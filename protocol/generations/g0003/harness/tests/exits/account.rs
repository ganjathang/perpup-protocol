// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// A user who starts with a wallet, some SOL and one USDC account, creates every other account in a
// transaction and pays the network fees. Every lamport a transaction moves is recorded by name.

const DORA: &str = "dora";
const SOL: u64 = 1_000_000_000;

fn dora() -> Keypair { wallet(DORA) }

/// `user` creates the own token account for `mint` and pays its rent.
fn ix_share_account(user: &str, mint: Address) -> Instruction {
    let owner = at(user);
    Instruction { program_id: ASSOCIATED, data: vec![1], accounts: vec![ws(owner), w(associated(owner, mint)), r(owner), r(mint), r(SYSTEM), r(TOKEN)] }
}
/// The owner closes an empty token account.
fn ix_close_tokens(user: &str, account: Address) -> Instruction {
    Instruction { program_id: TOKEN, accounts: vec![w(account), w(at(user)), rs(at(user))], data: vec![9] }
}
/// Core CloseAccount on an empty trading account; the lamports go to the owner.
fn ix_close_trading(user: &str) -> Instruction { core_ix(vec![19], vec![w(portfolio_of(user)), rs(at(user)), w(at(user))]) }

impl World {
    /// `user` has `sol` lamports and USDC, and no other account.
    fn newcomer(&mut self, user: &str, sol: u64) {
        self.sim.airdrop(&at(user), sol);
        self.seed(quote_of(user), token_bytes(quote(), at(user), WALLET_QUOTE));
    }
    /// `user` signs alone, creates the share account and pays for it.
    fn creates_shares(&mut self, user: &str, mint: Address) {
        let out = send_by(self, &wallet(user), &[], &[ix_share_account(user, mint)]);
        assert!(out.accepted, "a share account of {user}: {} from {}", out.error, out.program);
    }
    /// The two instructions that create a trading account.
    fn ixs_trading_account(&self, user: &str) -> [Instruction; 2] {
        let (owner, new) = (at(user), portfolio_of(user));
        let mut data = 3u32.to_le_bytes().to_vec();
        data.extend(owner.as_ref());
        data.extend((TRADING_SEED.len() as u64).to_le_bytes());
        data.extend(TRADING_SEED.as_bytes());
        for v in [self.rent(976), 976] { data.extend(v.to_le_bytes()); }
        data.extend(core().as_ref());
        [Instruction { program_id: SYSTEM, accounts: vec![ws(owner), w(new)], data }, core_ix(vec![5], vec![w(dex()), w(new), rs(owner)])]
    }
    /// A fill against the pool at the state of now, bound to `limit`.
    fn ix_fill(&self, p: &Pool, user: &str, own: Address, buy: bool, quantity: u64, limit: u64) -> Instruction {
        let (mine, pool) = (self.open_position(p, own), self.open_position(p, p.portfolio));
        let closes = mine.is_some_and(|l| l.long != buy);
        let reduces = pool.is_some_and(|l| l.long == buy);
        let (mode, side) = if closes && reduces { (1, !buy) } else if closes || reduces { (4, buy) } else { (0, buy) };
        let matcher = key_at(&self.data(p.portfolio), 112);
        let data = [&[23, 1, mode, u8::from(side)][..], &quantity.to_le_bytes(), &limit.to_le_bytes()].concat();
        core_ix(data, vec![w(dex()), w(own), rs(at(user)), w(p.portfolio), r(matcher_program()), w(matcher), w(p.market), r(p.price())])
    }
    fn largest_fill(&self, p: &Pool) -> u64 { self.u(key_at(&self.data(p.portfolio), 112), 400) }
}

/// A transaction built one instruction after the other, each against the state the earlier ones leave.
struct Draft { world: World, ixs: Vec<Instruction>, by: &'static str }
impl Draft {
    /// Starts with a unit limit and a priority fee, as every transaction of a client does.
    fn new(world: &World, by: &'static str) -> Self { Self { world: world.clone(), ixs: vec![compute_limit(400_000), compute_price(1_000)], by } }
    fn add(&mut self, ix: Instruction) {
        let by = wallet(self.by);
        let signers: Vec<&Keypair> = [&by].into_iter().filter(|k| ix.accounts.iter().any(|a| a.is_signer && a.pubkey == k.pubkey())).collect();
        self.world.must(std::slice::from_ref(&ix), &signers);
        self.ixs.push(ix);
    }
}

/// Names for the accounts whose lamports a case follows.
type Names = Vec<(Address, String)>;

fn curve_names(site: &Site) -> Names {
    [(site.key, "curve"), (site.shares(0), "share mint"), (site.escrow(), "curve escrow"), (site.fee_escrow(), "curve fee escrow"), (slot_key(site.mint), "mint slot"), (site.record().0, "market record"),
     (treasury(), "treasury"), (keeper().pubkey(), "helper"), (opener().pubkey(), "opener"), (ref_key(site.mint), "price reference")].map(|(k, n)| (k, n.to_string())).into()
}
fn user_names(user: &str, mint: Address) -> Names {
    [(at(user), "user"), (shares_of(user, mint), "share account"), (portfolio_of(user), "trading account"), (quote_of(user), "USDC account")].map(|(k, n)| (k, n.to_string())).into()
}
fn pool_names(p: &Pool) -> Names {
    p.created().into_iter().chain([(p.reserve_receiver, "reserve receiver"), (p.price(), "price account"), (dex(), "exchange"), (vault(), "vault")]).map(|(k, n)| (k, n.to_string())).collect()
}

/// Where the lamports of one transaction went. Positive: the account has more than before.
struct Flow { fee: u64, moved: Vec<(String, i128)> }
impl Flow {
    fn of(&self, name: &str) -> i128 { self.moved.iter().find(|(n, _)| n == name).map_or(0, |(_, by)| *by) }
}

impl Suite {
    /// One transaction of `payer`, who pays the network fee. The row records the lamports of every account
    /// that has more or fewer afterwards; an account without a name in `names` fails the case.
    #[allow(clippy::too_many_arguments)]
    fn paid_by(&mut self, world: &mut World, payer: &Keypair, name: &str, proves: &str, ixs: &[Instruction], names: &Names) -> Flow {
        let before = world.clone();
        let row = self.case_by(world, payer, name, proves, ixs, &[], Expect::Ok, "");
        let fee = transaction_fee(1, ixs);
        let mut keys: Vec<Address> = ixs.iter().flat_map(|ix| ix.accounts.iter().map(|a| a.pubkey)).chain([payer.pubkey()]).collect();
        keys.sort();
        keys.dedup();
        let mut moved = vec![];
        for k in keys {
            let by = i128::from(world.lamports(k)) - i128::from(before.lamports(k));
            if by == 0 { continue; }
            let label = names.iter().find(|(known, _)| *known == k).map(|(_, n)| n.clone());
            row.check(label.is_some(), &format!("the account {k} whose lamports changed is known"));
            let label = label.unwrap_or(k.to_string());
            row.metric(&format!("lamports {} {label}", if by > 0 { "to" } else { "from" }), by.unsigned_abs() as u64);
            moved.push((label, by));
        }
        row.metric("networkFee", fee).metric("signatures", 1);
        let bytes = row.out.bytes;
        row.check(moved.iter().map(|(_, by)| by).sum::<i128>() == -i128::from(fee), "all lamports that moved add up to the network fee");
        row.check(bytes <= 1_232, "at most 1,232 bytes");
        Flow { fee, moved }
    }
}
