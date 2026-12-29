// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Every case runs twice: with a plain key and with a wallet program's address in its place. Both use the same trading
// account and token accounts, so that the records can be compared.

use generation_4_harness::TRADING_FEE_BPS;
use model::{difference, fee, Line};
use solana_program_runtime::solana_sbpf::program::BuiltinFunctionDefinition;

/// The pool's four fifths of the reward pot, and the market's buffer in basis points of the curve's target.
const POOL_SHARE_BPS: u64 = 8_000;
const TARGET_BUFFER_BPS: u64 = 80;
/// The curve's virtual reserves when it opens and its fee.
const VIRTUAL_QUOTE: u64 = 9_500_000_000;
const VIRTUAL_SHARES: u64 = 2_000_000_000_000;
const CURVE_FEE_BPS: u64 = 95;
/// The net amounts of the three buyers of the fixture, the last one more than the curve takes.
const PURCHASES: [u64; 3] = [10_000_000, 5_000_003, 2 * TARGET];
/// The mark at graduation.
const GRADUATION_MARK: u64 = 50_000_000;
/// Errors of the runtime, as `Outcome` shows them.
const DATA_CARRIER: &str = "InstructionError(1, InvalidArgument)";

#[derive(Clone, Copy, PartialEq, Debug)]
enum Kind { Key, Program }

#[derive(Clone, Copy)]
struct Holder { kind: Kind }

/// The wallet of the cases and its trading account and token accounts, by name.
const NAME: &str = "casey";
const WALLET_ID: u8 = 1;

impl Holder {
    fn address(self) -> Address {
        match self.kind { Kind::Key => wallet(NAME).pubkey(), Kind::Program => program::vault(WALLET_ID).0 }
    }
    fn portfolio(self) -> Address { portfolio_of(NAME) }
    fn quote(self) -> Address { quote_of(NAME) }
    fn shares(self, world: &World, p: &Pool) -> Address { associated(self.address(), world.share_mint(p)) }
    /// The instruction as this holder sends it.
    fn sends(self, ix: Instruction) -> Instruction {
        match self.kind { Kind::Key => ix, Kind::Program => program::wrap(WALLET_ID, ix) }
    }
    fn signers(self) -> Vec<Keypair> {
        match self.kind { Kind::Key => vec![wallet(NAME)], Kind::Program => vec![] }
    }
}

impl World {
    /// The holder's quote account, and the test wallet deployed.
    fn holder(&mut self, p: Option<&Pool>, kind: Kind) -> Holder {
        let holder = Holder { kind };
        self.sim.add_builtin(program::WALLET, |svm, id| svm.add_builtin(id, program::ProgramWallet::register));
        self.seed(holder.quote(), token_bytes(quote(), holder.address(), WALLET_QUOTE));
        if let Some(p) = p {
            let shares = holder.shares(self, p);
            self.seed(shares, token_bytes(self.share_mint(p), holder.address(), 0));
        }
        holder
    }

    /// `before` and then `ix` as the holder sends it, in one transaction.
    fn attempt(&mut self, holder: Holder, before: &[Instruction], ix: Instruction, also: &[Keypair]) -> Outcome {
        let mut ixs = vec![compute_limit(1_400_000)];
        ixs.extend_from_slice(before);
        ixs.push(holder.sends(ix));
        let mut signers = holder.signers();
        signers.extend(also.iter().map(Keypair::insecure_clone));
        send(self, &signers.iter().collect::<Vec<_>>(), &ixs)
    }

    #[track_caller]
    fn does(&mut self, label: &str, holder: Holder, before: &[Instruction], ix: Instruction, also: &[Keypair]) -> Outcome {
        let out = self.attempt(holder, before, ix, also);
        assert!(out.accepted, "{:?} {label}: {} from {}", holder.kind, out.error, out.program);
        println!("[measure] {:?} {label}: {} CU, {} bytes, depth {}", holder.kind, out.cu, out.bytes, out.max_invoke_depth);
        assert!(out.bytes <= 1_232, "{label}: {} bytes", out.bytes);
        out
    }

    /// `ix` with the fee payer's signature where the holder's stands, sent without the wallet: refused by `program`
    /// with `error`, and nothing changes.
    #[track_caller]
    fn refuses_the_payer(&mut self, label: &str, holder: Holder, before: &[Instruction], mut ix: Instruction, program: &str, error: &str) {
        for meta in &mut ix.accounts {
            if meta.pubkey == holder.address() { meta.pubkey = keeper().pubkey(); }
        }
        let mut ixs = vec![compute_limit(1_400_000)];
        ixs.extend_from_slice(before);
        ixs.push(ix);
        let out = send(self, &[], &ixs);
        let wanted = format!("InstructionError({}, {error})", ixs.len() - 1);
        assert_eq!((out.accepted, out.program.as_str(), out.error.as_str()), (false, program, wanted.as_str()), "{label}");
        assert!(out.changed.is_empty(), "{label}: {:?}", out.changed);
    }

    /// The trading account: the payer creates it, and the holder initializes it with the new account's signature.
    fn opens_account(&mut self, holder: Holder) {
        let create = self.create_account(holder.portfolio(), 904, core());
        let init = core_ix(vec![5], vec![r(dex()), ws(holder.portfolio()), rs(holder.address())]);
        self.does("open a trading account", holder, &[create], init, &[trading(NAME)]);
        let account = self.sim.get_account(&holder.portfolio()).expect("trading account");
        assert_eq!((account.owner, account.data.len()), (core(), 904));
        assert!(account.data.windows(32).any(|w| w == holder.address().as_ref()), "the holder owns it");
    }

    fn collateral_accounts(&self, holder: Holder) -> Vec<AccountMeta> {
        vec![r(dex()), w(holder.portfolio()), rs(holder.address()), w(holder.quote()), r(quote()), w(vault()), r(TOKEN)]
    }

    /// Capital and locked margin of the holder's trading account.
    fn booked(&self, holder: Holder) -> u64 {
        self.u(holder.portfolio(), pfl::CAPITAL) + self.u(holder.portfolio(), pfl::LOCKED)
    }

    fn request_deposit(&self, p: &Pool, holder: Holder, amount: u64, nonce: u32) -> (Address, Instruction) {
        let user = holder.address();
        let request = p.request(user, nonce);
        let mut data = vec![12u8];
        for v in [amount, 0] { data.extend(v.to_le_bytes()); }
        data.extend(nonce.to_le_bytes());
        for v in [self.rent(208), MAX] { data.extend(v.to_le_bytes()); }
        let ix = wrapper_ix(data, vec![ws(user), w(p.key), r(p.market), w(p.deposit_escrow), w(request), w(holder.quote()),
            r(holder.shares(self, p)), r(self.share_mint(p)), r(quote()), r(TOKEN), r(SYSTEM)]);
        (request, ix)
    }

    /// The holder's request with the fee payer as the one who asks: its own request address, the holder's accounts.
    fn payer_asks(&self, p: &Pool, holder: Holder, amount: u64) -> (Address, Instruction) {
        let (_, mut ix) = self.request_deposit(p, holder, amount, 101);
        let request = p.request(keeper().pubkey(), 101);
        ix.accounts[4].pubkey = request;
        (request, ix)
    }

    /// The payer's transfer that funds a request's address before the holder asks.
    fn funds(&self, request: Address) -> Instruction {
        let data = [&2u32.to_le_bytes()[..], &self.rent(208).to_le_bytes()].concat();
        Instruction { program_id: SYSTEM, accounts: vec![ws(keeper().pubkey()), w(request)], data }
    }

    /// A funded request, a later round and its execution. Returns the shares, checked against the pool's figures.
    fn joins(&mut self, p: &Pool, holder: Holder, amount: u64) -> u64 {
        let (request, ix) = self.request_deposit(p, holder, amount, 101);
        let lamports = self.lamports(holder.address());
        let (cash, escrow) = (self.tokens(holder.quote()), self.tokens(p.deposit_escrow));
        let (other, asks) = self.payer_asks(p, holder, amount);
        let funded = [self.funds(other)];
        // the Wrapper's errTokenAccount: a token account that is not the asker's
        self.refuses_the_payer("a request by the fee payer", holder, &funded, asks, "Wrapper", "Custom(1422)");
        let before = [self.funds(request)];
        self.does("request a pool deposit, funded by the payer", holder, &before, ix, &[]);
        assert_eq!((self.lamports(request), self.lamports(holder.address())), (self.rent(208), lamports), "nothing left the holder");
        let d = self.data(request);
        assert_eq!((key_at(&d, req::USER), key_at(&d, req::QUOTE), key_at(&d, req::SHARE)), (holder.address(), holder.quote(), holder.shares(self, p)));
        assert_eq!((self.tokens(holder.quote()), self.tokens(p.deposit_escrow)), (cash - amount, escrow + amount));
        assert_eq!(self.u(p.key, pol::PENDING_DEPOSIT), amount);

        self.priced_round(p);
        self.refresh(p, p.portfolio);
        // the execution books waiting fees first, which changes what a share costs
        if self.u(p.market, mkt::REWARD) > 0 { self.must(&[self.ix_settle_fees(p)], &[]); }
        let (m, total, capital, shares) = (self.money(p), self.total(p), self.capital(p), self.tokens(holder.shares(self, p)));
        let base = m.equity() + m.profit + m.buffer;
        let minted = part(amount, total, base);
        let cost = u64::try_from((u128::from(minted) * u128::from(base)).div_ceil(u128::from(total))).unwrap();
        assert!(minted > 0);
        self.executes(p, request);
        assert_eq!(self.tokens(holder.shares(self, p)) - shares, minted);
        assert_eq!(self.tokens(holder.quote()), cash - cost, "what the shares do not cost goes back");
        assert_eq!(self.capital(p), capital + cost);
        assert_eq!((self.lamports(holder.address()), self.exists(request)), (lamports + self.rent(208), false), "the rent goes to the holder");
        assert_eq!((self.u(p.key, pol::PENDING_DEPOSIT), self.tokens(p.deposit_escrow)), (0, escrow));
        minted
    }
}

#[test]
fn a_program_wallet_opens_an_account_pays_in_trades_and_withdraws() {
    let (base, p) = World::graduated();
    let records = [Kind::Key, Kind::Program].map(|kind| {
        let mut world = base.clone();
        let holder = world.holder(None, kind);
        world.opens_account(holder);

        let paid = 1_000 * USDC;
        let vaulted = world.tokens(vault());
        let ix = core_ix([&[6][..], &paid.to_le_bytes()].concat(), world.collateral_accounts(holder));
        world.does("pay in collateral", holder, &[], ix, &[]);
        assert_eq!((world.booked(holder), world.tokens(holder.quote()), world.tokens(vault())), (paid, WALLET_QUOTE - paid, vaulted + paid));

        let (line, mark) = (Line::read(&world.data(p.matcher)), world.mark(&p));
        world.refresh(&p, p.portfolio);
        let cap = line.capacity(world.money(&p).equity(), mark);
        let quantity = cap / 2;
        let price = mark + line.distance(mark, cap, 0, quantity);
        let trade = core_ix([&[23, 0, 1][..], &quantity.to_le_bytes(), &price.to_le_bytes()].concat(),
            vec![r(dex()), w(holder.portfolio()), rs(holder.address()), w(p.portfolio), r(matcher_program()), w(p.matcher), r(INSTRUCTIONS), w(p.market)]);
        // the price account's record, the crank and `CheckMark` need no signer, so a program wallet sends them as they are
        let checks = world.checks_mark(&p);
        world.refuses_the_payer("a trade by the fee payer", holder, &checks, trade.clone(), "Core", "IllegalOwner");
        world.does("open against the pool", holder, &checks, trade, &[]);
        assert_eq!((world.u(p.matcher, 16), world.u(p.matcher, 24)), (price, quantity), "the quote");
        let (mine, pools) = (world.position(&p, holder.portfolio()).unwrap(), world.position(&p, p.portfolio).unwrap());
        assert_eq!((mine.raw, pools.raw), (quantity, quantity));
        assert_ne!(mine.side, pools.side);
        let costs = difference(quantity, price, mark) + fee(quantity, mark, TRADING_FEE_BPS);
        assert_eq!(world.booked(holder), paid - costs);

        let out = 100 * USDC;
        let mut accounts = world.collateral_accounts(holder);
        accounts.push(r(p.market));
        let (cash, vaulted) = (world.tokens(holder.quote()), world.tokens(vault()));
        let ix = core_ix([&[7][..], &out.to_le_bytes()].concat(), accounts);
        // Core's ownerMismatch
        world.refuses_the_payer("a withdrawal by the fee payer", holder, &[], ix.clone(), "Core", "Custom(111)");
        world.does("withdraw with the position open", holder, &[], ix, &[]);
        assert_eq!((world.booked(holder), world.tokens(holder.quote()), world.tokens(vault())), (paid - costs - out, cash + out, vaulted - out));
        (quantity, price, world.booked(holder), world.tokens(holder.quote()), mine.side)
    });
    assert_eq!(records[0], records[1], "the plain key and the program wallet end the same");
}

/// The same on a price account that the price program made: each fill has the look, the record, the crank and, where
/// it adds, the matcher's check ahead of the wallet's own instruction.
#[test]
fn a_program_wallet_opens_and_closes_on_a_real_pool_price() {
    let (mut world, p, rp) = World::real_graduated();
    world.trader("bob", 1_000 * USDC);
    let holder = world.holder(None, Kind::Program);
    world.opens_account(holder);
    let paid = 1_000 * USDC;
    let ix = core_ix([&[6][..], &paid.to_le_bytes()].concat(), world.collateral_accounts(holder));
    world.does("pay in collateral", holder, &[], ix, &[]);
    let quantity = world.capacity(&p) / 16;
    let out = world.real_fill(&p, &rp, "bob", false, 2 * quantity, true);
    measured_real("another trader opens short", &out);
    for (label, buys, adds) in [("program wallet opens long", true, false), ("program wallet closes, adding to the pool", false, true)] {
        world.pass(1);
        let mut before: Vec<Instruction> = world.current(&p, &rp).into();
        if adds { before.push(world.ix_check(&p)); }
        for k in [p.portfolio, holder.portfolio()] {
            if world.position(&p, k).is_some() { before.push(world.ix_refresh(&p, k)); }
        }
        let limit: u64 = if buys { 1_000_000_000_000 } else { 1 };
        let trade = core_ix([&[23, 0, u8::from(buys)][..], &quantity.to_le_bytes(), &limit.to_le_bytes()].concat(),
            vec![r(dex()), w(holder.portfolio()), rs(holder.address()), w(p.portfolio), r(matcher_program()), w(p.matcher), r(INSTRUCTIONS), w(p.market)]);
        world.does(label, holder, &before, trade, &[]);
    }
    assert!(world.position(&p, holder.portfolio()).is_none_or(|l| l.raw == 0));
    let mut accounts = world.collateral_accounts(holder);
    accounts.push(r(p.market));
    let out = world.booked(holder);
    let cash = world.tokens(holder.quote());
    let ix = core_ix([&[7][..], &out.to_le_bytes()].concat(), accounts);
    world.does("program wallet is paid out", holder, &[], ix, &[]);
    assert_eq!((world.booked(holder), world.tokens(holder.quote())), (0, cash + out));
}

#[test]
fn a_program_wallet_joins_the_pool_with_a_funded_request() {
    let (base, p) = World::graduated();
    let records = [Kind::Key, Kind::Program].map(|kind| {
        let mut world = base.clone();
        let holder = world.holder(Some(&p), kind);
        let shares = world.joins(&p, holder, 100 * USDC);
        (shares, world.tokens(holder.quote()), world.capital(&p), world.lamports(holder.address()))
    });
    assert_eq!(records[0], records[1]);
}

/// Without the payer's transfer the Wrapper takes the rent from the holder with a System transfer, which refuses an
/// account that carries data. An address without data pays through the same call.
#[test]
fn an_unfunded_request_needs_a_wallet_address_without_data() {
    let (base, p) = World::graduated();
    let lamports = 1_000_000_000;
    let with = |data: Vec<u8>| {
        let mut world = base.clone();
        let holder = world.holder(Some(&p), Kind::Program);
        let owner = if data.is_empty() { SYSTEM } else { program::WALLET };
        world.sim.set_account(holder.address(), Account { lamports, data, owner, executable: false, rent_epoch: 0 });
        (world, holder)
    };

    let (mut world, holder) = with(vec![7; 8]);
    let (request, ix) = world.request_deposit(&p, holder, 100 * USDC, 101);
    let out = world.attempt(holder, &[], ix, &[]);
    println!("[measure] unfunded request of an owner with data: {} from {}, depth {}", out.error, out.program, out.max_invoke_depth);
    assert_eq!((out.accepted, out.error.as_str(), out.program.as_str()), (false, DATA_CARRIER, "System"));
    assert!(out.changed.is_empty() && !world.exists(request), "{:?}", out.changed);
    // the same owner with its data joins when the payer funds the request's address
    world.joins(&p, holder, 100 * USDC);

    let (mut world, holder) = with(vec![]);
    let (request, ix) = world.request_deposit(&p, holder, 100 * USDC, 101);
    let out = world.does("request a pool deposit, paid by the wallet's address", holder, &[], ix, &[]);
    assert_eq!(out.max_invoke_depth, 3, "wallet, Wrapper, System");
    assert_eq!((world.lamports(request), world.lamports(holder.address())), (world.rent(208), lamports - world.rent(208)));
}

/// What the fixture's purchases leave: the shares they mint, and what holders and pool have in the fees beyond the
/// buffer. Each purchase takes `net` for `net * virtualShares / (virtualQuote + net)` shares. Its fee fills the buffer
/// up to 80 basis points of the reserve; four fifths of the rest are the holders', to whom a buyer also pays the
/// entry. No purchase here comes near the cap of the pot.
fn founding() -> (u64, u64) {
    let (mut quote, mut shares, mut minted) = (VIRTUAL_QUOTE, VIRTUAL_SHARES, 0);
    let (mut buffer, mut shared, mut entries) = (0, 0, 0);
    for wanted in PURCHASES {
        let net = wanted.min(TARGET - (quote - VIRTUAL_QUOTE));
        let out = part(net, shares, quote + net);
        let pot = entries + shared - shared / 5;
        if minted > 0 { entries += u64::try_from((u128::from(pot) * u128::from(out)).div_ceil(u128::from(minted))).unwrap(); }
        (quote, shares, minted) = (quote + net, shares - out, minted + out);
        let fee = (net * CURVE_FEE_BPS).div_ceil(10_000);
        let filled = fee.min(part(quote - VIRTUAL_QUOTE, TARGET_BUFFER_BPS, 10_000) - buffer);
        buffer += filled;
        shared += fee - filled;
    }
    assert_eq!((quote - VIRTUAL_QUOTE, buffer), (TARGET, part(TARGET, TARGET_BUFFER_BPS, 10_000)), "the purchases fill the curve");
    (minted, entries + shared - shared / 5)
}

/// What the redemption pays follows from the fixture: a curve of `TARGET`, the mark at graduation, the working
/// settings of the matcher, the holder's deposit and the founding shares of the curve's purchases.
#[test]
fn a_program_wallet_redeems_after_the_market_ended() {
    let (mut base, p) = World::graduated();
    let ((founding, extra), mark) = (founding(), base.mark(&p));
    assert_eq!((base.total(&p), base.pool_supply(&p)), (founding, founding), "the shares of the curve's purchases");
    let buffer = TARGET * TARGET_BUFFER_BPS / 10_000;
    assert_eq!((mark, base.capital(&p), base.u(p.market, mkt::BUFFER)), (GRADUATION_MARK, TARGET + extra, buffer));

    // a trader goes long one largest opening against the pool: a fifteenth of the capital as notional
    let largest = u64::try_from(u128::from(TARGET + extra) * 1_000_000 / (15 * u128::from(mark))).unwrap();
    let line = Line { depth: u64::MAX, half_spread: 20, skew: 3, slope: 800, max_oi: 2 * largest, base: largest };
    assert_eq!(base.capacity(&p), largest);
    base.trader("tom", 1_000 * USDC);
    base.trade(&p, "tom", true, false, largest);
    let price = mark + line.distance(mark, largest, 0, largest);
    // the pool gets the price difference and pays its own fee; both fees go to the reward pot, four fifths of it back
    let own_fee = fee(largest, mark, TRADING_FEE_BPS);
    let reward = 2 * own_fee;
    let capital = TARGET + extra + difference(largest, price, mark) - own_fee + part(reward, POOL_SHARE_BPS, 10_000);

    // the deposit pays for equity and buffer per share; the market then ends at the unchanged mark, and the buffer is
    // the pool's
    let amount = 100 * USDC;
    let minted = part(amount, founding, capital + buffer);
    let cost = u64::try_from((u128::from(minted) * u128::from(capital + buffer)).div_ceil(u128::from(founding))).unwrap();
    let equity = capital + cost + buffer;
    let pay = part(minted, equity, founding + minted);

    let records = [Kind::Key, Kind::Program].map(|kind| {
        let mut world = base.clone();
        let holder = world.holder(Some(&p), kind);
        let shares = world.joins(&p, holder, amount);
        // free capital and the margin that the pool's position locks
        assert_eq!((shares, world.money(&p).equity()), (minted, capital + cost));
        world.wind_down(&p);
        world.resolve(&p, &["tom"]);
        world.claim(&p, portfolio_of("tom"));
        assert!(world.status(&p) >= 2);

        let user = holder.address();
        let mut accounts = vec![ws(user)];
        accounts.extend(world.block(&p));
        accounts.extend([w(holder.shares(&world, &p)), w(holder.quote())]);
        let ix = wrapper_ix([&[7][..], &shares.to_le_bytes(), &pay.to_le_bytes(), &[ACCEPT_ZERO]].concat(), accounts);
        let cash = world.tokens(holder.quote());
        let out = world.does("redeem after the market ended", holder, &[], ix, &[]);
        assert_eq!(out.max_invoke_depth, if kind == Kind::Program { 4 } else { 3 }, "Wrapper, Core, Token");
        assert_eq!(world.tokens(holder.quote()), cash + pay);
        assert_eq!((world.tokens(holder.shares(&world, &p)), world.pool_supply(&p)), (0, founding));
        assert_eq!((world.capital(&p), world.u(p.market, mkt::BUFFER)), (equity - pay, 0));
        (shares, pay, world.tokens(holder.quote()), world.capital(&p))
    });
    assert_eq!(records[0], records[1]);
}
