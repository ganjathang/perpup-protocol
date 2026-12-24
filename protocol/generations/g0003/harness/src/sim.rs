// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

use std::collections::{BTreeMap, BTreeSet};
use std::ops::Deref;

use litesvm::types::TransactionResult;
use litesvm::LiteSVM;
use solana_account::Account;
use solana_address::Address;
use solana_clock::Clock;
use solana_message::AddressLookupTableAccount;
use solana_transaction::versioned::VersionedTransaction;

const SYSTEM_PROGRAM: Address = Address::from_str_const("11111111111111111111111111111111");
const TOKEN_PROGRAM: Address = Address::from_str_const("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
const SYSVAR_OWNER: Address = Address::from_str_const("Sysvar1111111111111111111111111111111111111");
const NATIVE_LOADER: Address = Address::from_str_const("NativeLoader1111111111111111111111111111111");

/// The two runtime profiles.
///
/// `baseline` is the simulator default. `direct-mapping` is
/// the profile of the qualified upstream runner: mainnet features of Agave 4.3.2 plus
/// account data direct mapping and the other gates that the simulator's list lacks.
pub fn runtime(profile: &str) -> LiteSVM {
    use agave_feature_set::*;

    match profile {
        "baseline" => LiteSVM::new().with_precompiles(),
        "direct-mapping" => {
            let mut features = LiteSVM::mainnet_feature_set();
            for (gate, slot) in [
                (virtual_address_space_adjustments::ID, 473_472_000),
                (account_data_direct_mapping::ID, 473_904_000),
                (direct_account_pointers_in_program_input::ID, 476_064_000),
                (enable_sha512_syscall::ID, 476_496_000),
                (set_lamports_per_byte_to_2575::ID, 479_520_000),
                (disable_sbpf_v0_v1_v2_deployment::ID, 479_952_000),
            ] {
                features.activate(&gate, slot);
            }
            assert_eq!(features.active().len(), 258);
            LiteSVM::default()
                .with_feature_set(features)
                .with_builtins()
                .with_lamports(1_000_000_000_000_000)
                .with_sysvars()
                .with_feature_accounts()
                .with_default_programs()
                .with_sigverify(true)
                .with_blockhash_check(true)
                .with_precompiles()
        }
        _ => panic!("unknown runtime profile {profile}"),
    }
}

/// The simulator, with a record of every state that no sequence of transactions produced.
///
/// The wrapped simulator is private and only readable from outside, so a test cannot write an
/// account without passing `set_account`, which decides whether the write is reachable.
#[derive(Clone)]
pub struct Sim {
    svm: LiteSVM,
    /// Accounts holding constructed content, with their content before the first such write.
    constructed: BTreeMap<Address, Option<Account>>,
    wallets: BTreeSet<Address>,
    /// Clock of the last transaction that succeeded.
    executed_at: (u64, i64),
    /// A transaction succeeded on constructed state; everything after it is constructed too.
    derived: bool,
    /// Programs exchanged after their deployment, which no transaction can do to an immutable one.
    replaced: BTreeSet<Address>,
    /// Lookup tables that the messages of a suite are compiled with.
    lookup_tables: Vec<AddressLookupTableAccount>,
}

impl Deref for Sim {
    type Target = LiteSVM;
    fn deref(&self) -> &LiteSVM {
        &self.svm
    }
}

/// Offset of the supply in a mint.
const SUPPLY: usize = 36;

/// Mint and amount of a token account.
fn holding(account: &Account) -> Option<(Address, u64)> {
    let d = &account.data;
    (d.len() == 165).then(|| (Address::new_from_array(d[..32].try_into().unwrap()), u64::from_le_bytes(d[64..72].try_into().unwrap())))
}

fn is_unused(account: Option<&Account>) -> bool {
    account.is_none_or(|a| a.owner == SYSTEM_PROGRAM && a.data.is_empty())
}

fn same_content(a: Option<&Account>, b: Option<&Account>) -> bool {
    let absent = |x: Option<&Account>| x.is_none_or(|x| x.lamports == 0 && x.data.is_empty());
    match (a, b) {
        (Some(x), Some(y)) if !(absent(a) && absent(b)) => {
            x.lamports == y.lamports && x.data == y.data && x.owner == y.owner && x.executable == y.executable
        }
        _ => absent(a) && absent(b),
    }
}

impl Sim {
    pub fn new(profile: &str) -> Self {
        Self { svm: runtime(profile), constructed: BTreeMap::new(), wallets: BTreeSet::new(), executed_at: (0, i64::MIN), derived: false, replaced: BTreeSet::new(), lookup_tables: vec![] }
    }

    pub fn lookup_tables(&self) -> &[AddressLookupTableAccount] {
        &self.lookup_tables
    }

    pub fn use_lookup_table(&mut self, table: AddressLookupTableAccount) {
        self.lookup_tables.push(table);
    }

    pub fn forget_lookup_tables(&mut self) {
        self.lookup_tables.clear();
    }

    /// Why the current state counts as constructed; empty for a state transactions can reach.
    pub fn constructed(&self) -> Vec<String> {
        let mut why: Vec<String> = self.constructed.keys().map(|k| format!("account {k} written directly")).collect();
        why.extend(self.replaced.iter().map(|k| format!("program {k} replaced after its deployment")));
        let clock = self.svm.get_sysvar::<Clock>();
        if clock.slot < self.executed_at.0 || clock.unix_timestamp < self.executed_at.1 {
            why.push("clock set before the last executed transaction".into());
        }
        if self.derived {
            why.push("follows a transaction that succeeded on constructed state".into());
        }
        why
    }

    /// Writes an account. The write is reachable, and leaves no mark, when it
    /// - restores the content from before a constructed write,
    /// - only adds lamports to an address without data (a transfer),
    /// - allocates zeroed, rent-exempt data at an unused address (System `CreateAccount`), or
    /// - creates or rewrites an account owned by a program that is not deployed here (a third
    ///   party's program).
    ///
    /// Everything else marks the state as constructed. The rules do not know whether an address is
    /// program-derived, so an allocation at such an address needs a look in review.
    pub fn set_account(&mut self, key: Address, account: Account) {
        let old = self.svm.get_account(&key);
        let unused = is_unused(old.as_ref());
        let transfer = unused && is_unused(Some(&account)) && !account.executable
            && account.lamports >= old.as_ref().map_or(0, |a| a.lamports);
        let funded = !account.executable && !account.data.is_empty()
            && account.lamports >= self.svm.minimum_balance_for_rent_exemption(account.data.len());
        let creation = unused && funded;
        let allocation = creation && account.data.iter().all(|b| *b == 0);
        let own = old.as_ref().is_some_and(|a| a.owner == account.owner && !a.executable);
        let foreign = (creation || (own && funded)) && self.is_foreign(&account.owner);
        if !(transfer || allocation || foreign) {
            self.constructed.entry(key).or_insert(old);
        }
        self.svm.set_account(key, account).expect("write account");
        let now = self.svm.get_account(&key);
        if self.constructed.get(&key).is_some_and(|before| same_content(before.as_ref(), now.as_ref())) {
            self.constructed.remove(&key);
        }
    }

    /// Writes an account that no transaction can leave behind, whatever the rules above say.
    pub fn set_constructed(&mut self, key: Address, account: Account) {
        let old = self.svm.get_account(&key);
        self.constructed.entry(key).or_insert(old);
        self.svm.set_account(key, account).expect("write account");
    }

    fn is_foreign(&self, owner: &Address) -> bool {
        ![SYSVAR_OWNER, NATIVE_LOADER].contains(owner) && self.svm.get_account(owner).is_none()
    }

    /// Seeds a token account or mint of a test wallet. Balances of outside users are inputs of a
    /// test, not program state, so this leaves no mark; it refuses any address not seeded by it.
    /// Tokens of a seeded mint are minted: its supply moves with the balance.
    pub fn seed_wallet(&mut self, key: Address, account: Account) {
        assert_eq!(account.owner, TOKEN_PROGRAM, "only token accounts and mints are wallet fixtures");
        assert!(self.wallets.contains(&key) || self.svm.get_account(&key).is_none(), "{key} is not a wallet fixture");
        self.wallets.insert(key);
        let before = self.svm.get_account(&key).as_ref().and_then(holding);
        let after = holding(&account);
        self.svm.set_account(key, account).expect("seed wallet");
        for (mint, burned, minted) in [before.map(|(m, n)| (m, n, 0)), after.map(|(m, n)| (m, 0, n))].into_iter().flatten() {
            if !self.wallets.contains(&mint) { continue; }
            let mut account = self.svm.get_account(&mint).expect("seeded mint");
            let supply = u64::from_le_bytes(account.data[SUPPLY..SUPPLY + 8].try_into().unwrap());
            let supply = (supply - burned).checked_add(minted).expect("supply of a seeded mint");
            account.data[SUPPLY..SUPPLY + 8].copy_from_slice(&supply.to_le_bytes());
            self.svm.set_account(mint, account).expect("seeded mint");
        }
    }

    /// Every account a program owns.
    pub fn owned_by(&self, program: &Address) -> Vec<Address> {
        self.svm.get_program_accounts(program).into_iter().filter(|(_, a)| a.lamports > 0).map(|(k, _)| k).collect()
    }

    /// Whether the supply of `mint` is the sum of all token accounts there are.
    pub fn conserves(&self, mint: Address) -> bool {
        let held: u128 = self.svm.get_program_accounts(&TOKEN_PROGRAM).iter().filter_map(|(_, a)| holding(a)).filter(|(m, _)| *m == mint).map(|(_, n)| u128::from(n)).sum();
        let supply = self.svm.get_account(&mint).expect("mint").data[SUPPLY..SUPPLY + 8].try_into().unwrap();
        held == u128::from(u64::from_le_bytes(supply))
    }

    pub fn set_clock(&mut self, slot: u64, unix_timestamp: i64) {
        self.svm.set_sysvar(&Clock { slot, unix_timestamp, ..Clock::default() });
    }

    pub fn send_transaction(&mut self, tx: impl Into<VersionedTransaction>) -> TransactionResult {
        let on_constructed_state = !self.constructed().is_empty();
        let result = self.svm.send_transaction(tx);
        if result.is_ok() {
            let clock = self.svm.get_sysvar::<Clock>();
            self.executed_at = (clock.slot, clock.unix_timestamp);
            self.derived |= on_constructed_state;
        }
        result
    }

    pub fn airdrop(&mut self, key: &Address, lamports: u64) {
        self.svm.airdrop(key, lamports).expect("airdrop");
    }

    pub fn expire_blockhash(&mut self) {
        self.svm.expire_blockhash();
    }

    pub fn add_program(&mut self, id: Address, elf: &[u8]) {
        self.svm.add_program(id, elf).unwrap_or_else(|e| panic!("load program {id}: {e:?}"));
    }

    /// Exchanges a deployed program, which marks the state as constructed.
    pub fn replace_program(&mut self, id: Address, elf: &[u8]) {
        assert!(self.svm.get_account(&id).is_some_and(|a| a.executable), "{id} is not deployed");
        self.add_program(id, elf);
        self.replaced.insert(id);
    }

    pub fn add_program_with_loader(&mut self, id: Address, elf: &[u8], loader: Address) {
        self.svm.add_program_with_loader(id, elf, loader).unwrap_or_else(|e| panic!("load program {id}: {e:?}"));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const KEY: Address = Address::new_from_array([7; 32]);
    const FOREIGN: Address = Address::new_from_array([8; 32]);

    fn sim() -> Sim {
        let mut sim = Sim::new("baseline");
        sim.set_clock(100, 1_000);
        sim
    }
    fn account(sim: &Sim, owner: Address, data: Vec<u8>) -> Account {
        Account { lamports: sim.minimum_balance_for_rent_exemption(data.len()), data, owner, executable: false, rent_epoch: 0 }
    }

    #[test]
    fn reachable_writes_leave_no_mark() {
        let mut sim = sim();
        for (i, (owner, data)) in [(SYSTEM_PROGRAM, vec![]), (TOKEN_PROGRAM, vec![0; 165]), (FOREIGN, vec![1; 40])].into_iter().enumerate() {
            let a = account(&sim, owner, data);
            sim.set_account(Address::new_from_array([20 + i as u8; 32]), a);
        }
        assert!(sim.constructed().is_empty(), "{:?}", sim.constructed());
    }

    #[test]
    fn seeded_tokens_are_minted() {
        let mut sim = sim();
        let mint = account(&sim, TOKEN_PROGRAM, vec![0; 82]);
        sim.seed_wallet(FOREIGN, mint);
        let wallet = |sim: &Sim, amount: u64| {
            let mut a = account(sim, TOKEN_PROGRAM, vec![0; 165]);
            a.data[..32].copy_from_slice(FOREIGN.as_ref());
            a.data[64..72].copy_from_slice(&amount.to_le_bytes());
            a
        };
        for (key, amount, supply) in [(KEY, 5, 5), (Address::new_from_array([9; 32]), 7, 12), (KEY, 1, 8)] {
            let a = wallet(&sim, amount);
            sim.seed_wallet(key, a);
            assert_eq!(sim.get_account(&FOREIGN).unwrap().data[SUPPLY], supply);
            assert!(sim.conserves(FOREIGN));
        }
        let mut a = wallet(&sim, 2);
        a.data[108] = 1;
        sim.set_account(KEY, a);
        assert!(!sim.conserves(FOREIGN));
    }

    #[test]
    fn a_third_party_may_rewrite_only_its_own_accounts() {
        let mut sim = sim();
        let first = account(&sim, FOREIGN, vec![1; 40]);
        sim.set_account(KEY, first.clone());
        sim.set_account(KEY, Account { data: vec![2; 40], ..first.clone() });
        assert!(sim.constructed().is_empty());
        sim.set_account(KEY, Account { owner: Address::new_from_array([9; 32]), ..first });
        assert_eq!(sim.constructed().len(), 1);
    }

    #[test]
    fn program_owned_content_is_constructed_until_restored() {
        let mut sim = sim();
        let zero = account(&sim, TOKEN_PROGRAM, vec![0; 165]);
        sim.set_account(KEY, zero.clone());
        let mut changed = zero.clone();
        changed.data[64] = 1;
        sim.set_account(KEY, changed);
        assert_eq!(sim.constructed().len(), 1);
        sim.set_account(KEY, zero);
        assert!(sim.constructed().is_empty());
    }

    #[test]
    fn removing_or_draining_an_account_is_constructed() {
        let mut sim = sim();
        sim.airdrop(&KEY, 5_000_000);
        let mut a = sim.get_account(&KEY).unwrap();
        a.lamports -= 1;
        sim.set_account(KEY, a);
        assert_eq!(sim.constructed().len(), 1);
    }

    #[test]
    fn sysvar_writes_are_constructed() {
        let mut sim = sim();
        let rent = Address::from_str_const("SysvarRent111111111111111111111111111111111");
        let mut a = sim.get_account(&rent).unwrap();
        a.data[0] ^= 1;
        sim.set_account(rent, a);
        assert_eq!(sim.constructed().len(), 1);
    }

    #[test]
    fn a_clock_behind_an_executed_transaction_is_constructed() {
        let mut sim = sim();
        let payer = solana_keypair::Keypair::new_from_array([9; 32]);
        use solana_signer::Signer;
        sim.airdrop(&payer.pubkey(), 1_000_000_000);
        let tx = solana_transaction::Transaction::new_signed_with_payer(&[], Some(&payer.pubkey()), &[&payer], sim.latest_blockhash());
        sim.send_transaction(tx).expect("empty transaction");
        sim.set_clock(200, 1_001);
        assert!(sim.constructed().is_empty());
        sim.set_clock(100, 999);
        assert_eq!(sim.constructed().len(), 1);
        sim.set_clock(100, 1_000);
        assert!(sim.constructed().is_empty());
    }

    #[test]
    fn success_on_constructed_state_marks_everything_after_it() {
        let mut sim = sim();
        let payer = solana_keypair::Keypair::new_from_array([9; 32]);
        use solana_signer::Signer;
        sim.airdrop(&payer.pubkey(), 1_000_000_000);
        let zero = account(&sim, TOKEN_PROGRAM, vec![0; 165]);
        sim.set_account(KEY, zero.clone());
        let mut changed = zero.clone();
        changed.data[0] = 1;
        sim.set_account(KEY, changed);
        let tx = solana_transaction::Transaction::new_signed_with_payer(&[], Some(&payer.pubkey()), &[&payer], sim.latest_blockhash());
        sim.send_transaction(tx).expect("empty transaction");
        sim.set_account(KEY, zero);
        assert_eq!(sim.constructed(), ["follows a transaction that succeeded on constructed state"]);
    }

    #[test]
    #[should_panic(expected = "is not a wallet fixture")]
    fn wallet_seeding_refuses_program_state() {
        let mut sim = sim();
        let a = account(&sim, TOKEN_PROGRAM, vec![0; 165]);
        sim.set_account(KEY, a.clone());
        sim.seed_wallet(KEY, a);
    }
}
