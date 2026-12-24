// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

/// Schema identifier the Verifier of release R1 implements.
const SCHEMA: u64 = 1;
const SLOT_HASHES: Address = Address::from_str_const("SysvarS1otHashes111111111111111111111111111");
const LOOKUP: Address = Address::from_str_const("AddressLookupTab1e1111111111111111111111111");

fn core() -> Address { key(of_release(ids::COMPONENTS[0])) }
fn adapter_program() -> Address { key(of_release(ids::COMPONENTS[1])) }
fn matcher_program() -> Address { key(of_release(ids::COMPONENTS[2])) }
fn dex() -> Address { key(of_release(ids::PRE_STATE)) }
fn vault() -> Address { key(of_release(ids::VAULT)) }

fn program_name(a: Address) -> String {
    let known = [(register(), "Register"), (curve_program(), "Curve"), (wrapper(), "Wrapper"), (verifier(), "Verifier"), (feed(), "Feed"), (core(), "Core"),
                 (adapter_program(), "Adapter"), (matcher_program(), "Matcher"), (TOKEN, "Token"), (SYSTEM, "System"), (COMPUTE_BUDGET, "ComputeBudget"),
                 (ED25519, "Ed25519"), (LOOKUP, "LookupTable"), (ASSOCIATED, "AssociatedToken")];
    known.iter().find(|(k, _)| *k == a).map_or_else(|| a.to_string(), |(_, n)| n.to_string())
}

fn instruction_name(ix: &Instruction) -> String {
    let name = match (program_name(ix.program_id).as_str(), ix.data.first().copied()) {
        ("Curve", Some(op)) => match op { 0 => "Open", 1 => "BuyV1", 3 => "SellV1", 5 => "Reopen", 12 => "SweepV1", 31 => "FinalizeHandoverV1", _ => "other" },
        ("Register", Some(op)) => match op { 0 => "Initialize", 5 => "ProposeRelease", 6 => "ActivateRelease", 10 => "MarkResolved", 11 => "RecommendMarket", _ => "other" },
        ("Wrapper", Some(op)) => match op { 1 => "Identity", 6 => "GraduateV1", 7 => "RedeemResolved", 9 => "SettleFees", 10 => "ClaimFees", 12 => "RequestDeposit", 13 => "SettleLocked", 14 => "CollectLocked", 15 => "RecoverOrphan",
            16 => "RequestRedeem", 17 => "AssertPortfolio", 19 => "RefreshCapacity", 21 => "ExecuteLpRequest", 22 => "CancelLpRequest", 23 => "CollectRequest", _ => "unknown" },
        ("Verifier", Some(op)) => match op { 0 => "AssertGraduationV1", 1 => "AssertReleaseV1", 2 => "AssertOperatingV1", 3 => "AssertResolvedV1", _ => "unknown" },
        ("Feed", Some(op)) => match op { 0 => "Observe", 1 => "Aggregate", 3 => "InitMintRef", 4 => "InitPrice", 5 => "Publish", _ => "other" },
        ("Core", Some(op)) => match op { 0 => "InitDex", 5 => "InitPortfolio", 6 => "DepositCollateral", 7 => "WithdrawCollateral", 8 => "DepositInsurance", 10 => "RefreshLeg", 11 => "Trade", 12 => "Liquidate",
            13 => "ClearDeadLeg", 14 => "StartWindDown", 16 => "ResolveMarket", 17 => "ClaimResolved", 19 => "CloseAccount", 23 => "TradeWithMatcher", 24 => "DepositBuffer", _ => "other" },
        ("Adapter", Some(1)) => "Crank",
        ("Token", Some(op)) => match op { 3 => "Transfer", 9 => "CloseAccount", 10 => "FreezeAccount", 11 => "ThawAccount", _ => "other" },
        ("AssociatedToken", Some(1)) => "CreateIdempotent",
        ("System", Some(3)) => "CreateAccountWithSeed",
        ("ComputeBudget", Some(op)) => match op { 2 => "SetComputeUnitLimit", 3 => "SetComputeUnitPrice", _ => "other" },
        ("Ed25519", _) => "Verify",
        ("System", _) => "Transfer",
        ("Wrapper" | "Verifier", None) => "empty data",
        _ => "other",
    };
    format!("{}.{name}", program_name(ix.program_id))
}

/// Whether the quote mint has a freeze authority, and the DEX's `allowFreeze` flag.
#[derive(Clone, Copy)]
struct Collateral { freezable: bool, flag: u8 }
/// USDC has a freeze authority, so Core opens a DEX over it only with the flag set.
const LIKE_USDC: Collateral = Collateral { freezable: true, flag: 1 };
const WITHOUT_FREEZE: Collateral = Collateral { freezable: false, flag: 0 };

impl World {
    /// The issuer of the quote mint freezes or thaws an account.
    fn freeze(&mut self, account: Address) { self.token_state(account, 10); }
    fn thaw(&mut self, account: Address) { self.token_state(account, 11); }
    fn token_state(&mut self, account: Address, op: u8) {
        self.must(&[Instruction { program_id: TOKEN, accounts: vec![w(account), r(quote()), rs(issuer().pubkey())], data: vec![op] }], &[&issuer()]);
    }

    /// The deployed programs, one DEX, funded wallets and mints; no config. `replaced` programs are
    /// loaded from another role.
    fn programs(replaced: &[(&str, &str)]) -> Self { Self::programs_over(replaced, LIKE_USDC) }
    fn programs_over(replaced: &[(&str, &str)], collateral: Collateral) -> Self {
        let mut world = Self::without_dex(replaced, collateral.freezable);
        world.must(&[world.ix_init_dex(collateral.flag)], &[]);
        world
    }
    fn without_dex(replaced: &[(&str, &str)], freezable: bool) -> Self {
        let mut sim = Sim::new(&std::env::var("HARNESS_PROFILE").expect("HARNESS_PROFILE"));
        sim.set_clock(1, 1);
        for (id, role) in [(register(), "REGISTER"), (curve_program(), "CURVE"), (wrapper(), "WRAPPER"), (verifier(), "VERIFIER"), (feed(), "FEED"),
                           (core(), "CORE"), (adapter_program(), "ADAPTER"), (matcher_program(), "MATCHER")] {
            sim.add_program(id, &elf(replaced.iter().find(|(r, _)| *r == role).map_or(role, |(_, by)| *by)));
        }
        let mut world = Self { sim };
        for k in [keeper(), opener(), operator(), bootstrap(), wallet("stranger")] { world.sim.airdrop(&k.pubkey(), 100_000_000_000); }
        world.clock(BASE_SLOT, BASE_TIME);
        world.seed(quote(), quote_mint_bytes(freezable));
        for mint in [key(ids::SOURCE_QUOTE_MINT), named("mint A"), named("mint B")] { world.seed(mint, mint_bytes(named("issuer"), 1_000_000)); }
        world.seed(treasury(), token_bytes(quote(), key(ids::TREASURY_OWNER), 11));
        for user in ["alice", "bob", "carol"] {
            world.sim.airdrop(&wallet(user).pubkey(), 1_000_000_000);
            world.seed(quote_of(user), token_bytes(quote(), wallet(user).pubkey(), WALLET_QUOTE));
        }
        assert!(world.sim.conserves(quote()), "the supply of the quote mint is what the wallets hold");
        let lamports = world.rent(136);
        world.sim.set_account(dex(), Account { lamports, data: vec![0; 136], owner: core(), executable: false, rent_epoch: 0 });
        world
    }
    fn ix_init_dex(&self, allow_freeze: u8) -> Instruction {
        let (address, bump) = pda(core(), &[b"dvlt", dex().as_ref()]);
        assert_eq!(address, vault(), "the draft Wrapper is compiled with the DEX's vault");
        let data = [&[0, bump, 6, allow_freeze][..], &self.rent(165).max(2_039_280).to_le_bytes()].concat();
        Instruction { program_id: core(), accounts: vec![w(dex()), ws(keeper().pubkey()), r(quote()), w(vault()), r(TOKEN), r(SYSTEM)], data }
    }
    /// The lookup table of section 10.3, created by the lookup table program.
    fn lookup_table(&mut self) { self.lookup_table_by(&opener()); }
    /// The slot hashes stand still, so a second table needs another authority for another address.
    fn lookup_table_by(&mut self, authority: &Keypair) {
        let addresses = vec![SYSTEM, TOKEN, core(), adapter_program(), matcher_program(), quote(), dex(), vault(), config_key(), self.head(), INSTRUCTIONS, verifier(), register()];
        let slot = u64_at(&self.data(SLOT_HASHES), 8);
        let (table, bump) = pda(LOOKUP, &[authority.pubkey().as_ref(), &slot.to_le_bytes()]);
        let create = [&[0, 0, 0, 0][..], &slot.to_le_bytes(), &[bump]].concat();
        let mut extend = [&[2, 0, 0, 0][..], &(addresses.len() as u64).to_le_bytes()].concat();
        for a in &addresses { extend.extend(a.as_ref()); }
        let accounts = vec![w(table), rs(authority.pubkey()), ws(authority.pubkey()), r(SYSTEM)];
        self.must(&[create, extend].map(|data| Instruction { program_id: LOOKUP, accounts: accounts.clone(), data }), &[authority]);
        self.pass(1);
        self.sim.use_lookup_table(AddressLookupTableAccount { key: table, addresses });
    }
    /// Release 1 is the head and has its lookup table; no curve yet.
    fn with_head(replaced: &[(&str, &str)]) -> Self { Self::with_target(replaced, TARGET) }
    fn with_target(replaced: &[(&str, &str)], target: u64) -> Self {
        Self::programs(replaced).started(target)
    }
    /// The Register is initialised, release 1 is the head and its lookup table is active.
    fn started(mut self, target: u64) -> Self {
        self.must(&[ix_initialize(&self, target, FEE_BPS)], &[&bootstrap()]);
        self.release(wrapper());
        self.lookup_table();
        self
    }
    /// The curve of `site` is full; the mint has a price of 50 quote per lot in unit 1.
    fn full_at(mut self, site: &Site) -> Self {
        self.run(|w| step_open_at(w, site));
        self.fill(site);
        self.init_reference(site.mint);
        let round = self.round(site.mint, 0, 5_000_000);
        self.deliver(&round);
        self.init_price(site.mint, 1);
        self
    }
    /// The curve of `site` is filled by one purchase; both venues report `price` in unit 0 and `depth`.
    fn full_with(mut self, site: &Site, price: u64, depth: u64) -> Self {
        self.run(|w| step_open_at(w, site));
        self.run(|w| step_buy(w, site, "carol", 2 * w.curve(site).u(crv::TARGET)));
        self.init_reference(site.mint);
        let round = Round { depth, ..self.round(site.mint, 0, price) };
        self.deliver(&round);
        self.init_price(site.mint, self.selected(site.mint));
        self
    }
    fn fill(&mut self, site: &Site) {
        self.run(|w| step_buy(w, site, "alice", 10_000_000));
        self.run(|w| step_buy(w, site, "bob", 5_000_003));
        self.run(|w| step_buy(w, site, "carol", 2 * w.curve(site).u(crv::TARGET)));
    }
    /// Mint A's curve is full and everything a graduation needs exists.
    fn ready() -> Self { Self::ready_with(&[]) }
    fn ready_with(replaced: &[(&str, &str)]) -> Self { Self::with_head(replaced).full_at(&site_a()) }
    /// Time and slots pass together, at 400 ms per slot.
    fn pass(&mut self, seconds: i64) {
        let (slot, now) = self.now();
        self.clock(slot + seconds as u64 * 1_000 / SLOT_MS, now + seconds);
    }
}
