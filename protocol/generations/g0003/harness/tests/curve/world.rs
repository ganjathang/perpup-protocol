// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

/// The program this suite is about, as named below.
const PROGRAM: &str = "Curve";
/// The test Verifier accepts any schema identifier.
const SCHEMA: u64 = 0x1122_3344_5566_7788;
fn program_name(a: Address) -> String {
    let known = [(register(), "Register"), (curve_program(), "Curve"), (wrapper(), "Wrapper"), (verifier(), "Verifier"), (feed(), "Feed"),
                 (TOKEN, "Token"), (SYSTEM, "System"), (COMPUTE_BUDGET, "ComputeBudget")];
    known.iter().find(|(k, _)| *k == a).map_or_else(|| a.to_string(), |(_, n)| n.to_string())
}

fn instruction_name(ix: &Instruction) -> String {
    let op = ix.data.first().copied();
    let name = match (program_name(ix.program_id).as_str(), op) {
        ("Curve", op) => op.map_or("empty data", |op| match op {
            0 => "Open", 1 => "BuyV1", 3 => "SellV1", 5 => "Reopen", 12 => "SweepV1", 13 => "RecoveryResetV1",
            30 => "HandoverV1", 31 => "FinalizeHandoverV1", _ => "unknown opcode",
        }),
        ("Register", Some(op)) => match op { 0 => "Initialize", 1 => "SetParams", 5 => "ProposeRelease", 6 => "ActivateRelease", 10 => "MarkResolved", _ => "other" },
        ("Wrapper", Some(0)) => "Graduate",
        ("Wrapper", Some(2)) => "Prepare",
        ("Token", Some(op)) => match op { 3 => "Transfer", 8 => "Burn", _ => "other" },
        ("ComputeBudget", _) => "SetComputeUnitLimit",
        ("Feed", _) => "Write",
        ("System", _) => "Transfer",
        _ => "other",
    };
    format!("{}.{name}", program_name(ix.program_id))
}

impl World {
    /// Deployed programs, funded wallets, mints and the accounts of the test release; no config.
    fn programs() -> Self {
        let mut sim = Sim::new(&std::env::var("HARNESS_PROFILE").expect("HARNESS_PROFILE"));
        sim.set_clock(1, 1);
        for (id, role) in [(register(), "REGISTER"), (curve_program(), "CURVE"), (wrapper(), "WRAPPER"), (next_wrapper(), "WRAPPER"), (verifier(), "VERIFIER"), (feed(), "FEED")] {
            sim.add_program(id, &elf(role));
        }
        // The components of a release are never executed here.
        for id in ids::COMPONENTS.map(key) {
            sim.add_program(id, &elf("WRAPPER"));
        }
        let mut world = Self { sim };
        for k in [keeper(), opener(), operator(), bootstrap(), wallet("stranger")] {
            world.sim.airdrop(&k.pubkey(), 100_000_000_000);
        }
        let least = world.rent(0);
        world.sim.airdrop(&wallet("poor payer").pubkey(), least);
        world.clock(BASE_SLOT, BASE_TIME);
        world.seed(quote(), quote_mint_bytes(true));
        for mint in [key(ids::SOURCE_QUOTE_MINT), named("mint A"), named("mint B")] {
            world.seed(mint, mint_bytes(named("issuer"), 1_000_000));
        }
        world.seed(key(ids::VAULT), token_bytes(quote(), named("vault owner"), 7_000_001));
        world.seed(treasury(), token_bytes(quote(), key(ids::TREASURY_OWNER), 11));
        world.third_party(key(ids::PRE_STATE), vec![0x5a; 104]);
        for user in ["alice", "bob", "carol"] {
            world.sim.airdrop(&wallet(user).pubkey(), 1_000_000_000);
            world.seed(quote_of(user), token_bytes(quote(), wallet(user).pubkey(), WALLET_QUOTE));
        }
        assert!(world.sim.conserves(quote()), "the supply of the quote mint is what the wallets hold");
        world
    }
    fn with_terms(target: u64, fee_bps: u64) -> Self {
        let mut world = Self::programs();
        world.must(&[ix_initialize(&world, target, fee_bps)], &[&bootstrap()]);
        world.release(wrapper());
        world
    }
    /// Release 1 is the head; no curve yet.
    fn with_head() -> Self { Self::with_terms(TARGET, FEE_BPS) }
    /// The curve of mint A is open and empty.
    fn open() -> Self { Self::open_with(TARGET, FEE_BPS) }
    fn open_with(target: u64, fee_bps: u64) -> Self {
        let mut world = Self::with_terms(target, fee_bps);
        world.run(step_open);
        world
    }
    /// Alice and Bob hold shares; the curve is at about 3 percent of its target.
    fn funded() -> Self {
        let mut world = Self::open();
        world.run(|w| step_buy(w, &site_a(), "alice", 10_000_000));
        world.run(|w| step_buy(w, &site_a(), "bob", 5_000_003));
        world
    }
    /// The curve reached its target and is frozen.
    fn full() -> Self { Self::funded().filled() }
    fn filled(mut self) -> Self {
        self.run(|w| step_buy(w, &site_a(), "carol", 2 * w.curve(&site_a()).u(crv::TARGET)));
        self
    }
    /// The curve of mint A graduated into release 1.
    fn graduated() -> Self {
        let mut world = Self::full();
        let g = world.graduation();
        world.must(&g.ixs(), &[&opener()]);
        world
    }
    /// An account of the test feed program with this time and slot, written by that program.
    fn evidence(&mut self, k: Address, size: usize, time: i64, slot: u64) {
        let lamports = self.rent(size);
        self.sim.set_account(k, Account { lamports, data: vec![0; size], owner: feed(), executable: false, rent_epoch: 0 });
        self.must(&[ix_feed_write(k, TIME_OFFSET, time as u64), ix_feed_write(k, SLOT_OFFSET, slot)], &[]);
    }
}
