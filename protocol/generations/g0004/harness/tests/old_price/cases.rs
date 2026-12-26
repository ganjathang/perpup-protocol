// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// One market whose price stops and one whose price goes on, with everything a user can have in the first.

/// Slots since the last price of the market, and what was done to the market then.
const AGES: [(&str, u64); 8] = [("fresh", 10), ("over a minute", 300), ("outage", 3_500), ("at the bound", 9_000),
    ("past the bound", 9_001), ("after the expiry", 412_000), ("ending", 9_001), ("resolved", 9_001)];
/// What a row expects at each of `AGES`: `ok`, or the first letter of the program that refuses, and its code.
type Answers = (&'static str, &'static str);
/// What both lines answer alike. "Later price": the market had one after the request was made.
const ALIKE: [Answers; 20] = [
    ("withdraw, no position",                         "ok    ok    ok    ok    ok    ok    ok    ok"),
    ("withdraw, position in another market",          "ok    ok    ok    ok    ok    ok    ok    ok"),
    ("collect a returned deposit",                    "ok    ok    ok    ok    ok    ok    ok    ok"),
    ("collect an owed payout",                        "ok    ok    ok    ok    ok    ok    ok    ok"),
    ("collect settled shares",                        "ok    ok    ok    ok    ok    ok    ok    ok"),
    ("cancel a deposit, no later price, owner",       "W1434 ok    ok    ok    ok    ok    ok    ok"),
    ("cancel a deposit, no later price, stranger",    "W1434 W1437 ok    ok    ok    ok    W1437 W1437"),
    ("execute a deposit, no later price",             "W1432 W1432 W1432 W1432 W1432 ok    ok    ok"),
    ("cancel a withdrawal, no later price, owner",    "W1434 ok    ok    ok    ok    ok    ok    ok"),
    ("cancel a withdrawal, no later price, stranger", "W1434 W1437 ok    ok    ok    ok    W1437 W1437"),
    ("execute a withdrawal, no later price",          "W1432 W1432 W1432 W1432 W1432 ok    ok    ok"),
    ("cancel a deposit, later price, owner",          "W1435 W1435 ok    ok    ok    ok    ok    ok"),
    ("cancel a deposit, later price, stranger",       "W1435 W1435 W1437 W1437 W1437 W1437 W1437 W1437"),
    ("execute a deposit, later price",                "ok    W1433 W1433 W1433 W1433 ok    ok    ok"),
    ("cancel a withdrawal, later price, owner",       "W1435 W1435 ok    ok    ok    ok    ok    ok"),
    ("cancel a withdrawal, later price, stranger",    "W1435 W1435 W1437 W1437 W1437 W1437 W1437 W1437"),
    ("execute a withdrawal, later price",             "ok    W1433 W1433 W1433 W1433 ok    ok    ok"),
    ("settle locked shares",                          "ok    W1471 W1471 W1471 W1413 W1413 W1413 ok"),
    ("start the end",                                 "C105  C105  C105  C105  ok    ok    C101  C101"),
    // Shares are redeemed without a request only after the resolution, and after the locked ones are settled.
    ("redeem shares",                                 "W1407 W1407 W1407 W1407 W1407 W1407 W1407 W1415"),
];

/// `gets`: the account that is paid if the instruction succeeds and the amount. `fills`: whose position changes.
struct Act { name: &'static str, ixs: Vec<Instruction>, by: &'static str, gets: Option<(Address, u64)>, fills: Option<Address> }

/// Mint A's market at its last price. Tom has a position in it, Una one in the other market, Ida none.
struct Stopped {
    world: World, p: Pool, other: Pool, since: (u64, i64),
    returned: (Address, u64), owed: (Address, u64), lot: u64, priced: [Address; 2], unpriced: [Address; 2],
}

const IN: u64 = 5 * USDC;
const BACK: u64 = 1_000_000;

impl Stopped {
    fn new() -> Self {
        let (mut world, p, other) = two_markets();
        for user in ["tom", "una", "ida"] { world.trader(user, 1_000 * USDC); }
        world.priced(&other);
        let first = world.largest(&other) / 8;
        world.must(&[compute_limit(1_400_000), world.fill_of(&other, "una", true, first)], &[&wallet("una")]);

        // Carol's locked shares are settled and not collected; a part of Alice's stays locked.
        world.trades(&p, "tom");
        world.leaves_all(&p, "carol");
        world.reduces(&p, "tom", 0);
        world.priced(&p);
        world.must(&[compute_limit(1_400_000), world.ix_settle_locked(&p)], &[&opener()]);
        let lot = world.u(p.key, pol::UNPAID);
        assert!(lot > 0);
        world.trades(&p, "tom");
        world.leaves_all(&p, "alice");
        world.reduces(&p, "tom", 8);
        assert!(world.u(p.key, pol::LOCKED) > 0);

        // Bob's token account takes nothing while a deposit comes back and a redemption is paid.
        let join = world.asks(&p, &Deposit { min_out: MAX, nonce: 11, ..deposit("bob", IN) });
        let leave = world.asks_back(&p, &Redemption { nonce: 12, flags: ACCEPT_ZERO | NO_LOCK, ..redemption("bob", BACK) });
        world.patch(quote_of("bob"), |a| a.data[108] = 2);
        world.priced(&p);
        for request in [join, leave] { world.must(&[compute_limit(1_400_000), world.execution(&p, request)], &[]); }
        world.patch(quote_of("bob"), |a| a.data[108] = 1);
        let owed = world.u(p.key, pol::OWED_QUOTE) - IN;
        assert!(owed > 0);

        // Two requests from before the last price and two from after it.
        let pair = |world: &mut World, nonce: u32| [
            world.asks(&p, &Deposit { nonce, ..deposit("bob", IN) }),
            world.asks_back(&p, &Redemption { nonce: nonce + 1, flags: ACCEPT_ZERO | NO_LOCK, ..redemption("bob", BACK) }),
        ];
        let priced = pair(&mut world, 21);
        world.priced(&p);
        world.refresh(&p, portfolio_of("tom"));
        let since = (world.u(p.market, mkt::LAST_ORACLE), world.now().1);
        let unpriced = pair(&mut world, 31);
        Self { world, p, other, since, returned: (join, IN), owed: (leave, owed), lot, priced, unpriced }
    }
    /// The same market so many slots after its last price. The other one had a price shortly before.
    fn aged(&self, slots: u64) -> World {
        let mut world = self.world.clone();
        let at = |world: &mut World, slots: u64| world.clock(self.since.0 + slots, self.since.1 + seconds_of(slots) as i64);
        if slots >= 3_000 {
            at(&mut world, slots - 400);
            world.priced(&self.other);
            world.refresh(&self.other, portfolio_of("una"));
        }
        assert!(world.now().0 <= self.since.0 + slots);
        at(&mut world, slots);
        assert_eq!(world.u(self.p.market, mkt::LAST_ORACLE), self.since.0);
        world
    }
    /// In the resolved market Bob's shares are paid once the locked ones are settled.
    fn last_shares(&self, mut world: World) {
        let (p, cash) = (&self.p, world.tokens(quote_of("bob")));
        world.must(&[compute_limit(1_400_000), world.ix_settle_locked(p)], &[&opener()]);
        let all = world.held_by(p, "bob");
        world.must(&[compute_limit(1_400_000), world.redemption_after(p, "bob", all)], &[&wallet("bob")]);
        assert!(all > 0 && world.held_by(p, "bob") == 0 && world.tokens(quote_of("bob")) > cash);
    }
    fn acts(&self, world: &World, fresh: bool) -> Vec<Act> {
        let p = &self.p;
        // A client settles a position in the transaction that needs it; an ended market has none to settle.
        let settled = |m: &Pool, k: Address, ix: Instruction| {
            let due = world.position(m, k).is_some() && world.status(m) != 2;
            due.then(|| world.ix_refresh(m, k)).into_iter().chain([ix]).collect::<Vec<_>>()
        };
        let withdraws = |user: &str, m: &Pool, amount: u64| {
            let mut accounts = vec![World::dex_meta(), w(portfolio_of(user)), rs(at(user)), w(quote_of(user)), r(quote()),
                w(vault()), r(TOKEN)];
            let held = [p, &self.other].into_iter().filter(|m| world.position(m, portfolio_of(user)).is_some());
            accounts.extend(held.map(|m| r(m.market)));
            settled(m, portfolio_of(user), core_ix([&[7][..], &amount.to_le_bytes()].concat(), accounts))
        };
        let paid = |name, ixs: Vec<Instruction>, by, to: Address, amount|
            Act { name, ixs, by, gets: Some((to, amount)), fills: None };
        let plain = |name, ixs: Vec<Instruction>, by| Act { name, ixs, by, gets: None, fills: None };
        let fill = |name, user: &'static str, buys, quantity| {
            let both = settled(p, p.portfolio, world.fill_of(p, user, buys, quantity));
            let (ix, first) = both.split_last().unwrap();
            let ixs = [first, &settled(p, portfolio_of(user), ix.clone())].concat();
            Act { name, ixs, by: user, gets: None, fills: Some(portfolio_of(user)) }
        };
        let (cash, shares) = (quote_of("bob"), world.shares(p, "bob"));
        let held = self.world.open_position(p, portfolio_of("tom")).unwrap().raw;
        let all = world.held_by(p, "bob");
        let mut acts = vec![
            paid("withdraw, no position", withdraws("ida", p, 1_000 * USDC), "ida", quote_of("ida"), 1_000 * USDC),
            paid("withdraw, position in this market", withdraws("tom", p, USDC), "tom", quote_of("tom"), USDC),
            paid("withdraw, position in another market", withdraws("una", &self.other, USDC), "una", quote_of("una"), USDC),
            paid("collect a returned deposit", vec![world.collection(p, "bob", self.returned.0)], "bob", cash, self.returned.1),
            paid("collect an owed payout", vec![world.collection(p, "bob", self.owed.0)], "bob", cash, self.owed.1),
            paid("collect settled shares", vec![world.ix_collect_locked(p, "carol", 0, 7)], "carol", quote_of("carol"), self.lot),
        ];
        for (requests, names) in [
            (self.unpriced, [
                ["cancel a deposit, no later price, owner", "cancel a deposit, no later price, stranger",
                    "execute a deposit, no later price"],
                ["cancel a withdrawal, no later price, owner", "cancel a withdrawal, no later price, stranger",
                    "execute a withdrawal, no later price"],
            ]),
            (self.priced, [
                ["cancel a deposit, later price, owner", "cancel a deposit, later price, stranger",
                    "execute a deposit, later price"],
                ["cancel a withdrawal, later price, owner", "cancel a withdrawal, later price, stranger",
                    "execute a withdrawal, later price"],
            ]),
        ] {
            for ((request, names), (to, amount)) in requests.iter().zip(names).zip([(cash, IN), (shares, BACK)]) {
                acts.push(paid(names[0], vec![world.cancellation(p, at("bob"), *request)], "bob", to, amount));
                acts.push(paid(names[1], vec![world.cancellation(p, at("stranger"), *request)], "stranger", to, amount));
                let ixs = settled(p, p.portfolio, world.execution(p, *request));
                // At a price that is too old it returns what was put in.
                acts.push(if fresh { plain(names[2], ixs, "stranger") } else { paid(names[2], ixs, "stranger", to, amount) });
            }
        }
        acts.extend([
            fill("open a trade", "ida", true, held),
            fill("reduce a trade", "tom", false, held / 2),
            fill("close a trade", "tom", false, held),
            plain("settle locked shares", settled(p, p.portfolio, world.ix_settle_locked(p)), "opener"),
            plain("start the end", vec![world.ix_end(p)], "stranger"),
            plain("redeem shares", vec![world.redemption_after(p, "bob", all)], "bob"),
        ]);
        acts
    }
}

impl World {
    /// The user buys, half the largest quantity of one opening.
    fn trades(&mut self, p: &Pool, user: &'static str) {
        self.priced(p);
        self.refresh(p, portfolio_of(user));
        self.must(&[compute_limit(1_400_000), self.fill_of(p, user, true, self.largest(p) / 2)], &[&wallet(user)]);
    }
    /// The user sells the position, but for one part of `keeps` if that is not zero.
    fn reduces(&mut self, p: &Pool, user: &'static str, keeps: u64) {
        self.priced(p);
        self.refresh(p, portfolio_of(user));
        let held = self.open_position(p, portfolio_of(user)).unwrap().raw;
        let quantity = held - held.checked_div(keeps).unwrap_or(0);
        self.must(&[compute_limit(1_400_000), self.fill_of(p, user, false, quantity)], &[&wallet(user)]);
        for k in [portfolio_of(user), p.portfolio] { self.refresh(p, k); }
        assert_eq!(self.open_position(p, portfolio_of(user)).map_or(0, |l| l.raw), held - quantity);
    }
    /// All shares of the user are redeemed; what the pool cannot pay now is locked in lot 7.
    fn leaves_all(&mut self, p: &Pool, user: &'static str) {
        let request = self.asks_back(p, &redemption(user, self.held_by(p, user)));
        self.priced(p);
        self.must(&[compute_limit(1_400_000), self.execution(p, request)], &[]);
    }
    fn held_by(&self, p: &Pool, user: &str) -> u64 { self.tokens(self.shares(p, user)) }
    /// What the instruction does on a copy: `ok`, with its effect checked, or who refused it.
    fn answers(&self, act: &Act) -> String {
        let mut next = self.clone();
        let ixs = [vec![compute_limit(1_400_000)], act.ixs.clone()].concat();
        let keys = [wallet(act.by), opener()];
        let signs = |k: &Keypair| ixs.iter().flat_map(|ix| &ix.accounts).any(|a| a.is_signer && a.pubkey == k.pubkey());
        let signers: Vec<&Keypair> = keys.iter().filter(|k| signs(k)).collect();
        let out = send(&mut next, &signers, &ixs);
        if !out.accepted {
            assert!(out.changed.is_empty(), "{}", act.name);
            let code = out.error.split("Custom(").nth(1).and_then(|rest| rest.split(')').next()).unwrap_or(&out.error);
            return format!("{}{code}", &out.program[..1]);
        }
        if let Some((to, amount)) = act.gets { assert_eq!(next.tokens(to) - self.tokens(to), amount, "{}", act.name); }
        if let Some(who) = act.fills { assert_ne!(next.data(who), self.data(who), "{}", act.name); }
        "ok".into()
    }
}

/// Every row at every age, against what both lines answer alike and what this one answers for itself.
pub fn checks(own: &[Answers]) {
    let stopped = Stopped::new();
    let mut table: Vec<(&str, Vec<String>)> = vec![];
    for (what, slots) in AGES {
        let mut world = stopped.aged(slots);
        if ["ending", "resolved"].contains(&what) { world.must(&[world.ix_end(&stopped.p)], &[]); }
        if what == "resolved" { world.resolved_with(&stopped.p, "tom"); }
        for (i, act) in stopped.acts(&world, slots == AGES[0].1).iter().enumerate() {
            if table.len() == i { table.push((act.name, vec![])); }
            table[i].1.push(world.answers(act));
        }
        if what == "resolved" { stopped.last_shares(world); }
    }
    assert_eq!(table.len(), ALIKE.len() + own.len());
    let wrong: Vec<String> = table.iter().filter_map(|(name, told)| {
        let (_, expected) = ALIKE.iter().chain(own).find(|(row, _)| row == name).unwrap_or_else(|| panic!("no row for {name}"));
        (told.iter().ne(expected.split_whitespace())).then(|| format!("{name}: {}, expected {expected}", told.join(" ")))
    }).collect();
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}
