// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The four states of section 11.3 in which a request waits although its price condition was met once. In
// each one six slots are recorded, counted from the request.

const WSOL_MINT: Address = Address::from_str_const("So11111111111111111111111111111111111111112");
/// WSOL at 50 USDC, as the FEED reads it at unit 0: price and confidence.
const WSOL_AT: (u64, u64) = (50_000_000, 50_000);

/// A two-hop round of the mint at `START`, signed against `WSOL_AT`: the instructions that verify and
/// store both records, and the one that takes the round in.
fn two_hop(world: &World, p: &Pool) -> (Vec<Instruction>, Instruction) {
    let round = Round { unit: p.unit, conf: 1_000, depth: 20_000_000_000, ..world.round(p.site.mint, p.unit, START / 50) };
    let leg = |venue: u16| [&venue.to_le_bytes()[..], &[venue as u8; 32], &[1], &[round.price, round.conf, round.depth, WSOL_AT.0, WSOL_AT.1].map(u64::to_le_bytes).concat()].concat();
    let digest = sha(&[b"PERPUP_PAIR_V1", &round.slot.to_le_bytes(), &round.time.to_le_bytes(), &[round.unit as u8], &leg(1), &leg(2)]);
    let store = [1, 2].into_iter().flat_map(|venue| {
        let mut message = round.message(venue);
        message[183] = 1;
        put(&mut message, 232, &digest[..24]);
        let [_, observe] = ix_observe(world, &round, venue);
        [ix_verify(&message), observe]
    }).collect();
    let mut take = ix_aggregate(&round);
    take.accounts[3] = r(ref_key(WSOL_MINT));
    (store, take)
}

impl World {
    fn wsol_round(&mut self) {
        if !self.exists(ref_key(WSOL_MINT)) { self.init_reference(WSOL_MINT); }
        let round = self.round(WSOL_MINT, -1, WSOL_AT.0 / 10);
        self.deliver(&round);
        assert_eq!(u64_at(&self.data(ref_key(WSOL_MINT)), 64) as i64, round.time, "the WSOL round was accepted");
    }
}

impl Life {
    /// Accepted from `slot` on, counted from the request, and not one slot earlier.
    fn opens(&mut self, name: &str, request: Address, slot: u64, signers: &[&'static str], ixs: &[Instruction]) {
        let mut other = self.clone();
        let left = self.world.u(request, req::SLOT) + slot - other.world.now().0;
        other.quiet(left - 1);
        let early = other.tries(signers, ixs);
        other.quiet(1);
        let out = other.try_send(signers, ixs);
        self.wrong = other.wrong;
        self.note(!early.accepted && out.accepted, format!("{name}: refused {} slots after the request with {}, accepted one slot later", slot - 1, early.error));
        self.value(name, slot);
    }
    fn since(&self, request: Address, slot: u64) -> u64 { slot - self.world.u(request, req::SLOT) }
    /// The last observation the price account shows and the last update of the market.
    fn records_last(&mut self, request: Address) {
        let signed = self.world.u(self.m[0].reference(), 80);
        let (observed, updated) = (self.since(request, signed), self.since(request, self.market_u(0, mkt::LAST_ORACLE)));
        self.value("1: last qualifying observation", observed);
        self.value("2: last update of the market", updated);
    }
    fn wind_down_opens(&mut self, request: Address) {
        let ix = self.ix_wind_down(0);
        let slot = self.since(request, self.market_u(0, mkt::LAST_ORACLE)) + STALE_SLOTS;
        self.opens("3: wind-down possible", request, slot, &[], &[ix]);
    }
    fn outage_opens(&mut self, request: Address, last: u64) {
        let ix = self.world.ix_cancel(&self.m[0], at("alice"), request, None);
        self.opens("4: outage rule", request, last + OUTAGE_AFTER_SLOTS, &["alice"], &[ix]);
    }
    fn expiry_opens(&mut self, request: Address) {
        let ix = self.ix_execute(0, request);
        self.opens("5: expiry", request, EXPIRY_AFTER_SLOTS, &[], &[ix]);
    }
    fn returned(&mut self, request_slot: u64) {
        let slot = self.world.now().0 - request_slot;
        self.value("6: first return of the shares", slot);
        self.statement("alice");
        let held = self.held(0, "alice");
        self.note(held > 0, format!("alice has {held} shares again"));
    }
    /// The market ends without a price and the request comes back from it.
    fn returned_by_wind_down(&mut self, asked: u64, request: Address) {
        self.until_overdue(0);
        self.winds_down(0);
        self.cancels(0, "alice", "alice", request);
        self.returned(asked);
    }
}

fn wait_cases(s: &mut Suite) {
    let (waiting, request) = Life::waiting();
    let asked = waiting.world.u(request, req::SLOT);
    s.group = "EXIT-WAITS";

    s.journey("all publication ends", "The owner takes the shares back twelve minutes after the last round, long before anything else opens", &waiting, |l| {
        l.round(0);
        l.alone = true;
        l.caller = "alice";
        l.records_last(request);
        let last = l.since(request, l.world.u(l.m[0].reference(), 88));
        l.outage_opens(request, last);
        l.wind_down_opens(request);
        l.expiry_opens(request);
        l.quiet(last + OUTAGE_AFTER_SLOTS - (l.world.now().0 - asked));
        l.cancels(0, "alice", "alice", request);
        l.returned(asked);
    });

    s.journey("the WSOL reference ends", "Two-hop rounds keep arriving and none is accepted: for the holder this is an outage", &waiting, |l| {
        let p = l.m[0];
        l.world.pass(4);
        l.world.wsol_round();
        let (store, take) = two_hop(&l.world, &p);
        for pair in store.chunks(2) { l.world.must(pair, &[]); }
        l.world.must(&[take, ix_publish(p.site.mint, p.unit)], &[]);
        let shown = l.world.shown(&p);
        l.same("converted price", shown, START);
        l.crank(0);
        l.records_last(request);
        let last = l.since(request, l.world.u(p.reference(), 88));
        l.outage_opens(request, last);
        l.wind_down_opens(request);
        l.expiry_opens(request);
        let mut refused = 0;
        while l.world.now().0 + EVIDENCE_AGE_SLOTS + 10 < asked + last + OUTAGE_AFTER_SLOTS {
            l.quiet(EVIDENCE_AGE_SLOTS + 10);
            let (store, take) = two_hop(&l.world, &p);
            for pair in store.chunks(2) { l.world.must(pair, &[]); }
            let out = l.tries(&[], &[take]);
            assert!(out.matches(&Expect::Code("Feed", 1010)), "{} from {}", out.error, out.program);
            refused += 1;
        }
        l.note(refused > 0, format!("{refused} two-hop rounds refused with 1010"));
        l.quiet(asked + last + OUTAGE_AFTER_SLOTS - l.world.now().0);
        l.caller = "alice";
        l.cancels(0, "alice", "alice", request);
        l.returned(asked);
    });

    s.journey("the price limit stays armed", "Every held-back round postpones the outage rule; the market runs out of updates, and its wind-down returns the shares", &waiting, |l| {
        let p = l.m[0];
        l.round(0);
        l.records_last(request);
        l.wind_down_opens(request);
        l.expiry_opens(request);
        let (mut held_back, mut last) = (0, 0);
        while l.age(0) + 1_500 < STALE_SLOTS {
            l.quiet(1_500);
            let price = if held_back % 2 == 0 { HIGH } else { START / 2 };
            let round = Round { unit: p.unit, ..l.world.round(p.site.mint, p.unit, price) };
            l.world.deliver(&round);
            assert_eq!(l.world.data(p.reference())[13], 1, "the limit is armed");
            held_back += 1;
            last = l.since(request, l.world.now().0);
            let mut later = l.clone();
            later.quiet(1_499);
            let ix = later.world.ix_cancel(&p, at("alice"), request, None);
            let out = later.try_send(&["alice"], &[ix]);
            l.wrong = later.wrong;
            assert!(out.matches(&Expect::Code("Wrapper", 1435)), "{} from {}", out.error, out.program);
        }
        l.note(true, format!("{held_back} rounds held back; the owner's cancellation is refused with 1435 all the time"));
        l.not_executed("execution while the limit is armed", request, 1433);
        // Only if no round followed the last one, and then later than the wind-down.
        l.outage_opens(request, last);
        l.caller = "alice";
        l.returned_by_wind_down(asked, request);
    });

    s.journey("evidence too old although the market is updated", "Signatures arrive at their slot limit on a fast cluster: the market lives on, nobody can execute, and the expiry returns the shares", &waiting, |l| {
        let p = l.m[0];
        let (mut late, mut last) = (0, 0);
        let expires = asked + EXPIRY_AFTER_SLOTS;
        loop {
            let left = expires - l.world.now().0;
            // The outage rule counts from the signed slot, one age limit before the delivery; rounds come more often.
            l.quiet(left.min(1_500));
            if left <= 1_500 { break; }
            let now = l.world.round(p.site.mint, p.unit, START);
            let round = Round { slot: now.slot - EVIDENCE_AGE_SLOTS, time: now.time - 45, ..now };
            l.world.deliver(&round);
            l.world.must(&[ix_publish(p.site.mint, p.unit)], &[]);
            l.quiet(1);
            l.crank(0);
            l.refresh(0, p.portfolio);
            let ix = l.ix_execute(0, request);
            let out = l.tries(&[], &[ix]);
            assert!(out.matches(&Expect::Code("Wrapper", 1433)), "{} from {}", out.error, out.program);
            let ix = l.world.ix_cancel(&p, at("alice"), request, None);
            let out = l.tries(&["alice"], &[ix]);
            assert!(out.matches(&Expect::Code("Wrapper", 1435)), "{} from {}", out.error, out.program);
            late += 1;
            last = l.since(request, l.world.u(p.reference(), 88));
        }
        l.note(late > 20, format!("{late} rounds, each taken in by the market; execution refused with 1433 and cancellation with 1435 after every one"));
        l.records_last(request);
        l.wind_down_opens(request);
        // The outage rule counts from the signed slot of the last round, and rounds arrive until the expiry.
        l.value("4: outage rule, never reached before the expiry", last + OUTAGE_AFTER_SLOTS);
        l.note(last + OUTAGE_AFTER_SLOTS > EXPIRY_AFTER_SLOTS, format!("4: the outage rule opens at {} at the earliest, after the expiry, so it does not apply", last + OUTAGE_AFTER_SLOTS));
        l.value("5: expiry", EXPIRY_AFTER_SLOTS);
        l.caller = "bob";
        let outcome = l.executes(0, "alice", request);
        l.note(outcome == LpOutcome::Returned, "bob returns the request of alice unchanged");
        l.returned(asked);
    });
}
