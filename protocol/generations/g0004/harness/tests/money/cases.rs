// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// After every step the curve's record, its two escrows and the share supply are what the model says, and the step moved
// what the model says. A refusal has the code of the model's reason and changes nothing.

use serde_json::{json, Value};

const HOLDER: &str = "alice";
const DONOR: &str = "bob";
/// The number of the reservation under which a curve graduates.
const NUMBER: u64 = 7;

fn amount(v: &Value) -> u64 { v.as_str().unwrap_or_else(|| panic!("an amount: {v}")).parse().unwrap() }

fn vectors() -> Value {
    let script = concat!(env!("CARGO_MANIFEST_DIR"), "/../client/curve-money-vectors.mjs");
    let out = std::process::Command::new("node").arg(script).output().expect("node");
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    serde_json::from_slice(&out.stdout).unwrap()
}

/// The Curve's error for a reason of the model.
fn code(refusal: &str) -> u32 {
    match refusal {
        "supplyBelowTarget" => 1122, "buyRelease" => 1157, "buyEpoch" => 1160, "buyNonce" => 1161, "maxSpend" => 1169, "noHolders" => 1171,
        "buyPhase" => 1172, "buyZero" => 1173, "buyShares" => 1174, "sellPhase" => 1176, "sellShares" => 1177, "sellMinimum" => 1178,
        "sellZero" => 1179, "notFrozen" => 1180, "resetPhase" => 1182, "ledger" => 1189, "resetSupply" => 1193, "overtaken" => 1198,
        other => panic!("a refusal without a code: {other}"),
    }
}

impl World {
    /// A release, and the reference and the price account of mint A.
    fn priced() -> Self {
        let mut world = Self::with_head(&[]);
        let site = site_a();
        world.init_reference(site.mint);
        world.round_at(&site, 5_000_000, DEPTH);
        world.init_price(site.mint, 1);
        world
    }
    /// The curve as the model describes it.
    fn state(&self, site: &Site) -> Value {
        let c = self.curve(site);
        let text = |v: u64| v.to_string();
        let own = |at: usize| text(c.u(at));
        json!({
            "target": own(crv::TARGET), "curveFee": own(crv::FEE_BPS), "capBps": "2000", "epoch": text(site.epoch.into()), "resetNonce": text(c.nonce().into()),
            "head": text(self.head_version()), "overtaken": c.0[crv::OVERTAKEN] == 1, "supply": text(self.supply(site.shares(0))),
            "buffer": own(crv::BUFFER), "pot": own(crv::POT), "pool": own(crv::POOL_PART), "protocol": own(crv::PROTOCOL), "carry": own(crv::CARRY),
            "ownerless": own(crv::OWNERLESS_HELD), "reserveEscrow": text(self.tokens(site.escrow())), "feeEscrow": text(self.tokens(site.fee_escrow())),
            "virtualShares": own(crv::VS), "reserve": own(crv::RESERVE), "bound": own(crv::HEAD), "reopened": c.0[crv::REOPENED] == 1,
            "phase": match c.phase() { OPEN => "open", FROZEN => "frozen", GRADUATED => "graduated", other => panic!("phase {other}") },
        })
    }
    /// A reservation at a fresh price and the graduation in the next slot, or the first of the two that is refused.
    fn hands_over(&mut self, site: &Site) -> Outcome {
        self.pass(61);
        self.round_at(site, 5_000_000, DEPTH);
        self.publish(site);
        let reserve = self.ix_reserve(site, NUMBER);
        let out = send(self, &[], &[reserve]);
        if !out.accepted { return out; }
        self.pass(1);
        let g = self.graduation_of(*site, NUMBER);
        send(self, &[], &g.ixs())
    }
    fn takes_step(&mut self, site: &Site, step: &str, args: &Value) -> Outcome {
        let of = |name: &str| amount(&args[name]);
        let (holder, donor) = (wallet(HOLDER), wallet(DONOR));
        match step {
            "purchase" => {
                let buy = Buy { net: of("net"), most: of("maxSpend"), least: of("minShares"), epoch: of("epoch") as u16, nonce: of("resetNonce") as u16, release: of("release") };
                let ix = ix_buy_as(self, site, HOLDER, &buy);
                send(self, &[&holder], &[ix])
            }
            "sale" => {
                let mut ix = ix_sell(self, site, HOLDER, of("shares"), args["acceptZero"].as_bool().unwrap());
                put(&mut ix.data, 9, &of("minTotal").to_le_bytes());
                send(self, &[&holder], &[ix])
            }
            "sweep" => send(self, &[], &[ix_sweep(site)]),
            "reset" => { let ix = ix_recovery(self, site); send(self, &[], &[ix]) }
            "burn" => send(self, &[&holder], &[ix_token_burn(HOLDER, site.shares(0), of("shares"))]),
            "reopen" => { self.pass(600); send(self, &[], &[ix_reopen(site)]) }
            "donate" => {
                let gifts = [(site.escrow(), of("reserve")), (site.fee_escrow(), of("fees"))].map(|(to, v)| ix_token_transfer(DONOR, quote_of(DONOR), to, v));
                send(self, &[&donor], &gifts)
            }
            "newRelease" => {
                self.propose(wrapper());
                let release = release_key(u64_at(&self.data(config_key()), 128) - 1);
                send(self, &[&operator()], &[ix_activate(release)])
            }
            "takeover" => { let ix = ix_open(self, &Site::with(site.mint, site.terms, site.epoch + 1)); send(self, &[&opener()], &[ix]) }
            "handover" => self.hands_over(site),
            other => panic!("an unknown step {other}"),
        }
    }
    /// What an accepted step paid whom.
    fn moved(&self, before: &World, site: &Site, step: &str) -> Value {
        let (shares, c, was) = (shares_of(HOLDER, site.shares(0)), self.curve(site), before.curve(site));
        let gain = |k: Address| (i128::from(self.tokens(k)) - i128::from(before.tokens(k))).to_string();
        let loss = |k: Address| (i128::from(before.tokens(k)) - i128::from(self.tokens(k))).to_string();
        let counted = |at: usize| c.u(at).wrapping_sub(was.u(at)).to_string();
        match step {
            "purchase" => json!({ "net": gain(site.escrow()), "fee": counted(crv::FEE_ACCRUED), "total": loss(quote_of(HOLDER)), "minted": gain(shares) }),
            "sale" => json!({ "out": loss(site.escrow()), "fee": counted(crv::FEE_ACCRUED), "total": gain(quote_of(HOLDER)) }),
            "sweep" => json!({ "protocol": counted(crv::PAID_FEES), "ownerless": counted(crv::PAID_OWNERLESS), "donations": counted(crv::PAID_DONATIONS), "total": gain(treasury()) }),
            "handover" => {
                let p = Pool::new(*site, NUMBER);
                // The pool's trading account got the capital, the market's buffer the rest, and the vault both.
                assert_eq!((c.u(crv::CAPITAL_PAID), c.u(crv::BUFFER_PAID)), (u64_at(&self.data(p.portfolio), 104), u64_at(&self.data(p.market), 392)));
                json!({ "capital": u64_at(&self.data(p.portfolio), 104).to_string(), "toBuffer": u64_at(&self.data(p.market), 392).to_string(), "total": gain(vault()) })
            }
            _ => json!({}),
        }
    }
}

/// Runs one case of the model on a curve of mint A with its terms. Returns how often each step was taken and refused.
fn replay(base: &World, case: &Value, seen: &mut std::collections::BTreeMap<String, u32>) {
    let (name, terms) = (case["name"].as_str().unwrap(), &case["terms"]);
    assert_eq!(amount(&terms["capBps"]), 2_000);
    let offer = Offer { target: amount(&terms["target"]), curve_fee: amount(&terms["curveFee"]) as u16, ..OFFER };
    let site = Site::with(site_a().mint, offer, 0);
    let mut world = base.clone();
    world.run(|w| step_open_at(w, &site));
    world.share_account(HOLDER, site.shares(0));
    for (i, entry) in case["steps"].as_array().unwrap().iter().enumerate() {
        let (step, result) = (entry["step"].as_str().unwrap(), &entry["result"]);
        let at = format!("{name}, step {i} {step} {}", entry["args"]);
        let before = world.clone();
        let out = world.takes_step(&site, step, &entry["args"]);
        let told = match result["refusal"].as_str() {
            None => {
                assert!(out.accepted, "{at}: {} from {}", out.error, out.program);
                let moved = world.moved(&before, &site, step);
                for (field, value) in moved.as_object().unwrap() { assert_eq!(*value, result[field], "{at}: {field}"); }
                "taken"
            }
            // Before the first purchase no market can be reserved, so the Curve is not asked.
            Some("notFull") if amount(&entry["state"]["bound"]) == 0 => { assert!(out.matches(&Expect::Code("Wrapper", 1409)), "{at}: {} from {}", out.error, out.program); "notFull" }
            Some(refusal) => {
                assert!(out.matches(&Expect::Code("Curve", code(refusal))), "{at}: expected {refusal}, got accepted={} {} from {}", out.accepted, out.error, out.program);
                assert!(out.changed.is_empty(), "{at}: a refusal changes nothing");
                refusal
            }
        };
        assert_eq!(world.state(&site), entry["state"], "{at}");
        let c = world.curve(&site);
        let wrong = c.violations(world.tokens(site.escrow()), world.tokens(site.fee_escrow()));
        assert!(wrong.is_empty(), "{at}: {wrong:?}");
        *seen.entry(format!("{step} {told}")).or_default() += 1;
    }
}

/// The cases whose last way is a market, and those that stay on the curve.
fn cases(with_market: bool) -> Vec<Value> {
    let starts = |case: &Value| case["steps"].as_array().unwrap().iter().any(|s| s["step"] == "handover");
    vectors()["curves"].as_array().unwrap().iter().filter(|case| starts(case) == with_market).cloned().collect()
}

#[test]
fn the_curve_moves_money_as_its_model_does() {
    let (base, mut seen) = (World::priced(), Default::default());
    for case in cases(false) { replay(&base, &case, &mut seen); }
    println!("[measure] steps on the curve: {seen:?}");
    for step in ["purchase taken", "sale taken", "sweep taken", "reset taken", "takeover taken", "burn taken", "donate taken", "purchase overtaken",
        "purchase noHolders", "purchase maxSpend", "purchase buyShares", "sale sellMinimum"] {
        assert!(seen.contains_key(step), "no case has {step}");
    }
}

#[test]
fn a_curve_hands_over_what_its_model_does() {
    let (base, mut seen) = (World::priced(), Default::default());
    for case in cases(true) { replay(&base, &case, &mut seen); }
    println!("[measure] steps to a market: {seen:?}");
    for step in ["handover taken", "handover notFull", "handover supplyBelowTarget", "sweep taken", "reopen taken"] {
        assert!(seen.contains_key(step), "no case has {step}");
    }
}

#[test]
fn the_client_and_the_harness_write_the_same_purchase() {
    let vectors = vectors();
    let (p, of) = (&vectors["purchase"], |name: &str| amount(&vectors["purchase"][name]));
    let buy = Buy { net: of("net"), most: of("maxSpend"), least: of("minShares"), epoch: of("epoch") as u16, nonce: of("resetNonce") as u16, release: of("release") };
    let hex: String = buy.data().iter().map(|b| format!("{b:02x}")).collect();
    assert_eq!(p["data"].as_str(), Some(hex.as_str()));
}
