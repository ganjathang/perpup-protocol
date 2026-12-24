// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The price the pool quotes, by its own arithmetic: a spread that grows with the position of the pool, with
// the last movements of the price and with trades in the same direction, on the worse of mark and price.

/// Movement and flow fade within this many slots.
const FADE: N = FADE_SLOTS as N;
/// The price movement is kept in 10^-9 of the price, the flow of trades in 10^-6 around its middle.
const WHOLE_MOVE: N = 1_000_000_000;
const MIDDLE: N = 1_000_000;

#[derive(Clone)]
struct Quotes {
    context: Address,
    /// Basis points between the price and the first quote.
    base: N,
    inventory: N, largest: N,
    price: N, slot: N, movement: N, flow: N, held: N, side: N,
    /// The last quote.
    filled_at: N, filled: N,
}

impl Quotes {
    fn new(context: Address, c: &Capacity, price: u64, base: u64) -> Self {
        Self { context, base: base.into(), inventory: c.inventory.into(), largest: c.fill.into(), price: price.into(), slot: 0, movement: 0, flow: MIDDLE, held: 0, side: FLAT, filled_at: 0, filled: 0 }
    }
    /// What traders took from the pool since the last quote: units, and whether they bought.
    fn taken(&self, side: N, held: N) -> (N, bool) {
        let signed = |side: N, held: N| match side { LONG => held, SHORT => -held, _ => 0 };
        let by = signed(self.side, self.held) - signed(side, held);
        (by.abs(), by > 0)
    }
}

impl Shadow {
    /// Price and quantity for a trader who buys or sells `quantity`; the pool's position is settled first.
    fn quote(&mut self, sight: &Sight, i: usize, buys: bool, mode: u8, quantity: N) -> Result<(N, N), Refusal> {
        let matcher = |ok: bool, code: u32| need(ok, "Matcher", code);
        let v = &self.venues[i];
        let (a, slot, q) = (&self.accounts[&v.pool.portfolio], sight.slot(), &v.quotes);
        let l = a.legs.get(&i).copied().unwrap_or_default();
        let (equity, initial) = (a.own(), a.sum(|l| l.initial));
        let (price, conf, age) = sight.round(&v.pool);
        core_needs(v.status < 2 && (v.status == 0 || mode == 1), 101)?;
        matcher(age <= 60, 300)?;
        matcher(conf <= floor_i(price * 500, 10_000), 301)?;
        matcher(l.side == FLAT || (l.settled == slot && (v.updated != slot || l.after_update == 1)), 606)?;

        let (taken, bought) = q.taken(l.side, l.raw);
        let passed = slot - q.slot;
        let fades = |v: N| if passed >= FADE { 0 } else { ceil_i(v * (FADE - passed), FADE) };
        let jump = if taken > 0 || (q.slot != 0 && passed < FADE) { floor_i((price - q.price).abs() * WHOLE_MOVE, q.price).min(WHOLE_MOVE) } else { 0 };
        let movement = (fades(q.movement) + jump).min(WHOLE_MOVE);
        let step = floor_i(taken.min(q.inventory) * MIDDLE, q.inventory) * if bought { 1 } else { -1 };
        let flow = (MIDDLE + fades((q.flow - MIDDLE).abs()) * (q.flow - MIDDLE).signum() + step).clamp(0, 2 * MIDDLE);

        let bound = floor_i(v.mark * (INITIAL - MAINTENANCE), 10_000);
        let (low, high) = ((v.mark - bound).max(1), v.mark + bound);
        let pad = ceil_i(conf * 20_000, 10_000);
        let (dearer, cheaper) = (v.mark.max(price), v.mark.min(price));
        let reduces = l.raw > 0 && l.side == if buys { LONG } else { SHORT };
        let filled = quantity.min(q.largest).min(if reduces { l.raw } else { quantity });
        let tilt = |raw: N| floor_i(raw.min(q.inventory) * 18, q.inventory).min(18);
        let at = if reduces {
            core_needs(mode == 1 || mode == 4, 103)?;
            matcher(mode == 1 || !v.deleveraged(), 601)?;
            let tilt = if v.deleveraged() { 0 } else { tilt(l.raw) };
            let base = if buys { dearer + pad } else { (cheaper - pad).max(1) };
            // The first three basis points of the tilt pay the spread, the rest is a rebate.
            let edge = if tilt >= 3 { -floor_i(base * (tilt - 3), 10_000) } else { ceil_i(base * (3 - tilt), 10_000) };
            let at = (if buys { base + edge } else { base - edge }).max(1);
            if mode == 1 { at } else {
                matcher(if buys { at <= high } else { at >= low }, 604)?;
                at.clamp(low, high)
            }
        } else {
            let after = l.raw + filled;
            matcher(after <= q.inventory, 602)?;
            matcher(value_of(after, dearer) <= floor_i(equity * 15_000, 10_000), 603)?;
            matcher(initial + ceil_i(value_of(filled, dearer) * INITIAL, 10_000).max(10_000) <= equity / 10, 609)?;
            let same_way = floor_i((if buys { flow - MIDDLE } else { MIDDLE - flow }).max(0) * 50, MIDDLE).min(50);
            // Spread, tilt, impact, movement, flow and the trading fee the pool pays.
            let edge = q.base + tilt(l.raw) + floor_i(after * 10, q.inventory) + floor_i(movement * 10_000, WHOLE_MOVE).min(50) + same_way + 10;
            if buys {
                let at = dearer + pad + ceil_i((dearer + pad) * edge, 10_000);
                matcher(mode == 1 || at <= high, 604)?;
                at
            } else {
                matcher(cheaper > pad, 604)?;
                let base = cheaper - pad;
                let at = base - ceil_i(base * edge, 10_000);
                matcher(at > 0 && (mode == 1 || at >= low), 604)?;
                at
            }
        };
        let q = &mut self.venues[i].quotes;
        if taken > 0 { *q = Quotes { price, slot, movement, flow, held: l.raw, side: l.side, ..q.clone() }; }
        else if q.slot == 0 { q.price = price; }
        else if passed >= FADE { (q.price, q.slot, q.movement, q.flow) = (price, slot, 0, MIDDLE); }
        (q.filled_at, q.filled) = (at, filled);
        Ok((at, filled))
    }
}
