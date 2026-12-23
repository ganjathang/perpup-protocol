// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Every number of the second books beside the number the programs hold. Free, locked and unpaid money,
// shares, requests, receipts and lots stand on lines of their own, so that nothing can hide in a sum.

/// Name, number of the programs, number of the books.
type Line<'a> = (String, N, &'a mut N);

/// Where the accumulators of Core start.
const SUMS_FROM: N = 1 << 62;

/// Programs and books agree about a transaction: accepted, or refused at the same instruction with the same
/// code. Signatures, frozen accounts, rounds and deadlines are not in the books; those refusals come from
/// other programs than Core, Adapter and Matcher and at no later instruction.
fn agrees(refusal: Option<&(usize, Refusal)>, out: &Outcome) -> bool {
    let theirs = ["Core", "Matcher", "Adapter"].contains(&out.program.as_str());
    match refusal {
        None => out.accepted || !theirs,
        Some((n, (program, code))) => !out.accepted && ((out.index == *n as i64 && out.matches(&Expect::Code(program, *code))) || (out.index <= *n as i64 && !theirs)),
    }
}

impl Shadow {
    fn lines<'a>(&'a mut self, world: &World) -> Vec<Line<'a>> {
        let mut lines: Vec<Line> = vec![];
        for (k, (name, v)) in &mut self.tokens { lines.push((name.clone(), world.tokens(*k).into(), v)); }
        let venues: Vec<Pool> = self.venues.iter().map(|v| v.pool).collect();
        for (k, a) in &mut self.accounts {
            let (d, name) = (world.data(*k), a.name.clone());
            lines.push((format!("free collateral of {name}"), u64_at(&d, pfl::CAPITAL).into(), &mut a.free));
            for (i, l) in &mut a.legs {
                let o = world.position(&venues[*i], *k).map(|p| p.offset);
                let word = |at: usize| o.map_or(-1, |o| N::from(u64_at(&d, o + at)));
                let byte = |at: usize| o.map_or(-1, |o| N::from(d[o + at]));
                let of = format!("of {name} in market {i}");
                lines.extend([
                    (format!("side {of}"), byte(1), &mut l.side), (format!("units {of}"), word(48), &mut l.raw), (format!("entry {of}"), word(56) - SUMS_FROM, &mut l.entry),
                    (format!("unpaid profit {of}"), word(64), &mut l.unpaid), (format!("locked collateral {of}"), word(96), &mut l.locked), (format!("maintenance margin {of}"), word(72), &mut l.maintenance),
                    (format!("initial margin {of}"), word(80), &mut l.initial), (format!("slot of the settlement {of}"), word(88), &mut l.settled), (format!("settled after the update {of}"), byte(3), &mut l.after_update),
                ]);
            }
        }
        for (i, v) in self.venues.iter_mut().enumerate() {
            let of = format!("of market {i}");
            if !v.closed {
                let d = world.data(v.pool.market);
                let word = |at: usize| N::from(u64_at(&d, at));
                let ([long, short], [raw_long, raw_short], [sum_long, sum_short], [paid, claims]) = (&mut v.open, &mut v.raw, &mut v.sums, &mut v.ratio);
                lines.extend([
                    (format!("status {of}"), d[mkt::STATUS].into(), &mut v.status), (format!("mark {of}"), word(mkt::MARK), &mut v.mark), (format!("last update {of}"), word(mkt::LAST_ORACLE), &mut v.updated),
                    (format!("open interest limit {of}"), word(mkt::MAX_OI), &mut v.ceiling),
                    (format!("open long {of}"), word(208), long), (format!("open short {of}"), word(216), short), (format!("long units {of}"), word(224), raw_long), (format!("short units {of}"), word(232), raw_short),
                    (format!("long accumulator {of}"), word(256) - SUMS_FROM, sum_long), (format!("short accumulator {of}"), word(264) - SUMS_FROM, sum_short),
                    (format!("proceeds {of}"), word(176), &mut v.proceeds), (format!("unpaid profit {of}"), word(mkt::TOTAL_PROFIT), &mut v.profits), (format!("buffer {of}"), word(mkt::BUFFER), &mut v.buffer),
                    (format!("charge on the buffer {of}"), word(mkt::BAD_DEBT), &mut v.bad_debt), (format!("fees {of}"), word(mkt::REWARD), &mut v.reward),
                    (format!("money for the claims {of}"), word(272), paid), (format!("claims at the resolution {of}"), word(280), claims),
                ]);
            }
            let (d, q, of) = (world.data(v.quotes.context), &mut v.quotes, format!("of pool {i}"));
            let word = |at: usize| N::from(u64_at(&d, at));
            lines.extend([
                (format!("inventory limit {of}"), word(392), &mut q.inventory), (format!("largest fill {of}"), word(400), &mut q.largest), (format!("price of the last fill {of}"), word(16), &mut q.filled_at),
                (format!("units of the last fill {of}"), word(24), &mut q.filled), (format!("price behind the quotes {of}"), word(520), &mut q.price), (format!("slot behind the quotes {of}"), word(528), &mut q.slot),
                (format!("price movement {of}"), u32_at(&d, 536).into(), &mut q.movement), (format!("flow of trades {of}"), u32_at(&d, 540).into(), &mut q.flow),
                (format!("position behind the quotes {of}"), word(544), &mut q.held), (format!("side behind the quotes {of}"), d[552].into(), &mut q.side),
            ]);
            let (d, s) = (world.data(v.pool.key), &mut v.shares);
            let word = |at: usize| N::from(u64_at(&d, at));
            let ([asked, offered], [owed, owed_shares]) = (&mut s.pending, &mut s.owed);
            lines.extend([
                (format!("shares {of}"), world.supply(v.pool.site.shares(0)).into(), &mut s.supply), (format!("locked shares {of}"), word(pol::LOCKED), &mut s.locked), (format!("epoch {of}"), word(pol::EPOCH), &mut s.epoch),
                (format!("capacity version {of}"), u32_at(&d, pol::VERSION).into(), &mut s.version), (format!("risk base {of}"), word(pol::RISK_BASE), &mut s.risk_base), (format!("buffer at the start {of}"), word(pol::BUFFER_SEED), &mut s.seed),
                (format!("buffer settled {of}"), d[pol::BUFFER_RECORDED].into(), &mut s.recorded), (format!("returned buffer {of}"), word(pol::BUFFER_RETURNED), &mut s.returned_buffer), (format!("fee carry {of}"), word(pol::FEE_CARRY), &mut s.carry),
                (format!("treasury fees earned {of}"), word(pol::ACCRUED), &mut s.accrued), (format!("treasury fees paid {of}"), word(pol::PAID), &mut s.paid), (format!("treasury fees held {of}"), word(pol::HELD), &mut s.held),
                (format!("equity without an owner {of}"), word(pol::OWNERLESS), &mut s.ownerless), (format!("USDC of open requests {of}"), word(pol::PENDING_DEPOSIT), asked), (format!("shares of open requests {of}"), word(pol::PENDING_REDEEM), offered),
                (format!("USDC of receipts {of}"), word(pol::OWED_QUOTE), owed), (format!("shares of receipts {of}"), word(pol::OWED_SHARES), owed_shares), (format!("uncollected payment of locked shares {of}"), word(pol::UNPAID), &mut s.unpaid),
            ]);
            for (n, (k, ask)) in s.requests.iter_mut().enumerate() {
                let d = world.data(*k);
                let word = |at: usize| if d.len() == 208 { N::from(u64_at(&d, at)) } else { -1 };
                let of = format!("of request {n} {of}");
                lines.extend([
                    (format!("amount {of}"), word(req::AMOUNT), &mut ask.amount), (format!("least result {of}"), word(req::MIN_OUT), &mut ask.min_out), (format!("most forfeited {of}"), word(req::MAX_FORFEIT), &mut ask.max_forfeit),
                    (format!("slot {of}"), word(req::SLOT), &mut ask.slot),
                ]);
                if let Some([owed, owed_shares]) = &mut ask.owed { lines.extend([(format!("owed USDC {of}"), word(req::OWED_QUOTE), owed), (format!("owed shares {of}"), word(req::OWED_SHARES), owed_shares)]); }
            }
            for (n, (k, lot)) in s.lots.iter_mut().enumerate() {
                let d = world.data(*k);
                let word = |at: usize| if d.len() == 104 { N::from(u64_at(&d, at)) } else { -1 };
                let of = format!("of lot {n} {of}");
                lines.extend([(format!("epoch {of}"), word(16), &mut lot.epoch), (format!("start {of}"), word(88), &mut lot.start), (format!("shares {of}"), word(96), &mut lot.shares)]);
            }
            for (epoch, [total, payment]) in &mut s.ends {
                let d = world.data(v.pool.epoch_end(small(*epoch)));
                lines.extend([(format!("locked shares of epoch {epoch} {of}"), u64_at(&d, 16).into(), total), (format!("payment for epoch {epoch} {of}"), u64_at(&d, 24).into(), payment)]);
            }
        }
        lines
    }
    /// Sums the programs keep, and accounts that must be gone. Everything here follows from the lines.
    fn sums(&self, world: &World) -> Vec<(String, N, N)> {
        let mut sums = vec![];
        for (k, a) in &self.accounts {
            let d = world.data(*k);
            let legs = (0..8).filter(|n| d[pfl::LEGS + n * pfl::LEG] != 0).count() as N;
            for (what, at, want) in [("locked collateral", pfl::LOCKED, a.locked()), ("maintenance margin", 96, a.sum(|l| l.maintenance)), ("initial margin", pfl::MARGIN, a.sum(|l| l.initial))] {
                sums.push((format!("all {what} of {}", a.name), u64_at(&d, at).into(), want));
            }
            sums.push((format!("positions of {}", a.name), legs, a.legs.len() as N));
            sums.push((format!("equity of {} against its items", a.name), a.equity(), a.book.equity()));
        }
        let all = |of: fn(&Venue) -> N| self.venues.iter().map(of).sum::<N>();
        for (what, at, want) in [("the vault of the DEX", dexf::VAULT, self.held(vault())), ("the DEX's collateral", dexf::CAPITAL, self.accounts.values().map(Trading::own).sum()), ("the DEX's insurance", 104, 0),
                                 ("the DEX's proceeds", 112, all(|v| v.proceeds)), ("the DEX's fees", dexf::REWARDS, all(|v| v.reward)), ("the DEX's buffers", dexf::BUFFER, all(|v| v.buffer))] {
            sums.push((what.into(), world.u(dex(), at).into(), want));
        }
        for (i, v) in self.venues.iter().enumerate() {
            let held: N = self.tokens.iter().filter(|(k, _)| { let d = world.data(**k); d.len() == 165 && key_at(&d, 0) == v.pool.site.shares(0) }).map(|(_, (_, v))| v).sum();
            sums.push((format!("shares of pool {i} in all accounts"), held, v.shares.supply));
            sums.push((format!("counters of pool {i}"), world.invariants(&v.pool).into(), 1));
            if v.closed { continue; }
            let part = |s: usize| if v.raw[s] > 0 && v.open[s] < v.raw[s] { floor_i(1_000_000_000 * v.open[s], v.raw[s]) } else { 1_000_000_000 };
            for (what, at, want) in [("long part that counts", 240, part(0)), ("short part that counts", 248, part(1))] { sums.push((format!("{what} of market {i}"), world.u(v.pool.market, at).into(), want)); }
        }
        for (k, name) in &self.ended { sums.push((format!("{name} still exists"), world.exists(*k).into(), 0)); }
        sums
    }
    /// Everything in which the programs and the books differ.
    fn differences(&mut self, world: &World) -> Vec<String> {
        let mut wrong: Vec<String> = self.lines(world).into_iter().filter(|(_, got, want)| got != *want).map(|(name, got, want)| format!("{name} {got} instead of {want}")).collect();
        wrong.extend(self.sums(world).into_iter().filter(|(_, got, want)| got != want).map(|(name, got, want)| format!("{name}: {got} instead of {want}")));
        wrong
    }
    /// The lines that stay silent when the books hold one atom more in them, each on its own.
    fn blind(&self, world: &World, only: Option<usize>) -> (usize, Vec<String>) {
        let count = self.clone().lines(world).len();
        let tried = only.map_or(0..count, |n| n % count..n % count + 1);
        let silent = tried.filter_map(|n| {
            let mut other = self.clone();
            let name = { let mut lines = other.lines(world); *lines[n].2 += 1; lines[n].0.clone() };
            let found: Vec<String> = other.lines(world).into_iter().filter(|(_, got, want)| got != *want).map(|(name, ..)| name).collect();
            (found != [name.clone()]).then_some(name)
        }).collect();
        (count, silent)
    }
}
