// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// VER-ORDER: the tables of section 15.4 are the order of AssertGraduationV1. Each row is broken
// together with the next one, and the first decides. Together with the case in which a row is broken
// alone, this fixes the whole order.

/// One broken condition.
#[derive(Clone, Copy)]
enum Fault {
    /// Bytes written over an account at a position of the list.
    Bytes(usize, usize, &'static [u8]),
    /// Another program owns the account.
    Owner(usize),
    /// A copy of the account at another address takes its place.
    Copy(usize),
    /// Bytes of the instruction data.
    Data(usize, &'static [u8]),
    /// A bump of the Curve's tail is one lower.
    Tail(usize),
    Armed, SignedAhead, SignedOld, ObservedOld, ObservedAhead,
}
use Fault::*;

impl Fault {
    /// What the fault writes: account and byte range. Two faults of the same field exclude each other.
    fn field(&self) -> Option<(usize, std::ops::Range<usize>)> {
        match *self {
            Bytes(account, from, bytes) => Some((account, from..from + bytes.len())),
            SignedAhead | SignedOld => Some((at::PRICE, 208..216)),
            ObservedOld | ObservedAhead => Some((at::PRICE, 93..101)),
            _ => None,
        }
    }
    fn excludes(&self, other: &Fault) -> bool {
        matches!((self.field(), other.field()), (Some((a, x)), Some((b, y))) if a == b && x.start < y.end && y.start < x.end)
    }
    fn apply(&self, world: &mut World, ix: &mut Instruction) {
        let (slot, now) = world.now();
        let k = |i: usize| ix.accounts[i].pubkey;
        let observed = |world: &mut World, time: i64| {
            world.patch(k(at::PRICE), |a| put(&mut a.data, 93, &time.to_le_bytes()));
            world.patch(k(at::REFERENCE), |a| put(&mut a.data, 64, &time.to_le_bytes()));
        };
        match *self {
            Bytes(account, from, bytes) => *world = overwritten(world, k(account), from, bytes),
            Owner(account) => world.patch(k(account), |a| a.owner = third_party()),
            Copy(account) => {
                let (from, to) = (k(account), named(&format!("copy of account {account}")));
                let original = world.sim.get_account(&from).unwrap();
                world.sim.set_constructed(to, original);
                ix.accounts[account].pubkey = to;
            }
            Data(from, bytes) => { assert_ne!(&ix.data[from..from + bytes.len()], bytes); put(&mut ix.data, from, bytes); }
            Tail(i) => ix.data[230 + i] -= 1,
            Armed => world.patch(k(at::REFERENCE), |a| { a.data[13] = 1; put(&mut a.data, 136, &now.to_le_bytes()); }),
            SignedAhead => world.patch_u64(k(at::PRICE), 208, slot + 1),
            SignedOld => world.patch_u64(k(at::PRICE), 208, slot - EVIDENCE_AGE_SLOTS - 1),
            ObservedOld => observed(world, now - 61),
            ObservedAhead => observed(world, now + 31),
        }
    }
}

/// The rows of section 15.4 from top to bottom, after the prefix that `prefix_order` covers. 1524
/// cannot be reached.
#[rustfmt::skip]
const ORDER: &[(u32, &str, Fault)] = &[
    (1301, "release form", Bytes(at::RELEASE, 0, b"X")), (1372, "other Verifier", Bytes(at::RELEASE, 96, &[9])), (1327, "interface", Bytes(at::RELEASE, 18, &[2])),
    (1328, "schema", Bytes(at::RELEASE, 512, &[2])), (1370, "component count", Bytes(at::RELEASE, 26, &[4])), (1326, "policy", Bytes(at::RELEASE, 416, &[0, 0])),

    (1349, "pool address", Data(121, &[1])), (1302, "market address", Copy(at::MARKET)), (1354, "market bump", Tail(0)), (1324, "adapter address", Copy(at::ADAPTER)),
    (1354, "adapter bump", Tail(1)), (1303, "market form", Bytes(at::MARKET, 0, b"X")), (1306, "stored oracle authority", Bytes(at::MARKET, 48, &[1, 2])),
    (1354, "oracle bump", Tail(2)), (1313, "stored reward recipient", Bytes(at::MARKET, 312, &[1, 2])), (1354, "reward bump", Tail(3)),
    (1314, "portfolio address", Copy(at::PORTFOLIO)), (1354, "portfolio bump", Tail(4)), (1321, "matcher address", Copy(at::MATCHER)), (1354, "matcher bump", Tail(5)),
    (1351, "deposit escrow address", Copy(at::DEPOSIT)), (1354, "deposit escrow bump", Tail(6)), (1352, "share escrow address", Copy(at::SHARE)), (1354, "share escrow bump", Tail(7)),
    (1353, "release escrow address", Copy(at::RELEASE_ESCROW)), (1354, "release escrow bump", Tail(8)), (1367, "fee escrow address", Copy(at::FEE)), (1354, "fee escrow bump", Tail(9)),
    (1371, "reserve receiver", Data(125, &[1, 2])), (1398, "buffer receiver", Data(157, &[1, 2])),

    (1355, "price account owner", Owner(at::PRICE)), (1376, "price account layout", Bytes(at::PRICE, 288, &[2])), (1377, "price account address", Bytes(at::PRICE, 233, &[1])),
    (1529, "price account names", Bytes(at::PRICE, 136, &[1, 2])), (1378, "reference form", Bytes(at::REFERENCE, 0, b"X")), (1379, "reference address", Bytes(at::REFERENCE, 8, &[1])),
    (1525, "no history", Bytes(at::REFERENCE, 9, &[0])), (1366, "no selection", Bytes(at::REFERENCE, 11, &[0])), (1380, "other unit", Bytes(at::REFERENCE, 12, &[2])),
    (1368, "round digest", Bytes(at::PRICE, 264, &[1, 2])), (1381, "round time", Bytes(at::REFERENCE, 64, &[9])), (1356, "price", Bytes(at::PRICE, 73, &[1, 0, 0, 0])),
    (1358, "confidence", Bytes(at::PRICE, 81, &[0xff; 8])), (1361, "armed", Armed), (1359, "depth zero", Bytes(at::PRICE, 224, &[0; 8])),
    (1382, "depth overflow", Bytes(at::PRICE, 216, &[0xff; 8])), (1383, "signed slot ahead", SignedAhead), (1365, "signed slot old", SignedOld),
    (1384, "observation old", ObservedOld), (1363, "observation ahead", ObservedAhead), (1357, "unit identifier", Data(221, &[2])),

    (1308, "no capacity", Bytes(at::PRICE, 216, &[1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0])), (1304, "market status", Bytes(at::MARKET, 4, &[1])),
    (1305, "market's DEX", Bytes(at::MARKET, 16, &[1, 2])), (1330, "market slot", Bytes(at::MARKET, 88, &[0])), (1307, "market price", Bytes(at::MARKET, 80, &[0x81])),
    (1386, "risk parameter", Bytes(at::MARKET, 128, &[7])), (1360, "ceiling", Bytes(at::MARKET, 168, &[0x56])), (1309, "exposure", Bytes(at::MARKET, 208, &[1])),
    (1331, "accumulators", Bytes(at::MARKET, 240, &[1])), (1332, "history", Bytes(at::MARKET, 456, &[1])), (1385, "lifecycle", Bytes(at::MARKET, 96, &[1])),
    (1333, "market reserved", Bytes(at::MARKET, 5, &[1])), (1310, "market buffer", Bytes(at::MARKET, 400, &[1])), (1311, "buffer authority", Bytes(at::MARKET, 408, &[1])),
    (1312, "insurance authority", Bytes(at::MARKET, 368, &[1])),

    (1315, "portfolio form", Bytes(at::PORTFOLIO, 0, &[0])), (1387, "portfolio's DEX", Bytes(at::PORTFOLIO, 24, &[1, 2])), (1316, "portfolio owner", Bytes(at::PORTFOLIO, 56, &[1, 2])),
    (1317, "capital", Bytes(at::PORTFOLIO, 88, &[1])), (1318, "margin", Bytes(at::PORTFOLIO, 16, &[1])), (1319, "legs", Bytes(at::PORTFOLIO, 4, &[1])),
    (1320, "portfolio's matcher", Bytes(at::PORTFOLIO, 112, &[1, 2])), (1334, "portfolio padding", Bytes(at::PORTFOLIO, 5, &[1])),
    (1388, "matcher form", Bytes(at::MATCHER, 0, &[0])), (1322, "matcher binding", Bytes(at::MATCHER, 80, &[1, 2])), (1336, "matcher feed id", Bytes(at::MATCHER, 488, &[1, 2])),
    (1389, "matcher parameter", Bytes(at::MATCHER, 144, &[16])), (1323, "matcher capacity", Bytes(at::MATCHER, 392, &[0x2b])), (1335, "matcher state", Bytes(at::MATCHER, 4, &[1])),
    (1391, "adapter form", Bytes(at::ADAPTER, 0, &[0])), (1375, "stored oracle bump", Bytes(at::ADAPTER, 4, &[1])), (1325, "adapter binding", Bytes(at::ADAPTER, 8, &[1, 2])),
    (1392, "adapter parameter", Bytes(at::ADAPTER, 5, &[0])), (1337, "adapter state", Bytes(at::ADAPTER, 192, &[1])),

    (1393, "DEX is not the release's", Copy(at::DEX)), (1394, "vault is not the release's", Copy(at::VAULT)), (1339, "DEX form", Bytes(at::DEX, 0, &[0])),
    (1340, "DEX collateral", Bytes(at::DEX, 7, &[0])), (1341, "newest market", Bytes(at::DEX, 72, &[3])), (1342, "DEX balances", Bytes(at::DEX, 96, &[0; 8])),
    (1347, "DEX before", Bytes(at::DEX, 104, &[1])), (1346, "vault state", Bytes(at::VAULT, 108, &[2])), (1526, "vault mint", Bytes(at::VAULT, 0, &[1, 2])),
    (1570, "vault authority", Bytes(at::VAULT, 32, &[1, 2])), (1527, "vault delegate", Bytes(at::VAULT, 72, &[1])), (1528, "vault close authority", Bytes(at::VAULT, 129, &[1])),
    (1571, "vault balance", Bytes(at::VAULT, 64, &[0; 8])),

    (1348, "pool owner", Owner(at::POOL)), (1397, "pool form", Bytes(at::POOL, 0, b"X")), (1373, "stored pool bump", Bytes(at::POOL, 8, &[1])), (1374, "stored reward bump", Bytes(at::POOL, 9, &[1])),
    (1500, "pool mint", Bytes(at::POOL, 16, &[1, 2])), (1501, "pool curve", Bytes(at::POOL, 48, &[1, 2])), (1502, "pool share mint", Bytes(at::POOL, 80, &[1, 2])),
    (1503, "pool market", Bytes(at::POOL, 112, &[1, 2])), (1504, "pool portfolio", Bytes(at::POOL, 144, &[1, 2])), (1505, "pool matcher", Bytes(at::POOL, 176, &[1, 2])),
    (1506, "pool adapter", Bytes(at::POOL, 208, &[1, 2])), (1507, "pool price account", Bytes(at::POOL, 240, &[1, 2])), (1508, "pool reference", Bytes(at::POOL, 272, &[1, 2])),
    (1509, "pool fee escrow", Bytes(at::POOL, 304, &[1, 2])), (1510, "pool release escrow", Bytes(at::POOL, 336, &[1, 2])), (1511, "pool deposit escrow", Bytes(at::POOL, 368, &[1, 2])),
    (1512, "pool share escrow", Bytes(at::POOL, 400, &[1, 2])), (1513, "pool release", Bytes(at::POOL, 432, &[1, 2])), (1514, "pool epoch", Bytes(at::POOL, 12, &[1])),
    (1515, "pool market number", Bytes(at::POOL, 464, &[9])), (1516, "pool unit", Bytes(at::POOL, 10, &[2])), (1517, "pool price", Bytes(at::POOL, 472, &[1])),
    (1518, "pool depth", Bytes(at::POOL, 480, &[1])), (1519, "pool slot", Bytes(at::POOL, 600, &[0])), (1520, "pool risk base", Bytes(at::POOL, 528, &[1])),
    (1350, "pool counters", Bytes(at::POOL, 624, &[1])), (1521, "buffer seed", Bytes(at::POOL, 488, &[1])), (1522, "matcher version", Bytes(at::POOL, 520, &[1])),
    (1523, "pool reserved", Bytes(at::POOL, 639, &[1])),

    (1530, "deposit form", Bytes(at::DEPOSIT, 108, &[2])), (1531, "deposit mint", Bytes(at::DEPOSIT, 0, &[1, 2])), (1532, "deposit authority", Bytes(at::DEPOSIT, 32, &[1, 2])),
    (1533, "deposit balance", Bytes(at::DEPOSIT, 64, &[1])), (1534, "deposit delegate", Bytes(at::DEPOSIT, 72, &[1])), (1535, "deposit native", Bytes(at::DEPOSIT, 109, &[1])),
    (1536, "deposit close authority", Bytes(at::DEPOSIT, 129, &[1])),
    (1540, "share form", Bytes(at::SHARE, 108, &[2])), (1541, "share mint", Bytes(at::SHARE, 0, &[1, 2])), (1542, "share authority", Bytes(at::SHARE, 32, &[1, 2])),
    (1543, "share balance", Bytes(at::SHARE, 64, &[1])), (1544, "share delegate", Bytes(at::SHARE, 72, &[1])), (1545, "share native", Bytes(at::SHARE, 109, &[1])),
    (1546, "share close authority", Bytes(at::SHARE, 129, &[1])),
    (1550, "release escrow form", Bytes(at::RELEASE_ESCROW, 108, &[2])), (1551, "release escrow mint", Bytes(at::RELEASE_ESCROW, 0, &[1, 2])),
    (1552, "release escrow authority", Bytes(at::RELEASE_ESCROW, 32, &[1, 2])), (1553, "release escrow balance", Bytes(at::RELEASE_ESCROW, 64, &[1])),
    (1554, "release escrow delegate", Bytes(at::RELEASE_ESCROW, 72, &[1])), (1555, "release escrow native", Bytes(at::RELEASE_ESCROW, 109, &[1])),
    (1556, "release escrow close authority", Bytes(at::RELEASE_ESCROW, 129, &[1])),
    (1560, "fee escrow form", Bytes(at::FEE, 108, &[2])), (1561, "fee escrow mint", Bytes(at::FEE, 0, &[1, 2])), (1562, "fee escrow authority", Bytes(at::FEE, 32, &[1, 2])),
    (1563, "fee escrow balance", Bytes(at::FEE, 64, &[1])), (1564, "fee escrow delegate", Bytes(at::FEE, 72, &[1])), (1565, "fee escrow native", Bytes(at::FEE, 109, &[1])),
    (1566, "fee escrow close authority", Bytes(at::FEE, 129, &[1])),

    (1362, "supply", Data(17, &[0; 8])),
];

fn order_of_checks(s: &mut Suite, world: &World, ix: &Instruction) {
    s.group = "VER-ORDER";
    let mut pair = |(code, first, fault): &(u32, &str, Fault), (_, next, other): &(u32, &str, Fault)| {
        let (mut world, mut ix) = (world.clone(), ix.clone());
        // Bytes first: a copy then takes the changed content along.
        let (a, b) = if matches!(fault, Copy(_)) { (other, fault) } else { (fault, other) };
        a.apply(&mut world, &mut ix);
        b.apply(&mut world, &mut ix);
        s.code(&world, &format!("order: {first} before {next}"), ix, &[], *code, &format!("{first} and {next} are both wrong"));
    };
    for (i, row) in ORDER.iter().enumerate() {
        if let Some(next) = ORDER[i + 1..].iter().find(|next| !row.2.excludes(&next.2)) { pair(row, next); }
    }
    let row = |code: u32| ORDER.iter().find(|r| r.0 == code).unwrap();
    pair(row(1308), row(1307));
    let tail: Change = ("tail length", |ix| ix.data[229] = 9);
    prefix_order(s, world, ix, "graduation", 13, ("data length", |ix| ix.data.push(0)), &[tail]);
    let mut foreign = ix.clone();
    foreign.accounts[at::RELEASE] = r(quote());
    s.code(world, "graduation prefix: tail length before release form", edited(&foreign, |d, _| d[229] = 9), &[], 1300, "the tail has nine bumps and account 0 is no release");
    s.code(world, "graduation prefix: privilege before release form", edited(&foreign, |_, a| a[13].is_writable = true), &[], 1329, "the last account is writable and account 0 is no release");
}

type Change = (&'static str, fn(&mut Instruction));

/// Account count and data length first, then account by account whether it repeats an earlier one and
/// whether it is writable or signs, and only then anything the data says (`later`). `last` is the
/// position of the last account.
fn prefix_order(s: &mut Suite, world: &World, ix: &Instruction, of: &str, last: usize, length: Change, later: &[Change]) {
    let signer = operator();
    let mut case = |name: String, code: u32, signed: bool, change: &dyn Fn(&mut Instruction)| {
        let mut ix = ix.clone();
        change(&mut ix);
        let signers: &[&Keypair] = if signed { &[&signer] } else { &[] };
        s.code(world, &format!("{of} prefix: {name}"), ix, signers, code, "both conditions are broken");
    };
    let writable = |ix: &mut Instruction, i: usize| ix.accounts[i].is_writable = true;
    let repeated = |ix: &mut Instruction, i: usize| ix.accounts[i] = ix.accounts[i - 1].clone();
    case(format!("{} before privilege", length.0), 1300, false, &|ix| { length.1(ix); writable(ix, 0); });
    case("account count before privilege".into(), 1300, false, &|ix| { ix.accounts.push(r(SYSTEM)); writable(ix, 0); });
    case("privilege before a later duplicate".into(), 1329, false, &|ix| { writable(ix, 0); repeated(ix, last); });
    case("a signing account before a later duplicate".into(), 1329, true, &|ix| { ix.accounts[0] = rs(operator().pubkey()); repeated(ix, last); });
    case("a duplicate before a later privilege".into(), 1300, false, &|ix| { repeated(ix, 2); writable(ix, last); });
    for (name, change) in later {
        for i in [0, last] {
            case(format!("privilege of account {i} before {name}"), 1329, false, &|ix| { writable(ix, i); change(ix); });
        }
    }
}
