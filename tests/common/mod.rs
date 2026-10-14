use aig::Aig;
use logicrs::Lit;

/// A bad property on the counter's value.
#[allow(dead_code)] // not every test uses every variant
pub enum Bad {
    Eq(u64),
    Gt(u64),
}

/// ASCII AIGER of a `width`-bit counter from zero that counts up to `limit` and stays there, or
/// wraps around without a limit, with one bad property per entry of `bads`.
pub fn counter(width: usize, limit: Option<u64>, bads: &[Bad]) -> String {
    let mut aig = Aig::new();
    let bits: Vec<Lit> = (0..width).map(|_| aig.new_leaf_node().lit()).collect();
    let mut carry = Lit::constant(true);
    let mut next = Vec::new();
    for &b in &bits {
        next.push(!aig.new_eq_node(b, carry));
        carry = aig.new_and_node(b, carry);
    }
    if let Some(limit) = limit {
        let below = !gt(&mut aig, &bits, limit - 1);
        for (n, &b) in next.iter_mut().zip(&bits) {
            let (count, stay) = (aig.new_and_node(below, *n), aig.new_and_node(!below, b));
            *n = aig.new_or_node(count, stay);
        }
    }
    for (b, n) in bits.iter().zip(next) {
        aig.add_latch(b.var(), n, Some(Lit::constant(false)));
    }
    for bad in bads {
        let lit = match *bad {
            Bad::Eq(k) => eq(&mut aig, &bits, k),
            Bad::Gt(k) => gt(&mut aig, &bits, k),
        };
        aig.bads.push(lit);
    }
    let mut out = Vec::new();
    aig.write_aiger(&mut out, true).unwrap();
    String::from_utf8(out).unwrap()
}

/// `bits == k`, least significant bit first.
fn eq(aig: &mut Aig, bits: &[Lit], k: u64) -> Lit {
    assert!(k < 1 << bits.len());
    aig.new_ands_node(
        bits.iter()
            .enumerate()
            .map(|(i, &b)| b.not_if(k >> i & 1 == 0)),
    )
}

/// `bits > k` as unsigned numbers, least significant bit first.
fn gt(aig: &mut Aig, bits: &[Lit], k: u64) -> Lit {
    assert!(k < 1 << bits.len());
    let mut gt = Lit::constant(false);
    for (i, &b) in bits.iter().enumerate() {
        gt = if k >> i & 1 == 1 {
            aig.new_and_node(b, gt)
        } else {
            aig.new_or_node(b, gt)
        };
    }
    gt
}
