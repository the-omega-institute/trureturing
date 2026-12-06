# Block signs and bilateral residue weights

## Abstract

Strict comparison and rational cotangent evaluation for the odd residue weights.

**Definition 1.1 (Odd residue classes).**

Lean statement: `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.OddResidue`

*Formalization.* `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.OddResidue` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jesse D. Wei; Guo Wei (2026). *Odd zeta values and the secant kernel, I: Cyclotomic approximants from the discrete cosine transform*. URL: <https://arxiv.org/abs/2612.03542v1>.

*Commentary.*

For every natural M, take every class modulo 4M whose least nonnegative representative is odd.

**Definition 1.2 (The positive block).**

Lean statement: `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.lowerHalf`

*Formalization.* `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.lowerHalf` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jesse D. Wei; Guo Wei (2026). *Odd zeta values and the secant kernel, I: Cyclotomic approximants from the discrete cosine transform*. URL: <https://arxiv.org/abs/2612.03542v1>.

*Commentary.*

The representative is less than 2M.

**Definition 1.3 (Deciding the positive block).**

Lean statement: `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.lowerHalfDecidable`

*Formalization.* `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.lowerHalfDecidable` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jesse D. Wei; Guo Wei (2026). *Odd zeta values and the secant kernel, I: Cyclotomic approximants from the discrete cosine transform*. URL: <https://arxiv.org/abs/2612.03542v1>.

*Commentary.*

Decide the strict inequality between natural numbers.

**Definition 1.4 (The block sign).**

Lean statement: `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.blockSign`

*Formalization.* `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.blockSign` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jesse D. Wei; Guo Wei (2026). *Odd zeta values and the secant kernel, I: Cyclotomic approximants from the discrete cosine transform*. URL: <https://arxiv.org/abs/2612.03542v1>.

*Commentary.*

Give the positive block sign one and its complement sign minus one.

**Definition 1.5 (Multiplication on odd residues).**

Lean statement: `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.unitPerm`

*Formalization.* `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.unitPerm` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jesse D. Wei; Guo Wei (2026). *Odd zeta values and the secant kernel, I: Cyclotomic approximants from the discrete cosine transform*. URL: <https://arxiv.org/abs/2612.03542v1>.

*Commentary.*

A unit multiplies an odd residue to another odd residue. Its inverse is the inverse permutation.

**Theorem 1.6 (Strict signed rearrangement).**

Lean statement: `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.relabel_sum_comparison`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.relabel_sum_comparison` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jesse D. Wei; Guo Wei (2026). *Odd zeta values and the secant kernel, I: Cyclotomic approximants from the discrete cosine transform*. URL: <https://arxiv.org/abs/2612.03542v1>.

*Commentary.*

Let M be positive and let a permutation act on all odd residues modulo 4M. Weights decrease strictly with the least nonnegative representative. Equality with the original weighted sum holds exactly when the permutation preserves both sign blocks. Strict decrease holds exactly when some class changes block.

**Theorem 1.7 (The two multipliers preserving the positive block).**

Lean statement: `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.lowerHalf_stabilizer`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.lowerHalf_stabilizer` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jesse D. Wei; Guo Wei (2026). *Odd zeta values and the secant kernel, I: Cyclotomic approximants from the discrete cosine transform*. URL: <https://arxiv.org/abs/2612.03542v1>.

*Commentary.*

For positive M, a unit modulo 4M maps the lower half of the odd residues into itself exactly when its representative is 1 or 2M−1. The second representative acts on this half by reflection.

**Definition 1.8 (The sine sign on residues).**

Lean statement: `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.paperSign`

*Formalization.* `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.paperSign` (`✓ std3`).

*Citation.* Jesse D. Wei; Guo Wei (2026). *Odd zeta values and the secant kernel, I: Cyclotomic approximants from the discrete cosine transform*. URL: <https://arxiv.org/abs/2612.03542v1>.

*Commentary.*

Apply the sign of the sine at π times the representative divided by 2M.

**Theorem 1.9 (The block and sine signs agree).**

Lean statement: `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.blockSign_eq_paperSign`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.blockSign_eq_paperSign` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jesse D. Wei; Guo Wei (2026). *Odd zeta values and the secant kernel, I: Cyclotomic approximants from the discrete cosine transform*. URL: <https://arxiv.org/abs/2612.03542v1>.

*Commentary.*

For positive M, the two signs coincide on each odd residue. The angles lie strictly between zero and π or strictly between π and 2π.

**Definition 1.10 (Rational cotangent derivative polynomials).**

Lean statement: `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.cotDerivativePolynomial`

*Formalization.* `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.cotDerivativePolynomial` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jesse D. Wei; Guo Wei (2026). *Odd zeta values and the secant kernel, I: Cyclotomic approximants from the discrete cosine transform*. URL: <https://arxiv.org/abs/2612.03542v1>.

*Commentary.*

Start at X. Obtain each successor by multiplying the derivative of the preceding polynomial by −1−X².

**Theorem 1.11 (Evaluation of an odd progression).**

Lean statement: `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.tsum_blockSign_residue_eq_cotDerivativePolynomial`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.tsum_blockSign_residue_eq_cotDerivativePolynomial` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jesse D. Wei; Guo Wei (2026). *Odd zeta values and the secant kernel, I: Cyclotomic approximants from the discrete cosine transform*. URL: <https://arxiv.org/abs/2612.03542v1>.

*Commentary.*

For positive M and n and any odd integer a, the bilateral complex series over integer j with denominator (a+4Mj)^(2n+1) equals π^(2n+1) times the polynomial of index 2n at cot(πa/(4M)), divided by (2n)! times (4M)^(2n+1).

**Definition 1.12 (The literal signed Dirichlet series).**

Lean statement: `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.paperSeries`

*Formalization.* `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.paperSeries` (`✓ std3`).

*Citation.* Jesse D. Wei; Guo Wei (2026). *Odd zeta values and the secant kernel, I: Cyclotomic approximants from the discrete cosine transform*. URL: <https://arxiv.org/abs/2612.03542v1>.

*Commentary.*

Sum the sine sign at πj/(2M) divided by j^(2n+1) over the positive odd integers j.

**Definition 1.13 (A bilateral weight).**

Lean statement: `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.bilateralWeight`

*Formalization.* `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.bilateralWeight` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jesse D. Wei; Guo Wei (2026). *Odd zeta values and the secant kernel, I: Cyclotomic approximants from the discrete cosine transform*. URL: <https://arxiv.org/abs/2612.03542v1>.

*Commentary.*

For an odd residue with representative a, sum the reciprocal s-th powers of a+4Mj over integer j.

**Theorem 1.14 (Half the finite signed sum).**

Lean statement: `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.paperSeries_eq_half_bilateral`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.paperSeries_eq_half_bilateral` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jesse D. Wei; Guo Wei (2026). *Odd zeta values and the secant kernel, I: Cyclotomic approximants from the discrete cosine transform*. URL: <https://arxiv.org/abs/2612.03542v1>.

*Commentary.*

For positive M and n the real series equals one half the sum of the sine sign times the bilateral weight of order 2n+1 over all odd residues. Pair positive and negative representatives. The odd denominator power and the sine sign both change sign, so the bilateral sum counts each positive term twice.

**Lemma 1.15 (Complex form of the bilateral weight).**

Lean statement: `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.ofReal_bilateralWeight`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.ofReal_bilateralWeight` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jesse D. Wei; Guo Wei (2026). *Odd zeta values and the secant kernel, I: Cyclotomic approximants from the discrete cosine transform*. URL: <https://arxiv.org/abs/2612.03542v1>.

*Commentary.*

For any natural M and s and each odd residue, casting the real weight to the complex numbers gives the series of the complex reciprocal powers.

**Theorem 1.16 (Strict decrease across odd representatives).**

Lean statement: `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.bilateralWeight_strict`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.bilateralWeight_strict` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jesse D. Wei; Guo Wei (2026). *Odd zeta values and the secant kernel, I: Cyclotomic approximants from the discrete cosine transform*. URL: <https://arxiv.org/abs/2612.03542v1>.

*Commentary.*

For positive M and n, a strictly larger representative has a strictly smaller bilateral weight of order 2n+1. Each bilateral weight is the positive progression weight minus the weight of the opposite class. The first decreases and the subtracted one increases.

## References

- Truth anchor: `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.OddResidue`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.bilateralWeight`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.bilateralWeight_strict`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.blockSign`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.blockSign_eq_paperSign`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.cotDerivativePolynomial`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.lowerHalf`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.lowerHalfDecidable`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.lowerHalf_stabilizer`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.ofReal_bilateralWeight`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.paperSeries`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.paperSeries_eq_half_bilateral`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.paperSign`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.relabel_sum_comparison`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.tsum_blockSign_residue_eq_cotDerivativePolynomial`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.unitPerm`
