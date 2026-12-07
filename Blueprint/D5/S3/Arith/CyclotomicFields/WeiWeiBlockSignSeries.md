# Block signs and bilateral residue weights

## Abstract

Strict comparison and rational cotangent evaluation for the odd residue weights.

**Definition 1.1 (Odd residue classes).**

Lean statement: `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.OddResidue`

*Formalization.* `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.OddResidue` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jesse D. Wei; Guo Wei (2026). *Odd zeta values and the secant kernel, I: Cyclotomic approximants from the discrete cosine transform*. URL: <https://arxiv.org/abs/2612.03542v1>.

*Commentary.*

For every natural M, OddResidue M is the subtype of a in ZMod (4M) with Odd (ZMod.val a). For M > 0, ZMod.val a is the least nonnegative representative. For M = 0, ZMod 0 is the integers and ZMod.val a is Int.natAbs a. This branch includes all odd integers.

**Definition 1.2 (The positive block).**

Lean statement: `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.lowerHalf`

*Formalization.* `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.lowerHalf` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jesse D. Wei; Guo Wei (2026). *Odd zeta values and the secant kernel, I: Cyclotomic approximants from the discrete cosine transform*. URL: <https://arxiv.org/abs/2612.03542v1>.

*Commentary.*

An odd residue is in the positive block when ZMod.val a < 2M. At M = 0 the positive block is empty.

**Definition 1.3 (Deciding the positive block).**

Lean statement: `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.lowerHalfDecidable`

*Formalization.* `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.lowerHalfDecidable` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jesse D. Wei; Guo Wei (2026). *Odd zeta values and the secant kernel, I: Cyclotomic approximants from the discrete cosine transform*. URL: <https://arxiv.org/abs/2612.03542v1>.

*Commentary.*

For each natural M and odd residue a, decide the natural-number inequality ZMod.val a < 2M.

**Definition 1.4 (The block sign).**

Lean statement: `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.blockSign`

*Formalization.* `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.blockSign` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jesse D. Wei; Guo Wei (2026). *Odd zeta values and the secant kernel, I: Cyclotomic approximants from the discrete cosine transform*. URL: <https://arxiv.org/abs/2612.03542v1>.

*Commentary.*

The real sign is 1 on the positive block and −1 elsewhere. At M = 0 it is always −1.

**Definition 1.5 (Multiplication on odd residues).**

Lean statement: `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.unitPerm`

*Formalization.* `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.unitPerm` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jesse D. Wei; Guo Wei (2026). *Odd zeta values and the secant kernel, I: Cyclotomic approximants from the discrete cosine transform*. URL: <https://arxiv.org/abs/2612.03542v1>.

*Commentary.*

For each natural M, multiplication by a unit permutes the full odd-residue subtype, including odd nonunits. Multiplication by the inverse unit gives the inverse permutation. At M = 0 the units are 1 and −1.

**Theorem 1.6 (Strict signed rearrangement).**

Lean statement: `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.relabel_sum_comparison`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.relabel_sum_comparison` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jesse D. Wei; Guo Wei (2026). *Odd zeta values and the secant kernel, I: Cyclotomic approximants from the discrete cosine transform*. URL: <https://arxiv.org/abs/2612.03542v1>.

*Commentary.*

Let M be positive and take real weights that decrease strictly with the least nonnegative representative. In the relabeled sum, evaluate the block sign at the permuted residue and the weight at the original residue. This sum equals the original sum exactly when the permutation preserves both sign blocks. It is strictly smaller exactly when some residue changes block.

**Theorem 1.7 (Unit multipliers preserving the positive block).**

Lean statement: `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.lowerHalf_stabilizer`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.lowerHalf_stabilizer` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jesse D. Wei; Guo Wei (2026). *Odd zeta values and the secant kernel, I: Cyclotomic approximants from the discrete cosine transform*. URL: <https://arxiv.org/abs/2612.03542v1>.

*Commentary.*

For positive M, a unit modulo 4M maps the lower half of the odd residues into itself exactly when its representative is 1 or 2M−1. The representative 2M−1 sends each lower-half representative a to 2M−a. The representatives coincide at 1 when M = 1.

**Definition 1.8 (The sine sign on residues).**

Lean statement: `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.paperSign`

*Formalization.* `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.paperSign` (`✓ std3`).

*Citation.* Jesse D. Wei; Guo Wei (2026). *Odd zeta values and the secant kernel, I: Cyclotomic approximants from the discrete cosine transform*. URL: <https://arxiv.org/abs/2612.03542v1>.

*Commentary.*

For each natural M and odd residue a, take the real sign of sin(π ZMod.val a / (2M)). At M = 0 Lean’s division by zero gives angle zero and the sine sign is zero.

**Theorem 1.9 (The block and sine signs agree).**

Lean statement: `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.blockSign_eq_paperSign`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.blockSign_eq_paperSign` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jesse D. Wei; Guo Wei (2026). *Odd zeta values and the secant kernel, I: Cyclotomic approximants from the discrete cosine transform*. URL: <https://arxiv.org/abs/2612.03542v1>.

*Commentary.*

For positive M, the two signs coincide on each odd residue. The angle lies in (0, π) on the positive block and in (π, 2π) on its complement.

**Definition 1.10 (Rational cotangent derivative polynomials).**

Lean statement: `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.cotDerivativePolynomial`

*Formalization.* `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.cotDerivativePolynomial` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jesse D. Wei; Guo Wei (2026). *Odd zeta values and the secant kernel, I: Cyclotomic approximants from the discrete cosine transform*. URL: <https://arxiv.org/abs/2612.03542v1>.

*Commentary.*

For each natural index k the polynomial has rational coefficients. Start at X and multiply the preceding polynomial’s derivative by −1−X² at each step.

**Theorem 1.11 (Evaluation of an odd progression).**

Lean statement: `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.tsum_blockSign_residue_eq_cotDerivativePolynomial`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.tsum_blockSign_residue_eq_cotDerivativePolynomial` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jesse D. Wei; Guo Wei (2026). *Odd zeta values and the secant kernel, I: Cyclotomic approximants from the discrete cosine transform*. URL: <https://arxiv.org/abs/2612.03542v1>.

*Commentary.*

For positive natural M and n and any odd integer a, sum 1/(a+4Mj)^(2n+1) over integer j in ℂ. The result is π^(2n+1) times the rational polynomial of index 2n evaluated in ℂ at cot(πa/(4M)), all divided by the product (2n)!·(4M)^(2n+1). Oddness keeps the node away from the poles.

**Definition 1.12 (The literal signed Dirichlet series).**

Lean statement: `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.paperSeries`

*Formalization.* `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.paperSeries` (`✓ std3`).

*Citation.* Jesse D. Wei; Guo Wei (2026). *Odd zeta values and the secant kernel, I: Cyclotomic approximants from the discrete cosine transform*. URL: <https://arxiv.org/abs/2612.03542v1>.

*Commentary.*

For natural M and n, take the real tsum over odd naturals j of the sine sign at πj/(2M) divided by j^(2n+1). These indices are precisely the positive odd integers. The series is summable for M > 0 and n > 0. At M = 0 every summand is zero.

**Definition 1.13 (A bilateral weight).**

Lean statement: `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.bilateralWeight`

*Formalization.* `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.bilateralWeight` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jesse D. Wei; Guo Wei (2026). *Odd zeta values and the secant kernel, I: Cyclotomic approximants from the discrete cosine transform*. URL: <https://arxiv.org/abs/2612.03542v1>.

*Commentary.*

For natural M and s and an odd residue a, take the real tsum over integer j of 1/(ZMod.val a + 4Mj)^s. Lean uses the totalized tsum. For M > 0 the reciprocal-power family is summable when s > 1.

**Theorem 1.14 (Half the finite signed sum).**

Lean statement: `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.paperSeries_eq_half_bilateral`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.paperSeries_eq_half_bilateral` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jesse D. Wei; Guo Wei (2026). *Odd zeta values and the secant kernel, I: Cyclotomic approximants from the discrete cosine transform*. URL: <https://arxiv.org/abs/2612.03542v1>.

*Commentary.*

For positive M and n the real series equals one half the sum of the sine sign times the bilateral weight of order 2n+1 over all odd residues. Pair each positive odd integer term with its negative in the opposite residue class. The odd denominator power and the sine sign both change sign, so the bilateral sum counts each positive term twice.

**Lemma 1.15 (Complex form of the bilateral weight).**

Lean statement: `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.ofReal_bilateralWeight`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.ofReal_bilateralWeight` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jesse D. Wei; Guo Wei (2026). *Odd zeta values and the secant kernel, I: Cyclotomic approximants from the discrete cosine transform*. URL: <https://arxiv.org/abs/2612.03542v1>.

*Commentary.*

For any natural M and s and odd residue a, casting the real weight to ℂ gives the complex tsum of the same reciprocal powers 1/(ZMod.val a + 4Mj)^s over integer j.

**Theorem 1.16 (Strict decrease across odd representatives).**

Lean statement: `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.bilateralWeight_strict`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.bilateralWeight_strict` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jesse D. Wei; Guo Wei (2026). *Odd zeta values and the secant kernel, I: Cyclotomic approximants from the discrete cosine transform*. URL: <https://arxiv.org/abs/2612.03542v1>.

*Commentary.*

For positive M and n, a strictly larger representative has a strictly smaller bilateral weight of order 2n+1. Each bilateral weight is the positive progression weight minus the weight of the opposite class. Negation reverses representative order, so the first strictly decreases and the subtracted one strictly increases.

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
