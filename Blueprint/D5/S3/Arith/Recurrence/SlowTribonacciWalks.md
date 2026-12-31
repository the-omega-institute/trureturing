# An affirmative answer to Spiro's slow Tribonacci Question 3.3

## Abstract

Uniform finite multiplicity of slow Tribonacci walks via exact inverse-fibre rounding and transverse quadratic energy.

Sam Spiro, Problems that I would like Somebody to Solve (17 May 2021), Section 3.2, Question 3.3, asks for an absolute bound on finite counts of ordered positive-integer initial triples reaching n at a globally maximal index. Source: https://mathweb.ucsd.edu/~sspiro/Research/Problems2Solve.pdf#page=4. The forward index is zero-based here, so it is one less than the source's index. Every theorem is exact. The arbitrary-window residual quadratic energy uses the real Perron-root recipe from the protected D5/S0/Tower/Tribonacci/PerronRoot source; the new mathematical content is its application to inverse integer fibres, uniform transverse separation, floor rounding in the positive extension cone, and the resulting absolute cardinality bound. The independent written Vandermonde proof in the source-theories library gives a different conservative bound. Neither bound is claimed sharp. This native synchronization is not a second independent open-problem KPI.

**Definition 1.1 (Triple).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.Triple`

*Formalization.* `D5/S3/Arith/Recurrence/SlowTribonacciWalks.Triple` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

An ordered triple, with all coordinate order and repetition preserved.

**Definition 1.2 (adv).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.adv`

*Formalization.* `D5/S3/Arith/Recurrence/SlowTribonacciWalks.adv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Advance the actual Tribonacci window from (x,y,z) to (y,z,x+y+z).

**Definition 1.3 (back).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.back`

*Formalization.* `D5/S3/Arith/Recurrence/SlowTribonacciWalks.back` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Invert the integer companion step as (z−x−y,x,y).

**Definition 1.4 (advN).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.advN`

*Formalization.* `D5/S3/Arith/Recurrence/SlowTribonacciWalks.advN` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Iterate the forward companion step exactly k times; indices start at zero.

**Definition 1.5 (backN).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.backN`

*Formalization.* `D5/S3/Arith/Recurrence/SlowTribonacciWalks.backN` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Iterate the inverse companion step exactly k times in the same triple space.

**Theorem 1.6 (adv back).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.adv_back`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/SlowTribonacciWalks.adv_back` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The forward step undoes the inverse on every additive commutative group.

**Theorem 1.7 (back adv).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.back_adv`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/SlowTribonacciWalks.back_adv` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The inverse step undoes the forward step on every additive commutative group.

**Theorem 1.8 (advN succ right).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.advN_succ_right`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/SlowTribonacciWalks.advN_succ_right` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

One extra forward step may be taken before the k-fold iterate.

**Theorem 1.9 (backN succ right).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.backN_succ_right`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/SlowTribonacciWalks.backN_succ_right` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

One extra inverse step may be taken before the k-fold iterate.

**Theorem 1.10 (backN advN).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.backN_advN`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/SlowTribonacciWalks.backN_advN` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The exact integer and real forward iterates have inverse iterates.

**Theorem 1.11 (advN backN).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.advN_backN`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/SlowTribonacciWalks.advN_backN` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The exact inverse iterate followed by the forward iterate is identity.

**Definition 1.12 (subV).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.subV`

*Formalization.* `D5/S3/Arith/Recurrence/SlowTribonacciWalks.subV` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Componentwise difference of ordered triples.

**Definition 1.13 (scale).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.scale`

*Formalization.* `D5/S3/Arith/Recurrence/SlowTribonacciWalks.scale` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Multiply every component of a triple by the same scalar.

**Definition 1.14 (castV).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.castV`

*Formalization.* `D5/S3/Arith/Recurrence/SlowTribonacciWalks.castV` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Cast each integer initial coordinate to the real numbers.

**Theorem 1.15 (cast adv).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.cast_adv`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/SlowTribonacciWalks.cast_adv` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual companion step commutes with the integer-to-real embedding.

**Theorem 1.16 (cast back).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.cast_back`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/SlowTribonacciWalks.cast_back` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual inverse step commutes with the integer-to-real embedding.

**Theorem 1.17 (cast advN).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.cast_advN`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/SlowTribonacciWalks.cast_advN` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All forward iterates agree under exact casting.

**Theorem 1.18 (cast backN).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.cast_backN`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/SlowTribonacciWalks.cast_backN` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All inverse iterates agree under exact casting.

**Theorem 1.19 (cast sub).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.cast_sub`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/SlowTribonacciWalks.cast_sub` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The integer-to-real embedding preserves triple subtraction.

**Theorem 1.20 (back sub).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.back_sub`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/SlowTribonacciWalks.back_sub` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual inverse companion map preserves triple subtraction.

**Theorem 1.21 (backN sub).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.backN_sub`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/SlowTribonacciWalks.backN_sub` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every inverse iterate preserves triple subtraction.

**Theorem 1.22 (adv scale).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.adv_scale`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/SlowTribonacciWalks.adv_scale` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual forward companion map preserves scalar multiplication.

**Theorem 1.23 (advN scale).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.advN_scale`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/SlowTribonacciWalks.advN_scale` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every forward iterate preserves scalar multiplication.

**Definition 1.24 (walkTerm).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.walkTerm`

*Formalization.* `D5/S3/Arith/Recurrence/SlowTribonacciWalks.walkTerm` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Literal Tribonacci term, with zero representing the source's first term.

**Theorem 1.25 (walkTerm initial).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.walkTerm_initial`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/SlowTribonacciWalks.walkTerm_initial` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The first three terms of the forward iteration reproduce the actual ordered initial triple.

**Theorem 1.26 (walkTerm recurrence).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.walkTerm_recurrence`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/SlowTribonacciWalks.walkTerm_recurrence` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every later term is the sum of the three immediately preceding terms, exactly as in the source.

**Definition 1.27 (Pos).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.Pos`

*Formalization.* `D5/S3/Arith/Recurrence/SlowTribonacciWalks.Pos` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

All three coordinates of the literal integer initial triple are strictly positive.

**Definition 1.28 (Hit).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.Hit`

*Formalization.* `D5/S3/Arith/Recurrence/SlowTribonacciWalks.Hit` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The positive initial triple hits natural n at the zero-based index k.

**Definition 1.29 (Slow).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.Slow`

*Formalization.* `D5/S3/Arith/Recurrence/SlowTribonacciWalks.Slow` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The actual hit is globally maximal over every competing positive integer triple and every index.

**Definition 1.30 (SlowWalk).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.SlowWalk`

*Formalization.* `D5/S3/Arith/Recurrence/SlowTribonacciWalks.SlowWalk` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The initial triple attains n at some globally maximal index.

**Theorem 1.31 (extend one).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.extend_one`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/SlowTribonacciWalks.extend_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the last initial coordinate exceeds the sum of the other two, its inverse is positive and reaches n exactly one index later.

**Theorem 1.32 (no extension).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.no_extension`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/SlowTribonacciWalks.no_extension` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At a maximal index, no positive integer triple in the entire affine fibre lies in the strict extension cone.

**Theorem 1.33 (hit fibre).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.hit_fibre`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/SlowTribonacciWalks.hit_fibre` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The full integer affine fibre of the actual hit is precisely the inverse iterate of (n,s,t) with arbitrary integer s,t.

**Theorem 1.34 (slow index ge three).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.slow_index_ge_three`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/SlowTribonacciWalks.slow_index_ge_three` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every n at least three, the triple (1,1,n−2) attains n at the fourth source index, so the maximal zero-based index is at least three.

**Definition 1.35 (errL).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.errL`

*Formalization.* `D5/S3/Arith/Recurrence/SlowTribonacciWalks.errL` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

First transverse coordinate y−alpha*x, removing the Perron direction.

**Definition 1.36 (errM).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.errM`

*Formalization.* `D5/S3/Arith/Recurrence/SlowTribonacciWalks.errM` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Second transverse coordinate z−alpha*y, removing the Perron direction.

**Definition 1.37 (qEnergy).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.qEnergy`

*Formalization.* `D5/S3/Arith/Recurrence/SlowTribonacciWalks.qEnergy` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Positive residual quadratic form M²+(alpha−1)ML+alpha⁻¹L² on the transverse coordinates. The form is the arbitrary-window extension of the fixed-sequence residual-energy identity in the protected PerronRoot module.

**Definition 1.38 (perron).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.perron`

*Formalization.* `D5/S3/Arith/Recurrence/SlowTribonacciWalks.perron` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The linear functional x+(alpha²−alpha)y+alpha*z, with exact inverse-step scaling alpha⁻¹.

**Definition 1.39 (Bounded).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.Bounded`

*Formalization.* `D5/S3/Arith/Recurrence/SlowTribonacciWalks.Bounded` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Common real absolute-value bound on every component of an actual triple.

**Theorem 1.40 (errL back).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.errL_back`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/SlowTribonacciWalks.errL_back` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the actual inverse, the first transverse coordinate becomes alpha*((1−alpha)L−M) by the literal cubic equation.

**Theorem 1.41 (errM back).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.errM_back`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/SlowTribonacciWalks.errM_back` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the actual inverse, the second transverse coordinate is the previous first one.

**Theorem 1.42 (energy back).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.energy_back`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/SlowTribonacciWalks.energy_back` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The arbitrary-window quadratic energy scales exactly by alpha under the inverse companion step.

**Theorem 1.43 (perron back).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.perron_back`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/SlowTribonacciWalks.perron_back` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The Perron functional scales exactly by alpha inverse under the inverse companion step.

**Theorem 1.44 (energy backN).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.energy_backN`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/SlowTribonacciWalks.energy_backN` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every inverse iterate k, the transverse energy scales by alpha^k, with no asymptotic approximation.

**Theorem 1.45 (perron backN).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.perron_backN`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/SlowTribonacciWalks.perron_backN` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every inverse iterate k, the Perron functional scales by alpha^(-k).

**Theorem 1.46 (inv bounds).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.inv_bounds`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/SlowTribonacciWalks.inv_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every real alpha strictly between one and two, its inverse lies between one half and one.

**Theorem 1.47 (q bounds).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.q_bounds`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/SlowTribonacciWalks.q_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact coercivity and upper bounds for the quadratic transverse energy on every real triple.

**Theorem 1.48 (energy nonneg).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.energy_nonneg`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/SlowTribonacciWalks.energy_nonneg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The arbitrary-window residual energy is nonnegative.

**Theorem 1.49 (err abs bound).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.err_abs_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/SlowTribonacciWalks.err_abs_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A common bound K on triple coordinates gives bound 3K on each transverse coordinate.

**Theorem 1.50 (perron coeff).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.perron_coeff`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/SlowTribonacciWalks.perron_coeff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The middle coefficient of the Perron functional lies in the exact interval [0,2].

**Theorem 1.51 (perron abs bound).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.perron_abs_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/SlowTribonacciWalks.perron_abs_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A common bound K on triple coordinates gives bound 5K on the Perron functional.

**Theorem 1.52 (energy upper).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.energy_upper`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/SlowTribonacciWalks.energy_upper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A triple bounded by K has transverse energy at most 36K² and squared Perron functional at most 25K².

**Theorem 1.53 (recover bound).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.recover_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/SlowTribonacciWalks.recover_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The transverse coordinates and Perron functional jointly reconstruct a triple with coordinate bound 40S when all three functionals have bound S.

**Theorem 1.54 (backN cover bound).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.backN_cover_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/SlowTribonacciWalks.backN_cover_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For an actual cubic root alpha and R²=alpha^k, every inverse iterate takes a triple bounded by K to one bounded by 800 R K. This supplies uniform exact lattice covering.

**Theorem 1.55 (backN transverse bound).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.backN_transverse_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/SlowTribonacciWalks.backN_transverse_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On the actual coordinate plane whose first coordinate is zero, if the inverse iterate has bound R K, then the original triple has bound 60K. The restriction is essential; the whole space contains a contracting direction.

**Definition 1.56 (LEVec).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.LEVec`

*Formalization.* `D5/S3/Arith/Recurrence/SlowTribonacciWalks.LEVec` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Componentwise ordering on actual real triples.

**Definition 1.57 (eig).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.eig`

*Formalization.* `D5/S3/Arith/Recurrence/SlowTribonacciWalks.eig` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The literal positive Perron eigenvector (1,alpha,alpha²).

**Definition 1.58 (PosR).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.PosR`

*Formalization.* `D5/S3/Arith/Recurrence/SlowTribonacciWalks.PosR` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

All three components of a real triple are positive.

**Theorem 1.59 (adv mono).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.adv_mono`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/SlowTribonacciWalks.adv_mono` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The forward companion step preserves componentwise ordering.

**Theorem 1.60 (advN mono).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.advN_mono`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/SlowTribonacciWalks.advN_mono` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every forward iterate preserves componentwise ordering.

**Theorem 1.61 (adv posR).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.adv_posR`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/SlowTribonacciWalks.adv_posR` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A positive real window remains positive after one forward step.

**Theorem 1.62 (advN posR).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.advN_posR`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/SlowTribonacciWalks.advN_posR` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A positive real window remains positive at every forward iterate.

**Theorem 1.63 (adv eig).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.adv_eig`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/SlowTribonacciWalks.adv_eig` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The positive Perron vector is an actual eigenvector by the literal cubic equation.

**Theorem 1.64 (advN eig).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.advN_eig`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/SlowTribonacciWalks.advN_eig` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All forward iterates of the Perron vector scale exactly by alpha^k.

**Theorem 1.65 (advN add).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.advN_add`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/SlowTribonacciWalks.advN_add` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Forward iterates compose at the exact sum of indices.

**Theorem 1.66 (real pos of int).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.real_pos_of_int`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/SlowTribonacciWalks.real_pos_of_int` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A positive integer initial triple casts to a positive real triple.

**Theorem 1.67 (row test bound).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.row_test_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/SlowTribonacciWalks.row_test_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The first coordinate of the actual forward iterate of (1,1,4) is strictly positive and at most 4alpha^k.

**Theorem 1.68 (coordinate growth).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.coordinate_growth`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/SlowTribonacciWalks.coordinate_growth` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For k at least three, any nonnegative M bounded by an initial coordinate satisfies M alpha^k ≤ 32 times the first coordinate of the actual forward iterate.

**Theorem 1.69 (slow bound from n).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.slow_bound_from_n`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/SlowTribonacciWalks.slow_bound_from_n` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The exact upper bound n≤6400 alpha^k R bounds every positive solution coordinate in the fibre by 204800R.

**Theorem 1.70 (floor error).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.floor_error`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/SlowTribonacciWalks.floor_error` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The integer floor of any real coordinate differs from it by at most one in absolute value.

**Theorem 1.71 (maximal n bound).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.maximal_n_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/SlowTribonacciWalks.maximal_n_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If n exceeded 6400 alpha^k R, the real ray (r,r,4r) would lie sufficiently deep in the extension cone. Floor the two free coordinates of the forward image, use the inverse fibre and its uniform covering estimate, and construct an actual positive integer hit at a strictly later index. Thus a maximal hit obeys the displayed global bound.

**Theorem 1.72 (positive difference bound).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.positive_difference_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/SlowTribonacciWalks.positive_difference_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Differences of two positive integer triples with common coordinate bound K are bounded by K after casting.

**Theorem 1.73 (integer fibre coordinate bound).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.integer_fibre_coordinate_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/SlowTribonacciWalks.integer_fibre_coordinate_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any positive competing hit at the maximal index, the difference of its forward image and the chosen maximal hit lies in the first-zero plane and is bounded in every coordinate by 12,288,000 using the transverse bound.

**Theorem 1.74 (root exists).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.root_exists`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/SlowTribonacciWalks.root_exists` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An actual real cubic root between one and two is constructed by the intermediate value theorem, in accord with the protected PerronRoot module's established root.

**Theorem 1.75 (scale exists).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.scale_exists`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/SlowTribonacciWalks.scale_exists` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every integer k and alpha>1, the real scale R is at least one and its square equals alpha^k.

**Definition 1.76 (intBoxCode).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.intBoxCode`

*Formalization.* `D5/S3/Arith/Recurrence/SlowTribonacciWalks.intBoxCode` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Exact integer interval encoding into Fin 24,576,001.

**Theorem 1.77 (intBoxCode inj).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.intBoxCode_inj`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/SlowTribonacciWalks.intBoxCode_inj` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

This integer interval encoding is injective.

**Theorem 1.78 (uniform injection).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.uniform_injection`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/SlowTribonacciWalks.uniform_injection` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The full subtype of globally maximal positive initial triples for each n≥3 injects into a product of two fixed finite intervals. This is a global injection, not a finite sweep or a density result.

**Theorem 1.79 (slow uniform finite).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.slow_uniform_finite`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/SlowTribonacciWalks.slow_uniform_finite` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every n at least three has finitely many slow Tribonacci initial triples.

**Theorem 1.80 (slow uniform count).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.slow_uniform_count`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/SlowTribonacciWalks.slow_uniform_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every n at least three has at most 24,576,001 squared slow Tribonacci initial triples. The exact constant is intentionally conservative, not an optimum claim.

**Theorem 1.81 (adv pos).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.adv_pos`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/SlowTribonacciWalks.adv_pos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual integer forward step preserves strict positivity.

**Theorem 1.82 (advN pos).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.advN_pos`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/SlowTribonacciWalks.advN_pos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All actual forward iterates of a positive integer initial triple remain positive.

**Theorem 1.83 (hit ge three).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.hit_ge_three`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/SlowTribonacciWalks.hit_ge_three` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A positive ordered integer triple cannot reach one or two at any source index of four or greater.

**Theorem 1.84 (slow small infinite).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.slow_small_infinite`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/SlowTribonacciWalks.slow_small_infinite` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For n=1 or n=2, independently varying the first coordinate gives infinitely many globally maximal triples reaching n at source index three.

**Theorem 1.85 (spiro question three three).**

Lean statement: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.spiro_question_three_three`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/SlowTribonacciWalks.spiro_question_three_three` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The full source question is affirmative: there exists an absolute natural c such that every positive n has infinitely many slow Tribonacci walks or a finite number bounded by c. The actual 24,576,001-square constant is proved by inverse-fibre rounding, exact Perron energy and a uniform integer-box injection.

## References

- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.Bounded`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.Hit`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.LEVec`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.Pos`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.PosR`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.Slow`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.SlowWalk`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.Triple`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.adv`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.advN`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.advN_add`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.advN_backN`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.advN_eig`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.advN_mono`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.advN_pos`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.advN_posR`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.advN_scale`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.advN_succ_right`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.adv_back`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.adv_eig`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.adv_mono`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.adv_pos`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.adv_posR`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.adv_scale`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.back`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.backN`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.backN_advN`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.backN_cover_bound`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.backN_sub`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.backN_succ_right`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.backN_transverse_bound`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.back_adv`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.back_sub`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.castV`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.cast_adv`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.cast_advN`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.cast_back`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.cast_backN`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.cast_sub`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.coordinate_growth`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.eig`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.energy_back`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.energy_backN`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.energy_nonneg`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.energy_upper`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.errL`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.errL_back`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.errM`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.errM_back`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.err_abs_bound`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.extend_one`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.floor_error`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.hit_fibre`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.hit_ge_three`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.intBoxCode`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.intBoxCode_inj`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.integer_fibre_coordinate_bound`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.inv_bounds`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.maximal_n_bound`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.no_extension`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.perron`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.perron_abs_bound`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.perron_back`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.perron_backN`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.perron_coeff`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.positive_difference_bound`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.qEnergy`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.q_bounds`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.real_pos_of_int`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.recover_bound`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.root_exists`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.row_test_bound`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.scale`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.scale_exists`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.slow_bound_from_n`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.slow_index_ge_three`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.slow_small_infinite`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.slow_uniform_count`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.slow_uniform_finite`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.spiro_question_three_three`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.subV`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.uniform_injection`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.walkTerm`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.walkTerm_initial`
- Truth anchor: `D5/S3/Arith/Recurrence/SlowTribonacciWalks.walkTerm_recurrence`
