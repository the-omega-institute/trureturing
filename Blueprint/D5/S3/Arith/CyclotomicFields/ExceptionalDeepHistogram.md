# Exact ternary square-ratio transport and deep-gap fibre equality

## Abstract

Exceptional deep Cayley square-class histogram

**Theorem 1.1 (Constructive square ratio of ternary units at every precision).**

Lean statement: `D5/S3/Arith/CyclotomicFields/ExceptionalDeepHistogram.exists_unit_square_ratio`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/ExceptionalDeepHistogram.exists_unit_square_ratio` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For signed integers a and b, assume 3 does not divide a and a and b agree modulo three. At every positive precision a times the square of an integer u is congruent to b, with u equal to one modulo three. The proof chooses each next digit explicitly: if b minus a times u squared equals P times c for P a positive power of three, replace u by u plus P times 2ac. The next error is divisible by three P. This exact arithmetic gives the finite unit used in the fibre bijection below.

**Theorem 1.2 (Square-class transport preserves every fibre of any common readout).**

Lean statement: `D5/S3/Arith/CyclotomicFields/ExceptionalDeepHistogram.square_class_observation_fibres`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/ExceptionalDeepHistogram.square_class_observation_fibres` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On a positive finite ternary residue ring, scaled square samples from a and b of the same nonzero ternary class have identical counts for each output of any common readout. Multiplication by the constructed unit gives a bijection of individual labelled fibres, including the zero fibre. Its inverse is multiplication by the finite unit inverse; no assumption of nondegeneracy on the readout is needed.

**Theorem 1.3 (Exact deep Cayley gap counts depend only on the unit square class).**

Lean statement: `D5/S3/Arith/CyclotomicFields/ExceptionalDeepHistogram.deep_gap_same_unit_class`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/ExceptionalDeepHistogram.deep_gap_same_unit_class` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At output precision s, use t equal to 3^e times the unit coefficient times the square of the natural representative of a sample from the size 3^h residue ring, and report 16t divided by (1−t)^2 in that output ring. Assume s is at most e+h, so changing a representative cannot change the reported gap. Every gap fibre then has exactly the same size for signed unit coefficients with equal residue modulo three, including saturation and the trivial sample domain. When e=0 a denominator may be nonunit; this equality is expressly about the totalized ZMod inverse as defined, not a division by a unit. The literal exceptional deep orbit below has e=d+2J≥3, where the denominator is always a unit.

The literal reduced orbit in the existing Exceptional Cayley model has m=3^s, q=3^(s−1), a divisible by three, J=min(v3(a+3),s−1), h=s−1−J and d=min(v3(a),s). For the nonzero coefficient class the deep branch consists of all slopes 3^J z: its exact readout is this definition with e=d+2J and unit coefficient a/3^d. The bound s≤e+h follows because d+J≥1. The orbit-to-branch identification and the all-valuations counts are written arithmetic, not native consequences of this module.

For the reduced model at s≥3, a=6 and a=15 have equal deep laws; their primitive cosets are disjoint with mass 2/3 each, giving total variation exactly 2/3. At s=2 the full laws agree. This total variation conclusion is a paper-level deduction from literal primitive and deep branch formulas, not a separate Lean theorem here. Physical marked-anchor and grouping realization, Chebotarev, and actual Wall–Sun–Sun prime existence remain open.

**Theorem 1.4 (Sharp zero-fibre count for the projected deep gap).**

Lean statement: `D5/S3/Arith/CyclotomicFields/ExceptionalDeepHistogram.deep_zero_fibre_card`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/ExceptionalDeepHistogram.deep_zero_fibre_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the coefficient is a ternary unit, e is positive and s is at most e+h, the number of size 3^h residues yielding gap zero is exactly 3^(h−floor((s−e+1)/2)), with natural truncated subtraction. The norm denominator and the factor sixteen are units, so the zero condition is exactly 3^s dividing 3^e times the square of the representative. Cancelling the scaled power and using prime factorization identifies the representatives divisible by 3^ceil((s−e)/2). Division by that power gives an explicit bijection onto a complete initial interval of the indicated size. In the reduced literal orbit model e=d+2J, the exponent equals h−ceil(max(0,s−d−2J)/2). The nonzero count and the proof that the actual deep exponents span the projected chart remain written-only.

## References

- Truth anchor: `D5/S3/Arith/CyclotomicFields/ExceptionalDeepHistogram.deep_gap_same_unit_class`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/ExceptionalDeepHistogram.deep_zero_fibre_card`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/ExceptionalDeepHistogram.exists_unit_square_ratio`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/ExceptionalDeepHistogram.square_class_observation_fibres`
