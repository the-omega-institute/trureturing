# Idempotents of Axiswise Affine Monoids

## Abstract

Determine when idempotent affine operators are given by their ranges and commute exactly when the ranges meet, count them, and find the maximal commuting families.

**Definition 1.1 (Composition of coefficient pairs).**

Lean statement: `D5/S3/Algebra/AxiswiseAffineIdempotents.comp`

*Formalization.* `D5/S3/Algebra/AxiswiseAffineIdempotents.comp` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Let K be a ring and let I be a type of axes. An operator is a family P of pairs (a,b) in K x K indexed by I. The composite of (a,b) and (c,d) is (ac, ad+b) on each axis.

**Definition 1.2 (The action on states).**

Lean statement: `D5/S3/Algebra/AxiswiseAffineIdempotents.act`

*Formalization.* `D5/S3/Algebra/AxiswiseAffineIdempotents.act` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The operator (a,b) sends a state x, a function from I to K, to ax+b on each axis.

**Theorem 1.3 (Composition acts as composition).**

Lean statement: `D5/S3/Algebra/AxiswiseAffineIdempotents.act_comp`

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/AxiswiseAffineIdempotents.act_comp` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Over every ring, acting by the composite of P and Q is acting by Q and then by P.

On each axis both sides equal acx + ad + b.

**Theorem 1.4 (The coordinate criterion).**

Lean statement: `D5/S3/Algebra/AxiswiseAffineIdempotents.idempotent_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/AxiswiseAffineIdempotents.idempotent_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Over every ring, P is idempotent if and only if on every axis the multiplier a satisfies aa = a and the translation b satisfies ab = 0.

The square of (a,b) is (aa, ab+b). Compare the two coordinates.

**Theorem 1.5 (When idempotents only keep or pin).**

Lean statement: `D5/S3/Algebra/AxiswiseAffineIdempotents.keep_or_pin_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/AxiswiseAffineIdempotents.keep_or_pin_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let K be a ring and let I be nonempty. The following are equivalent. First, for every operator P, P is idempotent exactly when each axis is either (1,0) or has multiplier 0. Second, every idempotent scalar of K is 0 or 1.

If 0 and 1 are the only idempotent scalars, the coordinate criterion leaves a = 1 with b = 0, or a = 0 with b arbitrary. Conversely, for an idempotent scalar e the operator equal to (e,0) on every axis is idempotent, so the first condition forces e to be 1 or 0. Integral domains and local rings satisfy the condition. The integers modulo 6 do not. If I is empty, the first condition always holds, which is why I must be nonempty.

**Theorem 1.6 (Idempotents that keep r axes).**

Lean statement: `D5/S3/Algebra/AxiswiseAffineIdempotents.card_idempotents_of_rank`

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/AxiswiseAffineIdempotents.card_idempotents_of_rank` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let I be finite with n elements, and let K be a nontrivial ring whose only idempotents are 0 and 1. For every natural number r, the number of idempotent operators whose multiplier is 1 on exactly r axes is the binomial coefficient n choose r times the (n-r)-th power of the cardinality of K. An infinite set has cardinality 0 by convention here, the exponent n-r is 0 when r exceeds n, and the zeroth power of 0 is 1.

Record the set of kept axes and the pinned value on each remaining axis. Every r-element set and every choice of values arise from exactly one idempotent. For infinite K both sides are 0 when r is less than n and 1 when r equals n. For r greater than n both sides are 0. In the trivial ring 0 = 1, so the single operator keeps every axis and the formula fails for r = 0 and nonempty I.

**Theorem 1.7 (The total count and its converse).**

Lean statement: `D5/S3/Algebra/AxiswiseAffineIdempotents.card_idempotents_eq_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/AxiswiseAffineIdempotents.card_idempotents_eq_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let I be finite and nonempty with n elements, and let K be a finite ring. The number of idempotent operators equals the n-th power of 1 plus the cardinality of K if and only if K is nontrivial and its only idempotents are 0 and 1.

The idempotent operators form an n-fold product, so it suffices to count the idempotent pairs on one axis. For nontrivial K, the pair (1,0) and the pairs (0,b) are 1 + |K| distinct idempotent pairs. The count is therefore standard exactly when there are no others, and an additional idempotent scalar e gives the additional pair (e,0). For the trivial ring there is one pair, not two. If I is empty, both counts are 1 for every ring. Under the convention that infinite sets have cardinality 0, an infinite field gives 0 on the left and 1 on the right.

**Theorem 1.8 (Ranges are fixed-point sets).**

Lean statement: `D5/S3/Algebra/AxiswiseAffineIdempotents.mem_range_act_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/AxiswiseAffineIdempotents.mem_range_act_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Over every ring, a state lies in the range of an idempotent operator P if and only if P fixes it.

If x is P applied to y, applying P again gives x.

**Theorem 1.9 (Inclusion of ranges).**

Lean statement: `D5/S3/Algebra/AxiswiseAffineIdempotents.range_subset_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/AxiswiseAffineIdempotents.range_subset_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Over every ring, let P be any operator and Q an idempotent one. The range of P is contained in the range of Q if and only if Q composed with P is P.

If the range is contained, Q fixes every value of P, so the two operators agree at every state. The values of an operator at the constant states 0 and 1 determine its coefficients, hence the coefficient families agree.

**Theorem 1.10 (Commuting, meeting and intersecting).**

Lean statement: `D5/S3/Algebra/AxiswiseAffineIdempotents.commute_tfae`

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/AxiswiseAffineIdempotents.commute_tfae` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let P and Q be idempotent operators over a ring, and assume that their multipliers commute on every axis. The following are equivalent: PQ = QP; the ranges of P and Q have a common point; the range of PQ is the intersection of the two ranges.

If P and Q commute, every value of PQ is fixed by both, and a state fixed by both is a value of PQ. The intersection is then nonempty because every range is. If both operators fix a point c, write e and f for the two multipliers. The products have multipliers ef and fe and translations (1-ef)c and (1-fe)c, so they agree. The assumption is implied by the first condition. It cannot be dropped, since two idempotent matrices both fix zero and need not commute.

**Theorem 1.11 (Central idempotents).**

Lean statement: `D5/S3/Algebra/AxiswiseAffineIdempotents.central_idempotents_tfae`

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/AxiswiseAffineIdempotents.central_idempotents_tfae` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let K be a ring and let I be nonempty. The following are equivalent. Every idempotent scalar commutes with every scalar. Two idempotent operators with the same range are equal. Two idempotent operators whose ranges have a common point commute. The composite PQ of two idempotent operators is idempotent. For all idempotent operators P and Q, PQP = PQ.

If idempotent scalars are central, operators with a common fixed point commute by the preceding theorem. If two idempotents have the same range, then QP = P and PQ = Q, and commuting makes them equal. Closure and the law PQP = PQ follow axis by axis from ab = 0 and cd = 0. For the converse directions, let e be an idempotent scalar, let x be any scalar and put f = e + ex(1-e). Then ef = f and fe = e, so f is idempotent and the operators (e,0) and (f,0) have the same range. The second condition gives e = f, and the fifth, applied to e and f, gives the same. The product f(1-e) is ex(1-e), whose square is zero, so the fourth condition makes it vanish. In each case ex(1-e) = 0. Applying this to e and to 1-e shows that e is central. Commutative rings and rings without zero divisors satisfy the conditions. A ring of 2 by 2 matrices over a nontrivial ring does not. For empty I the last four conditions always hold.

**Theorem 1.12 (Idempotents and coordinate flats).**

Lean statement: `D5/S3/Algebra/AxiswiseAffineIdempotents.range_bijOn_axis_flats_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/AxiswiseAffineIdempotents.range_bijOn_axis_flats_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let K be a ring and let I be nonempty. Consider the sets of states of the form: all x with x(i) = c(i) for every i in J, where J is a set of axes and c is a state. The range map is a bijection from the idempotent operators onto this family of sets if and only if every idempotent scalar of K is 0 or 1.

If 0 and 1 are the only idempotent scalars, the range of an idempotent is free on the kept axes and prescribed on the pinned ones. Conversely, pin the axes in J to the values of c and keep the others. Injectivity follows because 0 and 1 are central. For necessity, let e be an idempotent scalar and suppose that the range of the operator (e,0) is such a flat. If an axis is prescribed, the states 0 and e agree there, so e = 0. If an axis is free, the state equal to 1 there and 0 elsewhere is fixed, so e = 1. For empty I the range map is always such a bijection.

**Theorem 1.13 (Ranges of arbitrary operators).**

Lean statement: `D5/S3/Algebra/AxiswiseAffineIdempotents.exists_idempotent_range_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/AxiswiseAffineIdempotents.exists_idempotent_range_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let P be any operator over a ring. Some idempotent operator has the same range as P if and only if on every axis the multiplier a of P admits a scalar x with axa = a.

If axa = a, then e = ax is idempotent and the operator (e,(1-e)b) has the same range as (a,b). Conversely, let (e,f) be an idempotent with the same range as (a,b). It fixes b and a+b, so ea = a. Its values f and e+f lie in the range of (a,b), so e is a multiple ay of a, and aya = a. The condition holds for every operator over a field. When idempotent scalars are central, the idempotent is unique.

**Theorem 1.14 (Maximal commuting families are points).**

Lean statement: `D5/S3/Algebra/AxiswiseAffineIdempotents.maximal_commuting_bijOn_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/AxiswiseAffineIdempotents.maximal_commuting_bijOn_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let I be nonempty and let K be a ring with finitely many idempotents. Consider the assignment that sends a state c to the set of all idempotent operators that fix c. It is a bijection from states onto the maximal sets of pairwise commuting idempotent operators if and only if every idempotent scalar commutes with every scalar.

If idempotent scalars are central, operators that fix a common state commute. If a commuting set contains all idempotents through c, it contains the constant operator with value c, and any idempotent commuting with this constant fixes c. This gives maximality and recovers c. For surjectivity, consider one axis. Two commuting idempotent pairs with the same multiplier are equal, so only finitely many pairs occur. Applying one of them to a common fixed value of the others gives a common fixed value of all, and induction on the number of pairs applies. Choosing a value on each axis gives a state, whatever the number of axes. Conversely, if the bijection holds, idempotents with a common fixed point commute, so the preceding equivalence shows that idempotent scalars are central. Finiteness cannot be dropped: in the ring of eventually constant binary sequences, with one axis, operators pinning the n-th entry to the parity of n commute but fix no common state. For empty I the assignment is a bijection over every ring.

**Definition 1.15 (The idempotent through a point).**

Lean statement: `D5/S3/Algebra/AxiswiseAffineIdempotents.through`

*Formalization.* `D5/S3/Algebra/AxiswiseAffineIdempotents.through` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Fix a state c over a commutative ring. A family e of idempotent scalars indexed by the axes determines the operator with multiplier e and translation (1-e)c.

**Theorem 1.16 (The Boolean algebra through a point).**

Lean statement: `D5/S3/Algebra/AxiswiseAffineIdempotents.through_boolean`

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/AxiswiseAffineIdempotents.through_boolean` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a state c over a commutative ring K. The construction above is a bijection from families of idempotent scalars onto the idempotent operators that fix c. The families carry the axiswise Boolean algebra in which the meet of e and f is ef, the join is e+f-ef and the complement is 1-e. Under the bijection the meet becomes composition, and the complement of an operator with multiplier a has multiplier 1-a and translation ac. One family lies below another if and only if the first range is contained in the second. The range of a meet is the intersection of the ranges. The range of a join is the set of all x+y-c with x in the first range and y in the second.

An operator that fixes c satisfies b = (1-a)c, which recovers it from its multiplier. A state x lies in the range for e exactly when (1-e)(x-c) = 0. If (1-e)(1-f)(x-c) = 0, then x = y+z-c with y = c+e(x-c) and z = c+(1-e)(x-c), and y and z lie in the two ranges. The remaining clauses follow from this membership test, inclusion of ranges and the theorem on commuting idempotents. At c = 0 the join is the sum of coordinate submodules, which is usually larger than their union.

## References

- Truth anchor: `D5/S3/Algebra/AxiswiseAffineIdempotents.act`
- Truth anchor: `D5/S3/Algebra/AxiswiseAffineIdempotents.act_comp`
- Truth anchor: `D5/S3/Algebra/AxiswiseAffineIdempotents.card_idempotents_eq_iff`
- Truth anchor: `D5/S3/Algebra/AxiswiseAffineIdempotents.card_idempotents_of_rank`
- Truth anchor: `D5/S3/Algebra/AxiswiseAffineIdempotents.central_idempotents_tfae`
- Truth anchor: `D5/S3/Algebra/AxiswiseAffineIdempotents.commute_tfae`
- Truth anchor: `D5/S3/Algebra/AxiswiseAffineIdempotents.comp`
- Truth anchor: `D5/S3/Algebra/AxiswiseAffineIdempotents.exists_idempotent_range_iff`
- Truth anchor: `D5/S3/Algebra/AxiswiseAffineIdempotents.idempotent_iff`
- Truth anchor: `D5/S3/Algebra/AxiswiseAffineIdempotents.keep_or_pin_iff`
- Truth anchor: `D5/S3/Algebra/AxiswiseAffineIdempotents.maximal_commuting_bijOn_iff`
- Truth anchor: `D5/S3/Algebra/AxiswiseAffineIdempotents.mem_range_act_iff`
- Truth anchor: `D5/S3/Algebra/AxiswiseAffineIdempotents.range_bijOn_axis_flats_iff`
- Truth anchor: `D5/S3/Algebra/AxiswiseAffineIdempotents.range_subset_iff`
- Truth anchor: `D5/S3/Algebra/AxiswiseAffineIdempotents.through`
- Truth anchor: `D5/S3/Algebra/AxiswiseAffineIdempotents.through_boolean`
