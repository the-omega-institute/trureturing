# Terminal lifts and the incidence count

## Abstract

The terminal run and incidence count reduce the type inequality to a charge.

The parameter P records the multiplicity m and greatest gap F of the additive submonoid S of the naturals. Write c = F + 1, L = max(S ∩ [0,F]), and r = F − L. The finite pair set D′ consists of (f,s) with f pseudo-Frobenius and s in S satisfying f < s < L. Each nonterminal pseudo-Frobenius number contributes one further pair at L. The terminal gaps contribute zero, giving σ = t − r + |D′|. The primitive elements are the unique minimal generating set. The Apéry set consists of members that cannot be written as m plus another member.

**Theorem 1.1 (m pos).**

$$\forall ( S : AddSubmonoid ( \mathbb{N} ) ) ( P : Parameters ( S ) ) , 0 < P.m$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/Marashdeh/Reduction.m_pos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Throughout, P contains the multiplicity and Frobenius data of S. Embedding carriers use the elements of their indicated finite sets.

**Theorem 1.2 (m mem).**

$$\forall ( S : AddSubmonoid ( \mathbb{N} ) ) ( P : Parameters ( S ) ) , P.m \in S$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/Marashdeh/Reduction.m_mem` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Throughout, P contains the multiplicity and Frobenius data of S. Embedding carriers use the elements of their indicated finite sets.

**Theorem 1.3 (m le).**

$$\forall ( S : AddSubmonoid ( \mathbb{N} ) ) ( P : Parameters ( S ) ) , \forall ( n : \mathbb{N} ) , 0 < n \land n \in S \Rightarrow P.m \le n$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/Marashdeh/Reduction.m_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Throughout, P contains the multiplicity and Frobenius data of S. Embedding carriers use the elements of their indicated finite sets.

**Theorem 1.4 (mem of F lt).**

$$\forall ( S : AddSubmonoid ( \mathbb{N} ) ) ( P : Parameters ( S ) ) , \forall ( n : \mathbb{N} ) , P.F < n \Rightarrow n \in S$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/Marashdeh/Reduction.mem_of_F_lt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Throughout, P contains the multiplicity and Frobenius data of S. Embedding carriers use the elements of their indicated finite sets.

**Theorem 1.5 (mem of conductor le).**

$$\forall ( S : AddSubmonoid ( \mathbb{N} ) ) ( P : Parameters ( S ) ) , \forall ( n : \mathbb{N} ) , P.conductor \le n \Rightarrow n \in S$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/Marashdeh/Reduction.mem_of_conductor_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Throughout, P contains the multiplicity and Frobenius data of S. Embedding carriers use the elements of their indicated finite sets.

**Theorem 1.6 (last lt F).**

$$\forall ( S : AddSubmonoid ( \mathbb{N} ) ) ( P : Parameters ( S ) ) , P.last < P.F$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/Marashdeh/Reduction.last_lt_F` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Throughout, P contains the multiplicity and Frobenius data of S. Embedding carriers use the elements of their indicated finite sets.

**Theorem 1.7 (le last).**

$$\forall ( S : AddSubmonoid ( \mathbb{N} ) ) ( P : Parameters ( S ) ) , \forall ( n : \mathbb{N} ) , n \le P.F \land n \in S \Rightarrow n \le P.last$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/Marashdeh/Reduction.le_last` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Throughout, P contains the multiplicity and Frobenius data of S. Embedding carriers use the elements of their indicated finite sets.

**Theorem 1.8 (mem pf).**

$$\forall ( S : AddSubmonoid ( \mathbb{N} ) ) ( P : Parameters ( S ) ) , \forall ( f : \mathbb{N} ) , f \in P.pf \iff IsPF ( S , f )$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/Marashdeh/Reduction.mem_pf` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Throughout, P contains the multiplicity and Frobenius data of S. Embedding carriers use the elements of their indicated finite sets.

**Theorem 1.9 (isPF of gap of conductor le add m).**

$$\forall ( S : AddSubmonoid ( \mathbb{N} ) ) ( P : Parameters ( S ) ) , \forall ( f : \mathbb{N} ) , \neg ( f \in S ) \land P.conductor \le f + P.m \Rightarrow IsPF ( S , f )$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/Marashdeh/Reduction.isPF_of_gap_of_conductor_le_add_m` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Throughout, P contains the multiplicity and Frobenius data of S. Embedding carriers use the elements of their indicated finite sets.

**Theorem 1.10 (mem terminalLifts).**

$$\forall ( S : AddSubmonoid ( \mathbb{N} ) ) ( P : Parameters ( S ) ) , \forall ( b : \mathbb{N} ) , b \in P.terminalLifts \iff P.last + P.m < b \land b \le P.F + P.m$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/Marashdeh/Reduction.mem_terminalLifts` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Throughout, P contains the multiplicity and Frobenius data of S. Embedding carriers use the elements of their indicated finite sets.

**Theorem 1.11 (apery le).**

$$\forall ( S : AddSubmonoid ( \mathbb{N} ) ) ( P : Parameters ( S ) ) , \forall ( b : \mathbb{N} ) , b \in apery ( S , P.m ) \Rightarrow b \le P.F + P.m$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/Marashdeh/Reduction.apery_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Throughout, P contains the multiplicity and Frobenius data of S. Embedding carriers use the elements of their indicated finite sets.

**Theorem 1.12 (terminalLift isAperyMax).**

$$\forall ( S : AddSubmonoid ( \mathbb{N} ) ) ( P : Parameters ( S ) ) , \forall ( b : \mathbb{N} ) , b \in P.terminalLifts \Rightarrow IsAperyMax ( P , b )$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/Marashdeh/Reduction.terminalLift_isAperyMax` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Throughout, P contains the multiplicity and Frobenius data of S. Embedding carriers use the elements of their indicated finite sets.

**Theorem 1.13 (apery summands).**

$$\forall ( S : AddSubmonoid ( \mathbb{N} ) ) ( P : Parameters ( S ) ) , \forall ( a , b : \mathbb{N} ) , a \in S \land b \in S \land a + b \in apery ( S , P.m ) \Rightarrow a \in apery ( S , P.m ) \land b \in apery ( S , P.m )$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/Marashdeh/Reduction.apery_summands` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Throughout, P contains the multiplicity and Frobenius data of S. Embedding carriers use the elements of their indicated finite sets.

**Theorem 1.14 (mem primitives).**

$$\forall ( S : AddSubmonoid ( \mathbb{N} ) ) ( P : Parameters ( S ) ) , \forall ( p : \mathbb{N} ) , p \in P.primitives \iff IsPrimitive ( S , p )$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/Marashdeh/Reduction.mem_primitives` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Throughout, P contains the multiplicity and Frobenius data of S. Embedding carriers use the elements of their indicated finite sets.

**Theorem 1.15 (mem primitiveTargets).**

$$\forall ( S : AddSubmonoid ( \mathbb{N} ) ) ( P : Parameters ( S ) ) , \forall ( p : \mathbb{N} ) , p \in P.primitiveTargets \iff IsPrimitive ( S , p ) \land p \in apery ( S , P.m )$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/Marashdeh/Reduction.mem_primitiveTargets` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Throughout, P contains the multiplicity and Frobenius data of S. Embedding carriers use the elements of their indicated finite sets.

**Theorem 1.16 (card primitiveTargets).**

$$\forall ( S : AddSubmonoid ( \mathbb{N} ) ) ( P : Parameters ( S ) ) , card ( P.primitiveTargets ) = P.edim - 1$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/Marashdeh/Reduction.card_primitiveTargets` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Throughout, P contains the multiplicity and Frobenius data of S. Embedding carriers use the elements of their indicated finite sets.

**Theorem 1.17 (mem dPrime).**

$$\forall ( S : AddSubmonoid ( \mathbb{N} ) ) ( P : Parameters ( S ) ) , \forall ( f , s : \mathbb{N} ) , ( f , s ) \in P.dPrime \iff IsPF ( S , f ) \land s \in S \land f < s \land s < P.last$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/Marashdeh/Reduction.mem_dPrime` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Throughout, P contains the multiplicity and Frobenius data of S. Embedding carriers use the elements of their indicated finite sets.

**Theorem 1.18 (mem dPrime of secondLayer).**

$$\forall ( S : AddSubmonoid ( \mathbb{N} ) ) ( P : Parameters ( S ) ) , \forall ( j , s : \mathbb{N} ) , ( \neg ( 2 P.m + j \in S ) \land 2 P.m + s \in S \land j < s \land 2 P.m + s < P.last \land P.conductor \le 3 P.m + j ) \Rightarrow ( 2 P.m + j , 2 P.m + s ) \in P.dPrime$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/Marashdeh/Reduction.mem_dPrime_of_secondLayer` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The local bound c ≤ 3m + j puts (2m + j) + m at or above the conductor. Every positive semigroup member is at least m, so adding any such member to the gap 2m + j gives membership. The gap is therefore pseudo-Frobenius. In the semigroup generated by 2 and 11, the gap 5 and member 6 lie below the last element 8. The sum 5 + 2 = 7 is also a gap, so 5 fails the pseudo-Frobenius condition.

**Theorem 1.19 (conjecture49 iff runLength).**

$$\forall ( S : AddSubmonoid ( \mathbb{N} ) ) ( P : Parameters ( S ) ) , P.type \le P.edim - 1 + P.sigma \iff P.runLength \le P.edim - 1 + card ( P.dPrime )$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/Marashdeh/Reduction.conjecture49_iff_runLength` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Throughout, P contains the multiplicity and Frobenius data of S. Embedding carriers use the elements of their indicated finite sets.

**Theorem 1.20 (mem decomposableLifts).**

$$\forall ( S : AddSubmonoid ( \mathbb{N} ) ) ( P : Parameters ( S ) ) , \forall ( b : \mathbb{N} ) , b \in P.decomposableLifts \iff b \in P.terminalLifts \land IsDecomposable ( S , b )$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/Marashdeh/Reduction.mem_decomposableLifts` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Throughout, P contains the multiplicity and Frobenius data of S. Embedding carriers use the elements of their indicated finite sets.

**Theorem 1.21 (decomposableLift summands).**

$$\forall ( S : AddSubmonoid ( \mathbb{N} ) ) ( P : Parameters ( S ) ) , \forall ( b : \mathbb{N} ) , b \in P.decomposableLifts \Rightarrow \exists ( a , d : \mathbb{N} ) , a \in apery ( S , P.m ) \land d \in apery ( S , P.m ) \land 0 < a \land 0 < d \land b = a + d \land a \le P.last + P.m \land d \le P.last + P.m$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/Marashdeh/Reduction.decomposableLift_summands` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Throughout, P contains the multiplicity and Frobenius data of S. Embedding carriers use the elements of their indicated finite sets.

**Theorem 1.22 (mem availablePrimitives).**

$$\forall ( S : AddSubmonoid ( \mathbb{N} ) ) ( P : Parameters ( S ) ) , \forall ( p : \mathbb{N} ) , p \in P.availablePrimitives \iff IsPrimitive ( S , p ) \land p \neq P.m \land \neg ( p \in P.terminalLifts )$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/Marashdeh/Reduction.mem_availablePrimitives` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Throughout, P contains the multiplicity and Frobenius data of S. Embedding carriers use the elements of their indicated finite sets.

**Theorem 1.23 (conjecture49 of decomposableCharge).**

$$\forall ( S : AddSubmonoid ( \mathbb{N} ) ) ( P : Parameters ( S ) ) , Nonempty ( Embedding ( P.decomposableLifts , Sum ( P.availablePrimitives , P.dPrime ) ) ) \Rightarrow P.type \le P.edim - 1 + P.sigma$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/Marashdeh/Reduction.conjecture49_of_decomposableCharge` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Throughout, P contains the multiplicity and Frobenius data of S. Embedding carriers use the elements of their indicated finite sets.

## References

- Truth anchor: `D5/S3/Arith/NumericalSemigroups/Marashdeh/Reduction.apery_le`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/Marashdeh/Reduction.apery_summands`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/Marashdeh/Reduction.card_primitiveTargets`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/Marashdeh/Reduction.conjecture49_iff_runLength`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/Marashdeh/Reduction.conjecture49_of_decomposableCharge`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/Marashdeh/Reduction.decomposableLift_summands`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/Marashdeh/Reduction.isPF_of_gap_of_conductor_le_add_m`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/Marashdeh/Reduction.last_lt_F`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/Marashdeh/Reduction.le_last`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/Marashdeh/Reduction.m_le`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/Marashdeh/Reduction.m_mem`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/Marashdeh/Reduction.m_pos`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/Marashdeh/Reduction.mem_availablePrimitives`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/Marashdeh/Reduction.mem_dPrime`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/Marashdeh/Reduction.mem_dPrime_of_secondLayer`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/Marashdeh/Reduction.mem_decomposableLifts`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/Marashdeh/Reduction.mem_of_F_lt`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/Marashdeh/Reduction.mem_of_conductor_le`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/Marashdeh/Reduction.mem_pf`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/Marashdeh/Reduction.mem_primitiveTargets`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/Marashdeh/Reduction.mem_primitives`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/Marashdeh/Reduction.mem_terminalLifts`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/Marashdeh/Reduction.terminalLift_isAperyMax`
- Dependency: [D5/S3/Arith/NumericalSemigroups/ArslanInceNiceGluing](../ArslanInceNiceGluing.md)
- Dependency: [D5/S3/Arith/NumericalSemigroups/GarciaSanchezONeillEvenMultiplicityDescent](../GarciaSanchezONeillEvenMultiplicityDescent.md)
