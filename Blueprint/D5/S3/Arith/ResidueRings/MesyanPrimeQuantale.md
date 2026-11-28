# Prime-characteristic reconstruction in Mesyan's Question 33

## Abstract

The additive-submonoid quantale determines a unital prime-characteristic ring up to the prime-field exception.

**Theorem 1.1 (Classification of prime-characteristic additive-submonoid quantales).**

$$\forall (p q: \mathbb{N}) [Fact(Nat.Prime(p))] [Fact(Nat.Prime(q))] (R: Type u) (S: Type v) [Ring(R)] [Ring(S)] [CharP(R, p)] [CharP(S, q)], (\exists (f: OrderIso(AddSubmonoid(R), AddSubmonoid(S))), \forall (A B: AddSubmonoid(R)), f(A \cdot B) = f(A) \cdot f(B)) \Leftrightarrow (Nonempty(RingEquiv(R, S)) \lor (Nonempty(RingEquiv(ZMod(p), R)) \land Nonempty(RingEquiv(ZMod(q), S))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/ResidueRings/MesyanPrimeQuantale.classify_prime` (`✓ std3`). ∎

*Resolves.* `Problems/mesyan-2026-question-33-prime-characteristic-reconstruction` (proved) by `D5/S3/Arith/ResidueRings/MesyanPrimeQuantale.classify_prime`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"mesyan-2026-question-33-prime-characteristic-reconstruction","declaration_gid":"D5/S3/Arith/ResidueRings/MesyanPrimeQuantale.classify_prime","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Zachary Mesyan (2026). *Quantales Arising From Rings*. DOI: [10.48550/arXiv.2611.31109](https://doi.org/10.48550/arXiv.2611.31109). URL: <https://arxiv.org/abs/2611.31109v1>.

*Commentary.*

Let R and S be associative unital rings of prime characteristics p and q, respectively. The carrier universe levels u and v are independent. The rings may be noncommutative and have infinite dimension over their prime fields. AddSubmonoid denotes the lattice of all additive submonoids, ordered by inclusion. Its product is the least additive submonoid containing the ordered pairwise products. This is the positive finite sum product of Definition 4, since zero is a product of two zeros. An order isomorphism preserves arbitrary joins, so multiplication preservation makes it a quantale isomorphism. `D5/L/ArithUnits/mesyan2026quantales`.

An additive submonoid is a subspace over the prime field. The join of two distinct atoms has p + 1 atoms below it, so the order determines p as soon as there are two atoms. Dimension one gives a prime field, and all prime fields have the same two-element quantale. At a common prime the prime-field case also gives a ring isomorphism. At distinct primes it is the only possible collision.

In dimension two, a basis consisting of the unit and a nonscalar element reduces the ring to a finite field of order p², a product of two copies of the prime field, or the dual numbers. The field has no zero product of atoms. The split product has a zero product of distinct atoms, and every atom has nonzero square. The dual numbers have a square-zero atom.

In rank at least three, choose a complement to the unit line and transport it through the submodule order isomorphism. Projective points outside the complement give affine coordinates. The intersection of a line through two chart points with the complement determines their difference direction. Parallelograms give additivity for independent directions, and an auxiliary independent direction extends it to dependent pairs. Additivity implies prime-field linearity. The resulting lift acts on all singleton spans, including the zero span.

Normalize the lift to fix the unit. For each nonzero left multiplier, the transported linear maps have the same image span on every input. Evaluating at the unit fixes the proportionality factor and gives multiplicativity in the original order. The resulting ring isomorphism realizes the given lattice map in rank at least three. The dimension-two conclusion requires only existence of a ring isomorphism. Conversely a ring isomorphism transports all submonoids and their products. The second clause of Question 33 concerns arbitrary unital rings.

## References

- Truth anchor: `D5/S3/Arith/ResidueRings/MesyanPrimeQuantale.classify_prime`
- Dependency: [D5/S3/Arith/ResidueRings/MesyanPrimeQuantaleReconstruction](MesyanPrimeQuantaleReconstruction.md)
