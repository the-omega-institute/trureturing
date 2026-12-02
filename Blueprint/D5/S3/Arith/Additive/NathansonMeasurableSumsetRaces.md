# Nathanson's Problem 2 on the real line

## Abstract

Compact real sets realize arbitrary differences of Lebesgue measures of iterated sumsets.

**Definition 1.1 (Unions of closed intervals).**

$$\forall (m : \mathbb{N}), \forall (S : \operatorname{Set}\left(\mathbb{R}\right)), \operatorname{IntervalUnion}\left(m, S\right) \Leftrightarrow (\exists (a : \operatorname{Fin}\left(m\right) \to \mathbb{R}), \exists (b : \operatorname{Fin}\left(m\right) \to \mathbb{R}), S = \operatorname{iUnion}\left((\lambda j \mapsto \operatorname{Icc}\left(a\left(j\right), b\left(j\right)\right))\right))$$

*Formalization.* `D5/S3/Arith/Additive/NathansonMeasurableSumsetRaces.IntervalUnion` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

An interval with reversed endpoints is empty. A union indexed by Fin m therefore expresses an upper bound of m closed intervals.

**Theorem 1.2 (Prescribed real measure differences and identical higher sumsets).**

$$\forall (n : \mathbb{N}), \forall (H : \mathbb{N}), (2 \le n) \Rightarrow \left((2 \le H) \Rightarrow \forall (theta : \operatorname{Fin}\left(n - 1\right) \to \left(\operatorname{Fin}\left(H\right) \to \mathbb{R}\right)), \exists (A : \operatorname{Fin}\left(n\right) \to \operatorname{Set}\left(\mathbb{R}\right)), (\forall (i : \operatorname{Fin}\left(n\right)), (\operatorname{IsCompact}\left(A\left(i\right)\right)) \land (\operatorname{IntervalUnion}\left(H + 4, A\left(i\right)\right))) \land ((\forall (i : \operatorname{Fin}\left(n\right)), \forall (h : \mathbb{N}), (\operatorname{MeasurableSet}\left(((h) \cdot A\left(i\right))\right)) \land (\operatorname{volume}\left(((h) \cdot A\left(i\right))\right) \ne \infty)) \land ((\forall (i : \operatorname{Fin}\left(n - 1\right)), \forall (k : \operatorname{Fin}\left(H\right)), \mu ((\operatorname{val}\left(k\right) + 1) \cdot A\left(\langle \operatorname{val}\left(i\right) \rangle\right)) - \mu ((\operatorname{val}\left(k\right) + 1) \cdot A\left(\langle \operatorname{val}\left(i\right) + 1 \rangle\right)) = theta\left(i, k\right)) \land (\forall (i : \operatorname{Fin}\left(n\right)), \forall (j : \operatorname{Fin}\left(n\right)), \forall (h : \mathbb{N}), (H + 1 \le h) \Rightarrow (h) \cdot A\left(i\right) = (h) \cdot A\left(j\right))))\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Additive/NathansonMeasurableSumsetRaces.nathanson_problem_two_real` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Melvyn B. Nathanson (2026). *Sumset size races for measurable sets*. DOI: [10.48550/arXiv.2601.11490](https://doi.org/10.48550/arXiv.2601.11490). URL: <https://arxiv.org/abs/2601.11490v1>.

*Commentary.*

Problem 2 on printed page 3 of arXiv:2601.11490v1 asks for the real-line prescription for n, H ≥ 2. The source's Theorem 5 covers arrays that are a common positive real scale times integers. Here the independently adjustable gap lengths give arbitrary real entries on the actual sumsets. The group-valued Haar-measure alternative is treated in the written dossier. The source's row and order are i.val + 1 and k.val + 1. In the formula the angle brackets form indices in Fin n from the indicated values. The product with an order denotes pointwise Minkowski addition with repetitions. The zero-fold sumset is the singleton {0}. Volume is Lebesgue measure and its real-valued form is used for differences. Each sumset is measurable and has finite volume.

Take δ = 1/(16H²). The negative cumulative row sums give offsets whose adjacent differences are the requested data. Use successive differences of the offsets to perturb one gap length per order, with a common positive dilation large enough to keep each normalized gap between (r − 1)δ and rδ. Adding [0,(h − 1)δ] leaves exactly the gaps with r ≥ h. Their length changes telescope to the offset at order h divided by the dilation.

Place the gapped set Y in [7/6,5/3], and adjoin [0,5/6] and [2,17/6] to form Z. In the sumset of [0,δ] ∪ (4 + Z), group terms by the number chosen from 4 + Z. The zero-copy block and the union of blocks with at least two copies are fixed. At each measured order the one-copy block is disjoint from both fixed parts. Its dependence on the data comes from Y + [0,(h − 1)δ]. The final dilation restores the requested differences. The H gaps leave at most H + 1 intervals in Y, and the other three intervals give the bound H + 4.

At order H + 1 and above every gap closes in the one-copy block. All blocks then agree as sets across the family, and their union agrees even at orders where blocks overlap.

## References

- Truth anchor: `D5/S3/Arith/Additive/NathansonMeasurableSumsetRaces.IntervalUnion`
- Truth anchor: `D5/S3/Arith/Additive/NathansonMeasurableSumsetRaces.nathanson_problem_two_real`
