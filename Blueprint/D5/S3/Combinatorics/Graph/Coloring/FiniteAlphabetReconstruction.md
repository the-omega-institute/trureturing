# Finite-alphabet reconstruction

## Abstract

Reconstruction from proportional coloring polynomials.

**Theorem 1.1 (Reconstruction from proportional coloring polynomials).**

$$\forall T \in Type,\; \forall S \in Type,\; \forall E \in \operatorname{ColorSystem}\left(T\right),\; \forall F \in \operatorname{ColorSystem}\left(S\right),\; \forall Iso \in T \to S \to Prop,\; \operatorname{HasLeastColorRecurrence}\left(E\right) \Rightarrow \left(\operatorname{HasLeastColorRecurrence}\left(F\right) \Rightarrow \left(\left(\forall x \in T,\; \forall y \in S,\; \operatorname{MultisetRel}\left(Iso, \operatorname{children}\left(E, x\right), \operatorname{children}\left(F, y\right)\right) \Rightarrow \operatorname{Iso}\left(x, y\right)\right) \Rightarrow \left(\forall n \in \mathbb{N},\; \forall t \in T,\; \forall s \in S,\; \operatorname{size}\left(E, t\right) \le n \Rightarrow \left(\operatorname{size}\left(F, s\right) \le n \Rightarrow \left(\operatorname{Proportional}\left(\operatorname{P}\left(E, t\right), \operatorname{P}\left(F, s\right), \operatorname{alphabetBound}\left(n\right)\right) \Rightarrow \operatorname{Iso}\left(t, s\right)\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/FiniteAlphabetReconstruction.reconstruct` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Splitting off two least colors expresses the child product as a product of linear factors. Their constant terms are nonzero at the palettes supplied by the size bounds. Matching the normalized slopes in the fraction field preserves multiplicity. Prefix evaluation and cancellation give proportionality at the smaller palette, where induction applies.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/FiniteAlphabetReconstruction.reconstruct`
