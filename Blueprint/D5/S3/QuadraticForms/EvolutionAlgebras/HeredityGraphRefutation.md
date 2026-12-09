# Hereditary evolution algebras and presented graphs

## Abstract

A single presented associated digraph does not detect heredity.

**Definition 1.1 (claim).**

$$\operatorname{claim} = \forall (k : \operatorname{Type}), ([\operatorname{Field}\left(k\right)] [\operatorname{CharZero}\left(k\right)] \forall (V : \operatorname{Type}), (\forall (W : \operatorname{Type}), (\forall (\iota : \operatorname{Type}), ([\operatorname{AddCommGroup}\left(V\right)] [\operatorname{Module}\left(k, V\right)] [\operatorname{AddCommGroup}\left(W\right)] [\operatorname{Module}\left(k, W\right)] [\operatorname{Finite}\left(\iota\right)] \forall (\mu : \operatorname{LinearMap}\left(\operatorname{RingHom}.\operatorname{id}\left(k\right), V, \operatorname{LinearMap}\left(\operatorname{RingHom}.\operatorname{id}\left(k\right), V, V\right)\right)), (\forall (\nu : \operatorname{LinearMap}\left(\operatorname{RingHom}.\operatorname{id}\left(k\right), W, \operatorname{LinearMap}\left(\operatorname{RingHom}.\operatorname{id}\left(k\right), W, W\right)\right)), (\forall (b : \operatorname{Module}.\operatorname{Basis}\left(\iota, k, V\right)), (\forall (c : \operatorname{Module}.\operatorname{Basis}\left(\iota, k, W\right)), ((\operatorname{DerivationAnnihilatorObstruction}.\operatorname{IsEvolutionAlgebra}\left(\mu\right)) \Rightarrow ((\operatorname{DerivationAnnihilatorObstruction}.\operatorname{IsEvolutionAlgebra}\left(\nu\right)) \Rightarrow ((\forall (i : \iota), (\forall (j : \iota), ((i \ne j) \Rightarrow (\mu\left(b\left(i\right), b\left(j\right)\right) = 0)))) \Rightarrow ((\forall (i : \iota), (\forall (j : \iota), ((i \ne j) \Rightarrow (\nu\left(c\left(i\right), c\left(j\right)\right) = 0)))) \Rightarrow ((\operatorname{DegenerateGraphBalanceRefutation}.\operatorname{associatedGraph}\left(\mu, b\right) = \operatorname{DegenerateGraphBalanceRefutation}.\operatorname{associatedGraph}\left(\nu, c\right)) \Rightarrow ((\operatorname{DirectSumHeredityRefutation}.\operatorname{Hereditary}\left(\mu\right)) \Leftrightarrow (\operatorname{DirectSumHeredityRefutation}.\operatorname{Hereditary}\left(\nu\right)))))))))))))))$$

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/HeredityGraphRefutation.claim` (`✓ std3`).

*Citation.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

Question 12 in section 2.2.2, p. 22 asks “Is this property detected by the graphs?” The formula selects detection from one associated support digraph of a presented natural basis. It compares two evolution algebras over the same characteristic-zero field, with natural bases indexed by the same finite type. Equal directed support is asserted to give equivalent heredity status. Heredity requires an intrinsic natural basis for every multiplication-closed subspace with its inherited product.

**Theorem 1.2 (result).**

$$\neg (\forall (k : \operatorname{Type}), ([\operatorname{Field}\left(k\right)] [\operatorname{CharZero}\left(k\right)] \forall (V : \operatorname{Type}), (\forall (W : \operatorname{Type}), (\forall (\iota : \operatorname{Type}), ([\operatorname{AddCommGroup}\left(V\right)] [\operatorname{Module}\left(k, V\right)] [\operatorname{AddCommGroup}\left(W\right)] [\operatorname{Module}\left(k, W\right)] [\operatorname{Finite}\left(\iota\right)] \forall (\mu : \operatorname{LinearMap}\left(\operatorname{RingHom}.\operatorname{id}\left(k\right), V, \operatorname{LinearMap}\left(\operatorname{RingHom}.\operatorname{id}\left(k\right), V, V\right)\right)), (\forall (\nu : \operatorname{LinearMap}\left(\operatorname{RingHom}.\operatorname{id}\left(k\right), W, \operatorname{LinearMap}\left(\operatorname{RingHom}.\operatorname{id}\left(k\right), W, W\right)\right)), (\forall (b : \operatorname{Module}.\operatorname{Basis}\left(\iota, k, V\right)), (\forall (c : \operatorname{Module}.\operatorname{Basis}\left(\iota, k, W\right)), ((\operatorname{DerivationAnnihilatorObstruction}.\operatorname{IsEvolutionAlgebra}\left(\mu\right)) \Rightarrow ((\operatorname{DerivationAnnihilatorObstruction}.\operatorname{IsEvolutionAlgebra}\left(\nu\right)) \Rightarrow ((\forall (i : \iota), (\forall (j : \iota), ((i \ne j) \Rightarrow (\mu\left(b\left(i\right), b\left(j\right)\right) = 0)))) \Rightarrow ((\forall (i : \iota), (\forall (j : \iota), ((i \ne j) \Rightarrow (\nu\left(c\left(i\right), c\left(j\right)\right) = 0)))) \Rightarrow ((\operatorname{DegenerateGraphBalanceRefutation}.\operatorname{associatedGraph}\left(\mu, b\right) = \operatorname{DegenerateGraphBalanceRefutation}.\operatorname{associatedGraph}\left(\nu, c\right)) \Rightarrow ((\operatorname{DirectSumHeredityRefutation}.\operatorname{Hereditary}\left(\mu\right)) \Leftrightarrow (\operatorname{DirectSumHeredityRefutation}.\operatorname{Hereditary}\left(\nu\right))))))))))))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/HeredityGraphRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/kmv-q12-heredity-graph-detection` (refuted) by `D5/S3/QuadraticForms/EvolutionAlgebras/HeredityGraphRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"kmv-q12-heredity-graph-detection","declaration_gid":"D5/S3/QuadraticForms/EvolutionAlgebras/HeredityGraphRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

Over ℚ, take the three-dimensional dot-product algebra A with output along (1, 1, 1) and algebra B with square-coordinate columns (−3, 1, 2), (4, −1, −3), (8, −3, −5). Both standard coordinate bases are natural and give the same complete digraph, including loops. A is hereditary because the restricted symmetric form on each closed subspace admits an orthogonal basis. In B the closed plane x₀+x₁+x₂=0 has basis (−3, 2, 1), (2, −1, −1) and product (s,t)(u,v)=(su,sv+tu) in those coordinates. The mixed-product equations for a natural basis would force its scalar and nilpotent coordinate functionals to be proportional, contradicting their values on the second displayed vector. The counterexample therefore refutes detection from one presented support digraph. Detection from the entire collection of associated graphs over all natural bases is a separate question.

## References

- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/HeredityGraphRefutation.claim`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/HeredityGraphRefutation.result`
- Dependency: [D5/S3/QuadraticForms/EvolutionAlgebras/DegenerateGraphBalanceRefutation](DegenerateGraphBalanceRefutation.md)
- Dependency: [D5/S3/QuadraticForms/EvolutionAlgebras/DirectSumHeredityRefutation](DirectSumHeredityRefutation.md)
