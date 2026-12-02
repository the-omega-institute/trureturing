# RaisingOperatorLaurent

## Abstract

Additive evaluation of Laurent monomials packages root selections. An inserted rectangular block factors after summing the signed cross-root choices.

Additive evaluation of Laurent monomials packages root selections. An inserted rectangular block factors after summing the signed cross-root choices.

**Definition 1.1 (exteriorEval).**

Lean statement: `D5/S3/Combinatorics/Partitions/RaisingOperatorLaurent.exteriorEval`

*Formalization.* `D5/S3/Combinatorics/Partitions/RaisingOperatorLaurent.exteriorEval` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

noncomputable def exteriorEval (g : G → R) : AddMonoidAlgebra R G →+ R

**Definition 1.2 (exponentMonomial).**

Lean statement: `D5/S3/Combinatorics/Partitions/RaisingOperatorLaurent.exponentMonomial`

*Formalization.* `D5/S3/Combinatorics/Partitions/RaisingOperatorLaurent.exponentMonomial` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

noncomputable def exponentMonomial (e : G) : AddMonoidAlgebra R G

**Definition 1.3 (optionalMonomial).**

Lean statement: `D5/S3/Combinatorics/Partitions/RaisingOperatorLaurent.optionalMonomial`

*Formalization.* `D5/S3/Combinatorics/Partitions/RaisingOperatorLaurent.optionalMonomial` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

noncomputable def optionalMonomial (e : Option G) : AddMonoidAlgebra R G

**Theorem 1.4 (sum_rectangle_cross_at).**

Lean statement: `D5/S3/Combinatorics/Partitions/RaisingOperatorLaurent.sum_rectangle_cross_at`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/RaisingOperatorLaurent.sum_rectangle_cross_at` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem sum_rectangle_cross_at {ι : Type*} {n : ℕ} (s : Fin n → Finset ι) (x : ι → G) (y : ℕ → Option G) (h : ∀ a, (s a).card < n - a.val) (f : ℤ → R) (g : G → R) (w : ℤ) : (∑ C ∈ Fintype.piFinset (fun a : Fin n => (s a).powerset ×ˢ (range a.val).powerset), if ∀ a, ∀ j ∈ (C a).2, (y j).isSome then ((-1 : R) ^ ∑ a : Fin n, ((C a).1.card + (C a).2.card)) * g (∑ a : Fin n, ((∑ u ∈ (C a).1, x u) + (∑ j ∈ (C a).2, (y j).getD 0))) * (Matrix.of fun a b : Fin n => f (w + b.val - ((a.val : ℤ) + (C a).1.card - (C a).2.card))).det else 0) = (exteriorEval g (∏ a : Fin n, ∏ u ∈ s a, (1 - exponentMonomial (R := R) (x u) * optionalMonomial (R := R) (y a.val)))) * (Matrix.of fun a b : Fin n => f (w + b.val - a.val)).det

**Definition 1.5 (rootMonomial).**

Lean statement: `D5/S3/Combinatorics/Partitions/RaisingOperatorLaurent.rootMonomial`

*Formalization.* `D5/S3/Combinatorics/Partitions/RaisingOperatorLaurent.rootMonomial` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

noncomputable def rootMonomial {α : Type*} [DecidableEq α] (p : α × α) : AddMonoidAlgebra R (α → ℤ)

**Theorem 1.6 (eval_rootProduct).**

Lean statement: `D5/S3/Combinatorics/Partitions/RaisingOperatorLaurent.eval_rootProduct`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/RaisingOperatorLaurent.eval_rootProduct` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem eval_rootProduct {α : Type*} [DecidableEq α] (g : (α → ℤ) → R) (E : Finset (α × α)) : AddMonoidAlgebra.liftNC (AddMonoidHom.id R) (fun e => g e.toAdd) (∏ p ∈ E, (1 - rootMonomial (R := R) p)) = ∑ U ∈ E.powerset, (-1 : R) ^ U.card * g (fun a => ((U.filter fun p => p.1 = a).card : ℤ) - ((U.filter fun p => p.2 = a).card : ℤ))

**Definition 1.7 (BlockExp).**

Lean statement: `D5/S3/Combinatorics/Partitions/RaisingOperatorLaurent.BlockExp`

*Formalization.* `D5/S3/Combinatorics/Partitions/RaisingOperatorLaurent.BlockExp` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

abbrev BlockExp (n : ℕ)

**Definition 1.8 (Joint).**

Lean statement: `D5/S3/Combinatorics/Partitions/RaisingOperatorLaurent.Joint`

*Formalization.* `D5/S3/Combinatorics/Partitions/RaisingOperatorLaurent.Joint` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

abbrev Joint (R : Type*) [Semiring R] (G : Type*) (n : ℕ)

**Definition 1.9 (blockRootProduct).**

Lean statement: `D5/S3/Combinatorics/Partitions/RaisingOperatorLaurent.blockRootProduct`

*Formalization.* `D5/S3/Combinatorics/Partitions/RaisingOperatorLaurent.blockRootProduct` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

noncomputable def blockRootProduct (R : Type*) [CommRing R] (G : Type*) [AddCommMonoid G] (n : ℕ) : Joint R G n

**Definition 1.10 (jointEval).**

Lean statement: `D5/S3/Combinatorics/Partitions/RaisingOperatorLaurent.jointEval`

*Formalization.* `D5/S3/Combinatorics/Partitions/RaisingOperatorLaurent.jointEval` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

def jointEval {n : ℕ} (g : G → R) (f : ℤ → R) (w : ℤ) (e : G × BlockExp n) : R

**Definition 1.11 (jointCrossProduct).**

Lean statement: `D5/S3/Combinatorics/Partitions/RaisingOperatorLaurent.jointCrossProduct`

*Formalization.* `D5/S3/Combinatorics/Partitions/RaisingOperatorLaurent.jointCrossProduct` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

noncomputable def jointCrossProduct {ι : Type*} {n : ℕ} (s : Fin n → Finset ι) (x : ι → G) (y : ℕ → Option G) : Joint R G n

**Theorem 1.12 (eval_jointRectangle).**

Lean statement: `D5/S3/Combinatorics/Partitions/RaisingOperatorLaurent.eval_jointRectangle`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/RaisingOperatorLaurent.eval_jointRectangle` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem eval_jointRectangle {ι : Type*} {n : ℕ} (s : Fin n → Finset ι) (x : ι → G) (y : ℕ → Option G) (h : ∀ a, (s a).card < n - a.val) (g : G → R) (f : ℤ → R) (w : ℤ) : exteriorEval (jointEval g f w) (jointCrossProduct s x y * blockRootProduct R G n) = exteriorEval g (∏ a : Fin n, ∏ u ∈ s a, (1 - exponentMonomial (R := R) (x u) * optionalMonomial (R := R) (y a.val))) * (Matrix.of fun a b : Fin n => f (w + b.val - a.val)).det

**Definition 1.13 (exteriorInsert).**

Lean statement: `D5/S3/Combinatorics/Partitions/RaisingOperatorLaurent.exteriorInsert`

*Formalization.* `D5/S3/Combinatorics/Partitions/RaisingOperatorLaurent.exteriorInsert` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

def exteriorInsert (G : Type*) [AddCommMonoid G] (n : ℕ) : G →+ G × BlockExp n

**Theorem 1.14 (eval_exterior_mul_jointRectangle).**

Lean statement: `D5/S3/Combinatorics/Partitions/RaisingOperatorLaurent.eval_exterior_mul_jointRectangle`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/RaisingOperatorLaurent.eval_exterior_mul_jointRectangle` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem eval_exterior_mul_jointRectangle {ι : Type*} {n : ℕ} (s : Fin n → Finset ι) (x : ι → G) (y : ℕ → Option G) (h : ∀ a, (s a).card < n - a.val) (g : G → R) (f : ℤ → R) (w : ℤ) (p : AddMonoidAlgebra R G) : exteriorEval (jointEval g f w) (AddMonoidAlgebra.mapDomainRingHom R (exteriorInsert G n) p * (jointCrossProduct s x y * blockRootProduct R G n)) = exteriorEval g (p * ∏ a : Fin n, ∏ u ∈ s a, (1 - exponentMonomial (R := R) (x u) * optionalMonomial (R := R) (y a.val))) * (Matrix.of fun a b : Fin n => f (w + b.val - a.val)).det

**Theorem 1.15 (exteriorEval_mapDomain).**

Lean statement: `D5/S3/Combinatorics/Partitions/RaisingOperatorLaurent.exteriorEval_mapDomain`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/RaisingOperatorLaurent.exteriorEval_mapDomain` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem exteriorEval_mapDomain {M N : Type*} [AddCommMonoid M] [AddCommMonoid N] (g : N → R) (F : M →+ N) (p : AddMonoidAlgebra R M) : exteriorEval g (AddMonoidAlgebra.mapDomainRingHom R F p) = exteriorEval (g ∘ F) p

**Definition 1.16 (rootFactors).**

Lean statement: `D5/S3/Combinatorics/Partitions/RaisingOperatorLaurent.rootFactors`

*Formalization.* `D5/S3/Combinatorics/Partitions/RaisingOperatorLaurent.rootFactors` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

noncomputable def rootFactors {α : Type*} [Fintype α] {H : Type*} [AddCommGroup H] (edge : α → α → Prop) [DecidableRel edge] (v : α → H) : AddMonoidAlgebra R H

**Theorem 1.17 (eval_reindexed_rootFactors).**

Lean statement: `D5/S3/Combinatorics/Partitions/RaisingOperatorLaurent.eval_reindexed_rootFactors`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/RaisingOperatorLaurent.eval_reindexed_rootFactors` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem eval_reindexed_rootFactors {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] {H : Type*} [AddCommGroup H] (q : β → β → Prop) [DecidableRel q] (d : α ≃ β) (F : (β → ℤ) →+ H) (g : H → R) : exteriorEval g (rootFactors (R := R) (fun a b => q (d a) (d b)) (fun a => F (Pi.single (d a) 1))) = ∑ U ∈ (univ.filter (fun p : β × β => q p.1 p.2)).powerset, (-1 : R) ^ U.card * g (F (fun a => ((U.filter fun p => p.1 = a).card : ℤ) - ((U.filter fun p => p.2 = a).card : ℤ)))

## References

- Truth anchor: `D5/S3/Combinatorics/Partitions/RaisingOperatorLaurent.BlockExp`
- Truth anchor: `D5/S3/Combinatorics/Partitions/RaisingOperatorLaurent.Joint`
- Truth anchor: `D5/S3/Combinatorics/Partitions/RaisingOperatorLaurent.blockRootProduct`
- Truth anchor: `D5/S3/Combinatorics/Partitions/RaisingOperatorLaurent.eval_exterior_mul_jointRectangle`
- Truth anchor: `D5/S3/Combinatorics/Partitions/RaisingOperatorLaurent.eval_jointRectangle`
- Truth anchor: `D5/S3/Combinatorics/Partitions/RaisingOperatorLaurent.eval_reindexed_rootFactors`
- Truth anchor: `D5/S3/Combinatorics/Partitions/RaisingOperatorLaurent.eval_rootProduct`
- Truth anchor: `D5/S3/Combinatorics/Partitions/RaisingOperatorLaurent.exponentMonomial`
- Truth anchor: `D5/S3/Combinatorics/Partitions/RaisingOperatorLaurent.exteriorEval`
- Truth anchor: `D5/S3/Combinatorics/Partitions/RaisingOperatorLaurent.exteriorEval_mapDomain`
- Truth anchor: `D5/S3/Combinatorics/Partitions/RaisingOperatorLaurent.exteriorInsert`
- Truth anchor: `D5/S3/Combinatorics/Partitions/RaisingOperatorLaurent.jointCrossProduct`
- Truth anchor: `D5/S3/Combinatorics/Partitions/RaisingOperatorLaurent.jointEval`
- Truth anchor: `D5/S3/Combinatorics/Partitions/RaisingOperatorLaurent.optionalMonomial`
- Truth anchor: `D5/S3/Combinatorics/Partitions/RaisingOperatorLaurent.rootFactors`
- Truth anchor: `D5/S3/Combinatorics/Partitions/RaisingOperatorLaurent.rootMonomial`
- Truth anchor: `D5/S3/Combinatorics/Partitions/RaisingOperatorLaurent.sum_rectangle_cross_at`
- Dependency: [D5/S3/Combinatorics/Partitions/RaisingOperatorDeterminant](RaisingOperatorDeterminant.md)
