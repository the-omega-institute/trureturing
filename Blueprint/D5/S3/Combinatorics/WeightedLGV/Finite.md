# Signed Weighted LGV: Finite

## Abstract

Finite path-family data, signed weights and disjointness support the concrete path and collision construction. The terminal determinant algebra is owned by the Determinant module.

**Theorem 1.1 (sum eq zero of sign reversing involution).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Finite.sum_eq_zero_of_sign_reversing_involution`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Finite.sum_eq_zero_of_sign_reversing_involution` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

Abstract sign-reversing cancellation lemma. This is the algebraic heart of the first-intersection involution: if the bad objects are paired by a fixed-point-free involution and paired weights add to zero, then their total contribution is zero.

All universe levels are arbitrary. Names are interpreted in LGV. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem sum_eq_zero_of_sign_reversing_involution {Bad A : Type*} [Fintype Bad] [AddCommMonoid A] (weight : Bad → A) (swap : Bad → Bad) (hcancel : ∀ b : Bad, weight b + weight (swap b) = 0) (hfixed : ∀ b : Bad, weight b ≠ 0 → swap b ≠ b) (hinvol : ∀ b : Bad, swap (swap b) = b) : (∑ b : Bad, weight b) = 0.

**Definition 1.2 (FinitePathNetwork).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Finite.FinitePathNetwork`

*Formalization.* `D5/S3/Combinatorics/WeightedLGV/Finite.FinitePathNetwork` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

A finite weighted path network between a common finite source/sink index type. Path s t is the finite type of directed paths from source s to sink t. The path matrix has (s,t) entry equal to the sum of weights of all such paths, following the conventional source-row, sink-column orientation.

All universe levels are arbitrary. Names are interpreted in LGV. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The structure and its fields are: structure FinitePathNetwork (R : Type u) (ι : Type v) where Path : ι → ι → Type w instFintypePath : ∀ s t : ι, Fintype (Path s t) weight : ∀ {s t : ι}, Path s t → R.

**Definition 1.3 (PathFamily).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Finite.PathFamily`

*Formalization.* `D5/S3/Combinatorics/WeightedLGV/Finite.PathFamily` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

A path family realizing the sink permutation σ.

All universe levels are arbitrary. Names are interpreted in LGV.FinitePathNetwork. Section notation: variable {R : Type u} {ι : Type v}; variable [Fintype ι] [DecidableEq ι]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The declaration has signature: abbrev PathFamily (N : FinitePathNetwork R ι) (σ : Equiv.Perm ι).

**Definition 1.4 (instFintypePathFamily).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Finite.instFintypePathFamily`

*Formalization.* `D5/S3/Combinatorics/WeightedLGV/Finite.instFintypePathFamily` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

The indicated finite types give the displayed enumeration or decidability instance.

All universe levels are arbitrary. Names are interpreted in LGV.FinitePathNetwork. Section notation: variable {R : Type u} {ι : Type v}; variable [Fintype ι] [DecidableEq ι]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The declaration has signature: instance instFintypePathFamily (N : FinitePathNetwork R ι) (σ : Equiv.Perm ι) : Fintype (N.PathFamily σ).

**Definition 1.5 (SignedPathFamily).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Finite.SignedPathFamily`

*Formalization.* `D5/S3/Combinatorics/WeightedLGV/Finite.SignedPathFamily` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

A path family together with the permutation it realizes.

All universe levels are arbitrary. Names are interpreted in LGV.FinitePathNetwork. Section notation: variable {R : Type u} {ι : Type v}; variable [Fintype ι] [DecidableEq ι]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The declaration has signature: abbrev SignedPathFamily (N : FinitePathNetwork R ι).

**Definition 1.6 (instFintypeSignedPathFamily).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Finite.instFintypeSignedPathFamily`

*Formalization.* `D5/S3/Combinatorics/WeightedLGV/Finite.instFintypeSignedPathFamily` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

The indicated finite types give the displayed enumeration or decidability instance.

All universe levels are arbitrary. Names are interpreted in LGV.FinitePathNetwork. Section notation: variable {R : Type u} {ι : Type v}; variable [Fintype ι] [DecidableEq ι]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The declaration has signature: instance instFintypeSignedPathFamily (N : FinitePathNetwork R ι) : Fintype N.SignedPathFamily.

**Definition 1.7 (matrix).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Finite.matrix`

*Formalization.* `D5/S3/Combinatorics/WeightedLGV/Finite.matrix` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

The path matrix of a finite weighted path network.

All universe levels are arbitrary. Names are interpreted in LGV.FinitePathNetwork. Section notation: variable {R : Type u} {ι : Type v}; variable [Fintype ι] [DecidableEq ι]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The declaration has signature: def matrix [AddCommMonoid R] (N : FinitePathNetwork R ι) : Matrix ι ι R.

**Definition 1.8 (familyWeight).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Finite.familyWeight`

*Formalization.* `D5/S3/Combinatorics/WeightedLGV/Finite.familyWeight` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

Multiplicative weight of a path family.

All universe levels are arbitrary. Names are interpreted in LGV.FinitePathNetwork. Section notation: variable {R : Type u} {ι : Type v}; variable [Fintype ι] [DecidableEq ι]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The declaration has signature: def familyWeight [CommMonoid R] (N : FinitePathNetwork R ι) {σ : Equiv.Perm ι} (family : N.PathFamily σ) : R.

**Definition 1.9 (signedFamilyWeight).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Finite.signedFamilyWeight`

*Formalization.* `D5/S3/Combinatorics/WeightedLGV/Finite.signedFamilyWeight` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

Signed multiplicative weight of a path family carrying its permutation.

All universe levels are arbitrary. Names are interpreted in LGV.FinitePathNetwork. Section notation: variable {R : Type u} {ι : Type v}; variable [Fintype ι] [DecidableEq ι]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The declaration has signature: def signedFamilyWeight [CommRing R] (N : FinitePathNetwork R ι) (family : N.SignedPathFamily) : R.

**Theorem 1.10 (signedFamilyWeight eq neg of sign eq neg).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Finite.signedFamilyWeight_eq_neg_of_sign_eq_neg`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Finite.signedFamilyWeight_eq_neg_of_sign_eq_neg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

If a transformation preserves the unsigned family product and negates the permutation sign, then it negates the signed LGV family weight.

All universe levels are arbitrary. Names are interpreted in LGV.FinitePathNetwork. Section notation: variable {R : Type u} {ι : Type v}; variable [Fintype ι] [DecidableEq ι]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem signedFamilyWeight_eq_neg_of_sign_eq_neg [CommRing R] (N : FinitePathNetwork R ι) {family swapped : N.SignedPathFamily} (hsign : Equiv.Perm.sign swapped.1 = -Equiv.Perm.sign family.1) (hweight : N.familyWeight swapped.2 = N.familyWeight family.2) : N.signedFamilyWeight swapped = -N.signedFamilyWeight family.

**Theorem 1.11 (signedFamilyWeight eq neg of right swap).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Finite.signedFamilyWeight_eq_neg_of_right_swap`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Finite.signedFamilyWeight_eq_neg_of_right_swap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

Signed-weight negation when the swapped family has permutation obtained by a right transposition and the unsigned product is unchanged. This is the form used by the usual first-intersection tail swap: the sources are fixed and the two realized sinks are exchanged.

All universe levels are arbitrary. Names are interpreted in LGV.FinitePathNetwork. Section notation: variable {R : Type u} {ι : Type v}; variable [Fintype ι] [DecidableEq ι]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem signedFamilyWeight_eq_neg_of_right_swap [CommRing R] (N : FinitePathNetwork R ι) {family swapped : N.SignedPathFamily} {i j : ι} (hij : i ≠ j) (hperm : swapped.1 = family.1 * Equiv.swap i j) (hweight : N.familyWeight swapped.2 = N.familyWeight family.2) : N.signedFamilyWeight swapped = -N.signedFamilyWeight family.

**Theorem 1.12 (signedFamilyWeight add eq zero of swap eq neg).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Finite.signedFamilyWeight_add_eq_zero_of_swap_eq_neg`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Finite.signedFamilyWeight_add_eq_zero_of_swap_eq_neg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

Convenience form of the sign-reversing cancellation obligation. Concrete first-intersection tail-swap proofs usually show that the swapped signed family weight is the negative of the original one. This lemma turns that statement into the w + w' = 0 field expected by the bundled LGV cancellation certificate.

All universe levels are arbitrary. Names are interpreted in LGV.FinitePathNetwork. Section notation: variable {R : Type u} {ι : Type v}; variable [Fintype ι] [DecidableEq ι]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem signedFamilyWeight_add_eq_zero_of_swap_eq_neg [CommRing R] (N : FinitePathNetwork R ι) {family swapped : N.SignedPathFamily} (hweight : N.signedFamilyWeight swapped = -N.signedFamilyWeight family) : N.signedFamilyWeight family + N.signedFamilyWeight swapped = 0.

**Definition 1.13 (PairwiseDisjoint).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Finite.PairwiseDisjoint`

*Formalization.* `D5/S3/Combinatorics/WeightedLGV/Finite.PairwiseDisjoint` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

Pairwise disjointness for a path family realizing a fixed permutation.

All universe levels are arbitrary. Names are interpreted in LGV.FinitePathNetwork. Section notation: variable {R : Type u} {ι : Type v}; variable [Fintype ι] [DecidableEq ι]; variable {n : ℕ}. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The declaration has signature: def PairwiseDisjoint (N : FinitePathNetwork R (Fin n)) (Disjoint : ∀ {s₁ t₁ s₂ t₂ : Fin n}, N.Path s₁ t₁ → N.Path s₂ t₂ → Prop) {σ : Equiv.Perm (Fin n)} (family : N.PathFamily σ) : Prop.

**Definition 1.14 (SignedPairwiseDisjoint).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Finite.SignedPairwiseDisjoint`

*Formalization.* `D5/S3/Combinatorics/WeightedLGV/Finite.SignedPairwiseDisjoint` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

Pairwise disjointness for a signed path family.

All universe levels are arbitrary. Names are interpreted in LGV.FinitePathNetwork. Section notation: variable {R : Type u} {ι : Type v}; variable [Fintype ι] [DecidableEq ι]; variable {n : ℕ}. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The declaration has signature: def SignedPairwiseDisjoint (N : FinitePathNetwork R (Fin n)) (Disjoint : ∀ {s₁ t₁ s₂ t₂ : Fin n}, N.Path s₁ t₁ → N.Path s₂ t₂ → Prop) (family : N.SignedPathFamily) : Prop.

## References

- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Finite.FinitePathNetwork`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Finite.PairwiseDisjoint`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Finite.PathFamily`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Finite.SignedPairwiseDisjoint`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Finite.SignedPathFamily`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Finite.familyWeight`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Finite.instFintypePathFamily`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Finite.instFintypeSignedPathFamily`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Finite.matrix`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Finite.signedFamilyWeight`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Finite.signedFamilyWeight_add_eq_zero_of_swap_eq_neg`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Finite.signedFamilyWeight_eq_neg_of_right_swap`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Finite.signedFamilyWeight_eq_neg_of_sign_eq_neg`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Finite.sum_eq_zero_of_sign_reversing_involution`
