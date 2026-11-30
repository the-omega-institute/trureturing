/- GID: D5/S3/Combinatorics/AlgebraicComplexity/Matching/Covers
   generality: G
   mirror-B: D5/B/S3/Combinatorics/AlgebraicComplexity/Matching/Covers
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: An equivalence between exact covers and pairs of permutations. -/

import D5.S3.Combinatorics.AlgebraicComplexity.Matching.Projection

set_option autoImplicit false

open MvPolynomial
namespace OmegaMatching

/-- Row i records the second and third entries of its chosen triple. -/
def Covers (m : ℕ) (f : Fin m → Fin m × Fin m) : Prop :=
  (∀ j, ∃! i, (f i).1 = j) ∧ (∀ j, ∃! i, (f i).2 = j)

private theorem bijective_of_unique {A B : Type} {g : A → B}
    (h : ∀ j, ∃! i, g i = j) : Function.Bijective g := by
  exact ⟨fun i k hik => (h (g k)).unique hik rfl, fun j => (h j).exists⟩

noncomputable def coverEquiv (m : ℕ) : {f // Covers m f} ≃ Equiv.Perm (Fin m) × Equiv.Perm (Fin m) where
  toFun f := (Equiv.ofBijective _ (bijective_of_unique f.2.1),
              Equiv.ofBijective _ (bijective_of_unique f.2.2))
  invFun p := ⟨fun i => (p.1 i,p.2 i), by
    constructor
    · intro j
      exact ⟨p.1.symm j, p.1.apply_symm_apply j, fun i hi => p.1.injective (hi.trans (p.1.apply_symm_apply j).symm)⟩
    · intro j
      exact ⟨p.2.symm j, p.2.apply_symm_apply j, fun i hi => p.2.injective (hi.trans (p.2.apply_symm_apply j).symm)⟩⟩
  left_inv f := by ext i <;> rfl
  right_inv p := by apply Prod.ext <;> apply Equiv.ext <;> intro i <;> rfl

noncomputable def coverPoly (m : ℕ) : MvPolynomial (Fin m × Fin m × Fin m) ℚ := by
  classical
  exact ∑ f : {f // Covers m f}, ∏ i, X (i,(f.val i).1,(f.val i).2)

theorem cover_eq_matching (m : ℕ) : coverPoly m = matching m := by
  classical
  unfold coverPoly matching
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (coverEquiv m) _ _ (fun f => rfl)

theorem cover_lower_bound : ∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s : ℕ,
    Statement.Computes (coverPoly m) s → Statement.Beyond c m s := by
  simpa only [cover_eq_matching] using matching_lower_bound

end OmegaMatching
