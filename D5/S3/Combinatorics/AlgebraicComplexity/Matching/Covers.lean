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

universe u

/-- Row i records the second and third entries of its chosen triple. -/
def Covers (m : ℕ) (f : Fin m → Fin m × Fin m) : Prop :=
  (∀ j, ∃! i, (f i).1 = j) ∧ (∀ j, ∃! i, (f i).2 = j)

noncomputable def coverEquiv (m : ℕ) : {f // Covers m f} ≃ Equiv.Perm (Fin m) × Equiv.Perm (Fin m) where
  toFun f := (Equiv.ofBijective _ ((Function.bijective_iff_existsUnique _).mpr f.2.1),
              Equiv.ofBijective _ ((Function.bijective_iff_existsUnique _).mpr f.2.2))
  invFun p := ⟨fun i => (p.1 i, p.2 i), ⟨p.1.bijective.existsUnique, p.2.bijective.existsUnique⟩⟩
  left_inv f := by ext i <;> rfl
  right_inv p := by apply Prod.ext <;> apply Equiv.ext <;> intro i <;> rfl

noncomputable def coverPolyOver (R : Type u) [CommSemiring R] (m : ℕ) : MvPolynomial (Fin m × Fin m × Fin m) R := by
  classical
  exact ∑ f : {f // Covers m f}, ∏ i, X (i,(f.val i).1,(f.val i).2)

theorem cover_eq_matching_over (R : Type u) [CommSemiring R] (m : ℕ) : coverPolyOver R m = matchingOver R m := by
  classical
  unfold coverPolyOver matchingOver
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (coverEquiv m) _ _ (fun f => rfl)

/-- Fixed-coefficient circuit bound over all fields of the given characteristic. -/
theorem cover_lower_bound_over (p : ℕ) (hne : p ≠ 2) :
    ∃ m₀ : ℕ, ∀ (F : Type u) [Field F] [CharP F p], ∀ m ≥ m₀, ∀ s : ℕ,
      Statement.Computes (coverPolyOver F m) s → Statement.Beyond (1 / 1600 ^ 2) m s := by
  simpa only [cover_eq_matching_over] using matching_lower_bound_over.{u} p hne

end OmegaMatching
