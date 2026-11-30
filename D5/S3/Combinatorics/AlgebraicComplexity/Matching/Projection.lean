/- GID: D5/S3/Combinatorics/AlgebraicComplexity/Matching/Projection
   generality: G
   mirror-B: D5/B/S3/Combinatorics/AlgebraicComplexity/Matching/Projection
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A size-preserving diagonal projection from tripartite matchings to the permanent. -/

import D5.S3.Combinatorics.AlgebraicComplexity.Matching.Permanent

set_option autoImplicit false

open MvPolynomial
namespace OmegaMatching

universe u

/-- A projection sends each old variable to a new variable or a scalar. -/
noncomputable def leaf {R : Type u} [CommSemiring R] {W : Type} : W ⊕ R → MvPolynomial W R := Sum.elim X C

theorem computes_project {R : Type u} [CommSemiring R] {V W : Type}
    (rho : V → W ⊕ R) {p : MvPolynomial V R} {s : ℕ} (hp : Statement.Computes p s) :
    Statement.Computes (bind₁ (leaf ∘ rho) p) s := by
  obtain ⟨l, hl, k, hk, rfl⟩ := hp
  refine ⟨fun j => bind₁ (leaf ∘ rho) (l j), fun j hj => ?_, k, hk, rfl⟩
  rcases hl j hj with ⟨i, h⟩ | ⟨c, h⟩ | ⟨a, ha, b, hb, h⟩ | ⟨a, ha, b, hb, h⟩
  · cases he : rho i with
    | inl w => exact Or.inl ⟨w, by simp [h, Function.comp_apply, he, leaf]⟩
    | inr c => exact Or.inr (Or.inl ⟨c, by simp [h, Function.comp_apply, he, leaf]⟩)
  · exact Or.inr (Or.inl ⟨c, by simp [h]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨a,ha,b,hb,by simp only [h,map_add]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨a,ha,b,hb,by simp only [h,map_mul]⟩))

noncomputable def matching (m : ℕ) : MvPolynomial (Fin m × Fin m × Fin m) ℚ :=
  ∑ a : Equiv.Perm (Fin m), ∑ b : Equiv.Perm (Fin m), ∏ i, X (i, a i, b i)

def diagonal (m : ℕ) (t : Fin m × Fin m × Fin m) : (Fin m × Fin m) ⊕ ℚ :=
  if t.2.2 = t.1 then .inl (t.2.1,t.1) else .inr 0

theorem project_matching (m : ℕ) :
    bind₁ (leaf ∘ diagonal m) (matching m) = Statement.perm ℚ m := by
  classical
  unfold matching Statement.perm
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum, Finset.sum_eq_single (Equiv.refl (Fin m))]
  · simp [map_prod, Function.comp_apply, diagonal, leaf]
  · intro b _ hne
    have hex : ∃ i, b i ≠ i := by
      by_contra! h
      exact hne (Equiv.ext h)
    obtain ⟨i,hi⟩ := hex
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Function.comp_apply, diagonal, leaf,hi])
  · simp

theorem matching_lower_bound : ∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s : ℕ,
    Statement.Computes (matching m) s → Statement.Beyond c m s := by
  obtain ⟨c, hc, m₀, h⟩ := rationalPermanent
  refine ⟨c,hc,m₀, fun m hm s hs => h m hm s ?_⟩
  simpa only [project_matching] using computes_project (diagonal m) hs

end OmegaMatching
