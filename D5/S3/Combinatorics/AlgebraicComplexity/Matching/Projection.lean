/- GID: D5/S3/Combinatorics/AlgebraicComplexity/Matching/Projection
   generality: G
   mirror-B: D5/B/S3/Combinatorics/AlgebraicComplexity/Matching/Projection
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A size-preserving diagonal projection from tripartite matchings to the permanent. -/

import D5.S3.Combinatorics.AlgebraicComplexity.Solution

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

noncomputable def matchingOver (R : Type u) [CommSemiring R] (m : ℕ) : MvPolynomial (Fin m × Fin m × Fin m) R :=
  ∑ a : Equiv.Perm (Fin m), ∑ b : Equiv.Perm (Fin m), ∏ i, X (i, a i, b i)

def diagonalOver (R : Type u) [CommSemiring R] (m : ℕ) (t : Fin m × Fin m × Fin m) : (Fin m × Fin m) ⊕ R :=
  if t.2.2 = t.1 then .inl (t.2.1,t.1) else .inr 0

/-- The rational instance used in the exact matching-polynomial reduction. -/
noncomputable abbrev matching (m : ℕ) := matchingOver ℚ m

abbrev diagonal (m : ℕ) := diagonalOver ℚ m

theorem project_matching_over (R : Type u) [CommSemiring R] (m : ℕ) :
    bind₁ (leaf ∘ diagonalOver R m) (matchingOver R m) = Statement.perm R m := by
  classical
  unfold matchingOver Statement.perm
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum, Finset.sum_eq_single (Equiv.refl (Fin m))]
  · simp [map_prod, Function.comp_apply, diagonalOver, leaf]
  · intro b _ hne
    have hex : ∃ i, b i ≠ i := by
      by_contra! h
      exact hne (Equiv.ext h)
    obtain ⟨i,hi⟩ := hex
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Function.comp_apply, diagonalOver, leaf,hi])
  · simp

theorem project_matching (m : ℕ) :
    bind₁ (leaf ∘ diagonal m) (matching m) = Statement.perm ℚ m :=
  project_matching_over ℚ m

/-- The permanent bound has one threshold for every field of a given characteristic. -/
theorem permanent_lower_bound_over (p : ℕ) (hp : p = 0 ∨ p.Prime) (hne : p ≠ 2) :
    ∃ m₀ : ℕ, ∀ (F : Type u) [Field F] [CharP F p], ∀ m ≥ m₀, ∀ s : ℕ,
      Statement.Computes (Statement.perm F m) s → Statement.Beyond (1 / 1600 ^ 2) m s := by
  obtain ⟨m₀, h⟩ := Paper.thm_allfields_fixed.{u} p hp
  exact ⟨m₀, fun F _ _ m hm s => (h F m hm s).2 hne⟩

/-- The explicit rational bound at the coefficient obtained over all fields. -/
theorem rationalPermanentFixed : ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s : ℕ,
    Statement.Computes (Statement.perm ℚ m) s → Statement.Beyond (1 / 1600 ^ 2) m s := by
  obtain ⟨m₀, h⟩ := permanent_lower_bound_over.{0} 0 (Or.inl rfl) (by decide)
  exact ⟨m₀, h ℚ⟩

/-- The rational specialization of the permanent bound. -/
theorem rationalPermanent : ∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s : ℕ,
    Statement.Computes (Statement.perm ℚ m) s → Statement.Beyond c m s := by
  exact ⟨1 / 1600 ^ 2, by norm_num, rationalPermanentFixed⟩

/-- Fixed-coefficient circuit bound over all fields of the given characteristic. -/
theorem matching_lower_bound_over (p : ℕ) (hp : p = 0 ∨ p.Prime) (hne : p ≠ 2) :
    ∃ m₀ : ℕ, ∀ (F : Type u) [Field F] [CharP F p], ∀ m ≥ m₀, ∀ s : ℕ,
      Statement.Computes (matchingOver F m) s → Statement.Beyond (1 / 1600 ^ 2) m s := by
  obtain ⟨m₀, h⟩ := permanent_lower_bound_over.{u} p hp hne
  refine ⟨m₀, fun F _ _ m hm s hs => h F m hm s ?_⟩
  simpa only [project_matching_over] using computes_project (diagonalOver F m) hs

theorem matching_lower_bound : ∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s : ℕ,
    Statement.Computes (matching m) s → Statement.Beyond c m s := by
  obtain ⟨c, hc, m₀, h⟩ := rationalPermanent
  refine ⟨c,hc,m₀, fun m hm s hs => h m hm s ?_⟩
  simpa only [project_matching] using computes_project (diagonal m) hs

end OmegaMatching
