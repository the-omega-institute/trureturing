/- GID: D5/S3/Combinatorics/AlgebraicComplexity/Matching/Masks
   generality: G
   mirror-B: D5/B/S3/Combinatorics/AlgebraicComplexity/Matching/Masks
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The exact-cover polynomial as a sum over Boolean selectors. -/

import D5.S3.Combinatorics.AlgebraicComplexity.Matching.Covers

set_option autoImplicit false

open MvPolynomial
namespace OmegaMatching

universe u

abbrev Mask (m : ℕ) := Fin m → Fin m × Fin m → Bool

def ValidMask {m : ℕ} (w : Mask m) : Prop :=
  (∀ i, ∃! t, w i t = true) ∧
  (∀ j, ∃! i, ∃ k, w i (j,k) = true) ∧ (∀ k, ∃! i, ∃ j, w i (j,k) = true)

noncomputable def row {m : ℕ} (w : {w : Mask m // ValidMask w}) (i : Fin m) : Fin m × Fin m :=
  (w.2.1 i).exists.choose

private theorem selected_row {m : ℕ} (w : {w : Mask m // ValidMask w}) (i : Fin m) :
    w.val i (row w i) = true := (w.2.1 i).exists.choose_spec

private theorem row_iff {m : ℕ} (w : {w : Mask m // ValidMask w}) (i : Fin m) (t : Fin m × Fin m) :
    w.val i t = true ↔ row w i = t :=
  ⟨fun h => (w.2.1 i).unique (selected_row w i) h, fun h => h ▸ selected_row w i⟩

def encode {m : ℕ} (f : {f // Covers m f}) : {w : Mask m // ValidMask w} := ⟨fun i t => decide (f.val i = t), by
    refine ⟨fun i => ⟨f.val i, by simp, fun t ht => (of_decide_eq_true ht).symm⟩, ?_, ?_⟩
    · intro j
      simpa [Prod.ext_iff] using f.2.1 j
    · intro k
      simpa [Prod.ext_iff] using f.2.2 k⟩

noncomputable def maskEquiv (m : ℕ) : {w : Mask m // ValidMask w} ≃ {f // Covers m f} where
  toFun w := ⟨row w, by
    have hc (i j : Fin m) : (∃ k, w.val i (j,k) = true) ↔ (row w i).1 = j := by simp [row_iff, Prod.ext_iff]
    have ht (i k : Fin m) : (∃ j, w.val i (j,k) = true) ↔ (row w i).2 = k := by simp [row_iff, Prod.ext_iff]
    exact ⟨fun j => by simpa only [hc] using w.2.2.1 j, fun k => by simpa only [ht] using w.2.2.2 k⟩⟩
  invFun := encode
  left_inv w := by
    apply Subtype.ext
    funext i t
    by_cases h : row w i = t
    · simp [encode, h, (row_iff w i t).2 h]
    · have hn := mt (row_iff w i t).1 h
      simp_all [encode]
  right_inv f := by
    apply Subtype.ext
    funext i
    symm
    apply of_decide_eq_true
    exact selected_row (encode f) i

noncomputable def maskPolyOver (R : Type u) [CommSemiring R] (m : ℕ) : MvPolynomial (Fin m × Fin m × Fin m) R := by
  classical
  exact ∑ w : {w : Mask m // ValidMask w}, ∏ i, ∏ t : Fin m × Fin m,
    if w.val i t then X (i,t) else 1

/-- The rational instance used in the exact matching-polynomial reduction. -/
noncomputable abbrev maskPoly (m : ℕ) := maskPolyOver ℚ m

theorem mask_eq_cover_over (R : Type u) [CommSemiring R] (m : ℕ) : maskPolyOver R m = coverPolyOver R m := by
  classical
  unfold maskPolyOver coverPolyOver
  refine Fintype.sum_equiv (maskEquiv m) _ _ fun w => ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.prod_eq_single (row w i)]
  · simp [selected_row,maskEquiv]
  · intro t _ h
    simp [row_iff, Ne.symm h]
  · simp

theorem mask_eq_cover (m : ℕ) : maskPoly m = coverPoly m :=
  mask_eq_cover_over ℚ m

/-- Fixed-coefficient circuit bound over all fields of the given characteristic. -/
theorem mask_lower_bound_over (p : ℕ) (hp : p = 0 ∨ p.Prime) (hne : p ≠ 2) :
    ∃ m₀ : ℕ, ∀ (F : Type u) [Field F] [CharP F p], ∀ m ≥ m₀, ∀ s : ℕ,
      Statement.Computes (maskPolyOver F m) s → Statement.Beyond (1 / 1600 ^ 2) m s := by
  simpa only [mask_eq_cover_over] using cover_lower_bound_over.{u} p hp hne

theorem mask_lower_bound : ∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s : ℕ,
    Statement.Computes (maskPoly m) s → Statement.Beyond c m s := by
  simpa only [mask_eq_cover] using cover_lower_bound

end OmegaMatching
