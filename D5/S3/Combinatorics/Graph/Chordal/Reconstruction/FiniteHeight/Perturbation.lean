/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/FiniteHeight/Perturbation
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Chordal/Reconstruction/FiniteHeight/Perturbation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A perturbation that improves the vertical reconstruction estimate. -/

import OmegaBuild.Commands
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.WeightedTwoStepBFS
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Module

/-! # The finite-height perturbation -/

compile_only_with_mathlib

namespace SimpleGraph.FiniteHeightBanach

open scoped BigOperators

variable {V E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem norm_weighted_sum_le {s : Finset V} {w b : V → ℝ} {f : V → E}
    (hw : ∀ p ∈ s, 0 ≤ w p) (hb : ∀ p ∈ s, ‖f p‖ ≤ b p) :
    ‖∑ p ∈ s, w p • f p‖ ≤ ∑ p ∈ s, w p * b p := by
  exact (norm_sum_le s _).trans (Finset.sum_le_sum fun p hp => by
    rw [norm_smul, Real.norm_of_nonneg (hw p hp)]
    exact mul_le_mul_of_nonneg_left (hb p hp) (hw p hp))

theorem weighted_bound {s : Finset V} {w : V → ℝ} {f : V → E} {z : E} {R : ℝ}
    (hw : ∀ p ∈ s, 0 ≤ w p) (hs : ∑ p ∈ s, w p = 1)
    (hb : ∀ p ∈ s, ‖f p - z‖ ≤ R) : ‖(∑ p ∈ s, w p • f p) - z‖ ≤ R := by
  have he : (∑ p ∈ s, w p • (f p - z)) = (∑ p ∈ s, w p • f p) - z := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hs, one_smul]
  rw [← he]
  simpa only [← Finset.sum_mul, hs, one_mul] using norm_weighted_sum_le hw hb

private theorem weighted_bound_one_cohort [DecidableEq V] {s : Finset V} {w : V → ℝ}
    {f : V → E} {x : V} (hx : x ∈ s) (hw : ∀ p ∈ s, 0 ≤ w p)
    (hs : ∑ p ∈ s, w p = 1) (hb : ∀ p ∈ s, ‖f p‖ ≤ 4) (hx₂ : ‖f x‖ ≤ 2) :
    ‖∑ p ∈ s, w p • f p‖ ≤ 4 - 2 * w x := by
  have h := norm_weighted_sum_le (f := f) (b := fun p => if p = x then 2 else 4) hw
    (fun p hp => by by_cases he : p = x <;> simp_all)
  have hsum := Finset.sum_erase_add (s := s) w hx
  apply h.trans
  rw [← Finset.sum_erase_add _ _ hx]
  simp only [ite_true]
  rw [Finset.sum_congr rfl (g := fun p => w p * 4) (fun p hp =>
      by rw [if_neg (Finset.ne_of_mem_erase hp)]), ← Finset.sum_mul]
  linarith

private theorem residual_reverse (g : V → V → E) (hsk : ∀ x y, g y x = -g x y)
    (u : V → E) (x y : V) : ‖g y x + u y - u x‖ = ‖g x y + u x - u y‖ := by
  rw [hsk x y, show -g x y + u y - u x = -(g x y + u x - u y) by abel, norm_neg]

/-- A weighted predecessor average reduces the vertical residual by a uniform positive gap. -/
theorem exists_perturbed_potential [DecidableEq V] {G : SimpleGraph V} {o : V}
    {g : V → V → E} (hg : ∀ x y, g y x = -g x y)
    (u : V → E) (P : V → Finset V) (w : V → V → ℝ) (F : V → ℝ) (B : ℝ)
    (hB : 0 ≤ B) (hF : ∀ v, 0 ≤ F v ∧ F v ≤ B)
    (hfirst : ∀ v, G.dist o v ≤ 1 → F v = 0)
    (hw : ∀ x p, p ∈ P x → 0 ≤ w x p)
    (hs : ∀ x, 2 ≤ G.dist o x → ∑ p ∈ P x, w x p = 1)
    (hroot : ∀ x y, G.Adj x y → G.dist o x = 0 → G.dist o y = 1 ∧
      ‖g x y + u x - u y‖ = 0)
    (horiz : ∀ x y, G.Adj x y → G.dist o x = G.dist o y → ‖g x y + u x - u y‖ ≤ 3)
    (hbase : ∀ x y, G.Adj x y → ‖g x y + u x - u y‖ ≤ 4)
    (hneigh : ∀ y, 2 ≤ G.dist o y →
      ‖(∑ p ∈ P y, w y p • (u p + g p y)) - u y‖ ≤ 2)
    (hsite : ∀ x y, G.Adj x y → G.dist o x + 1 = G.dist o y → 2 ≤ G.dist o y →
      (∀ p ∈ P y, ‖g x y + u x - (u p + g p y)‖ ≤ 4) ∧
      ∃ p ∈ P y, ‖g x y + u x - (u p + g p y)‖ ≤ 2 ∧
        F y * w y p = 1 + F x) :
    ∃ v : V → E, ∀ x y, G.Adj x y → ‖g x y + v x - v y‖ ≤ 4 - 1 / (1 + 2 * B) := by
  classical
  let d : ℝ := 1 / (1 + 2 * B)
  let l (v : V) : ℝ := d * F v / 2
  let A (v : V) : E := if 2 ≤ G.dist o v then ∑ p ∈ P v, w v p • (u p + g p v) else u v
  let shift (v : V) := l v • (A v - u v)
  let v (x : V) := u x + shift x
  have hd0 : 0 < d := by dsimp [d]; positivity
  have hd1 : d ≤ 1 := (div_le_one (by positivity : 0 < 1 + 2 * B)).mpr (by linarith)
  have hdB : d + 2 * d * B = 1 := by
    have he : 1 + 2 * B ≠ 0 := ne_of_gt (by positivity)
    dsimp [d]
    field_simp
    <;> ring
  have hl0 (x : V) : 0 ≤ l x := div_nonneg (mul_nonneg hd0.le (hF x).1) (by norm_num)
  have hl (x : V) : 4 * l x ≤ 1 - d := by
    have h := mul_le_mul_of_nonneg_left (hF x).2 hd0.le
    dsimp [l]
    linarith
  have hA (x : V) : ‖A x - u x‖ ≤ 2 := by
    by_cases hx : 2 ≤ G.dist o x
    · simpa only [A, if_pos hx] using hneigh x hx
    · simp [A, hx]
  have hshift (x : V) : ‖shift x‖ ≤ 2 * l x := by
    dsimp [shift]
    rw [norm_smul, Real.norm_of_nonneg (hl0 x), mul_comm]
    exact mul_le_mul_of_nonneg_right (hA x) (hl0 x)
  have hshift₁ (x : V) (hx : G.dist o x ≤ 1) : shift x = 0 := by
    simp [shift, l, hfirst x hx]
  have hforward (x y : V) (hxy : G.Adj x y) (hxyorder : G.dist o x ≤ G.dist o y) :
      ‖g x y + v x - v y‖ ≤ 4 - d := by
    by_cases hx : G.dist o x = 0
    · obtain ⟨hy, hz⟩ := hroot x y hxy hx
      simpa only [v, hshift₁ x (by omega), hshift₁ y (by omega), add_zero, hz] using
        (show 0 ≤ 4 - d by linarith)
    by_cases hdist : G.dist o x = G.dist o y
    · have he : g x y + v x - v y = (g x y + u x - u y) + shift x - shift y := by
        dsimp [v]
        abel
      rw [he]
      calc
        _ ≤ ‖(g x y + u x - u y) + shift x‖ + ‖shift y‖ := norm_sub_le _ _
        _ ≤ (‖g x y + u x - u y‖ + ‖shift x‖) + ‖shift y‖ :=
          add_le_add (norm_add_le _ _) le_rfl
        _ ≤ 4 - d := by linarith [horiz x y hxy hdist, hshift x, hshift y, hl x, hl y]
    have hadd : G.dist o x + 1 = G.dist o y := by
      have := hxy.diff_dist_adj (u := o)
      omega
    have hy : 2 ≤ G.dist o y := by omega
    obtain ⟨hall, p, hp, hp₂, hpw⟩ := hsite x y hxy hadd hy
    have hfit : ‖g x y + u x - A y‖ ≤ 4 - 2 * w y p := by
      have he : (∑ t ∈ P y, w y t • (g x y + u x - (u t + g t y))) =
          g x y + u x - A y := by
        simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hs y hy, one_smul,
          A, if_pos hy]
      rw [← he]
      exact weighted_bound_one_cohort hp (hw y) (hs y hy) hall hp₂
    have hl1 : 0 ≤ 1 - l y := by linarith [hl y]
    have he : g x y + v x - v y =
        ((1 - l y) • (g x y + u x - u y) + l y • (g x y + u x - A y)) + shift x := by
      dsimp only [v]
      dsimp only [shift]
      module
    have he' : (1 - l y) * 4 + l y * (4 - 2 * w y p) + 2 * l x = 4 - d := by
      dsimp [l]
      calc
        _ = 4 - d * (F y * w y p) + d * F x := by ring
        _ = _ := by rw [hpw]; ring
    rw [he, ← he']
    apply (norm_add_le _ _).trans
    refine add_le_add ?_ (hshift x)
    apply (norm_add_le _ _).trans
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hl1, Real.norm_of_nonneg (hl0 y)]
    exact add_le_add (mul_le_mul_of_nonneg_left (hbase x y hxy) hl1)
      (mul_le_mul_of_nonneg_left hfit (hl0 y))
  refine ⟨v, fun x y hxy => ?_⟩
  rcases le_total (G.dist o x) (G.dist o y) with h | h
  · exact hforward x y hxy h
  · rw [← residual_reverse g hg v x y]
    exact hforward y x hxy.symm h

end SimpleGraph.FiniteHeightBanach
