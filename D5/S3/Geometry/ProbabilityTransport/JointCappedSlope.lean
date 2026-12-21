/- GID: D5/S3/Geometry/ProbabilityTransport/JointCappedSlope
   generality: G
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/JointCappedSlope
   mirror-E: none(waiver:noncomputational)
   anchors: []
   utility: none
   digest: Pairwise residual crossings and zero give an attained finite slope reduction. -/

import D5.S3.Geometry.ProbabilityTransport.JointCappedCutoff
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace CostTransport.JointCappedSlope

noncomputable section

variable {I : Type*}

private def residual (t F : I → ℝ) (b : ℝ) (i : I) : ℝ := F i - b * t i

private def crossing (t F : I → ℝ) (ij : I × I) : ℝ :=
  (F ij.1 - F ij.2) / (t ij.1 - t ij.2)

private theorem residual_order_within_crossing (t F : I → ℝ) (b x : ℝ) (i j : I)
    (hr : residual t F b j ≤ residual t F b i)
    (hx : |x - b| ≤ |crossing t F (i,j) - b|) :
    residual t F x j ≤ residual t F x i := by
  let k := t i - t j
  let z := crossing t F (i,j)
  by_cases hk : k = 0
  · have heq : t i = t j := sub_eq_zero.mp hk
    unfold residual at *
    rw [heq] at hr ⊢
    linarith
  have hz : z * k = F i - F j := div_mul_cancel₀ _ hk
  have hid (y : ℝ) : residual t F y i - residual t F y j = (z - y) * k := by
    unfold residual
    calc
      F i - y * t i - (F j - y * t j) = (F i - F j) - y * k := by dsimp [k]; ring
      _ = (z - y) * k := by rw [← hz]; ring
  have hb : 0 ≤ (z - b) * k := (hid b) ▸ sub_nonneg.mpr hr
  change |x - b| ≤ |z - b| at hx
  rw [← sub_nonneg, hid]
  rcases lt_or_gt_of_ne hk with hneg | hpos
  · have hbz : z ≤ b := by
      by_contra! h
      exact (not_lt_of_ge hb) (mul_neg_of_pos_of_neg (sub_pos.mpr h) hneg)
    rw [abs_of_nonpos (sub_nonpos.mpr hbz)] at hx
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (by linarith [(abs_le.mp hx).1])) hneg.le
  · have hbz : b ≤ z := by
      by_contra! h
      exact (not_lt_of_ge hb) (mul_neg_of_neg_of_pos (sub_neg.mpr h) hpos)
    rw [abs_of_nonneg (sub_nonneg.mpr hbz)] at hx
    exact mul_nonneg (sub_nonneg.mpr (by linarith [(abs_le.mp hx).2])) hpos.le

open CostTransport.JointCappedCutoff

variable [Fintype I]

private theorem nearest_crossing (t F : I → ℝ) (b : ℝ) :
    ∃ c : ℝ, (c = 0 ∨ ∃ i j, t i ≠ t j ∧ c = (F i - F j) / (t i - t j)) ∧
      (∀ i j, |c - b| ≤ |crossing t F (i,j) - b|) := by
  classical
  let sites := insert 0 ((univ : Finset (I × I)).image (crossing t F))
  obtain ⟨c, hc, hmin⟩ := exists_min_image sites (fun x => |x - b|) ⟨0, mem_insert_self _ _⟩
  refine ⟨c, ?_, fun i j => hmin _ (mem_insert_of_mem (mem_image_of_mem _ (mem_univ (i,j))))⟩
  rcases mem_insert.mp hc with h | h
  · exact Or.inl h
  · obtain ⟨⟨i,j⟩, _, rfl⟩ := mem_image.mp h
    by_cases ht : t i = t j
    · exact Or.inl (by simp [crossing, ht])
    · exact Or.inr ⟨i, j, ht, rfl⟩

private theorem top_eq_residual [Nonempty I] (t F : I → ℝ) (b : ℝ) (m : I)
    (hm : ∀ i, residual t F b i ≤ residual t F b m) :
    topResidual t F b = residual t F b m := by
  classical
  unfold topResidual residual
  apply le_antisymm
  · apply max'_le
    intro _ hv
    obtain ⟨i, _, rfl⟩ := mem_image.mp hv
    exact hm i
  · exact le_max' (univ.image (fun (i : I) => F i - b * t i)) _
      (mem_image_of_mem _ (mem_univ m))

private theorem deficit_snapping [Nonempty I] (t F h : I → ℝ) (b M τ : ℝ)
    (hh : ∀ i, 0 ≤ h i) (hτ : 0 ≤ τ)
    (hr : above h (deficit t F b) τ ≤ M)
    (hl : τ = 0 ∨ M ≤ atLeast h (deficit t F b) τ) :
    ∃ k : I, 0 ≤ deficit t F b k ∧ above h (deficit t F b) (deficit t F b k) ≤ M ∧
      (deficit t F b k = 0 ∨ M ≤ atLeast h (deficit t F b) (deficit t F b k)) := by
  classical
  obtain ⟨m, _, hm⟩ := exists_max_image univ (residual t F b) univ_nonempty
  have htop := top_eq_residual t F b m (fun i => hm i (mem_univ i))
  let d := deficit t F b
  have hdm : d m = 0 := by simp [d, deficit, htop, residual]
  have hd (i : I) : 0 ≤ d i := by
    rw [show d i = residual t F b m - residual t F b i by simp [d, deficit, htop, residual]]
    exact sub_nonneg.mpr (hm i (mem_univ i))
  let sites := (univ : Finset I).filter (fun i => d i ≤ τ)
  obtain ⟨k, hk, hmax⟩ := exists_max_image sites d
    ⟨m, mem_filter.mpr ⟨mem_univ m, hdm ▸ hτ⟩⟩
  have hkt := (mem_filter.mp hk).2
  refine ⟨k, hd k, ?_, ?_⟩
  · have heq : above h d (d k) = above h d τ := by
      unfold above
      apply sum_congr rfl
      intro i _
      have hs : d k < d i ↔ τ < d i := by
        refine ⟨fun hi => ?_, fun hi => hkt.trans_lt hi⟩
        by_contra! hit
        exact (not_lt_of_ge (hmax i (mem_filter.mpr ⟨mem_univ i, hit⟩))) hi
      simp only [hs]
    exact heq ▸ hr
  · rcases hl with hz | hl
    · exact Or.inl (le_antisymm (hkt.trans_eq hz) (hd k))
    · refine Or.inr (hl.trans ?_)
      unfold atLeast
      apply sum_le_sum
      intro i _
      by_cases hi : τ ≤ d i
      · rw [ite_eq_left hi, ite_eq_left (hkt.trans hi)]
      · rw [ite_eq_right hi]
        split
        · exact hh i
        · exact le_rfl

private theorem cutoff_cost_midpoint [Nonempty I] (t F h : I → ℝ)
    (b x y M : ℝ) (k : I) (hmid : x + y = 2 * b)
    (hx : ∀ i j, residual t F b i ≤ residual t F b j → residual t F x i ≤ residual t F x j)
    (hy : ∀ i j, residual t F b i ≤ residual t F b j → residual t F y i ≤ residual t F y j) :
    cost h (deficit t F x) M (deficit t F x k) +
      cost h (deficit t F y) M (deficit t F y k) =
        2 * cost h (deficit t F b) M (deficit t F b k) := by
  classical
  obtain ⟨m, _, hm⟩ := exists_max_image univ (residual t F b) univ_nonempty
  have hb₀ : ∀ i, residual t F b i ≤ residual t F b m := fun i => hm i (mem_univ i)
  have hline (i j : I) :
      (residual t F x i - residual t F x j) + (residual t F y i - residual t F y j) =
        2 * (residual t F b i - residual t F b j) := by
    unfold residual
    linear_combination (t j - t i) * hmid
  have hdef : deficit t F x k + deficit t F y k = 2 * deficit t F b k := by
    unfold deficit
    rw [top_eq_residual t F b m hb₀,
      top_eq_residual t F x m (fun i => hx i m (hb₀ i)),
      top_eq_residual t F y m (fun i => hy i m (hb₀ i))]
    exact hline m k
  have hterm (z : ℝ) (i : I) :
      deficit t F z i - deficit t F z k = residual t F z k - residual t F z i := by
    unfold deficit residual
    ring
  have hsum (i : I) :
      h i * max 0 (deficit t F x i - deficit t F x k) +
        h i * max 0 (deficit t F y i - deficit t F y k) =
          2 * (h i * max 0 (deficit t F b i - deficit t F b k)) := by
    rw [hterm x i, hterm y i, hterm b i]
    by_cases hi : residual t F b i ≤ residual t F b k
    · rw [max_eq_right (sub_nonneg.mpr hi), max_eq_right (sub_nonneg.mpr (hx i k hi)),
        max_eq_right (sub_nonneg.mpr (hy i k hi))]
      linear_combination h i * hline k i
    · have hj := le_of_not_ge hi
      simp only [max_eq_left (sub_nonpos.mpr hj), max_eq_left (sub_nonpos.mpr (hx k i hj)),
        max_eq_left (sub_nonpos.mpr (hy k i hj)), mul_zero, add_zero]
  unfold cost
  have hs := congrArg (fun f : I → ℝ => ∑ i, f i) (funext hsum)
  simp only [sum_add_distrib, ← mul_sum] at hs
  linear_combination M * hdef + hs

/-- Some capped primal optimum is certified by a zero or crossing slope and an observed deficit. -/
theorem exists_primal_finite_slope_cutoff {n : ℕ} (t F h : Fin (n + 1) → ℝ) (rho : ℝ)
    (hh : ∀ i, 0 ≤ h i) (hρ : 0 ≤ rho) :
    ∃ value : ℝ,
      IsGreatest {p : ℝ | ∃ u : Fin (n + 1) → ℝ, (∑ i, u i) = 0 ∧
        (∑ i, t i * u i) = 0 ∧ (∀ i, 0 ≤ h i + u i) ∧
        (∑ i, |u i|) ≤ rho ∧ (∑ i, F i * u i) = p} value ∧
      IsLeast {v : ℝ | ∃ b : ℝ, ∃ k : Fin (n + 1),
        (b = 0 ∨ ∃ i j, t i ≠ t j ∧ b = (F i - F j) / (t i - t j)) ∧
        v = cost h (deficit t F b) (rho / 2) (deficit t F b k)} value := by
  classical
  obtain ⟨fixedSlope, _, value, hp, hmin⟩ := exists_primal_cutoff_dual t F h rho hh hρ
  obtain ⟨b, τ, ht, hr, hl, hv⟩ := hmin.1
  obtain ⟨k, hk, hkr, hkl⟩ := deficit_snapping t F h b (rho / 2) τ hh ht hr hl
  have hbest₀ := (fixedSlope b τ ht).mpr ⟨hr, hl⟩
  have hbest₁ := (fixedSlope b (deficit t F b k) hk).mpr ⟨hkr, hkl⟩
  have hbvalue : cost h (deficit t F b) (rho / 2) (deficit t F b k) = value :=
    (hbest₁.unique hbest₀).trans hv.symm
  obtain ⟨value', hp', dual⟩ := CostTransport.JointCappedDual.exists_primal_affine_dual t F h rho hh hρ
  have lower (x : ℝ) (j : Fin (n + 1)) :
      value ≤ cost h (deficit t F x) (rho / 2) (deficit t F x j) := by
    rw [hp.unique hp']
    obtain ⟨m, _, hm⟩ := exists_max_image univ (residual t F x) univ_nonempty
    have htop := top_eq_residual t F x m (fun i => hm i (mem_univ i))
    have hτx : 0 ≤ deficit t F x j := by
      unfold deficit
      rw [htop]
      exact sub_nonneg.mpr (hm j (mem_univ j))
    refine dual.2 ⟨topResidual t F x - deficit t F x j / 2, x, deficit t F x j / 2, by linarith, ?_, ?_⟩
    · intro i
      have hi := hm i (mem_univ i)
      unfold residual at hi
      rw [htop]
      unfold residual
      linarith
    · unfold cost
      rw [show rho / 2 * deficit t F x j = deficit t F x j / 2 * rho by ring]
      congr 1
      apply sum_congr rfl
      intro i _
      congr 2
      unfold deficit
      ring
  obtain ⟨c, hc, hnear⟩ := nearest_crossing t F b
  let c' := 2 * b - c
  have hdist : |c' - b| = |c - b| := by
    rw [show c' - b = -(c - b) by dsimp [c']; ring, abs_neg]
  have hcorder (i j : Fin (n + 1)) (hij : residual t F b i ≤ residual t F b j) :
      residual t F c i ≤ residual t F c j :=
    residual_order_within_crossing t F b c j i hij (hnear j i)
  have hc'order (i j : Fin (n + 1)) (hij : residual t F b i ≤ residual t F b j) :
      residual t F c' i ≤ residual t F c' j :=
    residual_order_within_crossing t F b c' j i hij (hdist.trans_le (hnear j i))
  have havg := cutoff_cost_midpoint t F h b c c' (rho / 2) k
    (by dsimp [c']; ring) hcorder hc'order
  have heq : value = cost h (deficit t F c) (rho / 2) (deficit t F c k) := by
    linarith only [lower c k, lower c' k, havg, hbvalue]
  refine ⟨value, hp, ⟨⟨c, k, hc, heq⟩, ?_⟩⟩
  intro v hv
  obtain ⟨x, j, _, rfl⟩ := hv
  exact lower x j

end
end CostTransport.JointCappedSlope
