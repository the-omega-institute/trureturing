/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/QuarticJung/RealL4Center
   generality: G
   mirror-B: none(waiver:covered-by-j4-l4-exact-and-quantum-separation-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Ambient quartic minimax centers admit active probability weights with balanced cubes. -/

import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.QuarticJung.RealL4Distance
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Active probability weights at an ambient quartic center -/

namespace SimpleGraph.QuarticJung

open Set
open scoped BigOperators

noncomputable section

private def quarticRadius {d : ℕ} (X : Fin 4 → Fin d → ℝ) (z : Fin d → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => quarticDistance (X i) z)

private theorem cost_le_radius {d : ℕ} (X : Fin 4 → Fin d → ℝ) (z : Fin d → ℝ)
    (i : Fin 4) : quarticDistance (X i) z ≤ quarticRadius X z :=
  Finset.le_sup' (fun j => quarticDistance (X j) z) (Finset.mem_univ i)

private theorem exists_quartic_minimizer {d : ℕ} (X : Fin 4 → Fin d → ℝ) :
    ∃ z, ∀ y, quarticRadius X z ≤ quarticRadius X y := by
  let r := max 1 (quarticRadius X (X 0))
  have hr₁ : 1 ≤ r := le_max_left _ _
  have hr₀ : 0 ≤ r := zero_le_one.trans hr₁
  have hcont : Continuous (quarticRadius X) := by
    apply Continuous.finset_sup'_apply Finset.univ_nonempty
    intro i _
    unfold quarticDistance
    exact continuous_finsetSum _ fun t _ => (continuous_const.sub (continuous_apply t)).pow 4
  have hsite : X 0 ∈ Metric.closedBall (X 0) r := Metric.mem_closedBall_self hr₀
  obtain ⟨z, _, hz⟩ :=
    (isCompact_closedBall (X 0) r).exists_isMinOn ⟨X 0, hsite⟩ hcont.continuousOn
  refine ⟨z, fun y => ?_⟩
  by_cases hy : y ∈ Metric.closedBall (X 0) r
  · exact hz hy
  · have hcost : quarticRadius X (X 0) ≤ quarticRadius X y := by
      by_contra! h
      apply hy
      rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hr₀]
      intro t
      change |y t - X 0 t| ≤ r
      rw [abs_sub_comm]
      by_contra! ht
      have hp := le_self_pow₀ (hr₁.trans ht.le) (by decide : (4 : ℕ) ≠ 0)
      rw [(show Even (4 : ℕ) from by decide).pow_abs] at hp
      have ht_cost : (X 0 t - y t) ^ 4 ≤ quarticDistance (X 0) y :=
        Finset.single_le_sum (f := fun k => (X 0 k - y k) ^ 4)
          (fun k _ => by positivity) (Finset.mem_univ t)
      exact (ht.trans_le (hp.trans (ht_cost.trans (cost_le_radius X y 0)))).not_ge
        (h.le.trans (le_max_right _ _))
    exact (hz hsite).trans hcost

private theorem quarticDistance_convex_combine {d : ℕ} (u x y : Fin d → ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    quarticDistance u (a • x + b • y) ≤ a * quarticDistance u x + b * quarticDistance u y := by
  unfold quarticDistance
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro t _
  have hm : u t - (a • x + b • y) t = a * (u t - x t) + b * (u t - y t) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (-u t) * hab
  rw [hm]
  have hc : ConvexOn ℝ Set.univ (fun s : ℝ => s ^ 4) :=
    (show Even (4 : ℕ) from by decide).convexOn_pow
  simpa only [smul_eq_mul] using hc.2
    (Set.mem_univ (u t - x t)) (Set.mem_univ (u t - y t)) ha hb hab

private theorem weighted_quartic_stationary {d : ℕ} (X : Fin 4 → Fin d → ℝ)
    (z : Fin d → ℝ) (w : Fin 4 → ℝ)
    (hmin : ∀ y, (∑ i, w i * quarticDistance (X i) z) ≤ ∑ i, w i * quarticDistance (X i) y)
    (t : Fin d) : ∑ i, w i * (X i t - z t) ^ 3 = 0 := by
  classical
  let tail (i : Fin 4) := ∑ k ∈ Finset.univ.erase t, (X i k - z k) ^ 4
  have hsplit (i : Fin 4) (s : ℝ) :
      quarticDistance (X i) (Function.update z t s) = tail i + (X i t - s) ^ 4 := by
    unfold quarticDistance tail
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ t), Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun k hk => by
      rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
  let f (s : ℝ) := ∑ i, w i * (tail i + (X i t - s) ^ 4)
  have hmin' : IsMinOn f Set.univ (z t) := by
    intro s _
    change f (z t) ≤ f s
    simpa only [f, ← hsplit, Function.update_eq_self] using hmin (Function.update z t s)
  have hd (i : Fin 4) :
      HasDerivAt (fun s => w i * (tail i + (X i t - s) ^ 4))
        (-4 * (w i * (X i t - z t) ^ 3)) (z t) := by
    have hId : HasDerivAt (fun s : ℝ => s) 1 (z t) := hasDerivAt_id (z t)
    convert (((hId.const_sub (X i t)).pow 4).const_add (tail i)).const_mul (w i) using 1
    norm_num
    ring
  have hs : HasDerivAt f (∑ i, -4 * (w i * (X i t - z t) ^ 3)) (z t) :=
    HasDerivAt.fun_sum (fun i _ => hd i)
  have hz := (hmin'.isLocalMin Filter.univ_mem).hasDerivAt_eq_zero hs
  rw [← Finset.mul_sum] at hz
  linarith

/-- An ambient four-site quartic center admits probability weights on its farthest
sites whose weighted residual cubes vanish in each coordinate. -/
theorem exists_quartic_center_weights {d : ℕ} (X : Fin 4 → Fin d → ℝ) :
    ∃ (z : Fin d → ℝ) (F : ℝ) (μ : Fin 4 → ℝ),
      (∀ i, 0 ≤ μ i) ∧ (∑ i, μ i) = 1 ∧
      (∀ i, quarticDistance (X i) z ≤ F) ∧
      (∀ i, 0 < μ i → quarticDistance (X i) z = F) ∧
      (∀ t, ∑ i, μ i * (X i t - z t) ^ 3 = 0) := by
  classical
  obtain ⟨z, hz⟩ := exists_quartic_minimizer X
  let F := quarticRadius X z
  let f : Fin 4 → ℝ := fun _ => F
  let U : Set (Fin 4 → ℝ) := {u | ∃ y, ∀ i, quarticDistance (X i) y < u i}
  have hUopen : IsOpen U := by
    have hU : U = ⋃ y : Fin d → ℝ, ⋂ i : Fin 4, {u : Fin 4 → ℝ | quarticDistance (X i) y < u i} := by
      ext u
      simp [U]
    rw [hU]
    exact isOpen_iUnion fun y => isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const (continuous_apply i)
  have hUconv : Convex ℝ U := by
    rintro u ⟨x, hx⟩ v ⟨y, hy⟩ a b ha hb hab
    refine ⟨a • x + b • y, fun i => ?_⟩
    change quarticDistance (X i) (a • x + b • y) < a * u i + b * v i
    refine (quarticDistance_convex_combine (X i) x y ha hb hab).trans_lt ?_
    rcases ha.eq_or_lt with he | hp
    · have hb' : 0 < b := by linarith
      exact add_lt_add_of_le_of_lt
        (mul_le_mul_of_nonneg_left (hx i).le ha) (mul_lt_mul_of_pos_left (hy i) hb')
    · exact add_lt_add_of_lt_of_le
        (mul_lt_mul_of_pos_left (hx i) hp) (mul_le_mul_of_nonneg_left (hy i).le hb)
  have hfu : f ∉ U := by
    rintro ⟨y, hy⟩
    obtain ⟨i, _, hi⟩ := Finset.univ.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i => quarticDistance (X i) y)
    exact (hz y).not_gt (hi.trans_lt (hy i))
  obtain ⟨l, hl⟩ := geometric_hahn_banach_point_open hUconv hUopen hfu
  have hweak (u : Fin 4 → ℝ) (y : Fin d → ℝ) (hu : ∀ i, quarticDistance (X i) y ≤ u i) :
      l f ≤ l u := by
    let one : Fin 4 → ℝ := fun _ => 1
    let T : Set ℝ := {s | l f ≤ l (u + s • one)}
    have hT : IsClosed T := isClosed_le continuous_const
      (l.continuous.comp (continuous_const.add (continuous_id.smul continuous_const)))
    have hsubset : Set.Ioi 0 ⊆ T := by
      intro s hs
      apply (hl _ ⟨y, fun i => ?_⟩).le
      change quarticDistance (X i) y < u i + s * 1
      simpa only [mul_one] using (hu i).trans_lt (lt_add_of_pos_right _ (show 0 < s from hs))
    have hzero : (0 : ℝ) ∈ closure (Set.Ioi 0) := by
      rw [closure_Ioi]
      exact Set.mem_Ici.mpr (le_refl (0 : ℝ))
    have hzT : (0 : ℝ) ∈ T := hT.closure_subset_iff.mpr hsubset hzero
    simpa [T] using hzT
  let w (i : Fin 4) := l (Pi.single i (1 : ℝ))
  have hl_sum (u : Fin 4 → ℝ) : l u = ∑ i, w i * u i := by
    have hu : (∑ i, u i • (Pi.single i (1 : ℝ) : Fin 4 → ℝ)) = u := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    calc
      l u = l (∑ i, u i • (Pi.single i (1 : ℝ) : Fin 4 → ℝ)) := congrArg l hu.symm
      _ = _ := by simp [map_sum, map_smul, smul_eq_mul, w, mul_comm]
  have hw (i : Fin 4) : 0 ≤ w i := by
    have h := hweak (f + Pi.single i 1) z (fun j => ?_)
    · simpa [map_add, w] using h
    · change quarticDistance (X j) z ≤ F + (Pi.single i (1 : ℝ) : Fin 4 → ℝ) j
      apply (cost_le_radius X z j).trans (le_add_of_nonneg_right ?_)
      by_cases hij : i = j <;> simp [hij]
  let S := ∑ i, w i
  have hS : 0 < S := by
    have h := hl (fun _ => F + 1) ⟨z, fun i => (cost_le_radius X z i).trans_lt (by linarith)⟩
    simp only [hl_sum, f, ← Finset.sum_mul] at h
    change S * F < S * (F + 1) at h
    linarith only [show S * (F + 1) - S * F = S by ring, h]
  have hlower (y : Fin d → ℝ) : S * F ≤ ∑ i, w i * quarticDistance (X i) y := by
    simpa only [hl_sum, f, ← Finset.sum_mul, S] using
      hweak (fun i => quarticDistance (X i) y) y (fun _ => le_rfl)
  have hupper : ∑ i, w i * quarticDistance (X i) z ≤ S * F := by
    change _ ≤ (∑ i, w i) * F
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (cost_le_radius X z i) (hw i)
  have hbalance := weighted_quartic_stationary X z w (fun y => hupper.trans (hlower y))
  have hslack (i : Fin 4) : 0 ≤ w i * (F - quarticDistance (X i) z) :=
    mul_nonneg (hw i) (sub_nonneg.mpr (cost_le_radius X z i))
  have hslack_sum : (∑ i, w i * (F - quarticDistance (X i) z)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    exact sub_eq_zero.mpr (le_antisymm hupper (hlower z)).symm
  let μ (i : Fin 4) := w i / S
  refine ⟨z, F, μ, fun i => div_nonneg (hw i) hS.le, ?_,
    cost_le_radius X z, ?_, ?_⟩
  · simp only [μ, ← Finset.sum_div]
    exact div_self hS.ne'
  · intro i hi
    have hwi := (div_pos_iff_of_pos_right hS).mp hi
    have hzero : w i * (F - quarticDistance (X i) z) = 0 :=
      le_antisymm (hslack_sum ▸ Finset.single_le_sum (fun j _ => hslack j) (Finset.mem_univ i))
        (hslack i)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hwi.ne')).symm
  · intro t
    simp only [μ, div_mul_eq_mul_div, ← Finset.sum_div, hbalance t, zero_div]

end

end SimpleGraph.QuarticJung
