/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/CubicQuarticJung/RealL6Upper
   generality: G
   mirror-B: none(waiver:covered-by-cubic-and-quartic-schatten-exact-separation-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The coordinatewise midrange bounds four real sixth-power distances. -/

import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicQuarticJung.CoordinatePowers

/-! # The four-point real sextic upper bound -/

namespace SimpleGraph.CubicQuarticJung

open LpHullGap (CoordinateSpace)

noncomputable section

private def midrange (a : Fin 4 → ℝ) : ℝ :=
  (Finset.univ.sup' Finset.univ_nonempty a + Finset.univ.inf' Finset.univ_nonempty a) / 2

private theorem midrange_bound (a : Fin 4 → ℝ) (i : Fin 4) :
    |a i - midrange a| ^ 6 ≤ (1 / 64 : ℝ) *
      ∑ j ∈ Finset.univ.erase i, |a i - a j| ^ 6 := by
  classical
  obtain ⟨hi, _, hhi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty a
  obtain ⟨lo, _, hlo⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty a
  have htop : a i ≤ a hi := hhi ▸ Finset.le_sup' a (Finset.mem_univ i)
  have hbottom : a lo ≤ a i := hlo ▸ Finset.inf'_le a (Finset.mem_univ i)
  have hsingle (j : Fin 4) :
      |a i - a j| ^ 6 ≤ ∑ l ∈ Finset.univ.erase i, |a i - a l| ^ 6 := by
    by_cases h : j = i
    · subst j
      simpa using (Finset.sum_nonneg (s := Finset.univ.erase i)
        (f := fun l => |a i - a l| ^ 6) fun l _ => pow_nonneg (abs_nonneg (a i - a l)) _)
    · exact Finset.single_le_sum (f := fun l => |a i - a l| ^ (6 : ℕ))
        (fun l _ => pow_nonneg (abs_nonneg (a i - a l)) _)
        (Finset.mem_erase.mpr ⟨h, Finset.mem_univ j⟩)
  have hz : midrange a = (a hi + a lo) / 2 := by rw [midrange, hhi, hlo]
  have half_le (b c : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : c ≤ b / 2) :
      c ^ 6 ≤ (1 / 64 : ℝ) * b ^ 6 := by
    calc
      c ^ 6 ≤ (b / 2) ^ 6 := pow_le_pow_left₀ hc h 6
      _ = _ := by ring
  by_cases hs : 0 ≤ a i - midrange a
  · rw [abs_of_nonneg hs]
    refine (half_le _ _ (abs_nonneg _) hs ?_).trans
      (mul_le_mul_of_nonneg_left (hsingle lo) (by norm_num))
    rw [abs_of_nonneg (sub_nonneg.mpr hbottom), hz]
    linarith
  · have hs' := le_of_not_ge hs
    rw [abs_of_nonpos hs']
    refine (half_le _ _ (abs_nonneg _) (by linarith) ?_).trans
      (mul_le_mul_of_nonneg_left (hsingle hi) (by norm_num))
    rw [abs_of_nonpos (sub_nonpos.mpr htop), hz]
    linarith

/-- Four real sites admit a center with sixth-power cost at most 3/64
of their maximum sixth-power pair cost. -/
theorem real_l6_upper {d : ℕ} (X : Fin 4 → CoordinateSpace 6 d) :
    ∃ z : CoordinateSpace 6 d, ∀ i,
      ‖X i - z‖ ^ 6 ≤ (3 / 64 : ℝ) * finiteDiameter (fun x y => ‖x - y‖ ^ 6) X := by
  classical
  let z : CoordinateSpace 6 d := WithLp.toLp _ (fun t => midrange (fun i => X i t))
  refine ⟨z, fun i => ?_⟩
  rw [← coordinateDistPow_eq_norm_pow (p := 6) (by decide)]
  calc
    (∑ t : Fin d, |X i t - z t| ^ 6) ≤
        ∑ t : Fin d, (1 / 64 : ℝ) *
          ∑ j ∈ Finset.univ.erase i, |X i t - X j t| ^ 6 :=
      Finset.sum_le_sum fun t _ => midrange_bound (fun j => X j t) i
    _ = (1 / 64 : ℝ) * ∑ j ∈ Finset.univ.erase i, ‖X i - X j‖ ^ 6 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      exact Finset.sum_congr rfl fun j _ => coordinateDistPow_eq_norm_pow (by decide) _ _
    _ ≤ (1 / 64 : ℝ) * ∑ _j ∈ Finset.univ.erase i,
        finiteDiameter (fun x y => ‖x - y‖ ^ 6) X :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun j _ => pair_le_finiteDiameter (fun x y => ‖x - y‖ ^ 6) X i j)
        (by norm_num)
    _ = _ := by
      simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
      ring

end

end SimpleGraph.CubicQuarticJung
