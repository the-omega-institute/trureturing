/- GID: D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowTail
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowTail
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Analysis.SpecificLimits.Normed]
   utility: none
   digest: Summing exponentially small failure bounds over linearly bounded levels. -/

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Analytic bounds for the sums over representation-count levels. -/

set_option autoImplicit false

namespace CirculantRainbow

open Finset Filter
open scoped BigOperators Topology

theorem level_exp_sum_le {α : Type} (U : Finset α) (R : α → ℕ)
    (a L : ℝ) (ha : 0 < a) (ha' : a ≤ 1)
    (hL : ∀ t ∈ U, L ≤ (R t : ℝ))
    (hlevel : ∀ j, (U.filter (fun t => R t = j)).card ≤ 25 * j) :
    ∑ t ∈ U, Real.exp (-a * (R t : ℝ)) ≤
      400 / a^2 * Real.exp (-a * L / 2) := by
  classical
  let q := Real.exp (-a / 2)
  have hq : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hden : a / 4 ≤ 1 - q := by
    have h := Real.add_one_le_exp (a / 2)
    have he : q * Real.exp (a / 2) = 1 := by
      dsimp [q]
      rw [← Real.exp_add]
      have hz : -a / 2 + a / 2 = 0 := by ring
      rw [hz, Real.exp_zero]
    have hqle : q ≤ 1 / (1 + a / 2) := by
      apply (le_div_iff₀ (by linarith : 0 < 1 + a / 2)).mpr
      calc
        q * (1 + a / 2) ≤ q * Real.exp (a / 2) :=
          mul_le_mul_of_nonneg_left (by linarith) hq.le
        _ = 1 := he
    have hbound : 1 / (1 + a / 2) ≤ 1 - a / 4 := by
      apply (div_le_iff₀ (by linarith : 0 < 1 + a / 2)).mpr
      nlinarith [mul_nonneg ha.le (show 0 ≤ 1 - a by linarith)]
    linarith
  have hnq : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hq]
  have hseries := (hasSum_coe_mul_geometric_of_norm_lt_one hnq).summable
  have hsum : ∑ j ∈ U.image R, (j : ℝ) * q^j ≤ 16 / a^2 := by
    calc
      _ ≤ ∑' j : ℕ, (j : ℝ) * q^j :=
        hseries.sum_le_tsum _ (fun j _ => by positivity)
      _ = q / (1 - q)^2 := tsum_coe_mul_geometric_of_norm_lt_one hnq
      _ ≤ 16 / a^2 := by
        have hd : 0 < (1 - q)^2 := by positivity
        have hc : 0 < a^2 := by positivity
        apply (div_le_div_iff₀ hd hc).mpr
        have hs : (a / 4)^2 ≤ (1 - q)^2 := by
          exact pow_le_pow_left₀ (by positivity) hden 2
        have hmul : q * a^2 ≤ a^2 := mul_le_of_le_one_left hc.le hq1.le
        nlinarith
  have hsplit (j : ℕ) (hj : j ∈ U.image R) :
      Real.exp (-a * (j : ℝ)) ≤ Real.exp (-a * L / 2) * q^j := by
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hj
    dsimp [q]
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg ha.le (sub_nonneg.mpr (hL t ht))]
  calc
    _ = ∑ j ∈ U.image R, ∑ t ∈ U.filter (fun t => R t = j), Real.exp (-a * (R t : ℝ)) := by
      symm
      exact sum_fiberwise_of_maps_to (fun _ ht => mem_image_of_mem R ht)
        (fun t => Real.exp (-a * (R t : ℝ)))
    _ ≤ ∑ j ∈ U.image R, 25 * (j : ℝ) * Real.exp (-a * (j : ℝ)) := by
      apply sum_le_sum
      intro j hj
      rw [show (∑ t ∈ U.filter (fun t => R t = j), Real.exp (-a * (R t : ℝ))) =
        ∑ _t ∈ U.filter (fun t => R t = j), Real.exp (-a * (j : ℝ)) by
          apply sum_congr rfl
          intro t ht
          rw [(mem_filter.mp ht).2]]
      simp only [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      exact_mod_cast hlevel j
    _ ≤ ∑ j ∈ U.image R, 25 * (j : ℝ) * (Real.exp (-a * L / 2) * q^j) :=
      sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hsplit j hj) (by positivity)
    _ = (25 * Real.exp (-a * L / 2)) * ∑ j ∈ U.image R, (j : ℝ) * q^j := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    _ ≤ (25 * Real.exp (-a * L / 2)) * (16 / a^2) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

/-- A single natural threshold controls the fair and biased error budgets. -/
theorem exists_error_threshold :
    ∃ C : ℕ, 50 ≤ C ∧
      921600 * Real.exp (-(C : ℝ) / 48) < 1 ∧
      ∀ m : ℕ, 50 * C < m →
        16 / (m : ℝ) + 921600 * (m : ℝ) * Real.exp (-Real.sqrt m / 2400) < 1 := by
  have hf : Tendsto (fun x : ℝ => 921600 * Real.exp (-x / 48)) atTop (𝓝 0) := by
    have ht : Tendsto (fun x : ℝ => x / 48) atTop atTop :=
      tendsto_id.atTop_div_const (by norm_num)
    have he := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
    simpa [neg_div] using (he.comp ht).const_mul (921600 : ℝ)
  have hb : Tendsto (fun x : ℝ => 16 / x + 921600 * x * Real.exp (-Real.sqrt x / 2400))
      atTop (𝓝 0) := by
    have ht : Tendsto (fun x : ℝ => Real.sqrt x / 2400) atTop atTop :=
      Real.tendsto_sqrt_atTop.atTop_div_const (by norm_num)
    have he := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp ht
    have he' : Tendsto (fun x : ℝ => 921600 * x * Real.exp (-Real.sqrt x / 2400)) atTop (𝓝 0) := by
      have hc := he.const_mul (921600 * 2400^2 : ℝ)
      have hc' : Tendsto (fun x : ℝ => 921600 * 2400^2 *
          ((Real.sqrt x / 2400)^2 * Real.exp (-(Real.sqrt x / 2400)))) atTop (𝓝 0) := by
        simpa using hc
      refine hc'.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      have hs := Real.sq_sqrt hx
      rw [show (Real.sqrt x / 2400)^2 = x / 2400^2 by rw [div_pow, hs]]
      rw [neg_div]
      ring
    have hd : Tendsto (fun x : ℝ => 16 / x) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul (16 : ℝ)
    simpa using hd.add he'
  obtain ⟨a, ha⟩ := eventually_atTop.mp (hf.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  obtain ⟨b, hb⟩ := eventually_atTop.mp (hb.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  obtain ⟨C, hC⟩ := exists_nat_gt (max 50 (max a b))
  have h50 : (50 : ℝ) ≤ C := (le_max_left _ _).trans hC.le
  have haC : a ≤ (C : ℝ) := ((le_max_left a b).trans (le_max_right 50 _)).trans hC.le
  have hbC : b ≤ (C : ℝ) := ((le_max_right a b).trans (le_max_right 50 _)).trans hC.le
  refine ⟨C, by exact_mod_cast h50, ha _ haC, ?_⟩
  intro m hm
  apply hb
  have hcm : C ≤ m := by omega
  exact hbC.trans (by exact_mod_cast hcm)

#print axioms level_exp_sum_le
#print axioms exists_error_threshold

end CirculantRainbow
