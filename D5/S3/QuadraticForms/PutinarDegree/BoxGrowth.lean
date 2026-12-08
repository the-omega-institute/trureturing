/- GID: D5/S3/QuadraticForms/PutinarDegree/BoxGrowth
   generality: G
   mirror-B: D5/B/S3/QuadraticForms/PutinarDegree/BoxGrowth
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A single shift selection outgrows every polynomial bound in the boundary conditioning. -/

import D5.S3.QuadraticForms.PutinarDegree.BoxBoundaryMargin
import D5.S3.QuadraticForms.PutinarDegree.FixedDegreeCompactness
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# No power bound for the box family

The BHC condition number is bounded above by `4 / ε` when `0 < ε ≤ 1 / 2`
and `0 < δ ≤ 1`. At `ε = 1 / n` a power of this bound is dominated by `2 ^ n`.
-/

namespace D5.S3.QuadraticForms.PutinarDegree.BoxGrowth

open D5.S3.QuadraticForms.PutinarDegree.BoxBoundaryMargin
open D5.S3.QuadraticForms.PutinarDegree.BoxFamily
open D5.S3.QuadraticForms.PutinarDegree.FixedDegreeCompactness
open D5.S3.QuadraticForms.PutinarDegree.ZeroShift

open Filter

noncomputable section

def boxGrowthIndex (ε : ℝ) : ℕ :=
  max 1 ⌈1 / ε⌉₊

theorem box_growth_index_one_div {n : ℕ} (hn : 1 ≤ n) :
    boxGrowthIndex (1 / (n : ℝ)) = n := by
  rw [boxGrowthIndex, one_div_one_div, Nat.ceil_natCast, max_eq_right hn]

/-- The shift at index `n` is half the smaller of one and the threshold at cap `2 ^ n`. -/
def boxGrowthShift (n : ℕ) : ℝ :=
  min 1 (Classical.choose (fixed_degree_obstruction (2 ^ n))) / 2

theorem box_growth_shift_spec (n : ℕ) :
    0 < boxGrowthShift n ∧ boxGrowthShift n ≤ 1 ∧
      ∀ ε : ℝ, ¬ PutinarAtMost boxGenerators (2 ^ n) (boxFamily ε (boxGrowthShift n)) := by
  let η := Classical.choose (fixed_degree_obstruction (2 ^ n))
  have hη : 0 < η ∧ ∀ δ : ℝ, 0 < δ → δ < η → ¬ HasDegreeBoundedDecomposition (2 ^ n) δ :=
    Classical.choose_spec (fixed_degree_obstruction (2 ^ n))
  have hmin : 0 < min 1 η := lt_min (by norm_num) hη.1
  have hpos : 0 < boxGrowthShift n := by
    change 0 < min 1 η / 2
    exact div_pos hmin (by norm_num)
  have hle : boxGrowthShift n ≤ 1 := by
    change min 1 η / 2 ≤ 1
    linarith only [min_le_left (1 : ℝ) η]
  have hlt : boxGrowthShift n < η := by
    change min 1 η / 2 < η
    linarith only [hmin, min_le_right (1 : ℝ) η]
  exact ⟨hpos, hle, fun _ h => hη.2 _ hpos hlt (restrict_certificate_at_one h)⟩

theorem box_growth_no_certificate {ε : ℝ} {d : ℕ} (hd : d ≤ 2 ^ boxGrowthIndex ε) :
    ¬ PutinarAtMost boxGenerators d (boxFamily ε (boxGrowthShift (boxGrowthIndex ε))) := by
  rintro ⟨s₀, s, hs₀, hs, hd₀, hweighted, heq⟩
  exact (box_growth_shift_spec (boxGrowthIndex ε)).2.2 ε
    ⟨s₀, s, hs₀, hs, hd₀.trans hd, fun i => (hweighted i).trans hd, heq⟩

/-- Every positive cutoff contains a parameter whose real power cap excludes every
natural degree bound at or below that cap. The shift belongs to one fixed family. -/
theorem box_growth_no_power_bound {C a r : ℝ} (hC : 0 < C) (ha : 0 < a) (hr : 0 < r) :
    ∃ ε : ℝ, 0 < ε ∧ ε < r ∧
      ∀ d : ℕ, (d : ℝ) ≤ C * boxKappa ε (boxGrowthShift (boxGrowthIndex ε)) ^ a →
        ¬ PutinarAtMost boxGenerators d (boxFamily ε (boxGrowthShift (boxGrowthIndex ε))) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨threshold, habove⟩ := eventually_atTop.mp
    ((tendsto_exp_mul_div_rpow_atTop a (Real.log 2) hlog).eventually_gt_atTop (C * (4 : ℝ) ^ a))
  obtain ⟨n, hn⟩ := exists_nat_gt (max 2 (max threshold (1 / r)))
  have hn_two : (2 : ℝ) ≤ (n : ℝ) := (le_max_left _ _).trans hn.le
  have hn_pos : 0 < (n : ℝ) := lt_of_lt_of_le (by norm_num) hn_two
  have hn_inner : max threshold (1 / r) < (n : ℝ) := (le_max_right _ _).trans_lt hn
  have hn_threshold : threshold ≤ (n : ℝ) := (le_max_left _ _).trans hn_inner.le
  have hn_cutoff : 1 / r < (n : ℝ) := (le_max_right _ _).trans_lt hn_inner
  have hn_one : 1 ≤ n :=
    Nat.one_le_cast.mp ((show (1 : ℝ) ≤ 2 by norm_num).trans hn_two)
  have hpow : (2 : ℝ) ^ n = Real.exp (Real.log 2 * (n : ℝ)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : 0 < (2 : ℝ))]
  have hdominance : C * (4 * (n : ℝ)) ^ a < ((2 ^ n : ℕ) : ℝ) := by
    rw [Real.mul_rpow (by norm_num : 0 ≤ (4 : ℝ)) hn_pos.le, ← mul_assoc,
      Nat.cast_pow, Nat.cast_ofNat, hpow]
    exact (lt_div_iff₀ (Real.rpow_pos_of_pos hn_pos a)).mp (habove _ hn_threshold)
  let ε : ℝ := 1 / (n : ℝ)
  have hε_pos : 0 < ε := div_pos (by norm_num) hn_pos
  have hε_lt : ε < r := by
    apply (div_lt_iff₀ hn_pos).mpr
    rw [mul_comm r]
    exact (div_lt_iff₀ hr).mp hn_cutoff
  have hε_small : ε ≤ 1 / 2 := (div_le_iff₀ hn_pos).mpr (by linarith only [hn_two])
  have hε_inv : 1 / ε = (n : ℝ) := one_div_one_div (n : ℝ)
  have hindex : boxGrowthIndex ε = n := box_growth_index_one_div hn_one
  let δ := boxGrowthShift (boxGrowthIndex ε)
  obtain ⟨hδ_pos, hδ_le, _⟩ := box_growth_shift_spec (boxGrowthIndex ε)
  have hκ := box_kappa_bounds hε_pos hε_small hδ_pos hδ_le
  have hκ_nonneg : 0 ≤ boxKappa ε δ :=
    (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hε_pos.le).trans hκ.1
  have hκ_le : boxKappa ε δ ≤ 4 * (n : ℝ) := by
    calc
      boxKappa ε δ ≤ 4 / ε := hκ.2
      _ = 4 * (n : ℝ) := by rw [show 4 / ε = 4 * (1 / ε) by ring, hε_inv]
  have hcap : C * boxKappa ε δ ^ a < ((2 ^ n : ℕ) : ℝ) :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hκ_nonneg hκ_le ha.le) hC.le)
      |>.trans_lt hdominance
  refine ⟨ε, hε_pos, hε_lt, ?_⟩
  intro d hd
  have hdegree : d < 2 ^ n := Nat.cast_lt.mp (hd.trans_lt hcap)
  exact box_growth_no_certificate (ε := ε) (by simpa only [hindex] using hdegree.le)

end

end D5.S3.QuadraticForms.PutinarDegree.BoxGrowth
