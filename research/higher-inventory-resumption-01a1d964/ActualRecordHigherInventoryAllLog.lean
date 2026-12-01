/- GID: D5/S3/Arith/Robin/PriceRecord/ActualRecordHigherInventoryAllLog
   generality: I
   mirror-B: D5/B/S3/Arith/Robin/PriceRecord/ActualRecordHigherInventoryAllLog
   mirror-E: none(waiver:general-asymptotic-analysis)
   anchors: []
   utility: none
   digest: Uniform all-real-log convergence of the full actual higher coordinate mismatch. -/

import D5.S3.Arith.Robin.PriceRecord.ActualRecordAllLogBudgetRemainder
import D5.S3.Arith.Robin.PriceRecord.ActualHigherInventoryCoercivity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

namespace D5.S3.Arith.Robin.PriceRecord.ActualRecordHigherInventoryAllLog

open Filter Real
open scoped Topology
open D5.S3.Arith.GoldenResourceOptimalInteger
open D5.S3.Arith.GoldenResource.ActualReserve.ActualReservePrimeMask (actualDefect)
open D5.S3.Arith.Robin.PriceRecord.ActualRecordHigherLayerResidual (completeFirstLayerLoss)
open D5.S3.Arith.Robin.PriceRecord.CompleteHigherInventoryDuality (coordinateWeight)
open D5.S3.Arith.Robin.PriceRecord.CanonicalRecordPowerDefect (higherInventoryMismatch)
open D5.S3.Arith.Robin.PriceRecord.ActualHigherInventoryCoercivity (actual_complete_higher_inventory_coercivity)
open D5.S3.Arith.Robin.PriceRecord.ActualRecordAllLogBudgetRemainder (actual_record_all_real_log_residual)

private theorem inventory_mismatch_nonneg (X : ℝ) (n : ℕ) :
    0 ≤ higherInventoryMismatch X n := by
  unfold higherInventoryMismatch coordinateWeight
  exact Finset.sum_nonneg (fun c _ => Real.log_natCast_nonneg c.1)

/- Exact normalization of the supplied finite L1 estimate. All real exponents,
   including negative ones, are handled at the positive base log X. -/
private theorem normalized_inventory_bound {X : ℝ} (hX : exp 2 ≤ X)
    (n : ℕ) (hn : 1 ≤ n) (a : ℝ) :
    let R := actualDefect X n - completeFirstLayerLoss X n
    Real.rpow (log X) a * higherInventoryMismatch X n / sqrt X ≤
      1000 * (sqrt (sqrt X * Real.rpow (log X) (2 * a + 2) * R) +
        sqrt X * Real.rpow (log X) (a + 1) * R +
        Real.rpow (log X) (a + 2) / sqrt X) := by
  have hX0 : 0 < X := (exp_pos 2).trans_le hX
  have hL : 2 ≤ log X := (le_log_iff_exp_le hX0).mpr hX
  have hL0 : 0 < log X := by linarith
  have hs : 0 < sqrt X := sqrt_pos.mpr hX0
  have hw : 0 ≤ Real.rpow (log X) a := Real.rpow_nonneg hL0.le a
  let R := actualDefect X n - completeFirstLayerLoss X n
  have hfinite : higherInventoryMismatch X n ≤
      1000 * (X ^ (3 / 4 : ℝ) * log X * sqrt R +
        X * log X * R + log X ^ 2) :=
    (actual_complete_higher_inventory_coercivity hX n hn).2
  have hlogOne : Real.rpow (log X) (a + 1) =
      Real.rpow (log X) a * log X :=
    Real.rpow_add_one hL0.ne' a
  have hlogTwo : Real.rpow (log X) (a + 2) =
      Real.rpow (log X) a * log X ^ 2 := by
    rw [Real.rpow_add hL0, Real.rpow_two]
  have hlogSquare : Real.rpow (log X) (2 * a + 2) =
      (Real.rpow (log X) a * log X) ^ 2 := by
    calc
      _ = Real.rpow (log X) ((a + 1) * 2) := by congr 1 <;> ring
      _ = (Real.rpow (log X) (a + 1)) ^ 2 := by
        rw [Real.rpow_mul hL0.le, Real.rpow_two]
      _ = _ := by rw [hlogOne]
  have hpower : sqrt X * sqrt (sqrt X) = X ^ (3 / 4 : ℝ) := by
    have hinner : sqrt (sqrt X) = X ^ ((1 / 2 : ℝ) * (1 / 2)) := by
      rw [Real.rpow_mul hX0.le (1 / 2) (1 / 2)]
      simp only [Real.sqrt_eq_rpow]
    calc
      sqrt X * sqrt (sqrt X) =
          X ^ (1 / 2 : ℝ) * X ^ ((1 / 2 : ℝ) * (1 / 2)) :=
        congrArg₂ (· * ·) (Real.sqrt_eq_rpow X) hinner
      _ = X ^ ((1 / 2 : ℝ) + (1 / 2) * (1 / 2)) :=
        (Real.rpow_add hX0 _ _).symm
      _ = _ := by
        rw [show (1 / 2 : ℝ) + (1 / 2) * (1 / 2) = 3 / 4 by norm_num]
  have hfirst :
      Real.rpow (log X) a * (X ^ (3 / 4 : ℝ) * log X * sqrt R) / sqrt X =
        sqrt (sqrt X * Real.rpow (log X) (2 * a + 2) * R) := by
    rw [hlogSquare,
      Real.sqrt_mul
        (mul_nonneg (sqrt_nonneg X)
          (sq_nonneg (Real.rpow (log X) a * log X))) R,
      Real.sqrt_mul (sqrt_nonneg X) ((Real.rpow (log X) a * log X) ^ 2),
      Real.sqrt_sq (mul_nonneg hw hL0.le), ← hpower]
    field_simp [hs.ne']
    <;> ring
  have hsecond :
      Real.rpow (log X) a * (X * log X * R) / sqrt X =
        sqrt X * Real.rpow (log X) (a + 1) * R := by
    rw [hlogOne]
    calc
      _ = Real.rpow (log X) a * ((sqrt X) ^ 2 * log X * R) / sqrt X := by
        rw [Real.sq_sqrt hX0.le]
      _ = _ := by field_simp [hs.ne'] <;> ring
  have hthird : Real.rpow (log X) a * log X ^ 2 / sqrt X =
      Real.rpow (log X) (a + 2) / sqrt X := by
    rw [hlogTwo]
  calc
    Real.rpow (log X) a * higherInventoryMismatch X n / sqrt X ≤
        Real.rpow (log X) a *
          (1000 * (X ^ (3 / 4 : ℝ) * log X * sqrt R +
            X * log X * R + log X ^ 2)) / sqrt X :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hfinite hw) hs.le
    _ = 1000 *
        (Real.rpow (log X) a * (X ^ (3 / 4 : ℝ) * log X * sqrt R) / sqrt X +
          Real.rpow (log X) a * (X * log X * R) / sqrt X +
          Real.rpow (log X) a * log X ^ 2 / sqrt X) := by ring
    _ = _ := by rw [hfirst, hsecond, hthird]

/-- One threshold, chosen before every original integer and every original
positive price, controls the full weighted higher coordinate symmetric
difference at the original clock X = log m. No support or exponent cap is
imposed on the actual inventory, and canonical occupancy remains strict. -/
theorem actual_record_all_real_log_higher_inventory :
    ∀ a : ℝ, ∀ ε : ℝ, 0 < ε →
      ∃ X0 : ℝ, 1 < X0 ∧
        ∀ m : ℕ, 2 ≤ m → ∀ mu : ℝ, 0 < mu →
          (∀ k : ℕ, 0 < k → k < m →
            goldenResourceObjective mu k < goldenResourceObjective mu m) →
          X0 ≤ log (m : ℝ) →
          let X := log (m : ℝ)
          0 ≤ Real.rpow (log X) a * higherInventoryMismatch X m / sqrt X ∧
          Real.rpow (log X) a * higherInventoryMismatch X m / sqrt X < ε := by
  intro a ε hε
  let δ : ℝ := ε / 3000
  have hδ : 0 < δ := div_pos hε (by norm_num)
  obtain ⟨B₁, _, hB₁⟩ := actual_record_all_real_log_residual
    (2 * a + 2) (δ ^ 2) (sq_pos_of_pos hδ)
  obtain ⟨B₂, _, hB₂⟩ := actual_record_all_real_log_residual (a + 1) δ hδ
  have htail : Tendsto
      (fun X : ℝ => Real.rpow (log X) (a + 2) / sqrt X) atTop (𝓝 0) := by
    simpa only [← Real.sqrt_eq_rpow] using
      (_root_.isLittleO_log_rpow_rpow_atTop (a + 2)
        (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
  have htailSmall : ∀ᶠ X : ℝ in atTop,
      Real.rpow (log X) (a + 2) / sqrt X < δ :=
    (tendsto_order.mp htail).2 δ hδ
  obtain ⟨B₃, hB₃⟩ := eventually_atTop.mp htailSmall
  refine ⟨max 2 (max (exp 2) (max B₁ (max B₂ B₃))),
    lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro m hm mu hmu hrecord hlarge
  rcases max_le_iff.mp hlarge with ⟨hclock2, hlarge⟩
  rcases max_le_iff.mp hlarge with ⟨hX, hlarge⟩
  rcases max_le_iff.mp hlarge with ⟨hB₁m, hlarge⟩
  rcases max_le_iff.mp hlarge with ⟨hB₂m, hB₃m⟩
  let X := log (m : ℝ)
  have hX1 : 1 < X := lt_of_lt_of_le (by norm_num) hclock2
  have hL0 : 0 < log X := log_pos hX1
  have hfirstSmall := hB₁ m hm mu hmu hrecord hB₁m
  have hsecondSmall := hB₂ m hm mu hmu hrecord hB₂m
  have hsqrtSmall :
      sqrt (sqrt X * Real.rpow (log X) (2 * a + 2) *
        (actualDefect X m - completeFirstLayerLoss X m)) < δ :=
    (Real.sqrt_lt hfirstSmall.1 hδ.le).mpr hfirstSmall.2
  have hlastSmall : Real.rpow (log X) (a + 2) / sqrt X < δ := hB₃ X hB₃m
  change 0 ≤ Real.rpow (log X) a * higherInventoryMismatch X m / sqrt X ∧
    Real.rpow (log X) a * higherInventoryMismatch X m / sqrt X < ε
  refine ⟨div_nonneg
    (mul_nonneg (Real.rpow_nonneg hL0.le a) (inventory_mismatch_nonneg X m))
    (sqrt_nonneg X), ?_⟩
  calc
    Real.rpow (log X) a * higherInventoryMismatch X m / sqrt X ≤
        1000 *
          (sqrt (sqrt X * Real.rpow (log X) (2 * a + 2) *
              (actualDefect X m - completeFirstLayerLoss X m)) +
            sqrt X * Real.rpow (log X) (a + 1) *
              (actualDefect X m - completeFirstLayerLoss X m) +
            Real.rpow (log X) (a + 2) / sqrt X) :=
      normalized_inventory_bound hX m (by omega) a
    _ < 1000 * (δ + δ + δ) :=
      mul_lt_mul_of_pos_left
        (add_lt_add (add_lt_add hsqrtSmall hsecondSmall.2) hlastSmall) (by norm_num)
    _ = ε := by dsimp [δ]; ring

end D5.S3.Arith.Robin.PriceRecord.ActualRecordHigherInventoryAllLog
