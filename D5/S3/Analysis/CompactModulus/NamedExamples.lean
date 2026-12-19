/- GID: D5/S3/Analysis/CompactModulus/NamedExamples
   generality: I
   mirror-B: D5/B/S3/Analysis/CompactModulus/NamedExamples
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: The compact modulus property fails on genuine c₀ and L¹(0,1). -/

module

public import D5.S3.Analysis.CompactModulus.Obstruction
public import Mathlib.Analysis.Normed.Group.ZeroAtInfty
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # The vanishing-sequence and interval counterexamples

Use the coordinate evaluations on c₀ and the integrals over shrinking dyadic
intervals on L¹. The evaluations against the test vectors have the same table
in both spaces.
-/

public section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ENNReal Topology ZeroAtInfty

namespace D5.S3.Analysis.CompactModulus

noncomputable section

/-- Real sequences vanishing at infinity with the supremum norm. -/
abbrev CZero := ZeroAtInftyContinuousMap ℕ ℝ

/-- Coordinate evaluation on the actual normed space c₀. -/
def coordinate (j : ℕ) : StrongDual ℝ CZero :=
  (LinearMap.mkContinuous
    { toFun := fun x => x j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    1 (fun x => by
      change ‖x j‖ ≤ 1 * ‖x‖
      simpa only [one_mul, ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
        ZeroAtInftyContinuousMap.toBCF_apply] using
        x.toBCF.norm_coe_le_norm j))

/-- A prefix of ones followed by zeros. -/
def prefixOnes (m : ℕ) : CZero where
  toFun j := if j ≤ m then 1 else 0
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [cocompact_eq_cofinite, Nat.cofinite_eq_atTop]
    exact tendsto_const_nhds.congr' ((eventually_gt_atTop m).mono fun j hj =>
      (ite_eq_right hj.not_ge).symm)

private theorem prefix_norm (m : ℕ) : ‖prefixOnes m‖ ≤ 1 := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  apply (BoundedContinuousFunction.norm_le zero_le_one).mpr
  intro j
  change ‖(if j ≤ m then 1 else 0 : ℝ)‖ ≤ 1
  split <;> simp

private theorem coordinate_detect (x : CZero) : ∃ j, coordinate j x < 1 := by
  have h := zero_at_infty x
  rw [cocompact_eq_cofinite, Nat.cofinite_eq_atTop] at h
  exact (h.eventually_lt_const zero_lt_one).exists

/-- The explicit rank-one map on c₀, built from all coordinate evaluations. -/
def cZeroOperator : CZero → StrongDual ℝ CZero :=
  rankOne 1 coordinate 0 (prefixOnes 0)

/-- The explicit map on c₀ is weakly continuous and violates the radius-one estimate. -/
theorem cZero_counterexample :
    Continuous (fun x : WeakSpace ℝ CZero => cZeroOperator ((toWeakSpace ℝ CZero).symm x)) ∧
      WeakToStrong cZeroOperator ∧ ¬ HasUnitBallEstimate cZeroOperator :=
  triangular_obstruction zero_lt_one coordinate 0 prefixOnes prefix_norm (by simp)
    (fun m j hj => by change (1 : ℝ) ≤ if j ≤ m then 1 else 0; simp [hj])
    (fun m j hj => ite_eq_right hj.not_ge)
    (fun x _ => coordinate_detect x)

/-- Lebesgue measure restricted to the open unit interval. -/
@[expose] def unitIntervalMeasure : Measure ℝ := volume.restrict (Ioo 0 1)

/-- The actual real L¹ space of the open unit interval. -/
abbrev IntervalL1 := Lp ℝ 1 unitIntervalMeasure

private def endpoint (j : ℕ) : ℝ := (1 / 2) ^ j

private abbrev initialInterval (j : ℕ) : Set ℝ := Ioo 0 (endpoint j)

private abbrev dyadicInterval (m : ℕ) : Set ℝ := Ico (endpoint (m + 1)) (endpoint m)

private theorem endpoint_pos (j : ℕ) : 0 < endpoint j := by unfold endpoint; positivity

private theorem endpoint_antitone : Antitone endpoint :=
  fun _ _ h => pow_right_anti₀ (by norm_num) (by norm_num) h

private theorem endpoint_succ (m : ℕ) : endpoint (m + 1) = endpoint m / 2 := by
  rw [endpoint, pow_succ, ← endpoint]
  ring

private theorem initialInterval_subset (j : ℕ) : initialInterval j ⊆ Ioo (0 : ℝ) 1 :=
  fun _ hx => ⟨hx.1, hx.2.trans_le (by simpa [endpoint] using endpoint_antitone (Nat.zero_le j))⟩

private theorem dyadicInterval_subset (m : ℕ) : dyadicInterval m ⊆ Ioo (0 : ℝ) 1 :=
  fun _ hx => ⟨(endpoint_pos (m + 1)).trans_le hx.1,
    hx.2.trans_le (by simpa [endpoint] using endpoint_antitone (Nat.zero_le m))⟩

private theorem initialInterval_measure (j : ℕ) :
    unitIntervalMeasure (initialInterval j) = ENNReal.ofReal (endpoint j) := by
  rw [unitIntervalMeasure, Measure.restrict_apply measurableSet_Ioo,
    inter_eq_left.mpr (initialInterval_subset j), initialInterval, Real.volume_Ioo, sub_zero]

private theorem dyadicInterval_measure (m : ℕ) :
    unitIntervalMeasure (dyadicInterval m) = ENNReal.ofReal (endpoint (m + 1)) := by
  rw [unitIntervalMeasure, Measure.restrict_apply measurableSet_Ico,
    inter_eq_left.mpr (dyadicInterval_subset m), dyadicInterval, Real.volume_Ico]
  congr 1
  rw [endpoint_succ]
  ring

/-- The normalized indicator of the half-open dyadic interval at index m. -/
def dyadicIndicator (m : ℕ) : IntervalL1 :=
  indicatorConstLp 1 (s := dyadicInterval m) measurableSet_Ico
    (by rw [dyadicInterval_measure]; exact ENNReal.ofReal_ne_top) (endpoint (m + 1))⁻¹

/-- Integration over the open initial dyadic interval at index j. -/
def initialIntegral (j : ℕ) : StrongDual ℝ IntervalL1 :=
  (L1.integralCLM (μ := unitIntervalMeasure.restrict (initialInterval j))).comp
    (LpToLpRestrictCLM ℝ ℝ ℝ unitIntervalMeasure 1 (initialInterval j))

private theorem initialIntegral_apply (j : ℕ) (x : IntervalL1) :
    initialIntegral j x = ∫ t in initialInterval j, x t ∂unitIntervalMeasure := by
  change L1.integralCLM (LpToLpRestrictCLM ℝ ℝ ℝ unitIntervalMeasure 1 (initialInterval j) x) = _
  rw [← L1.integral_eq, L1.integral_eq_integral]
  exact integral_congr_ae (LpToLpRestrictCLM_coeFn ℝ (initialInterval j) x)

private theorem dyadic_norm (m : ℕ) : ‖dyadicIndicator m‖ = 1 := by
  rw [dyadicIndicator, norm_indicatorConstLp (by norm_num) (by simp)]
  simp only [ENNReal.toReal_one, div_one, Real.rpow_one, measureReal_def, dyadicInterval_measure,
    ENNReal.toReal_ofReal (endpoint_pos _).le, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (endpoint_pos _))]
  exact inv_mul_cancel₀ (endpoint_pos _).ne'

private theorem dyadic_pair (m j : ℕ) : initialIntegral j (dyadicIndicator m) =
    if j ≤ m then 1 else 0 := by
  rw [initialIntegral_apply, dyadicIndicator, setIntegral_indicatorConstLp measurableSet_Ioo]
  split
  · rename_i hj
    have hsub : dyadicInterval m ⊆ initialInterval j := fun _ ht =>
      ⟨(endpoint_pos (m + 1)).trans_le ht.1, ht.2.trans_le (endpoint_antitone hj)⟩
    rw [inter_eq_left.mpr hsub, smul_eq_mul, measureReal_def, dyadicInterval_measure,
      ENNReal.toReal_ofReal (endpoint_pos _).le, mul_inv_cancel₀ (endpoint_pos _).ne']
  · rename_i hj
    have hdisj : Disjoint (dyadicInterval m) (initialInterval j) := by
      refine Set.disjoint_left.mpr fun t ht hs => ?_
      exact (hs.2.trans_le ((endpoint_antitone (by omega : m + 1 ≤ j)).trans ht.1)).false
    simp [hdisj.inter_eq]

private theorem initialIntegral_detect (x : IntervalL1) :
    ∃ j, initialIntegral j x < 1 := by
  have hm : Tendsto (unitIntervalMeasure ∘ initialInterval) atTop (𝓝 0) := by
    have he : Tendsto endpoint atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [Function.comp_def, initialInterval_measure] using
      (ENNReal.continuous_ofReal.tendsto 0).comp he
  have hx : Integrable x unitIntervalMeasure := (memLp_one_iff_integrable.mp (Lp.memLp x))
  simpa only [initialIntegral_apply] using
    ((hx.tendsto_setIntegral_nhds_zero hm).eventually_lt_const zero_lt_one).exists

/-- The explicit rank-one map on L¹(0,1), built from integrals over the initial intervals. -/
def intervalL1Operator : IntervalL1 → StrongDual ℝ IntervalL1 :=
  rankOne 1 initialIntegral 0 (dyadicIndicator 0)

/-- The explicit map on L¹(0,1) is weakly continuous and violates the radius-one estimate. -/
theorem intervalL1_counterexample :
    Continuous (fun x : WeakSpace ℝ IntervalL1 =>
      intervalL1Operator ((toWeakSpace ℝ IntervalL1).symm x)) ∧
      WeakToStrong intervalL1Operator ∧ ¬ HasUnitBallEstimate intervalL1Operator :=
  triangular_obstruction zero_lt_one initialIntegral 0 dyadicIndicator
    (fun m => (dyadic_norm m).le) (by simp)
    (fun m j hj => by rw [dyadic_pair, ite_eq_left hj])
    (fun m j hj => by rw [dyadic_pair, ite_eq_right hj.not_ge])
    (fun x _ => initialIntegral_detect x)

/-- Both Banach spaces named in Kasyanov's Problem 1 fail the universal property. -/
theorem named_spaces :
    ¬ UniversalCompactModulus CZero ∧ ¬ UniversalCompactModulus IntervalL1 :=
  ⟨not_universal_of_no_unit_ball_estimate cZero_counterexample.2.1 cZero_counterexample.2.2,
    not_universal_of_no_unit_ball_estimate intervalL1_counterexample.2.1
      intervalL1_counterexample.2.2⟩

end

end D5.S3.Analysis.CompactModulus
