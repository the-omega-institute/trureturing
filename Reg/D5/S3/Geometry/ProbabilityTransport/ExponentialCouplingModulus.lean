import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import Reg.D5.S3.Analytic.Probability.CompactStrassenAuditSupport
import D5.S3.Geometry.ProbabilityTransport.ExponentialCouplingModulus
import Mathlib.Analysis.SpecialFunctions.Log.Monotone

/-! Full-hypothesis nonvacuity and source-bound audit evidence for exponential observations. -/

namespace Reg.D5.S3.Geometry.ProbabilityTransport.ExponentialCouplingModulus

open MeasureTheory Set Filter Topology
open _root_.ExponentialCouplingModulus
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

noncomputable section

/-- A full tail-hypothesis witness, on the existing real Borel measure carrier. -/
def witnessCDF : StieltjesFunction ℝ where
  toFun x := 1 - Real.exp 1 * (Real.log (max (Real.exp 1) x) / max (Real.exp 1) x)
  mono' := by
    intro x y hxy
    have h := Real.log_div_self_antitoneOn
      (a := max (Real.exp 1) x) (b := max (Real.exp 1) y)
      (show max (Real.exp 1) x ∈ Ici (Real.exp 1) by exact le_max_left (Real.exp 1) x)
      (show max (Real.exp 1) y ∈ Ici (Real.exp 1) by exact le_max_left (Real.exp 1) y)
      (max_le_max_left _ hxy)
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left h (Real.exp_pos 1).le) 1
  right_continuous' x := by
    apply Continuous.continuousWithinAt
    refine continuous_const.sub (continuous_const.mul ?_)
    have hp : ∀ y : ℝ, 0 < max (Real.exp 1) y :=
      fun y => (Real.exp_pos 1).trans_le (le_max_left _ _)
    exact ((continuous_const.max continuous_id).log (fun y => (hp y).ne')).div
      (continuous_const.max continuous_id) (fun y => (hp y).ne')

theorem witness_cdf_bot : Tendsto witnessCDF atBot (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_le_atBot (Real.exp 1)] with x hx
  change (0 : ℝ) = 1 - Real.exp 1 * (Real.log (max (Real.exp 1) x) / max (Real.exp 1) x)
  rw [max_eq_left hx, Real.log_exp]
  field_simp
  ring

theorem witness_cdf_top : Tendsto witnessCDF atTop (𝓝 1) := by
  have h : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h' := (tendsto_const_nhds (x := (1 : ℝ))).sub (h.const_mul (Real.exp 1))
  simp only [mul_zero, sub_zero] at h'
  apply h'.congr'
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
  change 1 - Real.exp 1 * (Real.log x / x) =
    1 - Real.exp 1 * (Real.log (max (Real.exp 1) x) / max (Real.exp 1) x)
  rw [max_eq_right hx]

def witnessLaw : Measure ℝ := witnessCDF.measure

instance witness_probability : IsProbabilityMeasure witnessLaw :=
  witnessCDF.isProbabilityMeasure witness_cdf_bot witness_cdf_top

theorem witness_support : witnessLaw (Iio 0) = 0 := by
  have he : witnessLaw (Iic 0) = 0 := by
    rw [witnessLaw, witnessCDF.measure_Iic witness_cdf_bot]
    change ENNReal.ofReal ((1 - Real.exp 1 *
      (Real.log (max (Real.exp 1) 0) / max (Real.exp 1) 0)) - 0) = 0
    rw [max_eq_left (Real.exp_pos 1).le, Real.log_exp, sub_zero]
    have h : 1 - Real.exp 1 * (1 / Real.exp 1) = 0 := by field_simp; ring
    rw [h, ENNReal.ofReal_zero]
  exact measure_mono_null Iio_subset_Iic_self he

theorem witness_tail {R : ℝ} (hR : Real.exp 1 ≤ R) :
    witnessLaw.real (Ioi R) = Real.exp 1 * (Real.log R / R) := by
  have hR0 : 0 < R := (Real.exp_pos 1).trans_le hR
  have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hlog : 0 ≤ Real.log R := Real.log_nonneg ((le_of_lt he1).trans hR)
  rw [Measure.real, witnessLaw, witnessCDF.measure_Ioi witness_cdf_top]
  change (ENNReal.ofReal (1 - (1 - Real.exp 1 *
    (Real.log (max (Real.exp 1) R) / max (Real.exp 1) R)))).toReal = _
  rw [max_eq_right hR]
  have heq : 1 - (1 - Real.exp 1 * (Real.log R / R)) =
      Real.exp 1 * (Real.log R / R) := by ring
  rw [heq, ENNReal.toReal_ofReal (by positivity)]

theorem witness_tail_limit :
    Tendsto (fun R : ℝ => witnessLaw.real (Ioi R) / (Real.log R / R))
      atTop (𝓝 (Real.exp 1)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with R hR
  have hR0 : 0 < R := (Real.exp_pos 1).trans_le hR
  have hR1 : 1 < R := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hR
  rw [witness_tail hR, mul_div_cancel_right₀ _ (div_pos (Real.log_pos hR1) hR0).ne']

theorem full_hypothesis_witness (β c : ℝ) (hβ : 0 ≤ β) (hc : 0 < c) :
    IsProbabilityMeasure witnessLaw ∧ witnessLaw (Iio 0) = 0 ∧
    0 < Real.exp 1 ∧ 0 ≤ β ∧ 0 < c ∧
    Measurable (fun x : ℝ => Real.exp (-β * x)) ∧
    (∀ x : ℝ, 0 ≤ x → 1 * Real.exp (-β * x) ≤ Real.exp (-β * x) ∧
      Real.exp (-β * x) ≤ 1 * Real.exp (-β * x)) ∧
    Tendsto (fun R : ℝ => witnessLaw.real (Ioi R) / (Real.log R / R))
      atTop (𝓝 (Real.exp 1)) := by
  exact ⟨inferInstance, witness_support, Real.exp_pos 1, hβ, hc,
    by fun_prop, by intros; simp, witness_tail_limit⟩

namespace Cutoff

abbrev signature : Signature where
  Params := Unit
  State _ := Measure (ℝ × ℝ)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ => transportDistance) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 2) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := source_law% ExponentialCouplingModulus.asymmetric_cutoff_bound
    replacing (@transportDistance)
    with (r.readout () ())

theorem source_bridge : (type_of% @asymmetric_cutoff_bound) ↔ arena.Law actual := Iff.rfl

theorem actual_law : arena.Law actual := source_bridge.mp (@asymmetric_cutoff_bound)

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hcoup : CostTransport.IsCoupling (Measure.dirac ((0 : ℝ), (0 : ℝ)))
      (Measure.dirac (0 : ℝ)) (Measure.dirac (0 : ℝ)) := by
    constructor
    · exact Measure.map_dirac (f := Prod.fst) _
    · exact Measure.map_dirac (f := Prod.snd) _
  have hi := h (μ := Measure.dirac (0 : ℝ)) (π := Measure.dirac ((0 : ℝ), (0 : ℝ)))
    (b := fun _ => 1) (β := 0) (c := 1) (L := 1) (U := 1) (r := 0) (s := 0) (t := 1)
    hcoup (by simp) measurable_const (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by intros; simp) (by norm_num) (by norm_num)
  norm_num [rejected, realize, observationCost, observationKernel, integral_dirac] at hi

theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, Measure.dirac ((0 : ℝ), (1 : ℝ)), ?_⟩
  norm_num [actual, realize, transportDistance, clippedDistance, integral_dirac]

def source_registration : Registration arena (type_of% @asymmetric_cutoff_bound) where
  actual := actual
  bridge := source_bridge
  variation := ⟨actual_law, rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected,
    fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩,
    fun e => nomatch e⟩
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@asymmetric_cutoff_bound) (Realization signature) (Type) Unit := {
  unitName := `Reg.D5.S3.Geometry.ProbabilityTransport.ExponentialCouplingModulus.Cutoff.unit
  realizationName :=
    `Reg.D5.S3.Geometry.ProbabilityTransport.ExponentialCouplingModulus.Cutoff.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ => transportDistance) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := some (Measure (ℝ × ℝ))
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.ExponentialCouplingModulus
    definition := none
    coordinates := #[]
    readouts := #[
      { path := #["body", "body", "body", "body", "body", "body", "body",
          "body", "body", "body", "body", "body", "body", "body",
          "body", "body", "body", "body", "body", "body", "body",
          "fn", "arg", "fn"]
        stateBinder := 0
        functionOperand := true
        stateOperand := none
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Cutoff

namespace Quantile

abbrev signature : Signature where
  Params := Unit
  State _ := Measure ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ → ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ => Measure.quantile) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := source_law% ExponentialCouplingModulus.tail_quantile_uniform_lower
    replacing (@Measure.quantile)
    with (r.readout () ())

theorem source_bridge : (type_of% @tail_quantile_uniform_lower) ↔ arena.Law actual := Iff.rfl

theorem actual_law : arena.Law actual := source_bridge.mp (@tail_quantile_uniform_lower)

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hi := h (μ := witnessLaw) (K := Real.exp 1) (η := 1/2)
    (Real.exp_pos 1) witness_tail_limit (by norm_num) (by norm_num)
  have he : ∀ᶠ R : ℝ in atTop, False := by
    filter_upwards [hi, eventually_gt_atTop (0 : ℝ)] with R hR hR0
    have hR' := hR (1/2) (by constructor <;> norm_num)
    norm_num [rejected, realize] at hR'
    linarith
  obtain ⟨R, hR⟩ := he.exists
  exact hR

theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), Measure.dirac (0 : ℝ), Measure.dirac (1 : ℝ), ?_⟩
  intro heq
  have h0 : Measure.quantile (Measure.dirac (0 : ℝ)) (1/2) ≤ 0 := by
    rw [Measure.quantile_le_iff (by constructor <;> norm_num)]
    norm_num
  have h1 : ¬Measure.quantile (Measure.dirac (1 : ℝ)) (1/2) ≤ 0 := by
    rw [Measure.quantile_le_iff (by constructor <;> norm_num)]
    norm_num
  change Measure.quantile (Measure.dirac (0 : ℝ)) = Measure.quantile (Measure.dirac (1 : ℝ)) at heq
  rw [heq] at h0
  exact h1 h0

def source_registration : Registration arena (type_of% @tail_quantile_uniform_lower) where
  actual := actual
  bridge := source_bridge
  variation := ⟨actual_law, rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected,
    fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩,
    fun e => nomatch e⟩
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@tail_quantile_uniform_lower) (Realization signature) (Type) Unit := {
  unitName := `Reg.D5.S3.Geometry.ProbabilityTransport.ExponentialCouplingModulus.Quantile.unit
  realizationName :=
    `Reg.D5.S3.Geometry.ProbabilityTransport.ExponentialCouplingModulus.Quantile.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ => Measure.quantile) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := some (Measure ℝ)
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.ExponentialCouplingModulus
    definition := none
    coordinates := #[]
    readouts := #[
      { path := #["body", "body", "body", "body", "body", "body", "body",
          "body", "fn", "arg", "body", "body", "body", "arg",
          "fn", "fn"]
        stateBinder := 0
        functionOperand := true
        stateOperand := none
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Quantile

namespace Reflection

abbrev signature : Signature where
  Params := Unit
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ => Real.exp) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law f := ∀ {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {b : ℝ → ℝ} {K β c L U η : ℝ},
    Measurable b → 0 < K → 0 ≤ β → 0 < c → 0 < L → 0 < U →
    (∀ x, 0 ≤ x → L * Real.exp (-β * x) ≤ b x ∧
      b x ≤ U * Real.exp (-β * x)) →
    Tendsto (fun R : ℝ => μ.real (Ioi R) / (Real.log R / R)) atTop (𝓝 K) →
    0 < η → η < 1 →
    ∀ᶠ R : ℝ in atTop,
      IsProbabilityMeasure (reflectedTailCoupling μ R) ∧
      CostTransport.IsCoupling (reflectedTailCoupling μ R) μ μ ∧
      observationCost b c (reflectedTailCoupling μ R) ≤
        U ^ 2 / 2 * μ.real (Ioi R) * f.readout () () (-(1-η) *
          (Real.sqrt β + Real.sqrt (β + 2*c)) ^ 2 * R) ∧
      transportDistance (reflectedTailCoupling μ R) = μ.real (Ioi R) *
        ∫ u in Ioo (0 : ℝ) 1,
          min 1 |Measure.quantile (ProbabilityTheory.cond μ (Ioi R)) u -
            Measure.quantile (ProbabilityTheory.cond μ (Ioi R)) (1-u)|

theorem source_bridge : (type_of% @tail_reflection_bound) ↔ arena.Law actual := Iff.rfl

theorem actual_law : arena.Law actual := source_bridge.mp (@tail_reflection_bound)

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hi := h (μ := witnessLaw) (b := fun _ => 1) (K := Real.exp 1)
    (β := 0) (c := 1) (L := 1) (U := 1) (η := 1/2) measurable_const
    (Real.exp_pos 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intros; simp) witness_tail_limit (by norm_num) (by norm_num)
  have hfalse : ∀ᶠ R : ℝ in atTop, False := by
    filter_upwards [hi, eventually_ge_atTop (Real.exp 1)] with R hR hRe
    have hR0 := (Real.exp_pos 1).trans_le hRe
    have hR1 := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hRe
    have hmass : 0 < witnessLaw.real (Ioi R) := by
      rw [witness_tail hRe]
      exact mul_pos (Real.exp_pos 1) (div_pos (Real.log_pos hR1) hR0)
    have hnonneg : 0 ≤ observationCost (fun _ : ℝ => 1) 1
        (reflectedTailCoupling witnessLaw R) := by
      apply integral_nonneg
      intro p
      dsimp [observationKernel]
      positivity
    have hb := hR.2.2.1
    norm_num [rejected, realize] at hb
    nlinarith
  obtain ⟨R, hR⟩ := hfalse.exists
  exact hR

theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  change Real.exp 0 ≠ Real.exp 1
  exact Real.exp_injective.ne zero_ne_one

def source_registration : Registration arena (type_of% @tail_reflection_bound) where
  actual := actual
  bridge := source_bridge
  variation := ⟨actual_law, rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected,
    fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩,
    fun e => nomatch e⟩
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@tail_reflection_bound) (Realization signature) (Type) Unit := {
  unitName := `Reg.D5.S3.Geometry.ProbabilityTransport.ExponentialCouplingModulus.Reflection.unit
  realizationName :=
    `Reg.D5.S3.Geometry.ProbabilityTransport.ExponentialCouplingModulus.Reflection.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ => Real.exp) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := some ℝ
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.ExponentialCouplingModulus
    definition := none
    coordinates := #[]
    readouts := #[
      { path := #["body", "body", "body", "body", "body", "body", "body",
          "body", "body", "body", "body", "body", "body", "body",
          "body", "body", "body", "body", "body", "fn", "arg",
          "body", "arg", "arg", "fn", "arg", "arg", "arg",
          "fn"]
        stateBinder := 0
        functionOperand := true
        stateOperand := none
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Reflection

namespace DistanceLimit

abbrev arena : Arena where
  signature := Cutoff.signature
  Law r := source_law% ExponentialCouplingModulus.tail_reflection_distance_limit
    replacing (@transportDistance) with (r.readout () ())

theorem source_bridge : (type_of% @tail_reflection_distance_limit) ↔
    arena.Law Cutoff.actual := Iff.rfl

def rejected : Realization Cutoff.signature :=
  realize Cutoff.signature (fun _ _ _ => 0) (fun e => nomatch e)

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hi := h (μ := witnessLaw) (K := Real.exp 1) (Real.exp_pos 1) witness_tail_limit
  change Tendsto (fun R : ℝ => 0 / witnessLaw.real (Ioi R)) atTop (𝓝 (1 : ℝ)) at hi
  simp only [zero_div] at hi
  have h0 : Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  exact zero_ne_one (tendsto_nhds_unique h0 hi)

def source_registration : Registration arena (type_of% @tail_reflection_distance_limit) where
  actual := Cutoff.actual
  bridge := source_bridge
  variation := ⟨source_bridge.mp (@tail_reflection_distance_limit), rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected,
    fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩,
    fun e => nomatch e⟩
  dependence := Cutoff.dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@tail_reflection_distance_limit) (Realization Cutoff.signature) (Type) Unit := {
  unitName := `Reg.D5.S3.Geometry.ProbabilityTransport.ExponentialCouplingModulus.DistanceLimit.unit
  realizationName :=
    `Reg.D5.S3.Geometry.ProbabilityTransport.ExponentialCouplingModulus.DistanceLimit.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Cutoff.signature (fun _ _ => transportDistance) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := some (Measure (ℝ × ℝ))
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.ExponentialCouplingModulus
    definition := none
    coordinates := #[]
    readouts := #[
      { path := #["body", "body", "body", "body", "body", "fn", "fn",
          "arg", "body", "fn", "arg", "fn"]
        stateBinder := 0
        functionOperand := true
        stateOperand := none
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end DistanceLimit

#print axioms full_hypothesis_witness
#print axioms Cutoff.source_registration
#print axioms Quantile.source_registration
#print axioms Reflection.source_registration
#print axioms DistanceLimit.source_registration

end
end Reg.D5.S3.Geometry.ProbabilityTransport.ExponentialCouplingModulus
