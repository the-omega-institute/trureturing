import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Strict convexity and uniqueness depend on the actual inverse norm of each design. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness

open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness
  (legalRatios normalizedCost normalizedCost_strictConvex three_anchored_unique_optimum
    three_design_unique_quadratic_gap three_design_uniform_quadratic_gap
    three_design_scale_dependent_quadratic_gap endpoint_coefficient_69_fails)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredOptimalSampling
  (optimal_three_anchored_ratios)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingStability (samplingMatrix)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Set
open scoped Matrix.Norms.Operator

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℝ (fun _ => ℝ × ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature
    (fun _ t z => Real.pi * (t ^ 3 * ‖(samplingMatrix (![z.1, z.2] : Fin 2 → ℝ) t)⁻¹‖))
    (fun e => nomatch e)

private def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def designs : Set (ℝ × ℝ) := {z | 0 < z.1 ∧ z.1 < z.2 ∧ z.2 ≤ 1}

private def arena : Arena where
  signature := signature
  Law R := ∀ {t : ℝ}, t ∈ Ioc (0 : ℝ) 1 →
    let cost := R.readout () t
    let designs : Set (ℝ × ℝ) := {z | 0 < z.1 ∧ z.1 < z.2 ∧ z.2 ≤ 1}
    StrictConvexOn ℝ (Ioo 0 1) (fun x => cost (x, 1)) ∧
      ∃! z, z ∈ designs ∧ IsMinOn cost designs z

private theorem zero_rejected : ¬ arena.Law zeroReadout := by
  intro h
  have hconvex := (h (t := 1) (by norm_num)).1
  have hquarter : (1 / 4 : ℝ) ∈ Ioo 0 1 := by norm_num
  have hthree : (3 / 4 : ℝ) ∈ Ioo 0 1 := by norm_num
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hsum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hlt := hconvex.2 hquarter hthree (by norm_num) hhalf hhalf hsum
  change (0 : ℝ) < (1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * 0 at hlt
  norm_num at hlt

theorem dependence : ObservationalDependence signature actual := by
  intro _
  have h := optimal_three_anchored_ratios (t := 1) (by norm_num)
  change (∃ z ∈ designs, IsMinOn (actual.readout () 1) designs z) ∧ _ at h
  obtain ⟨z, hz, hmin⟩ := h.1
  refine ⟨1, z, (2 / 3, 1), ?_⟩
  intro he
  have hbase : IsMinOn (actual.readout () 1) designs (2 / 3, 1) := by
    intro u hu
    change actual.readout () 1 (2 / 3, 1) ≤ actual.readout () 1 u
    rw [← he]
    exact hmin hu
  have hbase_mem : ((2 / 3 : ℝ), (1 : ℝ)) ∈ designs := by norm_num [designs]
  have hbad := (h.2 (2 / 3, 1) hbase_mem hbase).2
  norm_num at hbad

def family : Registration arena (type_of% @three_anchored_unique_optimum) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@three_anchored_unique_optimum, zeroReadout, zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual zeroReadout zero_rejected
  dependence := dependence

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@three_anchored_unique_optimum) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness.three_anchored_unique_optimum.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


private abbrev normalizedSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℝ (fun _ => ℝ) (fun _ => ℝ)

private def normalizedActual : Realization normalizedSignature :=
  realize normalizedSignature (fun _ => normalizedCost) (fun e => nomatch e)

private def normalizedZero : Realization normalizedSignature :=
  realize normalizedSignature (fun _ _ _ => 0) (fun e => nomatch e)

private def normalizedArena : Arena where
  signature := normalizedSignature
  Law R := ∀ {t : ℝ}, t ∈ Ioc 0 1 →
    StrictConvexOn ℝ (Ioo 0 1) (R.readout () t)

private theorem normalized_zero_rejected : ¬ normalizedArena.Law normalizedZero := by
  intro h
  have ht : (1 : ℝ) ∈ Ioc 0 1 := by norm_num
  have hx : (1 / 4 : ℝ) ∈ Ioo 0 1 := by norm_num
  have hy : (3 / 4 : ℝ) ∈ Ioo 0 1 := by norm_num
  have halfPos : (0 : ℝ) < 1 / 2 := by norm_num
  have hbad := (h ht).2 hx hy (by norm_num) halfPos halfPos (by norm_num)
  norm_num [normalizedZero, realize] at hbad

private theorem normalized_dependence : ObservationalDependence normalizedSignature normalizedActual := by
  intro _
  have ht : (1 : ℝ) ∈ Ioc 0 1 := by norm_num
  have hx : (1 / 4 : ℝ) ∈ Ioo 0 1 := by norm_num
  have hy : (3 / 4 : ℝ) ∈ Ioo 0 1 := by norm_num
  have halfPos : (0 : ℝ) < 1 / 2 := by norm_num
  have hmid : (1 / 2 : ℝ) • (1 / 4 : ℝ) + (1 / 2 : ℝ) • (3 / 4 : ℝ) = 1 / 2 := by
    norm_num [smul_eq_mul]
  have hlt := (normalizedCost_strictConvex ht).2 hx hy (by norm_num) halfPos halfPos (by norm_num)
  rw [hmid] at hlt
  change normalizedCost 1 (1 / 2) < (1 / 2) * normalizedCost 1 (1 / 4) +
    (1 / 2) * normalizedCost 1 (3 / 4) at hlt
  by_cases hx' : normalizedCost 1 (1 / 2) = normalizedCost 1 (1 / 4)
  · refine ⟨1, 1 / 2, 3 / 4, ?_⟩
    change normalizedCost 1 (1 / 2) ≠ normalizedCost 1 (3 / 4)
    intro hy'
    linarith only [hlt, hx', hy']
  · exact ⟨1, 1 / 2, 1 / 4, hx'⟩

def normalizedFamily : Registration normalizedArena (type_of% @normalizedCost_strictConvex) where
  actual := normalizedActual
  bridge := Iff.rfl
  variation := ⟨@normalizedCost_strictConvex, normalizedZero, normalized_zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity normalizedArena.Law
    normalizedActual normalizedZero normalized_zero_rejected
  dependence := normalized_dependence

set_option linter.style.longLine false in
def normalizedAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@normalizedCost_strictConvex) (Realization normalizedSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness.normalizedCost_strictConvex.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness.normalizedFamily
  realizationSource := none
  generated := false
  arena := .source ⟨normalizedArena⟩
  objectArena := .source ⟨normalizedArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source normalizedArena ⟨normalizedFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize normalizedSignature normalizedActual.readout normalizedActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


private def gapArena (coefficient : ℝ → ℝ) : Arena where
  signature := signature
  Law R := ∀ {t : ℝ}, t ∈ Ioc (0 : ℝ) 1 →
    let cost := R.readout () t
    ∃ a ∈ Ioo (2 / 3 : ℝ) 1,
      (∀ z : ℝ × ℝ, z ∈ legalRatios ∧ IsMinOn cost legalRatios z ↔ z = (a, 1)) ∧
      ∀ x y : ℝ, 0 < x → x < y → y ≤ 1 →
        cost (a, 1) + coefficient t * (8 - 2 * t) * (x / y - a) ^ 2 ≤ y ^ 3 * cost (x, y)

private theorem zeroGapRejected (coefficient : ℝ → ℝ) :
    ¬ (gapArena coefficient).Law zeroReadout := by
  intro h
  obtain ⟨a, _, hmin, _⟩ := h (t := 1) (by norm_num)
  have isMin (x : ℝ) (hx : (x, 1) ∈ legalRatios) : (x, (1 : ℝ)) = (a, 1) := by
    apply (hmin (x, 1)).mp
    refine ⟨hx, ?_⟩
    intro z hz
    change (0 : ℝ) ≤ 0
    exact le_rfl
  have hthird := congrArg Prod.fst (isMin (1 / 3) (by norm_num [legalRatios]))
  have hhalf := congrArg Prod.fst (isMin (1 / 2) (by norm_num [legalRatios]))
  norm_num at hthird hhalf
  linarith

private abbrev quadraticGapArena : Arena := gapArena (fun t => 5 - t / 4)

def quadraticGapFamily : Registration quadraticGapArena
    (type_of% @three_design_unique_quadratic_gap) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@three_design_unique_quadratic_gap, zeroReadout, zeroGapRejected _⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity quadraticGapArena.Law
    actual zeroReadout (zeroGapRejected _)
  dependence := dependence

set_option linter.style.longLine false in
def quadraticGapAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@three_design_unique_quadratic_gap) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness.three_design_unique_quadratic_gap.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness.quadraticGapFamily
  realizationSource := none
  generated := false
  arena := .source ⟨quadraticGapArena⟩
  objectArena := .source ⟨quadraticGapArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source quadraticGapArena ⟨quadraticGapFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev uniformGapArena : Arena := gapArena (fun _ => 64)

def uniformGapFamily : Registration uniformGapArena
    (type_of% @three_design_uniform_quadratic_gap) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@three_design_uniform_quadratic_gap, zeroReadout, zeroGapRejected _⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity uniformGapArena.Law
    actual zeroReadout (zeroGapRejected _)
  dependence := dependence

set_option linter.style.longLine false in
def uniformGapAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@three_design_uniform_quadratic_gap) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness.three_design_uniform_quadratic_gap.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness.uniformGapFamily
  realizationSource := none
  generated := false
  arena := .source ⟨uniformGapArena⟩
  objectArena := .source ⟨uniformGapArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source uniformGapArena ⟨uniformGapFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev scaleDependentGapArena : Arena := gapArena (fun t => 64 + 8 * (1 - t))

def scaleDependentGapFamily : Registration scaleDependentGapArena
    (type_of% @three_design_scale_dependent_quadratic_gap) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@three_design_scale_dependent_quadratic_gap, zeroReadout, zeroGapRejected _⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity scaleDependentGapArena.Law
    actual zeroReadout (zeroGapRejected _)
  dependence := dependence

set_option linter.style.longLine false in
def scaleDependentGapAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@three_design_scale_dependent_quadratic_gap) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness.three_design_scale_dependent_quadratic_gap.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness.scaleDependentGapFamily
  realizationSource := none
  generated := false
  arena := .source ⟨scaleDependentGapArena⟩
  objectArena := .source ⟨scaleDependentGapArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source scaleDependentGapArena ⟨scaleDependentGapFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev endpointSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ × ℝ) (fun _ => ℝ)

private def endpointActual : Realization endpointSignature :=
  realize endpointSignature (fun _ _ => actual.readout () 1) (fun e => nomatch e)

private def endpointZero : Realization endpointSignature :=
  realize endpointSignature (fun _ _ _ => 0) (fun e => nomatch e)

private def endpointUpperArena : Arena where
  signature := endpointSignature
  Law R :=
    let cost := R.readout () ()
    ∃ a ∈ Ioo (2 / 3 : ℝ) 1,
      (∀ z : ℝ × ℝ, z ∈ legalRatios ∧ IsMinOn cost legalRatios z ↔ z = (a, 1)) ∧
      ∃ r ∈ Ioo (0 : ℝ) 1, cost (r, 1) < cost (a, 1) + 69 * (8 - 2 * 1) * (r - a) ^ 2

private theorem endpoint_zero_rejected : ¬ endpointUpperArena.Law endpointZero := by
  intro h
  obtain ⟨a, _, hmin, _⟩ := h
  have isMin (x : ℝ) (hx : (x, 1) ∈ legalRatios) : (x, (1 : ℝ)) = (a, 1) := by
    apply (hmin (x, 1)).mp
    refine ⟨hx, ?_⟩
    intro z hz
    change (0 : ℝ) ≤ 0
    exact le_rfl
  have hthird := congrArg Prod.fst (isMin (1 / 3) (by norm_num [legalRatios]))
  have hhalf := congrArg Prod.fst (isMin (1 / 2) (by norm_num [legalRatios]))
  norm_num at hthird hhalf
  linarith

private theorem endpoint_dependence : ObservationalDependence endpointSignature endpointActual := by
  intro i
  have hi : i = () := Subsingleton.elim _ _
  subst i
  obtain ⟨a, ha, hmin, _⟩ := endpoint_coefficient_69_fails
  refine ⟨(), (a, 1), (2 / 3, 1), ?_⟩
  intro he
  have hactual := ((hmin (a, 1)).mpr rfl).2
  have hbase : IsMinOn (fun z => actual.readout () 1 z) legalRatios (2 / 3, 1) := by
    intro z hz
    change actual.readout () 1 (a, 1) = actual.readout () 1 (2 / 3, 1) at he
    change actual.readout () 1 (2 / 3, 1) ≤ actual.readout () 1 z
    rw [← he]
    exact hactual hz
  have heq := (hmin (2 / 3, 1)).mp ⟨by norm_num [legalRatios], hbase⟩
  have hbound := congrArg Prod.fst heq
  change (2 / 3 : ℝ) = a at hbound
  linarith [ha.1]

def endpointUpperFamily : Registration endpointUpperArena (type_of% @endpoint_coefficient_69_fails) where
  actual := endpointActual
  bridge := Iff.rfl
  variation := ⟨endpoint_coefficient_69_fails, endpointZero, endpoint_zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity endpointUpperArena.Law
    endpointActual endpointZero endpoint_zero_rejected
  dependence := endpoint_dependence

set_option linter.style.longLine false in
def endpointUpperAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@endpoint_coefficient_69_fails) (Realization endpointSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness.endpoint_coefficient_69_fails.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness.endpointUpperFamily
  realizationSource := none
  generated := false
  arena := .source ⟨endpointUpperArena⟩
  objectArena := .source ⟨endpointUpperArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source endpointUpperArena ⟨endpointUpperFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize endpointSignature endpointActual.readout endpointActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness
