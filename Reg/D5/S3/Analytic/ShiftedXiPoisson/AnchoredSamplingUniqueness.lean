import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Uniqueness and scale ordering both depend on the actual inverse norm of each design. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness

open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness
  (three_anchored_unique_optimum)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredOptimalSampling
  (optimal_three_anchored_ratios)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingStability (samplingMatrix)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Set
open scoped Matrix.Norms.Operator

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℝ (fun _ => ℝ × ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature
    (fun _ t z => Real.pi * (t ^ 3 * ‖(samplingMatrix (![z.1, z.2] : Fin 2 → ℝ) t)⁻¹‖))
    (fun e => nomatch e)

private def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def designs : Set (ℝ × ℝ) := {z | 0 < z.1 ∧ z.1 < z.2 ∧ z.2 ≤ 1}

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

private theorem dependence : ObservationalDependence signature actual := by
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


open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness
  (three_anchored_optima_strictly_ordered)

private def orderArena : Arena where
  signature := signature
  Law R := ∀ {s t : ℝ}, 0 < s → s < t → t ≤ 1 →
    ∀ {z w : ℝ × ℝ},
      (0 < z.1 ∧ z.1 < z.2 ∧ z.2 ≤ 1) → (0 < w.1 ∧ w.1 < w.2 ∧ w.2 ≤ 1) →
    let costS := R.readout () s
    let costT := R.readout () t
    let designs : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1}
    IsMinOn costS designs z → IsMinOn costT designs w → z.1 < w.1

private theorem zero_order_rejected : ¬ orderArena.Law zeroReadout := by
  intro h
  let z : ℝ × ℝ := (1 / 2, 1)
  have hz : 0 < z.1 ∧ z.1 < z.2 ∧ z.2 ≤ 1 := by norm_num [z]
  have hmin : IsMinOn (fun _ : ℝ × ℝ => (0 : ℝ)) designs z := by
    intro p hp
    change (0 : ℝ) ≤ 0
    exact le_rfl
  have hbad := h (s := 1 / 2) (t := 1) (by norm_num) (by norm_num) le_rfl
    (z := z) (w := z) hz hz hmin hmin
  exact (lt_irrefl _ hbad)

def orderFamily : Registration orderArena (type_of% @three_anchored_optima_strictly_ordered) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@three_anchored_optima_strictly_ordered, zeroReadout, zero_order_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity orderArena.Law
    actual zeroReadout zero_order_rejected
  dependence := dependence

set_option linter.style.longLine false in
def orderAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@three_anchored_optima_strictly_ordered) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness.three_anchored_optima_strictly_ordered.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness.orderFamily
  realizationSource := none
  generated := false
  arena := .source ⟨orderArena⟩
  objectArena := .source ⟨orderArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source orderArena ⟨orderFamily⟩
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
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }, {
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness
