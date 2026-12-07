import D5.S3.Analytic.ShiftedXiPoisson.NymanVariableTailThreshold
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The readout evaluates the quadratic coefficient for two varying
sampling depths at a prescribed last depth. -/

set_option autoImplicit false

open LeanInformationAudit Polynomial Set

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanVariableTailThreshold

open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanVariableTailThreshold (fixed_last_depth_classification)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.PositiveMultiplicitySamples (kernel)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => ℝ) (fun _ => ℝ → ℝ → ℝ)

private def actual : Realization signature :=
  realize signature
    (fun _ _ b a t => (Lagrange.interpolate (insert t {a, b} : Finset ℝ) id kernel).coeff 2)
    (fun e => nomatch e)

private def bad : Realization signature :=
  realize signature (fun _ _ _ _ _ => 0) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law R := ∀ {b : ℝ}, b ∈ Ioc (0 : ℝ) 1 →
    let D := R.readout () () b
    let z := (1-√(1-b))/2
    let threshold := (1-4*z+√(1+8*z))/4
    (∀ {a : ℝ}, a ∈ Ioo (0 : ℝ) b →
      let y := (1-√(1-a))/2
      ((∃! t, t ∈ Ioo (0 : ℝ) a ∧ D a t = 0) ↔ threshold < y) ∧
        ((∀ t ∈ Ioo (0 : ℝ) a, 0 < D a t) ↔ y ≤ threshold)) ∧
      ((∃ a ∈ Ioo (0 : ℝ) b, ∃! t, t ∈ Ioo (0 : ℝ) a ∧ D a t = 0) ↔ (15/16 : ℝ) < b)

private theorem rejected_law : ¬ arena.Law bad := by
  intro h
  have hb : (1 : ℝ) ∈ Ioc 0 1 := by norm_num
  obtain ⟨a, ha, t, _, hUnique⟩ := (h hb).2.mpr (by norm_num)
  have hA : a/2 ∈ Ioo (0 : ℝ) a := ⟨by linarith [ha.1], by linarith [ha.1]⟩
  have hB : a/3 ∈ Ioo (0 : ℝ) a := ⟨by linarith [ha.1], by linarith [ha.1]⟩
  have hEqA := hUnique (a/2) ⟨hA, rfl⟩
  have hEqB := hUnique (a/3) ⟨hB, rfl⟩
  linarith [ha.1]

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 3/4, 1/2, ?_⟩
  intro he
  have hb : (3/4 : ℝ) ∈ Ioc 0 1 := by norm_num
  have ha : (1/2 : ℝ) ∈ Ioo 0 (3/4) := by norm_num
  have ht : (1/4 : ℝ) ∈ Ioo 0 (1/2) := by norm_num
  have hc := fixed_last_depth_classification hb
  have hMid := hc.1 ha
  have hbelow : (1-√(1-(1/2 : ℝ)))/2 ≤
      (1-4*((1-√(1-(3/4 : ℝ)))/2)+√(1+8*((1-√(1-(3/4 : ℝ)))/2)))/4 := by
    apply le_of_not_gt
    intro hgt
    have hExists := hMid.1.mpr hgt
    have hLast := hc.2.mp ⟨1/2, ha, hExists⟩
    norm_num at hLast
  have hp := hMid.2.mpr hbelow (1/4) ht
  have hread := congrFun (congrFun he (1/2)) (1/4)
  change (Lagrange.interpolate (insert (1/4) {1/2, 3/4} : Finset ℝ) id kernel).coeff 2 =
    (Lagrange.interpolate (insert (1/4) {1/2, 1/2} : Finset ℝ) id kernel).coeff 2 at hread
  let S : Finset ℝ := {1/4, 1/2}
  have hcard : S.card = 2 := by norm_num [S, Finset.card_insert_of_notMem]
  have hdeg := Lagrange.degree_interpolate_lt kernel (Function.injective_id.injOn (s := (↑S : Set ℝ)))
  rw [hcard] at hdeg
  have hz : (Lagrange.interpolate S id kernel).coeff 2 = 0 := coeff_eq_zero_of_degree_lt hdeg
  rw [Finset.insert_eq_of_mem (Finset.mem_singleton_self (1/2 : ℝ))] at hread
  change _ = (Lagrange.interpolate S id kernel).coeff 2 at hread
  rw [hz] at hread
  exact hp.ne' hread

def family : Registration arena (type_of% @fixed_last_depth_classification) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@fixed_last_depth_classification, bad, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual
    bad rejected_law
  dependence := dependence

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@fixed_last_depth_classification) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Analytic.ShiftedXiPoisson.NymanVariableTailThreshold.fixed_last_depth_classification.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanVariableTailThreshold.family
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
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanVariableTailThreshold
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanVariableTailThreshold
