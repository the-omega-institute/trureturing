import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.Entanglement.BellDiagonalCHSH.TetrahedronTail
import Mathlib.Analysis.Real.Pi.Bounds

/-! Source-bound observations of the strict volume tail as a function of the threshold. -/

namespace Reg.D5.S3.Quantum.Entanglement.BellDiagonalCHSH.TetrahedronTail

open _root_.D5.S3.Quantum.Entanglement.BellDiagonalCHSH
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (sensitivity)
open LeanInformationAudit Filter
open scoped Topology

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

private abbrev tailSignature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actualTail : Realization tailSignature :=
  realize tailSignature (fun _ _ b => volumeTail b) (fun e => nomatch e)

private def zeroTail : Realization tailSignature :=
  realize tailSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem one_lt_endpoint : (1 : ℝ) < Real.sqrt 2 :=
  (Real.lt_sqrt (by norm_num)).2 (by norm_num)

private theorem tail_endpoint : volumeTail (Real.sqrt 2) = 0 := by
  rw [(volumeTail_exact one_lt_endpoint.le le_rfl).1, div_self (by positivity),
    intervalIntegral.integral_same, mul_zero]

private theorem tail_at_one : volumeTail 1 = 3/2 + 3*Real.sqrt 2/2 - 9*Real.pi/8 := by
  obtain ⟨h,h'⟩ := volumeTail_exact (b := 1) le_rfl one_lt_endpoint.le
  rw [h,h']
  norm_num [Real.arcsin_one]
  have hroot : (Real.sqrt 2) ≠ 0 := by positivity
  field_simp
  nlinarith [sqrt_two_sq]

private theorem tail_positive : 0 < volumeTail 1 := by
  have hs : (7/5 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  rw [tail_at_one]
  linarith [Real.pi_lt_d2]

private theorem tail_dependence : ObservationalDependence tailSignature actualTail := by
  intro i
  have hi : i = () := Subsingleton.elim _ _
  subst i
  refine ⟨(), 1, Real.sqrt 2, ?_⟩
  change volumeTail 1 ≠ volumeTail (Real.sqrt 2)
  rw [tail_endpoint]
  exact tail_positive.ne'

abbrev exactArena : Arena where
  signature := tailSignature
  Law R := ∀ {b : ℝ}, 1 ≤ b → b ≤ Real.sqrt 2 →
    R.readout () () b = 9 * (∫ x in b / Real.sqrt 2..1, (1-x)*(x-Real.sqrt (b^2-x^2))) ∧
    9 * (∫ x in b / Real.sqrt 2..1, (1-x)*(x-Real.sqrt (b^2-x^2))) =
      3/2 + 3*b^3 / Real.sqrt 2 - 3/2*(2*b^2+1)*Real.sqrt (b^2-1) -
      9/2*b^2*(Real.arcsin (1/b)-Real.pi/4)

private theorem zero_fails_exact : ¬ exactArena.Law zeroTail := by
  intro h
  exact tail_positive.ne' ((volumeTail_exact (b := 1) le_rfl one_lt_endpoint.le).1.trans
    (h (b := 1) le_rfl one_lt_endpoint.le).1.symm)

def exactSource : Registration exactArena (type_of% @volumeTail_exact) where
  actual := actualTail
  bridge := Iff.rfl
  variation := ⟨volumeTail_exact, zeroTail, zero_fails_exact⟩
  sensitivity := sensitivity exactArena.Law actualTail zeroTail zero_fails_exact
  dependence := tail_dependence

def exactAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@volumeTail_exact) (Realization tailSignature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Entanglement.BellDiagonalCHSH.TetrahedronTail.exactUnit
  realizationName := `Reg.D5.S3.Quantum.Entanglement.BellDiagonalCHSH.TetrahedronTail.exactSource
  realizationSource := none
  generated := false
  arena := .source ⟨exactArena⟩
  objectArena := .source ⟨exactArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source exactArena ⟨exactSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize tailSignature (fun _ _ b => volumeTail b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Entanglement.BellDiagonalCHSH.TetrahedronTail
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev cubicArena : Arena where
  signature := tailSignature
  Law R := Tendsto (fun b => R.readout () () b / (2-b^2)^3) (𝓝[<] (Real.sqrt 2)) (𝓝 (3/64))

private theorem zero_fails_cubic : ¬ cubicArena.Law zeroTail := by
  intro h
  change Tendsto (fun b : ℝ => (0 : ℝ) / (2-b^2)^3) (𝓝[<] (Real.sqrt 2)) (𝓝 (3/64)) at h
  simp only [zero_div] at h
  have hzero : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[<] (Real.sqrt 2)) (𝓝 0) :=
    tendsto_const_nhds
  have he := tendsto_nhds_unique h hzero
  norm_num at he

def cubicSource : Registration cubicArena (type_of% @volumeTail_cubic_limit) where
  actual := actualTail
  bridge := Iff.rfl
  variation := ⟨volumeTail_cubic_limit, zeroTail, zero_fails_cubic⟩
  sensitivity := sensitivity cubicArena.Law actualTail zeroTail zero_fails_cubic
  dependence := tail_dependence

def cubicAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@volumeTail_cubic_limit) (Realization tailSignature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Entanglement.BellDiagonalCHSH.TetrahedronTail.cubicUnit
  realizationName := `Reg.D5.S3.Quantum.Entanglement.BellDiagonalCHSH.TetrahedronTail.cubicSource
  realizationSource := none
  generated := false
  arena := .source ⟨cubicArena⟩
  objectArena := .source ⟨cubicArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source cubicArena ⟨cubicSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize tailSignature (fun _ _ b => volumeTail b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Entanglement.BellDiagonalCHSH.TetrahedronTail
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "fn", "arg", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Entanglement.BellDiagonalCHSH.TetrahedronTail
