import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.FourierCircuit.TightTraceSlab
import Mathlib.Tactic.NormNum

/-! Actual extreme-pair subtraction entering the proper Bell trace pairing. -/
namespace Reg.D5.S3.Quantum.FourierCircuit.TightTraceSlab
open _root_.D5.S3.Quantum.FourierCircuit.TightTraceSlab
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section
private abbrev sig : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℝ (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization sig :=
  realize sig (fun _ p q => p-q) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (r a e w0 wm wp p q z v : ℝ)
    (_hr : 2/3 < r) (_ha : a=r-e) (_he : e < 57/10000)
    (_h0 : w0 < 24/10000)
    (_hm : 4935/10000 < wm) (_hp : 4935/10000 < wp)
    (_hv : 0 ≤ v) (_hv2 : v^2=wm*wp)
    (_hP : 5/6+a ≤ p) (_hQ : q ≤ 5/6-a)
    (_hz : 833/1000 < z),
    2 < (9/5)*v*(R.readout () p q)+z*(1-(9/5)*w0)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h0 := h 1 1 0 0 1 1 2 (-1) 1 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  change (2:ℝ)<(9/5)*1*0+1*(1-(9/5)*0) at h0
  norm_num at h0

private theorem dependence : ObservationalDependence sig actual := by
  intro i
  cases i
  refine ⟨(2:ℝ), (-1:ℝ), (-2:ℝ), ?_⟩
  change (2:ℝ)-(-1) ≠ 2-(-2)
  norm_num

def family : Registration arena (type_of% @proper_pairing_bound) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@proper_pairing_bound,rejected,rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@proper_pairing_bound) (Realization sig) Unit Unit where
  unitName := `D5.S3.Quantum.FourierCircuit.TightTraceSlab.proper_pairing_bound.__information_unit
  realizationName := `Reg.D5.S3.Quantum.FourierCircuit.TightTraceSlab.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p q => p-q) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.FourierCircuit.TightTraceSlab
    definition := none
    coordinates := #[6]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","body","body","body","body","body","body","body","body","body","body","body","body","arg","fn","arg","arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family
#print axioms registration
end
end Reg.D5.S3.Quantum.FourierCircuit.TightTraceSlab
