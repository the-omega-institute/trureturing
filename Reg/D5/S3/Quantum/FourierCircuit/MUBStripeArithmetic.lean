import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.FourierCircuit.MUBStripeArithmetic
import Mathlib.Tactic.NormNum

/-! Three interval sign readouts, scoped to the original public band theorems. -/

namespace Reg.D5.S3.Quantum.FourierCircuit.MUBStripeArithmetic.Band0
open _root_.D5.S3.Quantum.FourierCircuit.MUBStripeArithmetic
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev sig : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)
private def actual : Realization sig :=
  realize sig (fun _ _ x => f x) (fun e => nomatch e)
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (x : ℝ) (_ha : (-1000000:ℝ)/1000000≤x) (_hb : x≤(-99252:ℝ)/1000000),
    0<R.readout () () x

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hz := h (-1:ℝ) (by norm_num) (by norm_num)
  change (0:ℝ) < 0 at hz
  norm_num at hz

private theorem dependence : ObservationalDependence sig actual := by
  intro i
  cases i
  refine ⟨(), (0:ℝ), (1:ℝ), ?_⟩
  change f 0 ≠ f 1
  norm_num [f]

def family : Registration arena (type_of% @band_0) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@band_0, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@band_0) (Realization sig) Unit Unit where
  unitName := `D5.S3.Quantum.FourierCircuit.MUBStripeArithmetic.band_0.__information_unit
  realizationName := `Reg.D5.S3.Quantum.FourierCircuit.MUBStripeArithmetic.Band0.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ x => f x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.FourierCircuit.MUBStripeArithmetic
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family
#print axioms registration
end
end Reg.D5.S3.Quantum.FourierCircuit.MUBStripeArithmetic.Band0

namespace Reg.D5.S3.Quantum.FourierCircuit.MUBStripeArithmetic.Band2
open _root_.D5.S3.Quantum.FourierCircuit.MUBStripeArithmetic
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev sig : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)
private def actual : Realization sig :=
  realize sig (fun _ _ x => f x) (fun e => nomatch e)
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (x : ℝ) (_ha : (-99250:ℝ)/1000000≤x) (_hb : x≤(-60753:ℝ)/1000000),
    0< -R.readout () () x

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hz := h (-2/25:ℝ) (by norm_num) (by norm_num)
  change (0:ℝ) < -(0:ℝ) at hz
  norm_num at hz

private theorem dependence : ObservationalDependence sig actual := by
  intro i
  cases i
  refine ⟨(), (0:ℝ), (1:ℝ), ?_⟩
  change f 0 ≠ f 1
  norm_num [f]

def family : Registration arena (type_of% @band_2) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@band_2, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@band_2) (Realization sig) Unit Unit where
  unitName := `D5.S3.Quantum.FourierCircuit.MUBStripeArithmetic.band_2.__information_unit
  realizationName := `Reg.D5.S3.Quantum.FourierCircuit.MUBStripeArithmetic.Band2.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ x => f x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.FourierCircuit.MUBStripeArithmetic
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","arg","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family
#print axioms registration
end
end Reg.D5.S3.Quantum.FourierCircuit.MUBStripeArithmetic.Band2

namespace Reg.D5.S3.Quantum.FourierCircuit.MUBStripeArithmetic.Band4
open _root_.D5.S3.Quantum.FourierCircuit.MUBStripeArithmetic
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev sig : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)
private def actual : Realization sig :=
  realize sig (fun _ _ x => f x) (fun e => nomatch e)
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (x : ℝ) (_ha : (-60752:ℝ)/1000000≤x) (_hb : x≤(0:ℝ)/1000000),
    0<R.readout () () x

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hz := h (0:ℝ) (by norm_num) (by norm_num)
  change (0:ℝ) < 0 at hz
  norm_num at hz

private theorem dependence : ObservationalDependence sig actual := by
  intro i
  cases i
  refine ⟨(), (0:ℝ), (1:ℝ), ?_⟩
  change f 0 ≠ f 1
  norm_num [f]

def family : Registration arena (type_of% @band_4) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@band_4, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@band_4) (Realization sig) Unit Unit where
  unitName := `D5.S3.Quantum.FourierCircuit.MUBStripeArithmetic.band_4.__information_unit
  realizationName := `Reg.D5.S3.Quantum.FourierCircuit.MUBStripeArithmetic.Band4.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ x => f x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.FourierCircuit.MUBStripeArithmetic
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family
#print axioms registration
end
end Reg.D5.S3.Quantum.FourierCircuit.MUBStripeArithmetic.Band4
