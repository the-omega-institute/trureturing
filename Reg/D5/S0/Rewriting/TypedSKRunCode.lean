import D5.S0.Rewriting.TypedSKRunCode
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

namespace Reg.D5.S0.Rewriting.TypedSKRunCode

open _root_.D5.S0.Rewriting
open _root_.D5.S0.Rewriting.TypedSKRunCode (compile compile_eval)
open _root_.D5.S0.Rewriting.TypedSKCodec (Bits)
open _root_.D5.S0.Rewriting.TypedSKProofAcceptance (Target readRun)
open _root_.D5.S0.Rewriting.TypedSKValueCodec (packInput packRun)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

private abbrev readoutSignature : Signature :=
  signature (Σ n : Nat, Σ _ : Target n, Bits) (fun _ => Nat) (fun _ => Part Nat)

private def actual : Realization readoutSignature :=
  realize readoutSignature
    (fun _ p b => (compile p.2.1).eval (packInput (p.2.2, b))) (fun e => nomatch e)

private def exhausted : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => Part.some 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ {n : Nat} (target : Target n) (w : Bits) (b : Nat),
    O.readout () ⟨n, target, w⟩ b = Part.some (packRun (readRun target b w))

private def firstCell : Target 1 :=
  ⟨⟨by decide, 0, Vector.ofFn fun _ => Vector.ofFn fun s => .halt (s.val != 3)⟩, .bits⟩

private theorem emptyInputHalt : readRun firstCell 1 [] = .ok (true, []) := rfl

private theorem exhausted_fails : ¬ arena.Law exhausted := by
  intro law
  have bad := law firstCell [] 1
  rw [emptyInputHalt] at bad
  have impossible : (0 : Nat) = 30 := Part.some_injective bad
  omega

private theorem actual_depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨⟨1, firstCell, []⟩, 0, 1, ?_⟩
  intro same
  dsimp only [actual, realize] at same
  rw [compile_eval firstCell [] 0, compile_eval firstCell [] 1, emptyInputHalt] at same
  have impossible : (0 : Nat) = 30 := Part.some_injective same
  omega

def family : Registration arena (type_of% @compile_eval) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@compile_eval, exhausted, exhausted_fails⟩
  sensitivity := sensitivity arena.Law actual exhausted exhausted_fails
  dependence := actual_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@compile_eval) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKRunCode.compile_eval.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKRunCode.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature
    (fun _ p b => (compile p.2.1).eval (packInput (p.2.2, b))) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKRunCode
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S0.Rewriting.TypedSKRunCode
