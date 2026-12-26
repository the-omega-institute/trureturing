import D5.S3.Quantum.Algebra.AffineWalsh.HalfwordControl
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.HalfwordControl.NandReadout

open _root_.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.HalfwordControl
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

private abbrev readoutSignature : Signature :=
  signature Bool (fun _ => Bool) (fun _ => Affine)

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ x y => nand (logicWord x) (logicWord y)) (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => logicWord false) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ x y : Bool, O.readout () x y = logicWord (!(x && y))

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  exact (by decide : logicWord false ≠ logicWord true) (law false false)

private theorem actual_depends : ObservationalDependence readoutSignature actual := by
  intro _
  refine ⟨true, false, true, ?_⟩
  change nand (logicWord true) (logicWord false) ≠ nand (logicWord true) (logicWord true)
  rw [nand_logicWord, nand_logicWord]
  decide

def family : Registration arena (type_of% @nand_logicWord) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@nand_logicWord, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := actual_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@nand_logicWord) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.HalfwordControl.nand_logicWord.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.HalfwordControl.NandReadout.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ x y => nand (logicWord x) (logicWord y)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.HalfwordControl
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Algebra.AffineWalsh.HalfwordControl.NandReadout


namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.HalfwordControl.Selection

open _root_.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.HalfwordControl
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

private abbrev readoutSignature : Signature :=
  signature (Σ _ : Affine, Affine) (fun _ => Bool) (fun _ => Affine)

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ p c => select (logicWord c) p.1 p.2) (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => logicWord false) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (c : Bool) (a b : Affine),
    let branch := if c then b else a
    O.readout () ⟨a, b⟩ c = branch ∧
      ∀ x, eval (select (logicWord c) a b) x = eval branch x

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  exact (by decide : logicWord false ≠ logicWord true) (law false (logicWord true) (logicWord false)).1

private theorem actual_depends : ObservationalDependence readoutSignature actual := by
  intro _
  refine ⟨⟨logicWord false, logicWord true⟩, false, true, ?_⟩
  change select (logicWord false) (logicWord false) (logicWord true) ≠
    select (logicWord true) (logicWord false) (logicWord true)
  rw [(select_logicWord false _ _).1, (select_logicWord true _ _).1]
  decide

def family : Registration arena (type_of% @select_logicWord) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@select_logicWord, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := actual_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@select_logicWord) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.HalfwordControl.select_logicWord.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.HalfwordControl.Selection.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ p c => select (logicWord c) p.1 p.2)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.HalfwordControl
    definition := none
    coordinates := #[1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn", "arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Algebra.AffineWalsh.HalfwordControl.Selection
