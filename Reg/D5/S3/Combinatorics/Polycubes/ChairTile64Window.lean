import D5.S3.Combinatorics.Polycubes.ChairTile64Window
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Registration of the two ChairTile64 window round trips. -/

namespace Reg.D5.S3.Combinatorics.Polycubes.ChairTile64Window

open _root_.ChairTile64Window
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

namespace ExtractDeposit

private abbrev signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => BitVec 8) (fun _ => BitVec 8)

private def actual : Realization signature :=
  realize signature (fun _ _ w => pext (pdep w)) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (w : BitVec 8), R.readout () () w = w

private theorem erased_fails : ¬ arena.Law erased := by
  intro valid
  exact (by decide : (0 : BitVec 8) ≠ 1) (valid 1)

def family : Registration arena (type_of% pext_pdep) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨pext_pdep, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity _ actual erased erased_fails
  dependence := by
    intro role
    cases role
    refine ⟨(), 0, 1, ?_⟩
    change pext (pdep 0) ≠ pext (pdep 1)
    rw [pext_pdep, pext_pdep]
    decide

noncomputable def audit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      pext_pdep (Realization signature) Unit Unit where
  unitName := `ChairTile64Window.pext_pdep.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.ChairTile64Window.ExtractDeposit.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ w => pext (pdep w)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.ChairTile64Window
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ExtractDeposit

namespace DepositExtract

private abbrev signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => BitVec 64) (fun _ => BitVec 64)

private def actual : Realization signature :=
  realize signature (fun _ _ w => pdep (pext w)) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (w : BitVec 64), R.readout () () w = (w &&& windowMask)

private theorem erased_fails : ¬ arena.Law erased := by
  intro valid
  have h : (0 : BitVec 64) ≠ (0x40000000000 &&& windowMask) := by decide
  exact h (valid 0x40000000000)

def family : Registration arena (type_of% pdep_pext) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨pdep_pext, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity _ actual erased erased_fails
  dependence := by
    intro role
    cases role
    refine ⟨(), 0, 0x40000000000, ?_⟩
    change pdep (pext 0) ≠ pdep (pext 0x40000000000)
    rw [pdep_pext, pdep_pext]
    decide

noncomputable def audit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      pdep_pext (Realization signature) Unit Unit where
  unitName := `ChairTile64Window.pdep_pext.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.ChairTile64Window.DepositExtract.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ w => pdep (pext w)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.ChairTile64Window
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end DepositExtract

end Reg.D5.S3.Combinatorics.Polycubes.ChairTile64Window
