import D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The identity action is observed by reading the output cell at a given input cell. -/

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Algebra.AffineWalsh (Cell)
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine (eval identity eval_identity)
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

private abbrev cellSignature : Signature :=
  signature Unit (fun _ => Cell) (fun _ => Cell)

private def actual : Realization cellSignature :=
  realize cellSignature (fun _ _ x => eval identity x) (fun e => nomatch e)

private def rejected : Realization cellSignature :=
  realize cellSignature (fun _ _ _ => (0, 0, 0)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := cellSignature
  Law O := ∀ x : Cell, O.readout () () x = x

private theorem rejected_law : ¬ arena.Law rejected := by
  intro bad
  exact (by decide : (0 : Fin 4) ≠ 1) (congrArg Prod.fst (bad (1, 1, 1)))

private theorem actual_dependence : ObservationalDependence cellSignature actual := by
  intro i
  cases i
  refine ⟨(), (0, 0, 0), (1, 1, 1), ?_⟩
  change eval identity (0, 0, 0) ≠ eval identity (1, 1, 1)
  simp only [eval_identity]
  decide

def family : Registration arena (type_of% @eval_identity) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@eval_identity, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@eval_identity) (Realization cellSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.eval_identity.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize cellSignature (fun _ _ x => eval identity x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
