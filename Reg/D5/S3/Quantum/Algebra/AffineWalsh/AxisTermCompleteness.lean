import D5.S3.Quantum.Algebra.AffineWalsh.AxisTermCompleteness
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.AxisTermCompleteness

open _root_.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.AxisTermLocality
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.XorFromComposition
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.AxisTermCompleteness
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

private abbrev Parameters := Σ n : ℕ, WordTerm (Fin n)

private abbrev evalSignature :=
  signature Parameters (fun p => Fin p.1 → Affine) (fun _ => Affine)

private def actual : Realization evalSignature :=
  realize evalSignature (fun _ p u => p.2.eval u) (fun e => nomatch e)

private def erased : Realization evalSignature :=
  realize evalSignature (fun _ _ _ => constant (0, 0, 0)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := evalSignature
  Law O := ∀ (n : ℕ) (f : (Fin n → Affine) → Affine),
    (∃ t : WordTerm (Fin n), withoutXor t ∧ ∀ u, O.readout () ⟨n, t⟩ u = f u) ↔
      ∀ (k : Fin 3) (u v : Fin n → Affine),
        (∀ x, axisPair k (u x) = axisPair k (v x)) → axisPair k (f u) = axisPair k (f v)

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  obtain ⟨_, _, h⟩ := (law 0 (fun _ => constant (1, 0, 0))).mpr (fun _ _ _ _ => rfl)
  exact (by decide : constant (0, 0, 0) ≠ constant (1, 0, 0)) (h Fin.elim0)

private theorem actual_depends : ObservationalDependence evalSignature actual := by
  intro _
  refine ⟨⟨1, .variable 0⟩, fun _ => constant (0, 0, 0), fun _ => constant (1, 0, 0), ?_⟩
  exact (by decide : constant (0, 0, 0) ≠ constant (1, 0, 0))

def family : Registration arena (type_of% @representable_iff_axis_local) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@representable_iff_axis_local, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := actual_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@representable_iff_axis_local) (Realization evalSignature) Unit Unit where
  unitName := .str ``representable_iff_axis_local "audit"
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize evalSignature (fun _ p u => p.2.eval u) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.AxisTermCompleteness
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg", "body", "arg", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Algebra.AffineWalsh.AxisTermCompleteness
