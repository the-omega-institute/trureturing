import D5.S3.Quantum.Algebra.AffineWalsh.AffineTerm
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! These audits observe evaluations of the same fixed affine expression. -/

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.AffineTerm

open _root_.D5.S3.Quantum.Algebra.AffineWalsh
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.AffineTerm
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section
universe u

private abbrev Parameters := Σ ι : Type u, Term ι
private abbrev termSignature := signature Parameters.{u} (fun p => p.1 → Affine) (fun _ => Affine)

private def actual : Realization termSignature.{u} :=
  realize _ (fun _ p ρ => p.2.eval ρ) (fun e => nomatch e)

private def changed : Realization termSignature.{u} :=
  realize _ (fun _ p ρ => ⟨(p.2.eval ρ).shift, (0, 0, 0)⟩) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := termSignature.{u}
  Law O := ∀ {ι : Type u} (t : Term ι) {ρ σ : ι → Affine},
    (∀ i, (ρ i).scale = (σ i).scale) →
      (O.readout () ⟨ι, t⟩ ρ).scale = (t.eval σ).scale

private theorem changed_fails : ¬ arena.{u}.Law changed := by
  intro h
  let v : ULift.{u} Unit := ⟨()⟩
  have bad := h (.var v) (ρ := fun _ => constant (1, 1, 1))
    (σ := fun _ => constant (0, 0, 0)) (fun _ => rfl)
  exact (by decide : ((1, 1, 1) : Cell) ≠ (0, 0, 0)) bad

private theorem dependence : ObservationalDependence termSignature.{u} actual := by
  intro _
  let v : ULift.{u} Unit := ⟨()⟩
  refine ⟨⟨ULift.{u} Unit, .var v⟩, fun _ => identity, fun _ => constant (0, 0, 0), ?_⟩
  exact (by decide : identity ≠ constant (0, 0, 0))

def family : Registration arena.{u} (type_of% @Term.scale_congr.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@Term.scale_congr.{u}, changed, changed_fails⟩
  sensitivity := sensitivity arena.Law actual changed changed_fails
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@Term.scale_congr.{u}) (Realization termSignature.{u}) Unit Unit where
  unitName := .str ``Term.scale_congr "audit"
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize termSignature (fun _ p ρ => p.2.eval ρ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.AffineTerm
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

namespace Selection

private abbrev termInput := signature Unit (fun _ => Term Unit) (fun _ => Affine)

private def actual : Realization termInput :=
  realize _ (fun _ _ t => t.eval (fun _ => constant (cellCode.symm 0))) (fun e => nomatch e)

private def erased : Realization termInput :=
  realize _ (fun _ _ _ => constant (0, 0, 0)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := termInput
  Law O := ∀ t : Term Unit,
    ¬ (affineCode (O.readout () () t) = 0 ∧
      affineCode (t.eval (fun _ => constant (cellCode.symm 21))) = 1344)

private theorem erased_fails : ¬ arena.Law erased := by
  intro bad
  exact bad (.literal identity) ⟨rfl, rfl⟩

private theorem dependence : ObservationalDependence termInput actual := by
  intro _
  refine ⟨(), .literal identity, .literal (constant (0, 0, 0)), ?_⟩
  exact (by decide : identity ≠ constant (0, 0, 0))

def family : Registration arena (type_of% Term.no_reset_identity_selection) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨Term.no_reset_identity_selection, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    Term.no_reset_identity_selection (Realization termInput) Unit Unit where
  unitName := .str ``Term.no_reset_identity_selection "audit"
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize termInput (fun _ _ t => t.eval (fun _ => constant (cellCode.symm 0)))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.AffineTerm
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Selection
end
end Reg.D5.S3.Quantum.Algebra.AffineWalsh.AffineTerm
