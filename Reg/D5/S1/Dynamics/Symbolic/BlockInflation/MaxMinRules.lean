import D5.S1.Dynamics.Symbolic.BlockInflation.MaxMinRules
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observation of the family of maxima of minima. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S1.Dynamics.Symbolic.BlockInflation.MaxMinRules

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.D5.S1.Dynamics.Symbolic.BlockInflation.ScaleSets
open _root_.D5.S1.Dynamics.Symbolic.BlockInflation.MaxMinRules

universe u

namespace Family

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ ι : Type u, Σ _ : DecidableEq ι, Σ _ : ι, ι) (fun _ => ℕ)
    (fun p => ((p.1 → ℤ) → Bool) → (p.1 → ℤ) → Bool)

private noncomputable def actual : Realization signature.{u} :=
  realize signature
    (fun _ p h => letI := p.2.1; maxMinRule p.2.2.1 p.2.2.2 h)
    (fun e => nomatch e)

/-- Every member of the family is replaced by the first one. -/
private noncomputable def rejected : Realization signature.{u} :=
  realize signature (fun _ p _ => letI := p.2.1; maxMinRule p.2.2.1 p.2.2.2 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law T := ∀ {ι : Type u} [DecidableEq ι] {i j : ι} (_ : i ≠ j),
    Function.Injective (T.readout () ⟨ι, inferInstance, i, j⟩) ∧ ∀ h : ℕ, 1 ≤ h →
      (∀ b, 1 ≤ b → ScaleLaw (maxMinRule i j h) b) ∧
      ∀ N : Finset (ι → ℤ), (maxMinRule i j h ≠ fun x v => N.sup fun n => x (v + n)) ∧
        maxMinRule i j h ≠ fun x v => N.inf fun n => x (v + n)

private theorem rejected_fails : ¬ arena.{u}.Law rejected := by
  intro law
  have h := (law (ι := ULift Bool) (i := ⟨true⟩) (j := ⟨false⟩) (by simp)).1
  exact Nat.zero_ne_one (h rfl)

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨⟨ULift Bool, inferInstance, ⟨true⟩, ⟨false⟩⟩, (0 : ℕ), (1 : ℕ), fun h => ?_⟩
  exact Nat.zero_ne_one ((maxMinRule_exact (i := (⟨true⟩ : ULift.{u} Bool)) (j := ⟨false⟩)
    (by simp)).1 h)

noncomputable def source : Registration arena.{u} (type_of% @maxMinRule_exact.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@maxMinRule_exact, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@maxMinRule_exact.{u})
    (Realization signature.{u}) Unit Unit where
  unitName := .str ``maxMinRule_exact "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature
      (fun _ p h => letI := p.2.1; maxMinRule p.2.2.1 p.2.2.2 h)
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Dynamics.Symbolic.BlockInflation.MaxMinRules
    definition := none
    coordinates := #[0, 2, 3]
    readouts := #[{
      path := #[
        "body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Family

end Reg.D5.S1.Dynamics.Symbolic.BlockInflation.MaxMinRules
