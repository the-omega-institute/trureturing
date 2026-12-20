import D5.S3.Algebra.CommutativeAlgebra.AffineDomainLocalizationDimension
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Field.ULift
import Mathlib.RingTheory.KrullDimension.Field

/-! Observation of the Krull dimension of the principal localization. -/

namespace Reg.D5.S3.Algebra.CommutativeAlgebra.AffineDomainLocalizationDimension

open _root_.D5.S3.Algebra.CommutativeAlgebra.AffineDomainLocalizationDimension
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

universe u v

private abbrev RingParameters := Σ A : Type v, CommRing A

private abbrev dimensionSignature :=
  signature RingParameters.{v} (fun p => p.1) (fun _ => WithBot ℕ∞)

private def observedDimension (p : RingParameters.{v}) (t : p.1) : WithBot ℕ∞ :=
  letI := p.2
  ringKrullDim (Localization.Away t)

private def actual : Realization dimensionSignature.{v} :=
  realize dimensionSignature (fun _ p t => observedDimension p t) (fun e => nomatch e)

private def rejected : Realization dimensionSignature.{v} :=
  realize dimensionSignature (fun _ _ _ => ⊥) (fun e => nomatch e)

private abbrev dimensionArena : Arena where
  signature := dimensionSignature.{v}
  Law obs := ∀ (k : Type u) (A : Type v) [Field k] [inst : CommRing A]
    [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] (t : A) (_ : t ≠ 0),
    obs.readout () ⟨A, inst⟩ t = ringKrullDim A

private theorem rejected_fails : ¬ dimensionArena.{u,v}.Law rejected := by
  intro law
  let K := ULift.{u} ℚ
  let L := ULift.{v} ℚ
  let f : K →+* L := (RingHom.id ℚ).ulift
  let : Algebra K L := f.toAlgebra
  have hf : Function.Surjective f := fun y => ⟨⟨y.down⟩, rfl⟩
  let : Algebra.FiniteType K L :=
    RingHom.finiteType_algebraMap.mp (RingHom.FiniteType.of_surjective f hf)
  have h := law K L 1 one_ne_zero
  change (⊥ : WithBot ℕ∞) = ringKrullDim L at h
  rw [ringKrullDim_eq_zero_of_field] at h
  simp at h

private theorem dependence : ObservationalDependence dimensionSignature.{v} actual := by
  intro _
  let A := ULift.{v} ℚ
  refine ⟨⟨A, inferInstance⟩, 0, 1, ?_⟩
  change ringKrullDim (Localization.Away (0 : A)) ≠
    ringKrullDim (Localization.Away (1 : A))
  let : Subsingleton (Localization.Away (0 : A)) :=
    IsLocalization.subsingleton (M := Submonoid.powers (0 : A))
      (Submonoid.mem_powers 0)
  let : IsDomain (Localization.Away (1 : A)) :=
    IsLocalization.Away.isDomain (Localization.Away (1 : A)) (show (1 : A) ≠ 0 from one_ne_zero)
  rw [ringKrullDim_eq_bot_of_subsingleton]
  exact ne_of_lt ((show (⊥ : WithBot ℕ∞) < 0 by simp).trans_le
    ringKrullDim_nonneg_of_nontrivial)

def dimensionSource : Registration dimensionArena.{u,v}
    (type_of% @ringKrullDim_away_eq.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨ringKrullDim_away_eq, rejected, rejected_fails⟩
  sensitivity := sensitivity dimensionArena.Law actual rejected rejected_fails
  dependence := dependence

def dimensionAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@ringKrullDim_away_eq.{u,v}) (Realization dimensionSignature.{v}) Unit Unit where
  unitName := .str ``ringKrullDim_away_eq "audit"
  realizationName := ``dimensionSource
  realizationSource := none
  generated := false
  arena := .source ⟨dimensionArena⟩
  objectArena := .source ⟨dimensionArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source dimensionArena ⟨dimensionSource⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize dimensionSignature
    (fun _ p t => observedDimension p t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.CommutativeAlgebra.AffineDomainLocalizationDimension
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Algebra.CommutativeAlgebra.AffineDomainLocalizationDimension
