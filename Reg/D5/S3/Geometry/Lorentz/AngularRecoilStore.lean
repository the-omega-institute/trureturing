import D5.S3.Geometry.Lorentz.AngularRecoilStore
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Tactic.NormNum
import Reg.Support.UniverseSingleReadout

open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Geometry.Lorentz.AngularRecoilStore
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Geometry.Lorentz.AngularRecoilStore

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℤ) (fun _ => ℤ)

private def actual : Realization signature :=
  realize signature (fun _ _ charge => charge) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def overlapLaw (R : Realization signature) : Prop :=
  ∀ (n₁ n₂ e₁ e₂ m₁ m₂ : ℤ),
    (n₁ - m₁ = n₂ - m₂ ∧ e₁ + n₁ * n₁ - (n₁ - m₁) * (n₁ - m₁) =
      e₂ + n₂ * n₂ - (n₂ - m₂) * (n₂ - m₂)) ↔
    (n₁ - n₂ = m₁ - m₂ ∧ e₂ - e₁ = (R.readout () () m₁ - m₂) * (n₁ + n₂))

private abbrev arena : Arena := ⟨signature, overlapLaw⟩

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have store := ((law 3 1 7 15 1 (-1)).mp (by norm_num)).2
  change (15 : ℤ) - 7 = (0 - (-1)) * (3 + 1) at store
  norm_num at store

def source : Registration arena (type_of% matching_recoil_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨matching_recoil_iff, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := by
    intro _
    exact ⟨(), 0, 1, zero_ne_one⟩

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    matching_recoil_iff (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.Lorentz.AngularRecoilStore.matching_recoil_iff.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Lorentz.AngularRecoilStore.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ charge => charge) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Lorentz.AngularRecoilStore
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
        "arg", "arg", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.Lorentz.AngularRecoilStore
