import D5.S3.Geometry.AngularReadouts.PairOnlyPolarization
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Exact-source registrations for the two reduced clipped readouts. -/

namespace Reg.D5.S3.Geometry.AngularReadouts.PairOnlyPolarization

open _root_.D5.S3.Geometry.AngularReadouts.PairOnlyPolarization
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

namespace Pairs

private abbrev sig := signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization sig := realize sig (fun _ _ t => t) (fun e => nomatch e)

private def erased : Realization sig := realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R :=
    ∀ n : ℕ, 3 ≤ n → ∀ t : ℝ,
      (RecoversPairs n t ↔ 2 * ((n : ℝ) - 1) * R.readout () () t ≤ 1)

private theorem bad : ¬ arena.Law erased := by
  intro h
  have he := (h 3 (by decide) 1).2 (by norm_num [erased, realize])
  have ht := (sharp_pairs 3 (by decide) 1).1 he
  norm_num at ht

def source : Registration arena (type_of% @sharp_pairs) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sharp_pairs, erased, bad⟩
  sensitivity := sensitivity arena.Law actual erased bad
  dependence := fun _ => ⟨(), 0, 1, zero_ne_one⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sharp_pairs) (Realization sig) Unit Unit where
  unitName := .str ``sharp_pairs "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ t => t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.AngularReadouts.PairOnlyPolarization
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


end Pairs

namespace Except

private abbrev sig := signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization sig := realize sig (fun _ _ t => t) (fun e => nomatch e)

private def erased : Realization sig := realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R :=
    ∀ {n : ℕ}, 2 ≤ n → ∀ (p q : Fin n) (label : Bool) (t : ℝ),
      (RecoversExcept p q label t ↔ 2 * ((n : ℝ) - 1) * R.readout () () t ≤ 1)

private theorem bad : ¬ arena.Law erased := by
  intro h
  have he := (h (n := 2) (by decide) 0 1 true 1).2 (by norm_num [erased, realize])
  have ht := (sharp_except (n := 2) (by decide) 0 1 true 1).1 he
  norm_num at ht

def source : Registration arena (type_of% @sharp_except) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sharp_except, erased, bad⟩
  sensitivity := sensitivity arena.Law actual erased bad
  dependence := fun _ => ⟨(), 0, 1, zero_ne_one⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sharp_except) (Realization sig) Unit Unit where
  unitName := .str ``sharp_except "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ t => t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.AngularReadouts.PairOnlyPolarization
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "fn", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


end Except

end

end Reg.D5.S3.Geometry.AngularReadouts.PairOnlyPolarization
