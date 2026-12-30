import D5.S3.Geometry.AngularReadouts.ThresholdedPolarization
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.BigOperators.Fin

/-! Exact-source registrations for the recovery threshold and its anchor estimates. -/

namespace Reg.D5.S3.Geometry.AngularReadouts.ThresholdedPolarization

open _root_.D5.S3.Geometry.AngularReadouts.ThresholdedPolarization
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

private abbrev sig := signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization sig := realize sig (fun _ _ t => t) (fun e => nomatch e)

private def erased : Realization sig := realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R :=
    ∀ n : ℕ, 2 ≤ n → ∀ t : ℝ,
      (Recovers n t ↔ 2 * ((n : ℝ) - 1) * R.readout () () t ≤ 1)

private theorem bad : ¬ arena.Law erased := by
  intro h
  have he := (h 2 (by decide) 1).2 (by norm_num [erased, realize])
  have ht := (sharp_threshold 2 (by decide) 1).1 he
  norm_num at ht

def source : Registration arena (type_of% @sharp_threshold) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sharp_threshold, erased, bad⟩
  sensitivity := sensitivity arena.Law actual erased bad
  dependence := fun _ => ⟨(), 0, 1, zero_ne_one⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sharp_threshold) (Realization sig) Unit Unit where
  unitName := .str ``sharp_threshold "audit"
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
    owner := `D5.S3.Geometry.AngularReadouts.ThresholdedPolarization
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


namespace Visibility

private abbrev sig := signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization sig := realize sig (fun _ _ t => t) (fun e => nomatch e)

private def erased : Realization sig := realize sig (fun _ _ _ => 3) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R :=
    ∀ {n : ℕ} {t : ℝ} {x : Fin n → ℝ} {i j : Fin n},
      2 ≤ n → 2 * ((n : ℝ) - 1) * t ≤ 1 → UnitVector x → 0 < x i →
      (∀ l, x l ^ 2 ≤ x i ^ 2) → x j ≠ 0 →
      2 * R.readout () () t < (x i + |x j|) ^ 2

private theorem bad : ¬ arena.Law erased := by
  intro h
  let x : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0
  have hu : UnitVector x := by norm_num [UnitVector, x, Fin.sum_univ_two]
  have hm (i : Fin 2) : x i ^ 2 ≤ x 0 ^ 2 := by
    by_cases hi : i = 0 <;> norm_num [x, hi]
  have hcontra := h (n := 2) (t := 0) (x := x) (i := 0) (j := 0)
    (by decide) (by norm_num) hu (by norm_num [x]) hm (by norm_num [x])
  norm_num [erased, realize, x] at hcontra

def source : Registration arena (type_of% @anchor_visible) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@anchor_visible, erased, bad⟩
  sensitivity := sensitivity arena.Law actual erased bad
  dependence := fun _ => ⟨(), 0, 1, zero_ne_one⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@anchor_visible) (Realization sig) Unit Unit where
  unitName := .str ``anchor_visible "audit"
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
    owner := `D5.S3.Geometry.AngularReadouts.ThresholdedPolarization
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


end Visibility

namespace Axes

private abbrev sig := signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization sig := realize sig (fun _ _ t => t) (fun e => nomatch e)

private def erased : Realization sig := realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R :=
    ∀ {n : ℕ} {t : ℝ}, 2 ≤ n →
      2 * ((n : ℝ) - 1) * R.readout () () t ≤ 1 →
      ∀ {x y : Fin n → ℝ}, UnitVector x → UnitVector y →
      (∀ j, clip t (x j^2) = clip t (y j^2)) →
      ∃ i, 0 < x i^2 ∧ x i^2 = y i^2 ∧
        (∀ j, x j^2 ≤ x i^2) ∧ (∀ j, y j^2 ≤ y i^2)

private theorem bad : ¬ arena.Law erased := by
  intro h
  let x : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0
  let y : Fin 2 → ℝ := fun i => if i = 0 then 0 else 1
  have hx : UnitVector x := by norm_num [UnitVector, x, Fin.sum_univ_two]
  have hy : UnitVector y := by norm_num [UnitVector, y, Fin.sum_univ_two]
  have ha (i : Fin 2) : clip 1 (x i^2) = clip 1 (y i^2) := by
    by_cases hi : i = 0 <;> norm_num [clip, x, y, hi]
  obtain ⟨i, _, he, _⟩ := h (n := 2) (t := 1) (by decide)
    (by norm_num [erased, realize]) hx hy ha
  by_cases hi : i = 0 <;> norm_num [x, y, hi] at he

def source : Registration arena (type_of% @axis_center) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@axis_center, erased, bad⟩
  sensitivity := sensitivity arena.Law actual erased bad
  dependence := fun _ => ⟨(), 0, 1, zero_ne_one⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@axis_center) (Realization sig) Unit Unit where
  unitName := .str ``axis_center "audit"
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
    owner := `D5.S3.Geometry.AngularReadouts.ThresholdedPolarization
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "domain", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


end Axes

end

end Reg.D5.S3.Geometry.AngularReadouts.ThresholdedPolarization
