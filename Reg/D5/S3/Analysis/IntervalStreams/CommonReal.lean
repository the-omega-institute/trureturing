import D5.S3.Analysis.IntervalStreams.CommonReal
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands

/-! Observation of the membership of a real number in the intervals of a rational stream. -/

compile_only_with_mathlib

namespace Reg.D5.S3.Analysis.IntervalStreams.CommonReal

open _root_.D5.S3.Analysis.IntervalStreams.LevelwiseOverlap
open _root_.D5.S3.Analysis.IntervalStreams.CommonReal
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

universe u

private abbrev constant (q : ℚ) : Stream ℚ := ⟨fun _ => q, fun _ => q⟩
private theorem keeps_constant (q : ℚ) : Keeps (· ≤ ·) (constant q) :=
  fun _ _ => ⟨fun h => ⟨0, fun _ _ => h⟩, fun h => ⟨0, fun _ _ => h⟩⟩
private theorem not_lies : ¬ LiesIn 0 (constant 1) := fun h => by
  have := (h 0).1
  norm_num at this

namespace Common

private abbrev sig : Signature :=
  signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization sig :=
  realize sig (fun _ _ x => x) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ {ι : Type u} {I : ι → Stream ℚ} (_ : ∀ i, Keeps (· ≤ ·) (I i)),
      (∀ i j, Overlap (· ≤ ·) (I i) (I j)) ↔ ∃ r : ℝ, ∀ i, LiesIn (R.readout () () r) (I i)

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  obtain ⟨_, hr⟩ := (h (ι := PUnit.{u + 1}) (I := fun _ => constant 1) (fun _ => keeps_constant 1)).1
    fun _ _ _ => ⟨le_refl _, le_refl _⟩
  exact not_lies (hr ⟨⟩)

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  exact ⟨(), 0, 1, zero_ne_one⟩

def source : Registration arena.{u} (type_of% @overlap_iff_common_real.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@overlap_iff_common_real, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@overlap_iff_common_real.{u}) (Realization sig) Unit Unit where
  unitName := .str ``overlap_iff_common_real "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ x => x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalStreams.CommonReal
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "body", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Common

namespace Shrinking

private abbrev sig : Signature :=
  signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization sig :=
  realize sig (fun _ _ x => x) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ {J : Stream ℚ} (_ : Keeps (· ≤ ·) J ∧ Ordered (· ≤ ·) J),
      List.TFAE [
        ∀ ε : ℚ, 0 < ε → ∃ m, J.upper m - J.lower m < ε,
        ∃! r : ℝ, LiesIn (R.readout () () r) J,
        ∀ I K : Stream ℚ, Nested (· ≤ ·) I ∧ Ordered (· ≤ ·) I →
          Nested (· ≤ ·) K ∧ Ordered (· ≤ ·) K →
          Overlap (· ≤ ·) I J → Overlap (· ≤ ·) J K → Overlap (· ≤ ·) I K]

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have equivalent := h (J := constant 1) ⟨keeps_constant 1, fun _ => le_refl _⟩
  have forward := (equivalent.out 1 2).1
  obtain ⟨_, hr, _⟩ := forward fun ε hε => ⟨0, by simpa using hε⟩
  exact not_lies hr

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  exact ⟨(), 0, 1, zero_ne_one⟩

def source : Registration arena (type_of% @shrinking_tfae) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@shrinking_tfae, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@shrinking_tfae) (Realization sig) Unit Unit where
  unitName := .str ``shrinking_tfae "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ x => x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalStreams.CommonReal
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "fn", "arg", "arg", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Shrinking

end

end Reg.D5.S3.Analysis.IntervalStreams.CommonReal
