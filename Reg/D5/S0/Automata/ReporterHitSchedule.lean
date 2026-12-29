import D5.S0.Automata.ReporterHitSchedule
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S0.Automata.ReporterHitSchedule

open _root_.D5.S0.Automata.PeriodicReport
open _root_.D5.S0.Automata.ReporterHitSchedule
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ N => N) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  change (0 : ℕ) ≠ 1
  decide

namespace NeedleCoverIff

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (q n : ℕ) (a b : Bool) (_hq : 2 ≤ q) (_hn : 0 < n)
    (_hab : a ≠ b) (N : ℕ),
    (∃ x : Word, List.replicate n b <+: x ∧ x.length ≤ N ∧
      Covers q (needle a b n) x) ↔
    q * (n + 1) - 1 + (q - 2) / orbit q (n + 1) ≤ R.readout () () N

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have hab : true ≠ false := by decide
  have he := (needle_cover_iff 2 1 true false
    (by decide) (by decide) hab 3).mpr (by decide)
  have hl := (h 2 1 true false (by decide) (by decide) hab 3).mp he
  change 2 * (1 + 1) - 1 + (2 - 2) / orbit 2 (1 + 1) ≤ (0 : ℕ) at hl
  exact (by decide : ¬ 2 * (1 + 1) - 1 + (2 - 2) / orbit 2 (1 + 1) ≤ 0) hl

def sourceRegistration :
    Registration arena (type_of% @needle_cover_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@needle_cover_iff, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@needle_cover_iff) (Realization signature) Unit Unit where
  unitName := .str ``needle_cover_iff "__information_unit"
  realizationName := ``sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ N => N) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Automata.ReporterHitSchedule
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #[
        "body", "body", "body", "body",
        "body", "body", "body", "body",
        "arg", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end NeedleCoverIff

end Reg.D5.S0.Automata.ReporterHitSchedule
