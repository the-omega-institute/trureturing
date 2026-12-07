import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Arith.Primes.CloitreLCMThresholdRefutation
import Reg.Support.DependentFamily

/-!
# Escape registration for the exact permanent threshold at modulus two
-/

namespace Reg.D5.S3.Arith.Primes.CloitreLCMThresholdRefutation

open _root_.D5.S3.Arith.Primes.CloitreLCMThresholdRefutation
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

abbrev signature : Signature where
  Params := Unit
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ t => t) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 3) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ t : ℕ, Admissible 2 (r.readout () () t) ↔ 4 ≤ t

private theorem rejected_law : ¬ arena.Law rejected :=
  fun h => (by decide : ¬ 4 ≤ 3) ((admissible_two_iff 3).mp ((h 4).mpr le_rfl))

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 4, 3, ?_⟩
  change (4 : ℕ) ≠ 3
  decide

def source_registration : Registration arena (type_of% admissible_two_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨admissible_two_iff, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejected, fun j h => (h (Subsingleton.elim j i)).elim, rfl, rejected_law⟩
    · intro e
      exact nomatch e
  dependence := actual_dependence

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      admissible_two_iff (Realization signature) Unit Unit := {
  unitName := `Reg.D5.S3.Arith.Primes.CloitreLCMThresholdRefutation.unit
  realizationName := `Reg.D5.S3.Arith.Primes.CloitreLCMThresholdRefutation.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ t => t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Primes.CloitreLCMThresholdRefutation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Reg.D5.S3.Arith.Primes.CloitreLCMThresholdRefutation
