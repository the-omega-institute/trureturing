import LeanInformationAuditInterface.Contract.Registration
import D5.S3.ObserverMemory.Algorithms.WeightedArchiveClock
import Reg.Support.DependentFamily

open D5.S3.ObserverMemory.Algorithms.ArchiveClockRecovery
open D5.S3.ObserverMemory.Algorithms.WeightedArchiveClock
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace Reg.D5.S3.ObserverMemory.Algorithms.WeightedArchiveClock

noncomputable section

universe uX uA uY

@[reducible] def signature : Signature where
  Params := Type uX
  State X := List X
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Nat
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ states => states.length.mul states.length.pred) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

@[reducible] def arena : Arena where
  signature := signature
  Law R := ∀ {X : Type uX} {A : Type uA} {Y : Type uY}
    (S : System X A Y) (starts states : List X) (radius : Nat) (_ : ∀ x, x ∈ states),
      HasVisibleArchiveDecoder S starts radius ↔
        VisibleRadiusCertificate S starts (R.readout () X states) (radius.add radius)

private def resetSystem : System (ULift.{uX} Bool) (ULift.{uA} Unit) (ULift.{uY} Unit) where
  domain := fun _ _ => True
  domainDecidable := fun _ _ => inferInstance
  successor := fun _ _ => ULift.up false
  reading := fun _ _ _ => ULift.up ()
  cost := fun _ x => if x.down then 1 else 0

private def resetStarts : List (ULift.{uX} Bool) := [ULift.up false, ULift.up true]

private theorem resetStarts_complete (x : ULift.{uX} Bool) : x ∈ resetStarts := by
  rcases x with ⟨value⟩
  cases value <;> simp [resetStarts]

private theorem reset_false_absorbing (word : List (ULift.{uA} Unit)) :
    stateAfter resetSystem.{uX,uA,uY} (ULift.up false) word = ULift.up false := by
  induction word with
  | nil => rfl
  | cons action tail ih => exact ih

private theorem reset_passes_zero_budget :
    VisibleRadiusCertificate resetSystem.{uX,uA,uY} resetStarts 0 0 := by
  intro x _ y _
  constructor
  · intro pref _ a b loop _ backLeft backRight
    cases loop with
    | nil => rfl
    | cons action tail =>
      have aFalse : a = ULift.up false := backLeft.symm.trans (reset_false_absorbing tail)
      have bFalse : b = ULift.up false := backRight.symm.trans (reset_false_absorbing tail)
      rw [aFalse, bFalse]
  · intro word bounded _
    have empty := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero bounded)
    subst word
    exact ⟨Int.le_refl 0, Int.le_refl 0⟩

private theorem reset_has_no_zero_decoder :
    ¬ HasVisibleArchiveDecoder resetSystem.{uX,uA,uY} resetStarts 0 := by
  rintro ⟨decoder, covers⟩
  let action : ULift.{uA} Unit := ULift.up ()
  have hleft := covers (ULift.up false) (resetStarts_complete _) [action] (by
    simp [Legal, resetSystem])
  have hright := covers (ULift.up true) (resetStarts_complete _) [action] (by
    simp [Legal, resetSystem])
  let result := decoder [(action, ULift.up ())]
  have upper : Int.le result 0 := by
    simpa [result, visibleArchive, clock, resetSystem] using hleft.2
  have lower : Int.le 1 result := by
    simpa [result, visibleArchive, clock, resetSystem] using hright.1
  exact (show ¬ Int.le 1 0 from by change ¬ ((1 : Int) ≤ 0); decide) (Int.le_trans lower upper)

private theorem rejected_law : ¬ arena.{uX,uA,uY}.Law rejected := by
  intro law
  exact reset_has_no_zero_decoder
    ((law resetSystem.{uX,uA,uY} resetStarts resetStarts 0 resetStarts_complete).mpr reset_passes_zero_budget)

def evidence : Registration arena.{uX,uA,uY}
    (type_of% (@visible_weighted_archive_radius_iff.{uX,uA,uY})) where
  actual := actual
  bridge := Iff.rfl
  variation :=
    ⟨@visible_weighted_archive_radius_iff.{uX,uA,uY}, rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected,
    fun j h => (h (Subsingleton.elim j i)).elim, rfl, rejected_law⟩, fun e => nomatch e⟩
  dependence := by
    intro role
    cases role
    refine ⟨ULift.{uX} Bool, [], resetStarts, ?_⟩
    change (0 : Nat) ≠ 2
    decide

def registration : LeanInformationAudit.Contract.Registration.{uX+1, 0, 1, 0, 0, 0, uX+1, uX, 0, 0, 0, 0}
    (@visible_weighted_archive_radius_iff.{uX,uA,uY})
    (type_of% (realize signature.{uX} actual.{uX}.readout actual.{uX}.anchor)) Unit Unit := {
  unitName := Lean.Name.str
    (Lean.Name.str
      `D5.S3.ObserverMemory.Algorithms.WeightedArchiveClock.visible_weighted_archive_radius_iff
      "Reg.D5.S3.ObserverMemory.Algorithms.WeightedArchiveClock/Reg.D5.S3.ObserverMemory.Algorithms.WeightedArchiveClock.arena/[anonymous]")
    "__information_unit",
  realizationName := `Reg.D5.S3.ObserverMemory.Algorithms.WeightedArchiveClock.evidence,
  realizationSource := none,
  generated := false,
  arena := .source ⟨arena⟩,
  objectArena := .source ⟨arena⟩,
  catalog := Lean.Name.anonymous,
  localNames := false,
  realization := .source arena ⟨evidence⟩,
  correspondence := {stage := .evidence, objectStage := .evidence},
  bundleNonempty := .absent,
  readout := some (realize signature actual.readout actual.anchor),
  variation := .absent,
  sensitivity := .absent,
  partialSensitivity := none,
  escapeFrom := none,
  sourceSelection := some {
    owner := `D5.S3.ObserverMemory.Algorithms.WeightedArchiveClock,
    definition := none,
    coordinates := #[0],
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg", "fn", "arg"],
      stateBinder := 5,
      functionOperand := false,
      stateOperand := none,
      booleanPredicate := false }] },
  continuation := .unknown,
  familyRecord := none,
  options := #[] }

end
end Reg.D5.S3.ObserverMemory.Algorithms.WeightedArchiveClock
