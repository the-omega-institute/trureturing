import LeanInformationAuditInterface.Contract.Registration
import D5.S3.ObserverMemory.Algorithms.WeightedArchiveClockPrefix
import Reg.Support.DependentFamily

open D5.S3.ObserverMemory.Algorithms.ArchiveClockRecovery
open D5.S3.ObserverMemory.Algorithms.WeightedArchiveClockPrefix
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace Reg.D5.S3.ObserverMemory.Algorithms.WeightedArchiveClockPrefix

noncomputable section
universe uX uA uY

@[reducible] def signature : Signature where
  Params := Unit
  State _ := Nat
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Nat
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ n => n) (fun impossible => nomatch impossible)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun impossible => nomatch impossible)

@[reducible] def arena : Arena where
  signature := signature
  Law R := ∀ {X : Type uX} {A : Type uA} {Y : Type uY}
    (S : System X A Y) (starts : List X) (limit radius : Nat),
    HasVisibleArchiveDecoderThrough S starts (R.readout () () limit) radius ↔
      ∀ x ∈ starts, ∀ y ∈ starts, ∀ left right,
        left.length ≤ limit → right.length ≤ limit →
        Legal S x left → Legal S y right → visibleArchive S x left = visibleArchive S y right →
        clock S x left - clock S y right ≤ (radius : Int) + radius

private def resetSystem : System (ULift.{uX} Bool) (ULift.{uA} Unit) (ULift.{uY} Unit) where
  domain := fun _ _ => True
  domainDecidable := fun _ _ => isTrue trivial
  successor := fun _ _ => ULift.up false
  reading := fun _ _ _ => ULift.up ()
  cost := fun _ x => if x.down then 1 else 0

private theorem rejected_law : ¬ arena.{uX,uA,uY}.Law rejected := by
  intro law
  let l : ULift.{uX} Bool := ULift.up true
  let r : ULift.{uX} Bool := ULift.up false
  let a : ULift.{uA} Unit := ULift.up ()
  have noData : HasVisibleArchiveDecoderThrough resetSystem.{uX,uA,uY} [l, r] 0 0 := by
    refine ⟨fun _ => 0, ?_⟩
    intro x _ word _ short
    have nil := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero short)
    subst word
    exact ⟨Int.le_refl 0, Int.le_refl 0⟩
  have claimed := (law resetSystem [l, r] 1 0).mp noData
  have bad := claimed l (by simp) r (by simp) [a] [a] (by decide) (by decide)
    ⟨trivial, trivial⟩ ⟨trivial, trivial⟩ rfl
  exact (show ¬ (1 : Int) ≤ 0 by decide) bad

def evidence : Registration arena.{uX,uA,uY}
    (type_of% (@has_visible_archive_decoder_through_iff.{uX,uA,uY})) where
  actual := actual
  bridge := Iff.rfl
  variation :=
    ⟨@has_visible_archive_decoder_through_iff.{uX,uA,uY}, rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected,
    fun j h => (h (Subsingleton.elim j i)).elim, rfl, rejected_law⟩, fun impossible =>
      nomatch impossible⟩
  dependence := by
    intro role
    cases role
    exact ⟨(), 0, 1, by decide⟩


def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@has_visible_archive_decoder_through_iff.{uX,uA,uY})
    (type_of% (realize signature actual.readout actual.anchor)) Unit Unit := {
  unitName := Lean.Name.str
    (Lean.Name.str
      `D5.S3.ObserverMemory.Algorithms.WeightedArchiveClockPrefix.has_visible_archive_decoder_through_iff
      "Reg.D5.S3.ObserverMemory.Algorithms.WeightedArchiveClockPrefix/Reg.D5.S3.ObserverMemory.Algorithms.WeightedArchiveClockPrefix.arena/[anonymous]")
    "__information_unit",
  realizationName := `Reg.D5.S3.ObserverMemory.Algorithms.WeightedArchiveClockPrefix.evidence,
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
    owner := `D5.S3.ObserverMemory.Algorithms.WeightedArchiveClockPrefix,
    definition := none,
    coordinates := #[],
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"],
      stateBinder := 5,
      functionOperand := false,
      stateOperand := none,
      booleanPredicate := false }] },
  continuation := .unknown,
  familyRecord := none,
  options := #[] }


end

end Reg.D5.S3.ObserverMemory.Algorithms.WeightedArchiveClockPrefix
