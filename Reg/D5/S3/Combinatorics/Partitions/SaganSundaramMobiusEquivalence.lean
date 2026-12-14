import D5.S3.Combinatorics.Partitions.SaganSundaramMobiusEquivalence
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Combinatorics.Partitions.SaganSundaramMobiusEquivalence

open SaganSundaram
open SaganMobius.CutChain (orderedNumber unorderedNumber)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.Reg.Support.SingleDependentReadout (sensitivity)

noncomputable section

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ (fun _ => ℕ) (fun _ => ℤ)

private theorem B_one : B 1 1 = 1 := by
  change Fintype.card (Words 1 1 0) = 1
  refine Fintype.card_eq_one_iff.mpr ⟨⟨Equiv.refl _, ?_⟩, fun _ => Subsingleton.elim _ _⟩
  intro k
  simp [Descent, Pattern, Nat.pos_iff_ne_zero]

private theorem B_two : B 1 2 = 0 := by
  change Fintype.card (Words 1 2 1) = 0
  refine Fintype.card_eq_zero_iff.mpr ⟨fun word => ?_⟩
  have descent := (word.2 1).mpr (by simp [Pattern])
  rcases descent with ⟨h, _⟩
  exact Nat.lt_irrefl _ h.2

private theorem A_one : A 1 1 = 1 := by
  rw [A_recurrence (d := 1) (m := 1) (by decide) (by decide)]
  norm_num [B_one, A_zero]

private theorem A_two : A 1 2 = 1 := by
  rw [A_recurrence (d := 1) (m := 2) (by decide) (by decide)]
  have indices : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
  rw [indices, Finset.sum_insert (by decide : 1 ∉ ({2} : Finset ℕ)), Finset.sum_singleton]
  norm_num [B_one, B_two, A_one]

abbrev orderedArena : Arena where
  signature := signature
  Law R := ∀ {d : ℕ} (_hd : 0 < d),
    (∀ m : ℕ, 0 < m → orderedNumber d m = R.readout () d m) ↔
    (∀ m : ℕ, 0 < m → unorderedNumber d m = signedB d m)

abbrev unorderedArena : Arena where
  signature := signature
  Law R := ∀ {d : ℕ} (_hd : 0 < d),
    (∀ m : ℕ, 0 < m → orderedNumber d m = signedA d m) ↔
    (∀ m : ℕ, 0 < m → unorderedNumber d m = R.readout () d m)

/-- Matching a Möbius family everywhere and shifting it everywhere give opposite
truth values at the fixed block size one. -/
private theorem hasRejectedReadout (number : ℕ → ℕ → ℤ) (other : Prop) :
    ∃ R : Realization signature,
      ¬ ((∀ m : ℕ, 0 < m → number 1 m = R.readout () 1 m) ↔ other) := by
  by_cases holds : other
  · refine ⟨realize signature (fun _ d m => number d m + 1) (fun e => nomatch e), ?_⟩
    intro h
    have contradictionAtOne := h.mpr holds 1 (by decide)
    change number 1 1 = number 1 1 + 1 at contradictionAtOne
    omega
  · refine ⟨realize signature (fun _ d m => number d m) (fun e => nomatch e), ?_⟩
    intro h
    exact holds (h.mp (fun _ _ => rfl))

private theorem orderedRejected : ∃ bad, ¬ orderedArena.Law bad := by
  obtain ⟨bad, rejects⟩ := hasRejectedReadout orderedNumber
    (∀ m : ℕ, 0 < m → unorderedNumber 1 m = signedB 1 m)
  exact ⟨bad, fun h => rejects (h (d := 1) (by decide))⟩

private theorem unorderedRejected : ∃ bad, ¬ unorderedArena.Law bad := by
  obtain ⟨bad, rejects⟩ := hasRejectedReadout unorderedNumber
    (∀ m : ℕ, 0 < m → orderedNumber 1 m = signedA 1 m)
  exact ⟨bad, fun h => rejects (h (d := 1) (by decide)).symm⟩

def orderedFamily : Registration orderedArena (type_of% @question_2_5_exact) where
  actual := realize signature (fun _ d m => signedA d m) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@question_2_5_exact, orderedRejected⟩
  sensitivity := by
    obtain ⟨bad, rejects⟩ := orderedRejected
    exact sensitivity orderedArena.Law _ bad rejects
  dependence := by
    intro role
    refine ⟨1, 1, 2, ?_⟩
    change signedA 1 1 ≠ signedA 1 2
    norm_num [signedA, A_one, A_two]

def unorderedFamily : Registration unorderedArena (type_of% @question_2_5_exact) where
  actual := realize signature (fun _ d m => signedB d m) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@question_2_5_exact, unorderedRejected⟩
  sensitivity := by
    obtain ⟨bad, rejects⟩ := unorderedRejected
    exact sensitivity unorderedArena.Law _ bad rejects
  dependence := by
    intro role
    refine ⟨1, 1, 2, ?_⟩
    change signedB 1 1 ≠ signedB 1 2
    norm_num [signedB, B_one, B_two]

def registerOrdered : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@question_2_5_exact) (Realization signature) Unit Unit where
  unitName := `SaganSundaram.question_2_5_exact.orderedAudit
  realizationName := `Reg.D5.S3.Combinatorics.Partitions.SaganSundaramMobiusEquivalence.orderedFamily
  realizationSource := none
  generated := false
  arena := .source ⟨orderedArena⟩
  objectArena := .source ⟨orderedArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source orderedArena ⟨orderedFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ d m => signedA d m) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Partitions.SaganSundaramMobiusEquivalence
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "body", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def registerUnordered : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@question_2_5_exact) (Realization signature) Unit Unit where
  unitName := `SaganSundaram.question_2_5_exact.unorderedAudit
  realizationName := `Reg.D5.S3.Combinatorics.Partitions.SaganSundaramMobiusEquivalence.unorderedFamily
  realizationSource := none
  generated := false
  arena := .source ⟨unorderedArena⟩
  objectArena := .source ⟨unorderedArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source unorderedArena ⟨unorderedFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ d m => signedB d m) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Partitions.SaganSundaramMobiusEquivalence
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg", "body", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Partitions.SaganSundaramMobiusEquivalence
