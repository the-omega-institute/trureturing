import D5.S3.Observer.Separation.FixedBlockBoxTeaching
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Exact-source registration for the box teaching budget. -/

namespace Reg.D5.S3.Observer.Separation.FixedBlockBoxTeaching

open _root_.D5.S3.Observer.Separation.FixedBlockBoxTeaching (box teaching_budget_iff)
open _root_.D5.S3.Observer.Separation.FixedBlockBoolean (Realized)
open _root_.D5.S3.Observer.Separation.FixedBlockTeaching (Teaches)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

universe u v w

private abbrev sig := signature Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization sig :=
  realize sig (fun _ _ k => k) (fun e => nomatch e)

private def erased : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig
  Law R := ∀ {I : Type u} {X : I → Type v} {Y : Type w}
    [Fintype I] [Nonempty I] [∀ i, Fintype (X i)]
    (A : ∀ i, Finset (X i)),
    (∀ i, (A i).Nonempty) → (∀ i, ∃ v : X i, v ∉ A i) →
    ∀ (hit off : Y), hit ≠ off → ∀ k : ℕ,
    (∃ S, S.card ≤ k ∧ Teaches (fun _ => True) (box A hit off) S) ↔
      (Finset.univ.sup fun i => (A i).card) +
        (∑ i, (Fintype.card (X i) - (A i).card)) + 2 ^ Fintype.card I ≤
      R.readout () () k + (1 + Fintype.card I)

private theorem bad : ¬ arena.{u, v, w}.Law erased := by
  intro h
  let I := ULift.{u} Unit
  let X := ULift.{v} Bool
  let Y := ULift.{w} Bool
  let A : I → Finset X := fun _ => {⟨true⟩}
  let hit : Y := ⟨true⟩
  let off : Y := ⟨false⟩
  have inside (i : I) : (A i).Nonempty := ⟨⟨true⟩, Finset.mem_singleton_self _⟩
  have proper (i : I) : ∃ v : X, v ∉ A i := ⟨⟨false⟩, fun hm => (by decide : (⟨false⟩ : X) ≠ ⟨true⟩) (Finset.mem_singleton.mp hm)⟩
  have hne : hit ≠ off := by decide
  have hc (i : I) : (A i).card = 1 := Finset.card_singleton _
  have hI : Fintype.card I = 1 := by simp [I]
  have hX : Fintype.card X = 2 := by simp [X]
  have hsup : (Finset.univ.sup fun i => (A i).card) = 1 := by
    simp only [hc, Finset.sup_const Finset.univ_nonempty]
  have hsum : (∑ i, (Fintype.card X - (A i).card)) = 1 := by
    simp [hc, hX]
  have teach := (teaching_budget_iff A inside proper hit off hne 2).mpr (by
    rw [hsup, hsum, hI]
    decide)
  have impossible := (h A inside proper hit off hne 2).mp teach
  change (Finset.univ.sup fun i => (A i).card) +
        (∑ i, (Fintype.card X - (A i).card)) + 2 ^ Fintype.card I ≤
      0 + (1 + Fintype.card I) at impossible
  rw [hsup, hsum, hI] at impossible
  omega

def source : Registration arena.{u, v, w} (type_of% @teaching_budget_iff.{u, v, w}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@teaching_budget_iff.{u, v, w}, erased, bad⟩
  sensitivity := sensitivity arena.Law actual erased bad
  dependence := by
    intro _
    refine ⟨(), 0, 1, ?_⟩
    change (0 : ℕ) ≠ 1
    decide

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@teaching_budget_iff.{u, v, w}) (Realization sig) Unit Unit where
  unitName := .str ``teaching_budget_iff "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v, w}⟩
  objectArena := .source ⟨arena.{u, v, w}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u, v, w} ⟨source.{u, v, w}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ k => k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Separation.FixedBlockBoxTeaching
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "arg", "arg", "fn", "arg"]
      stateBinder := 12
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Observer.Separation.FixedBlockBoxTeaching
