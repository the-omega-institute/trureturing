import D5.S3.Combinatorics.Polycubes.ThresholdTwelveAxisRows
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The column-change observation for the complementary twelve-axis obstruction. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Polycubes.ThresholdTwelveAxisRows

open Finset
open _root_.D5.S3.Combinatorics.Polycubes
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open IntervalThresholdObstruction IntervalRowFiber ThresholdPairCarriers
open _root_.D5.S3.Combinatorics.Polycubes.ThresholdTwelveAxisRows
open LeanInformationAudit

noncomputable section

private abbrev signature :=
  Reg.Support.SingleDependentReadout.signature ℕ (fun n => Finset (Fin n)) (fun _ => ℕ)

private def actualReadout : Realization signature :=
  realize signature (fun _ _ indices => indices.card) (fun e => nomatch e)

private def relaxedReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law T := ∀ {n : ℕ} {w : Fin 12 → ℕ} {q : ℕ}
    (rows : Fin (n+1) → Finset (Fin 12))
    (_ : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (_ : ∀ j, T.readout () n (changes (fun i c => decide (c ∈ rows i)) j) ≤ 2)
    {A B C D : Finset (Fin 12)} {t x : Fin 12}
    (_ : minimalWinner w q A) (_ : minimalWinner w q B)
    (_ : minimalWinner w q C) (_ : minimalWinner w q D)
    (_ : B ∩ D = ∅) (_ : B ∪ D = univ) (_ : A ∩ C = {t,x}) (_ : t ≠ x)
    (_ : 3 ≤ A.card) (_ : 3 ≤ C.card) (_ : A.card + C.card = 8)
    (_ : A.card % 2 = C.card % 2)
    (_ : B.card % 2 ≠ A.card % 2) (_ : D.card % 2 ≠ A.card % 2)
    (_ : ∀ U V, minimalWinner w q U → minimalWinner w q V → 12 ≤ carrierCost 3 U V), False

private def w : Fin 12 → ℕ := ![5,5,1,1,2,2,2,2,2,2,2,2]
private def A : Finset (Fin 12) := {0,1,5,6}
private def C : Finset (Fin 12) := {0,1,7,8}
private def B : Finset (Fin 12) := {0,1,2,3,4}
private def D : Finset (Fin 12) := {5,6,7,8,9,10,11}

local instance (S : Finset (Fin 12)) : Decidable (winning w 14 S) := by
  unfold winning
  infer_instance

local instance (S : Finset (Fin 12)) : Decidable (minimalWinner w 14 S) := by
  unfold minimalWinner
  infer_instance

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4096 in
-- The certificate considers every subset of the twelve-axis carrier.
private theorem winner_shape :
    ∀ S : Finset (Fin 12), winning w 14 S →
      4 ≤ S.card ∧ (S.card ≤ 5 → 0 ∈ S ∧ 1 ∈ S) := by
  decide +kernel

private theorem pair_minimum {S T : Finset (Fin 12)}
    (sWin : winning w 14 S) (tWin : winning w 14 T) : 12 ≤ carrierCost 3 S T := by
  classical
  obtain ⟨sMin,sHeavy⟩ := winner_shape S sWin
  obtain ⟨tMin,tHeavy⟩ := winner_shape T tWin
  have count := card_union_add_card_inter S T
  by_cases zero : (S ∩ T).card = 0
  · have empty : S ∩ T = ∅ := card_eq_zero.mp zero
    have total : (∑ x : Fin 12, w x) = 28 := by decide +kernel
    have positive : ∀ x : Fin 12, 0 < w x := by decide +kernel
    have sum := sum_union_inter (s₁ := S) (s₂ := T) (f := w)
    rw [empty,sum_empty,add_zero] at sum
    have all : S ∪ T = univ := by
      by_contra notAll
      obtain ⟨i,away⟩ : ∃ i : Fin 12, i ∉ S ∪ T := by
        by_contra! h
        exact notAll (eq_univ_of_forall h)
      have upper : (∑ x ∈ insert i (S ∪ T), w x) ≤ ∑ x : Fin 12, w x :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
      rw [sum_insert away,total] at upper
      have h := positive i
      unfold winning at sWin tWin
      omega
    simp [carrierCost,all,zero]
  · unfold carrierCost
    by_cases enough : 10 ≤ S.card + T.card
    · omega
    · obtain ⟨s0,s1⟩ := sHeavy (by omega)
      obtain ⟨t0,t1⟩ := tHeavy (by omega)
      have sub : ({0,1} : Finset (Fin 12)) ⊆ S ∩ T := by
        simp [insert_subset_iff,s0,s1,t0,t1]
      have size : ({0,1} : Finset (Fin 12)).card = 2 := by decide +kernel
      have overlap := card_le_card sub
      omega

private theorem witness_minimal {S : Finset (Fin 12)} (quota : (∑ i ∈ S, w i) = 14) :
    minimalWinner w 14 S := by
  have positive : ∀ i, 0 < w i := by decide +kernel
  refine ⟨by unfold winning; omega,?_⟩
  intro T proper win
  obtain ⟨i,iS,iT⟩ : ∃ i ∈ S, i ∉ T := by
    by_contra! all
    exact (Finset.ssubset_iff_subset_ne.mp proper).2 (subset_antisymm proper.subset all)
  have larger : insert i T ⊆ S := insert_subset_iff.mpr ⟨iS,proper.subset⟩
  have bound := sum_le_sum_of_subset_of_nonneg (f := w) larger (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert iT] at bound
  have weightPositive := positive i
  unfold winning at win
  omega

private lemma sample_A : minimalWinner w 14 A := witness_minimal (by decide +kernel)
private lemma sample_B : minimalWinner w 14 B := witness_minimal (by decide +kernel)
private lemma sample_C : minimalWinner w 14 C := witness_minimal (by decide +kernel)
private lemma sample_D : minimalWinner w 14 D := witness_minimal (by decide +kernel)

private lemma relaxed_listing :
    ∃ (n : ℕ) (rows : Fin (n + 1) → Finset (Fin 12)),
      ∀ S, minimalWinner w 14 S ↔ ∃ i, rows i = S := by
  classical
  let Winning := {S : Finset (Fin 12) // minimalWinner w 14 S}
  let _ : Nonempty Winning := ⟨⟨A, sample_A⟩⟩
  have card_pos := Fintype.card_pos (α := Winning)
  let n := Fintype.card Winning - 1
  have size : n + 1 = Fintype.card Winning := by dsimp [n]; omega
  let e : Fin (n + 1) ≃ Winning := (finCongr size).trans (Fintype.equivFin Winning).symm
  refine ⟨n, fun i => (e i).val, fun S => ⟨?_, ?_⟩⟩
  · intro win
    obtain ⟨i,hi⟩ := e.surjective ⟨S,win⟩
    exact ⟨i,congrArg Subtype.val hi⟩
  · rintro ⟨i,rfl⟩
    exact (e i).property

private theorem observation_matches_source
    (T : Realization signature)
    (observe : ∀ (n : ℕ) (indices : Finset (Fin n)), T.readout () n indices = indices.card) :
    arena.Law T ↔ (type_of% @complementary_twelve_excludes_two_gains) := by
  simp only [observe]

private theorem rejects_relaxed_readout : ¬ arena.Law relaxedReadout := by
  intro law
  obtain ⟨n, rows, complete⟩ := relaxed_listing
  exact law rows complete (fun _ => Nat.zero_le _)
    (A := A) (B := B) (C := C) (D := D) (t := 0) (x := 1)
    sample_A sample_B sample_C sample_D
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (fun _ _ mS mT => pair_minimum mS.1 mT.1)


def columnChanges : Registration arena (type_of% @complementary_twelve_excludes_two_gains) where
  actual := actualReadout
  bridge := (observation_matches_source actualReadout (fun _ _ => rfl)).symm
  variation := ⟨(observation_matches_source actualReadout (fun _ _ => rfl)).mpr
    (@complementary_twelve_excludes_two_gains), relaxedReadout, rejects_relaxed_readout⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejects_relaxed_readout
  dependence := by
    intro _
    refine ⟨1, ∅, {0}, ?_⟩
    change (0 : ℕ) ≠ 1
    exact Nat.zero_ne_one

def changeRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@complementary_twelve_excludes_two_gains) (Realization signature) Unit Unit where
  unitName := Lean.Name.str
    `D5.S3.Combinatorics.Polycubes.ThresholdTwelveAxisRows.complementary_twelve_excludes_two_gains
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.ThresholdTwelveAxisRows.columnChanges
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨columnChanges⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ indices => indices.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.ThresholdTwelveAxisRows
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "domain", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Polycubes.ThresholdTwelveAxisRows
