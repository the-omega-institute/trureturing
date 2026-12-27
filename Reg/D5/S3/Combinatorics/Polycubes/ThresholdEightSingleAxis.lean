import D5.S3.Combinatorics.Polycubes.ThresholdEightSingleAxis
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The column-change observation at the radius-plus-eight boundary with a single common axis. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Polycubes.ThresholdEightSingleAxis

open Finset
open _root_.D5.S3.Combinatorics.Polycubes
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open IntervalThresholdObstruction IntervalRowFiber ThresholdPairCarriers
open _root_.D5.S3.Combinatorics.Polycubes.ThresholdEightSingleAxis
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
  Law T := ∀ {k n r : ℕ} {w : Fin k → ℕ} {q : ℕ} (rows : Fin (n + 1) → Finset (Fin k))
    (_ : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (_ : ∀ j, T.readout () n (changes (fun i c => decide (c ∈ rows i)) j) ≤ 2)
    {A B C D : Finset (Fin k)} {g t : Fin k}
    (_ : minimalWinner w q A) (_ : minimalWinner w q B)
    (_ : minimalWinner w q C) (_ : minimalWinner w q D)
    (_ : B ∩ D = {g}) (_ : B ∪ D = univ) (_ : t ≠ g)
    (_ : A ∩ C = {g,t}) (_ : 4 ≤ A.card) (_ : 4 ≤ C.card)
    (_ : A.card + C.card = 10) (_ : A.card % 2 = C.card % 2)
    (_ : B.card % 2 ≠ A.card % 2) (_ : D.card % 2 ≠ A.card % 2)
    (_ : k = r+8) (_ : 1 ≤ r)
    (_ : ∀ S T, minimalWinner w q S → minimalWinner w q T →
      k+r ≤ carrierCost r S T), False

private def w : Fin 11 → ℕ := ![3,2,2,1,1,2,2,2,2,1,8]
private def g : Fin 11 := 10
private def A : Finset (Fin 11) := {0,1,5,6,10}
private def C : Finset (Fin 11) := {0,2,7,8,10}
private def B : Finset (Fin 11) := {0,1,2,3,4,10}
private def D : Finset (Fin 11) := {5,6,7,8,9,10}

local instance (S : Finset (Fin 11)) : Decidable (winning w 17 S) := by
  unfold winning
  infer_instance

local instance (S : Finset (Fin 11)) : Decidable (minimalWinner w 17 S) := by
  unfold minimalWinner
  infer_instance

set_option maxHeartbeats 1200000 in
-- The size bound checks every subset of the eleven-axis witness.
private theorem sizes :
    ∀ S : Finset (Fin 11), winning w 17 S → 5 ≤ S.card ∧ (g ∉ S → 9 ≤ S.card) := by
  decide +kernel

private theorem pair_minimum {S T : Finset (Fin 11)}
    (sWin : winning w 17 S) (tWin : winning w 17 T) : 14 ≤ carrierCost 3 S T := by
  classical
  obtain ⟨sFive,sNine⟩ := sizes S sWin
  obtain ⟨tFive,tNine⟩ := sizes T tWin
  have count := card_union_add_card_inter S T
  by_cases hs : g ∈ S <;> by_cases ht : g ∈ T
  · have hg : g ∈ S ∩ T := mem_inter.mpr ⟨hs,ht⟩
    have pos := card_pos.mpr ⟨g,hg⟩
    by_cases only : (S ∩ T).card = 1
    · have sub : {g} ⊆ S ∩ T := singleton_subset_iff.mpr hg
      have core : S ∩ T = {g} := (eq_of_subset_of_card_le sub (by simp [only])).symm
      have wCore : (∑ x ∈ ({g} : Finset (Fin 11)), w x) = 8 := by decide +kernel
      have total : (∑ x : Fin 11, w x) = 26 := by decide +kernel
      have positive : ∀ x : Fin 11, 0 < w x := by decide +kernel
      have sum := sum_union_inter (s₁ := S) (s₂ := T) (f := w)
      rw [core,wCore] at sum
      have all : S ∪ T = univ := by
        by_contra notAll
        obtain ⟨i,away⟩ : ∃ i : Fin 11, i ∉ S ∪ T := by
          by_contra! h
          exact notAll (eq_univ_of_forall h)
        have upper : (∑ x ∈ insert i (S ∪ T), w x) ≤ ∑ x : Fin 11, w x :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
        rw [sum_insert away,total] at upper
        have h := positive i
        unfold winning at sWin tWin
        omega
      simp [carrierCost,all,only]
    · unfold carrierCost
      omega
  · have large := tNine ht
    unfold carrierCost
    omega
  · have large := sNine hs
    unfold carrierCost
    omega
  · have large := sNine hs
    unfold carrierCost
    omega


private lemma sample_A : minimalWinner w 17 A := by decide +kernel
private lemma sample_B : minimalWinner w 17 B := by decide +kernel
private lemma sample_C : minimalWinner w 17 C := by decide +kernel
private lemma sample_D : minimalWinner w 17 D := by decide +kernel

private lemma relaxed_listing :
    ∃ (n : ℕ) (rows : Fin (n + 1) → Finset (Fin 11)),
      ∀ S, minimalWinner w 17 S ↔ ∃ i, rows i = S := by
  classical
  let Winning := {S : Finset (Fin 11) // minimalWinner w 17 S}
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
    arena.Law T ↔ (type_of% @wide_pair_single_common_axis_excluded) := by
  simp only [observe]

private theorem rejects_relaxed_readout : ¬ arena.Law relaxedReadout := by
  intro law
  obtain ⟨n, rows, complete⟩ := relaxed_listing
  exact law (r := 3) rows complete (fun _ => Nat.zero_le _)
    (A := A) (B := B) (C := C) (D := D) (g := g) (t := 0)
    sample_A sample_B sample_C sample_D
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (fun _ _ mS mT => pair_minimum mS.1 mT.1)

def columnChanges : Registration arena (type_of% @wide_pair_single_common_axis_excluded) where
  actual := actualReadout
  bridge := (observation_matches_source actualReadout (fun _ _ => rfl)).symm
  variation := ⟨(observation_matches_source actualReadout (fun _ _ => rfl)).mpr
    (@wide_pair_single_common_axis_excluded), relaxedReadout, rejects_relaxed_readout⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejects_relaxed_readout
  dependence := by
    intro _
    refine ⟨1, ∅, {0}, ?_⟩
    change (0 : ℕ) ≠ 1
    exact Nat.zero_ne_one

def changeRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@wide_pair_single_common_axis_excluded) (Realization signature) Unit Unit where
  unitName := Lean.Name.str
    `D5.S3.Combinatorics.Polycubes.ThresholdEightSingleAxis.wide_pair_single_common_axis_excluded
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.ThresholdEightSingleAxis.columnChanges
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
    owner := `D5.S3.Combinatorics.Polycubes.ThresholdEightSingleAxis
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "domain", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


/-- The complete eleven-axis sample used when relaxing its column-change bound. -/
theorem relaxed_eleven_axis_pair :
    ∃ (w : Fin 11 → ℕ) (q n : ℕ) (rows : Fin (n+1) → Finset (Fin 11))
      (A B C D : Finset (Fin 11)) (g t : Fin 11),
      (∀ S, minimalWinner w q S ↔ ∃ i, rows i = S) ∧
      minimalWinner w q A ∧ minimalWinner w q B ∧ minimalWinner w q C ∧ minimalWinner w q D ∧
      B ∩ D = {g} ∧ B ∪ D = univ ∧ t ≠ g ∧ A ∩ C = {g,t} ∧
      A.card = 5 ∧ C.card = 5 ∧ B.card = 6 ∧ D.card = 6 ∧
      carrierCost 3 A C = 14 ∧
      (∀ S T, minimalWinner w q S → minimalWinner w q T → 14 ≤ carrierCost 3 S T) ∧
      ({1,5,6} : Finset (Fin 11)) ⊆ A \ C ∧
      ({2,7,8} : Finset (Fin 11)) ⊆ C \ A ∧
      (1 : Fin 11) ∈ B ∧ (2 : Fin 11) ∈ B ∧
      (5 : Fin 11) ∉ B ∧ (6 : Fin 11) ∉ B ∧ (7 : Fin 11) ∉ B ∧ (8 : Fin 11) ∉ B ∧
      ({g,t} : Finset (Fin 11)) ⊆ B := by
  obtain ⟨n,rows,complete⟩ := relaxed_listing
  refine ⟨w,17,n,rows,A,B,C,D,g,0,complete,sample_A,sample_B,sample_C,sample_D,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,fun _ _ mS mT => pair_minimum mS.1 mT.1,?_⟩
  all_goals decide +kernel

end
end Reg.D5.S3.Combinatorics.Polycubes.ThresholdEightSingleAxis
