import D5.S3.Combinatorics.Polycubes.ThresholdElevenAxisRows
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The column-change observation for the eleven-axis obstruction with two gained axes. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Polycubes.ThresholdElevenAxisRows

open Finset
open _root_.D5.S3.Combinatorics.Polycubes
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open IntervalThresholdObstruction IntervalRowFiber ThresholdPairCarriers
open _root_.D5.S3.Combinatorics.Polycubes.ThresholdElevenAxisRows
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
  Law T := ∀ {n : ℕ} {w : Fin 11 → ℕ} {q : ℕ} (rows : Fin (n + 1) → Finset (Fin 11))
    (_ : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (_ : ∀ j, T.readout () n (changes (fun i c => decide (c ∈ rows i)) j) ≤ 2)
    (_ : ∀ U V, minimalWinner w q U → minimalWinner w q V → 14 ≤ carrierCost 3 U V)
    {A B C D : Finset (Fin 11)} {z t x : Fin 11}
    (_ : B ∩ D = {z}) (_ : B ∪ D = univ)
    (_ : A ∩ C = {z,t,x}) (_ : z ≠ t) (_ : z ≠ x) (_ : t ≠ x)
    (_ : A.card = 4) (_ : C.card = 4)
    (_ : B.card % 2 = 1) (_ : D.card % 2 = 1)
    (_ : minimalWinner w q A) (_ : minimalWinner w q B)
    (_ : minimalWinner w q C) (_ : minimalWinner w q D), False

private def w : Fin 11 → ℕ := ![5,5,1,2,3,3,2,2,2,1,30]
private def g : Fin 11 := 10
private def A : Finset (Fin 11) := {0,1,4,10}
private def C : Finset (Fin 11) := {0,1,5,10}
private def B : Finset (Fin 11) := {0,1,2,3,10}
private def D : Finset (Fin 11) := {4,5,6,7,8,9,10}

local instance (S : Finset (Fin 11)) : Decidable (winning w 43 S) := by
  unfold winning
  infer_instance

local instance (S : Finset (Fin 11)) : Decidable (minimalWinner w 43 S) := by
  unfold minimalWinner
  infer_instance

set_option maxHeartbeats 1800000 in
-- The certificate describes the small winners among the subsets of eleven axes.
private theorem winner_shape :
    ∀ S : Finset (Fin 11), winning w 43 S →
      g ∈ S ∧ 4 ≤ S.card ∧ (S.card = 4 → 0 ∈ S ∧ 1 ∈ S ∧ (4 ∈ S ∨ 5 ∈ S)) ∧
        (S.card ≤ 5 → (0 ∈ S ∧ 1 ∈ S) ∨ ((0 ∈ S ∨ 1 ∈ S) ∧ 4 ∈ S ∧ 5 ∈ S)) := by
  decide +kernel

private theorem overlap_of_small_winners {S T : Finset (Fin 11)}
    (sWin : winning w 43 S) (tWin : winning w 43 T)
    (sSize : S.card = 4) (tSize : T.card ≤ 5) : 3 ≤ (S ∩ T).card := by
  classical
  obtain ⟨sg,_,shapeS,_⟩ := winner_shape S sWin
  obtain ⟨tg,_,_,shapeT⟩ := winner_shape T tWin
  obtain ⟨s0,s1,s4 | s5⟩ := shapeS sSize <;>
    rcases shapeT tSize with ⟨t0,t1⟩ | ⟨t0 | t1,t4,t5⟩
  · exact (show 3 ≤ ({g,0,1} : Finset (Fin 11)).card by decide +kernel).trans
      (card_le_card (by simp [insert_subset_iff,sg,tg,s0,t0,s1,t1]))
  · exact (show 3 ≤ ({g,0,4} : Finset (Fin 11)).card by decide +kernel).trans
      (card_le_card (by simp [insert_subset_iff,sg,tg,s0,t0,s4,t4]))
  · exact (show 3 ≤ ({g,1,4} : Finset (Fin 11)).card by decide +kernel).trans
      (card_le_card (by simp [insert_subset_iff,sg,tg,s1,t1,s4,t4]))
  · exact (show 3 ≤ ({g,0,1} : Finset (Fin 11)).card by decide +kernel).trans
      (card_le_card (by simp [insert_subset_iff,sg,tg,s0,t0,s1,t1]))
  · exact (show 3 ≤ ({g,0,5} : Finset (Fin 11)).card by decide +kernel).trans
      (card_le_card (by simp [insert_subset_iff,sg,tg,s0,t0,s5,t5]))
  · exact (show 3 ≤ ({g,1,5} : Finset (Fin 11)).card by decide +kernel).trans
      (card_le_card (by simp [insert_subset_iff,sg,tg,s1,t1,s5,t5]))

private theorem pair_minimum {S T : Finset (Fin 11)}
    (sWin : winning w 43 S) (tWin : winning w 43 T) : 14 ≤ carrierCost 3 S T := by
  classical
  obtain ⟨sg,sMin,_,_⟩ := winner_shape S sWin
  obtain ⟨tg,tMin,_,_⟩ := winner_shape T tWin
  have count := card_union_add_card_inter S T
  have pos := card_pos.mpr ⟨g,mem_inter.mpr ⟨sg,tg⟩⟩
  by_cases only : (S ∩ T).card = 1
  · have sub : {g} ⊆ S ∩ T := singleton_subset_iff.mpr (mem_inter.mpr ⟨sg,tg⟩)
    have core : S ∩ T = {g} := (eq_of_subset_of_card_le sub (by simp [only])).symm
    have wCore : (∑ x ∈ ({g} : Finset (Fin 11)), w x) = 30 := by decide +kernel
    have total : (∑ x : Fin 11, w x) = 56 := by decide +kernel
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
    by_cases enough : 10 ≤ S.card + T.card
    · omega
    · by_cases sizeS : S.card = 4
      · have overlap := overlap_of_small_winners sWin tWin sizeS (by omega)
        omega
      · have overlap := overlap_of_small_winners tWin sWin (by omega) (by omega)
        rw [inter_comm T S] at overlap
        omega

private lemma sample_A : minimalWinner w 43 A := by decide +kernel
private lemma sample_B : minimalWinner w 43 B := by decide +kernel
private lemma sample_C : minimalWinner w 43 C := by decide +kernel
private lemma sample_D : minimalWinner w 43 D := by decide +kernel

private lemma relaxed_listing :
    ∃ (n : ℕ) (rows : Fin (n + 1) → Finset (Fin 11)),
      ∀ S, minimalWinner w 43 S ↔ ∃ i, rows i = S := by
  classical
  let Winning := {S : Finset (Fin 11) // minimalWinner w 43 S}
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
    arena.Law T ↔ (type_of% @eleven_axis_two_gained_axes_excluded) := by
  simp only [observe]

private theorem rejects_relaxed_readout : ¬ arena.Law relaxedReadout := by
  intro law
  obtain ⟨n, rows, complete⟩ := relaxed_listing
  exact law rows complete (fun _ => Nat.zero_le _)
    (fun _ _ mS mT => pair_minimum mS.1 mT.1)
    (A := A) (B := B) (C := C) (D := D) (z := g) (t := 0) (x := 1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    sample_A sample_B sample_C sample_D


def columnChanges : Registration arena (type_of% @eleven_axis_two_gained_axes_excluded) where
  actual := actualReadout
  bridge := (observation_matches_source actualReadout (fun _ _ => rfl)).symm
  variation := ⟨(observation_matches_source actualReadout (fun _ _ => rfl)).mpr
    (@eleven_axis_two_gained_axes_excluded), relaxedReadout, rejects_relaxed_readout⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejects_relaxed_readout
  dependence := by
    intro _
    refine ⟨1, ∅, {0}, ?_⟩
    change (0 : ℕ) ≠ 1
    exact Nat.zero_ne_one

def changeRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@eleven_axis_two_gained_axes_excluded) (Realization signature) Unit Unit where
  unitName := Lean.Name.str
    `D5.S3.Combinatorics.Polycubes.ThresholdElevenAxisRows.eleven_axis_two_gained_axes_excluded
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.ThresholdElevenAxisRows.columnChanges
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
    owner := `D5.S3.Combinatorics.Polycubes.ThresholdElevenAxisRows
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


/-- The complete eleven-axis threshold listing used for the relaxed two-gain law. -/
theorem relaxed_two_gain_pair :
    ∃ (w : Fin 11 → ℕ) (q n : ℕ) (rows : Fin (n+1) → Finset (Fin 11))
      (A B C D : Finset (Fin 11)) (g t x : Fin 11),
      (∀ S, minimalWinner w q S ↔ ∃ i, rows i = S) ∧
      minimalWinner w q A ∧ minimalWinner w q B ∧ minimalWinner w q C ∧ minimalWinner w q D ∧
      B ∩ D = {g} ∧ B ∪ D = univ ∧ t ∉ ({g} : Finset (Fin 11)) ∧
      x ∉ ({g} : Finset (Fin 11)) ∧ t ≠ x ∧ A ∩ C = insert t (insert x {g}) ∧
      A.card = 4 ∧ C.card = 4 ∧ B.card % 2 = 1 ∧ D.card % 2 = 1 ∧
      (∀ S T, minimalWinner w q S → minimalWinner w q T → 14 ≤ carrierCost 3 S T) := by
  obtain ⟨n,rows,complete⟩ := relaxed_listing
  exact ⟨w,43,n,rows,A,B,C,D,g,0,1,complete,sample_A,sample_B,sample_C,sample_D,
    by decide +kernel,by decide +kernel,by decide,by decide,by decide,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    fun _ _ mS mT => pair_minimum mS.1 mT.1⟩

end
end Reg.D5.S3.Combinatorics.Polycubes.ThresholdElevenAxisRows
