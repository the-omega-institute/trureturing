import D5.S3.Combinatorics.Polycubes.ThresholdBalancedPrivateRows
import Reg.D5.S3.Combinatorics.Polycubes.ThresholdTwoGainPrivateRows
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The column-change observation for the short-witness exchange. -/

set_option autoImplicit false

open Finset
open D5.S3.Combinatorics.Polycubes
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open IntervalThresholdObstruction IntervalRowFiber ThresholdPairCarriers ThresholdComplementRows
open LeanInformationAudit

namespace Reg.D5.S3.Combinatorics.Polycubes.ThresholdBalancedPrivateRows

open _root_.D5.S3.Combinatorics.Polycubes.ThresholdBalancedPrivateRows
open Reg.D5.S3.Combinatorics.Polycubes.ThresholdTwoGainPrivateRows.Fixtures

noncomputable section

namespace BalancedPrivate

private abbrev signature :=
  Reg.Support.SingleDependentReadout.signature ℕ (fun n => Finset (Fin n)) (fun _ => ℕ)

private def actualReadout : Realization signature :=
  realize signature (fun _ _ indices => indices.card) (fun e => nomatch e)

private def relaxedReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law T := ∀ {k n r : ℕ}
    {w : Fin k → ℕ} {q : ℕ} (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (_ : ∀ j, T.readout () n (changes (fun i c => decide (c ∈ rows i)) j) ≤ 2)
    {A B C D K : Finset (Fin k)} {t x : Fin k}
    (mA : minimalWinner w q A) (mB : minimalWinner w q B)
    (mC : minimalWinner w q C) (mD : minimalWinner w q D)
    (core : B ∩ D = K) (cover : B ∪ D = univ)
    (meet : A ∩ C = insert t (insert x K))
    (tB : t ∈ B) (tD : t ∉ D) (xD : x ∈ D) (xB : x ∉ B)
    (meetB : (A ∩ B).card = K.card + 2) (meetD : (A ∩ D).card = K.card + 2)
    (shortB : B.card + A.card + r ≤ k + K.card) (shortD : D.card + A.card + r ≤ k + K.card)
    (radius : 1 ≤ r)
    (minimum : ∀ U V, minimalWinner w q U → minimalWinner w q V → k + r * K.card ≤ carrierCost r U V), False

/-! Four distinguished axes give a short witness that meets each anchor twice. -/

private def w : Fin 14 → ℕ := ![3,3,2,2,1,1,1,1,1,1,1,1,1,1]
private def A : Finset (Fin 14) := {0,1,2,3}
private def B : Finset (Fin 14) := {0,2,4,5,6,7,8}
private def C : Finset (Fin 14) := {0,1,4,5,9,10}
private def D : Finset (Fin 14) := {1,3,9,10,11,12,13}
private def H : Finset (Fin 14) := {0,1}
private def M : Finset (Fin 14) := {2,3}
private theorem positive : ∀ i, 0 < w i := by decide +kernel
private theorem mA : minimalWinner w 10 A := exact_weight_minimal positive (by decide +kernel)
private theorem mB : minimalWinner w 10 B := exact_weight_minimal positive (by decide +kernel)
private theorem mC : minimalWinner w 10 C := exact_weight_minimal positive (by decide +kernel)
private theorem mD : minimalWinner w 10 D := exact_weight_minimal positive (by decide +kernel)

private theorem three_weight_bound (U : Finset (Fin 14)) :
    ∑ i ∈ U, w i ≤ U.card + 2*(U ∩ H).card + (U ∩ M).card := by
  have cap : ∀ i, w i ≤ 1 + (if i ∈ H then 2 else 0) + (if i ∈ M then 1 else 0) :=
    by decide +kernel
  calc
    _ ≤ ∑ i ∈ U, (1 + (if i ∈ H then 2 else 0) + (if i ∈ M then 1 else 0)) :=
      sum_le_sum fun i _ => cap i
    _ = _ := by
      rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter]
      simp [filter_mem_eq_inter, Nat.mul_comm]

private theorem minimum {S T : Finset (Fin 14)} (mS : minimalWinner w 10 S)
    (mT : minimalWinner w 10 T) : 14 ≤ carrierCost 3 S T := by
  classical
  have constraints {U : Finset (Fin 14)} (win : winning w 10 U) :
      4 ≤ U.card ∧ (U.card ≤ 5 → H ⊆ U ∧ (U ∩ M).Nonempty) := by
    have cap := three_weight_bound U
    have hH : H.card = 2 := by decide
    have hM : M.card = 2 := by decide
    have h := card_le_card (inter_subset_right : U ∩ H ⊆ H)
    have m := card_le_card (inter_subset_right : U ∩ M ⊆ M)
    unfold winning at win
    refine ⟨by omega, fun small => ⟨?_, ?_⟩⟩
    · have eq : U ∩ H = H := eq_of_subset_of_card_le inter_subset_right (by omega)
      exact eq ▸ inter_subset_left
    · exact card_pos.mp (by omega)
  obtain ⟨sMin,sShort⟩ := constraints mS.1
  obtain ⟨tMin,tShort⟩ := constraints mT.1
  by_cases disjoint : S ∩ T = ∅
  · have full := separated_winners_cover positive (by decide +kernel) mS.1 mT.1 disjoint
    simp [carrierCost,disjoint,full]
  · by_contra! low
    have iPos := card_pos.mpr (nonempty_iff_ne_empty.mpr disjoint)
    have sum := card_union_add_card_inter S T
    unfold carrierCost at low
    have hH : H.card = 2 := by decide
    have hM : M.card = 2 := by decide
    have disj : H ∩ M = ∅ := by decide
    have caps {P Q : Finset (Fin 14)} (hP : H ⊆ P) (mP : (P ∩ M).Nonempty)
        (pShort : P.card ≤ 5) (qSize : P.card + Q.card ≤ 11)
        (qMin : 4 ≤ P.card) (hInter : (P ∩ Q).card ≤ 1) (winsP : winning w 10 P)
        (winsQ : winning w 10 Q) : False := by
      have boundH := card_le_card (subset_inter
        (show Q ∩ H ⊆ P from inter_subset_right.trans hP)
        (show Q ∩ H ⊆ Q from inter_subset_left))
      have qHC := three_weight_bound Q
      have boundM := card_le_card (inter_subset_right : Q ∩ M ⊆ M)
      have ph := card_le_card (inter_subset_right : P ∩ H ⊆ H)
      have pb := three_weight_bound P
      have overlap (u : Fin 14) (uP : u ∈ P) (uM : u ∈ M)
          (hex : (Q ∩ H).Nonempty) : u ∉ Q := by
        intro uQ
        obtain ⟨v,hv⟩ := hex
        obtain ⟨vQ,vH⟩ := mem_inter.mp hv
        have different : v ≠ u := by
          intro eq
          exact notMem_empty u (disj ▸ mem_inter.mpr ⟨eq ▸ vH,uM⟩)
        have two : ({v,u} : Finset (Fin 14)) ⊆ P ∩ Q := by
          simp [insert_subset_iff, hP vH, vQ, uP, uQ]
        have overlapCount := card_le_card two
        rw [card_insert_of_notMem (by simpa using different), card_singleton] at overlapCount
        omega
      unfold winning at winsP winsQ
      have existsHeavy : (Q ∩ H).Nonempty := card_pos.mp (by omega)
      by_cases short : P.card = 4
      · have pBoth : M ⊆ P := by
          have equality : P ∩ M = M := eq_of_subset_of_card_le inter_subset_right (by omega)
          exact equality ▸ inter_subset_left
        have none : Q ∩ M = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro i hi
          obtain ⟨iQ,iM⟩ := mem_inter.mp hi
          exact overlap i (pBoth iM) iM existsHeavy iQ
        rw [none,card_empty] at qHC
        omega
      · obtain ⟨u,hu⟩ := mP
        obtain ⟨uP,uM⟩ := mem_inter.mp hu
        have uAbsent := overlap u uP uM existsHeavy
        have proper : Q ∩ M ⊂ M := Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_right, fun eq =>
          uAbsent (mem_inter.mp (eq.symm ▸ uM)).1⟩
        have few := card_lt_card proper
        omega
    by_cases iOne : (S ∩ T).card = 1
    · rcases (show S.card ≤ 5 ∨ T.card ≤ 5 by omega) with ss | tt
      · exact caps (sShort ss).1 (sShort ss).2 ss (by omega) sMin (by omega) mS.1 mT.1
      · have tInter : (T ∩ S).card ≤ 1 := by rw [inter_comm T S]; omega
        exact caps (tShort tt).1 (tShort tt).2 tt (by omega) tMin tInter mT.1 mS.1
    · have hBoth : H ⊆ S ∩ T := subset_inter (sShort (by omega)).1 (tShort (by omega)).1
      have eq : S ∩ T = H := (eq_of_subset_of_card_le hBoth (by omega)).symm
      rcases (show S.card = 4 ∨ T.card = 4 by omega) with ss | tt
      · have h := three_weight_bound S
        have cap := card_le_card (inter_subset_right : S ∩ H ⊆ H)
        have pm : M ⊆ S := by
          have eq : S ∩ M = M := eq_of_subset_of_card_le inter_subset_right (by
            have win := mS.1; unfold winning at win; omega)
          exact eq ▸ inter_subset_left
        obtain ⟨i, hi⟩ := (tShort (by omega)).2
        obtain ⟨iT,iM⟩ := mem_inter.mp hi
        have iH : i ∈ H := eq ▸ mem_inter.mpr ⟨pm iM,iT⟩
        exact notMem_empty i (disj ▸ mem_inter.mpr ⟨iH,iM⟩)
      · have h := three_weight_bound T
        have cap := card_le_card (inter_subset_right : T ∩ H ⊆ H)
        have pm : M ⊆ T := by
          have eq : T ∩ M = M := eq_of_subset_of_card_le inter_subset_right (by
            have win := mT.1; unfold winning at win; omega)
          exact eq ▸ inter_subset_left
        obtain ⟨i, hi⟩ := (sShort (by omega)).2
        obtain ⟨iS,iM⟩ := mem_inter.mp hi
        have iH : i ∈ H := eq ▸ mem_inter.mpr ⟨iS,pm iM⟩
        exact notMem_empty i (disj ▸ mem_inter.mpr ⟨iH,iM⟩)

private theorem observation_matches_source
    (T : Realization signature)
    (observe : ∀ (n : ℕ) (indices : Finset (Fin n)), T.readout () n indices = indices.card) :
    arena.Law T ↔ (type_of% @split_gains_with_a_balanced_short_witness) := by
  simp only [observe]

private theorem rejects_relaxed_readout : ¬ arena.Law relaxedReadout := by
  intro law
  obtain ⟨n, rows, complete⟩ := list_winners mA
  apply law (r := 3) (K := ∅) (t := 0) (x := 1)
    rows complete (fun _ => Nat.zero_le _) mA mB mC mD
  all_goals first
    | exact fun _ _ mS mT => by simpa using minimum mS mT
    | decide +kernel

def columnChanges : Registration arena (type_of% @split_gains_with_a_balanced_short_witness) where
  actual := actualReadout
  bridge := (observation_matches_source actualReadout (fun _ _ => rfl)).symm
  variation := ⟨(observation_matches_source actualReadout (fun _ _ => rfl)).mpr
    (@split_gains_with_a_balanced_short_witness), relaxedReadout, rejects_relaxed_readout⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejects_relaxed_readout
  dependence := by
    intro _
    refine ⟨1, ∅, {0}, ?_⟩
    change (0 : ℕ) ≠ 1
    exact Nat.zero_ne_one

def changeRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@split_gains_with_a_balanced_short_witness) (Realization signature) Unit Unit where
  unitName := Lean.Name.str
    `D5.S3.Combinatorics.Polycubes.ThresholdBalancedPrivateRows.split_gains_with_a_balanced_short_witness
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.ThresholdBalancedPrivateRows.BalancedPrivate.columnChanges
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨columnChanges⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some actualReadout
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.ThresholdBalancedPrivateRows
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "domain", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end BalancedPrivate

end
end Reg.D5.S3.Combinatorics.Polycubes.ThresholdBalancedPrivateRows
