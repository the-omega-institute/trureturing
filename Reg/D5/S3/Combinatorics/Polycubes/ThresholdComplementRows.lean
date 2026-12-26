import D5.S3.Combinatorics.Polycubes.ThresholdComplementRows
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The column-change observation in the complementary-anchor obstruction. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Polycubes.ThresholdComplementRows

open Finset
open _root_.D5.S3.Combinatorics.Polycubes
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open IntervalThresholdObstruction IntervalRowFiber ThresholdPairCarriers
open _root_.D5.S3.Combinatorics.Polycubes.ThresholdComplementRows
open LeanInformationAudit

noncomputable section

private abbrev signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => Bool) (fun _ => Prop)

private def actualReadout : Realization signature :=
  realize signature (fun _ _ bit => bit = true) (fun e => nomatch e)

private def relaxedReadout : Realization signature :=
  realize signature (fun _ _ _ => True) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law T := ∀ {k n r : ℕ} {w : Fin k → ℕ} {q : ℕ} (rows : Fin (n + 1) → Finset (Fin k))
    (_ : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (_ : ∀ j, T.readout () () (decide ((changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)))
    (_ : r + 5 ≤ k) (_ : 1 ≤ r)
    (_ : ∀ S U, minimalWinner w q S → minimalWinner w q U → k ≤ carrierCost r S U)
    {A B C : Finset (Fin k)} (_ : minimalWinner w q A) (_ : minimalWinner w q B)
    (_ : minimalWinner w q C) (_ : minimalWinner w q Bᶜ)
    (_ : B.card % 2 ≠ A.card % 2) (_ : Bᶜ.card % 2 ≠ A.card % 2)
    (_ : A.card % 2 = C.card % 2)
    (_ : (A ∩ C).card = 1) (_ : A.card + C.card = 6)
    (_ : 2 ≤ A.card) (_ : 2 ≤ C.card), False

private def weights : Fin 8 → ℕ := ![3,2,2,1,1,1,1,1]

local instance (S : Finset (Fin 8)) : Decidable (winning weights 6 S) := by
  unfold winning
  infer_instance

local instance (S : Finset (Fin 8)) : Decidable (minimalWinner weights 6 S) := by
  unfold minimalWinner
  infer_instance

private lemma sample_winners_min_cost :
    ∀ S T : Finset (Fin 8), minimalWinner weights 6 S → minimalWinner weights 6 T →
      8 ≤ carrierCost 3 S T := by
  have small_loses : ∀ S : Finset (Fin 8), S.card < 3 → ¬ winning weights 6 S := by
    decide +kernel
  have total : (∑ i : Fin 8, weights i) = 12 := by decide +kernel
  have pos : ∀ i : Fin 8, 0 < weights i := by decide +kernel
  intro S T mS mT
  have size_s : 3 ≤ S.card := by
    by_contra! hs
    exact small_loses S hs mS.1
  have size_t : 3 ≤ T.card := by
    by_contra! ht
    exact small_loses T ht mT.1
  have sizes := card_union_add_card_inter S T
  by_cases overlap : (S ∩ T).Nonempty
  · have inter_pos := card_pos.mpr overlap
    unfold carrierCost
    omega
  · have disj : Disjoint S T := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp overlap)
    have ws : 6 ≤ ∑ i ∈ S, weights i := mS.1
    have wt : 6 ≤ ∑ i ∈ T, weights i := mT.1
    have sum := sum_union (f := weights) disj
    have full : S ∪ T = univ := by
      by_contra ne
      obtain ⟨j, jOut⟩ : ∃ j : Fin 8, j ∉ S ∪ T := by
        by_contra! full
        exact ne (eq_univ_of_forall full)
      have bound : (∑ i ∈ insert j (S ∪ T), weights i) ≤ ∑ i : Fin 8, weights i := by
        exact sum_le_sum_of_subset_of_nonneg (subset_univ (insert j (S ∪ T))) (fun _ _ _ => Nat.zero_le _)
      rw [sum_insert jOut] at bound
      have jPos := pos j
      omega
    simp [carrierCost, full]

private def A : Finset (Fin 8) := {0, 1, 3}
private def B : Finset (Fin 8) := {0, 3, 4, 5}
private def C : Finset (Fin 8) := {0, 2, 4}

private lemma sample_A : minimalWinner weights 6 A := by decide +kernel
private lemma sample_B : minimalWinner weights 6 B := by decide +kernel
private lemma sample_C : minimalWinner weights 6 C := by decide +kernel
private lemma sample_D : minimalWinner weights 6 Bᶜ := by decide +kernel

private lemma relaxed_listing :
    ∃ (n : ℕ) (rows : Fin (n + 1) → Finset (Fin 8)),
      ∀ S, minimalWinner weights 6 S ↔ ∃ i, rows i = S := by
  classical
  let Winning := {S : Finset (Fin 8) // minimalWinner weights 6 S}
  let _ : Nonempty Winning := ⟨⟨A, sample_A⟩⟩
  have card_pos := Fintype.card_pos (α := Winning)
  let n := Fintype.card Winning - 1
  have size : n + 1 = Fintype.card Winning := by dsimp [n]; omega
  let e : Fin (n + 1) ≃ Winning := (finCongr size).trans (Fintype.equivFin Winning).symm
  refine ⟨n, fun i => (e i).val, fun S => ⟨?_, ?_⟩⟩
  · intro win
    obtain ⟨i, hi⟩ := e.surjective ⟨S, win⟩
    exact ⟨i, congrArg Subtype.val hi⟩
  · rintro ⟨i, rfl⟩
    exact (e i).property


private theorem observation_matches_source
    (T : Realization signature)
    (observe : ∀ b : Bool, T.readout () () b ↔ b = true) :
    arena.Law T ↔ (type_of% @complementary_boundary_obstruction) := by
  simp only [observe, decide_eq_true_eq]

private theorem rejects_relaxed_readout : ¬ arena.Law relaxedReadout := by
  intro law
  obtain ⟨n, rows, complete⟩ := relaxed_listing
  exact law (r := 3) rows complete (fun _ => True.intro) (by decide) (by decide)
    sample_winners_min_cost sample_A sample_B sample_C sample_D
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def columnChanges : Registration arena (type_of% @complementary_boundary_obstruction) where
  actual := actualReadout
  bridge := (observation_matches_source actualReadout (fun _ => Iff.rfl)).symm
  variation := ⟨(observation_matches_source actualReadout (fun _ => Iff.rfl)).mpr
    (@complementary_boundary_obstruction), relaxedReadout, rejects_relaxed_readout⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejects_relaxed_readout
  dependence := by
    intro _
    refine ⟨(), true, false, ?_⟩
    intro eq
    exact Bool.false_ne_true (Eq.mp eq rfl)

def changeRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@complementary_boundary_obstruction) (Realization signature) Unit Unit where
  unitName := Lean.Name.str
    `D5.S3.Combinatorics.Polycubes.ThresholdComplementRows.complementary_boundary_obstruction
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.ThresholdComplementRows.columnChanges
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨columnChanges⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ bit => bit = true) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.ThresholdComplementRows
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "domain", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Polycubes.ThresholdComplementRows
