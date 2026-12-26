import D5.S3.Combinatorics.Polycubes.ThresholdSevenCommonAxes
import D5.S3.Combinatorics.Polycubes.ThresholdPairOptima
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The column-change observation when the covering anchors share two axes. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Polycubes.ThresholdSevenCommonAxes

open Finset
open _root_.D5.S3.Combinatorics.Polycubes
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open IntervalThresholdObstruction IntervalRowFiber ThresholdPairCarriers ThresholdPairOptima
open _root_.D5.S3.Combinatorics.Polycubes.ThresholdSevenCommonAxes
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
    {A B C D K : Finset (Fin k)} {t : Fin k}
    (_ : B ∩ D = K) (_ : B ∪ D = univ)
    (_ : k = r + K.card + 5) (_ : 1 ≤ r) (_ : t ∉ K)
    (_ : A ∩ C = insert t K) (_ : A.card + C.card = 2 * K.card + 6)
    (_ : A.card % 2 = C.card % 2)
    (_ : B.card % 2 ≠ A.card % 2) (_ : D.card % 2 ≠ A.card % 2)
    (_ : minimalWinner w q A) (_ : minimalWinner w q B)
    (_ : minimalWinner w q C) (_ : minimalWinner w q D)
    (_ : ∀ U V, minimalWinner w q U → minimalWinner w q V →
      k + r * K.card ≤ carrierCost r U V), False

private def weights : Fin 10 → ℕ := ![3,2,2,1,1,1,1,1,20,20]
private def A : Finset (Fin 10) := {0,1,3,8,9}
private def B : Finset (Fin 10) := {0,3,4,5,8,9}
private def C : Finset (Fin 10) := {0,2,4,8,9}
private def D : Finset (Fin 10) := {1,2,6,7,8,9}
private def K : Finset (Fin 10) := {8,9}

local instance (S : Finset (Fin 10)) : Decidable (winning weights 46 S) := by
  unfold winning
  infer_instance

local instance (S : Finset (Fin 10)) : Decidable (minimalWinner weights 46 S) := by
  unfold minimalWinner
  infer_instance

private lemma sample_A : minimalWinner weights 46 A := by decide +kernel
private lemma sample_B : minimalWinner weights 46 B := by decide +kernel
private lemma sample_C : minimalWinner weights 46 C := by decide +kernel
private lemma sample_D : minimalWinner weights 46 D := by decide +kernel

set_option maxHeartbeats 800000 in
-- The support and size bounds check all subsets of the ten-axis sample.
private theorem sample_winners_support :
    ∀ S : Finset (Fin 10), winning weights 46 S → K ⊆ S ∧ 5 ≤ S.card := by
  decide +kernel

private theorem sample_winners_min_cost :
    ∀ S T : Finset (Fin 10), minimalWinner weights 46 S → minimalWinner weights 46 T →
      10 + 3 * K.card ≤ carrierCost 3 S T := by
  classical
  have total : (∑ i : Fin 10, weights i) = 52 := by decide +kernel
  have pos : ∀ i : Fin 10, 0 < weights i := by decide +kernel
  have ksize : K.card = 2 := by decide +kernel
  have kweight : (∑ i ∈ K, weights i) = 40 := by decide +kernel
  intro S T mS mT
  obtain ⟨ks,ss⟩ := sample_winners_support S mS.1
  obtain ⟨kt,st⟩ := sample_winners_support T mT.1
  have sub : K ⊆ S ∩ T := fun _ h => mem_inter.mpr ⟨ks h,kt h⟩
  have cs := card_le_card sub
  have sums := card_union_add_card_inter S T
  by_cases equal : (S ∩ T).card = 2
  · have inter : S ∩ T = K := (eq_of_subset_of_card_le sub (by omega)).symm
    have ws : 46 ≤ ∑ i ∈ S, weights i := mS.1
    have wt : 46 ≤ ∑ i ∈ T, weights i := mT.1
    have inclusion := sum_union_inter (s₁ := S) (s₂ := T) (f := weights)
    rw [inter,kweight] at inclusion
    have full : S ∪ T = univ := by
      by_contra ne
      obtain ⟨j,jOut⟩ : ∃ j : Fin 10, j ∉ S ∪ T := by
        by_contra! h
        exact ne (eq_univ_of_forall h)
      have bound : (∑ i ∈ insert j (S ∪ T), weights i) ≤ ∑ i : Fin 10, weights i :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
      rw [sum_insert jOut,total] at bound
      have positive := pos j
      omega
    simp [carrierCost,full,equal,ksize]
  · unfold carrierCost
    omega

private lemma relaxed_listing :
    ∃ (n : ℕ) (rows : Fin (n + 1) → Finset (Fin 10)),
      ∀ S, minimalWinner weights 46 S ↔ ∃ i, rows i = S := by
  classical
  let Winning := {S : Finset (Fin 10) // minimalWinner weights 46 S}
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
    arena.Law T ↔ (type_of% @four_private_axes_with_common_core_obstruction) := by
  simp only [observe]

private theorem rejects_relaxed_readout : ¬ arena.Law relaxedReadout := by
  intro law
  obtain ⟨n, rows, complete⟩ := relaxed_listing
  exact law (r := 3) rows complete (fun _ => Nat.zero_le _)
    (A := A) (B := B) (C := C) (D := D) (K := K) (t := 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    sample_A sample_B sample_C sample_D sample_winners_min_cost

def columnChanges : Registration arena (type_of% @four_private_axes_with_common_core_obstruction) where
  actual := actualReadout
  bridge := (observation_matches_source actualReadout (fun _ _ => rfl)).symm
  variation := ⟨(observation_matches_source actualReadout (fun _ _ => rfl)).mpr
    (@four_private_axes_with_common_core_obstruction), relaxedReadout, rejects_relaxed_readout⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejects_relaxed_readout
  dependence := by
    intro _
    refine ⟨1, ∅, {0}, ?_⟩
    change (0 : ℕ) ≠ 1
    exact Nat.zero_ne_one

def changeRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@four_private_axes_with_common_core_obstruction) (Realization signature) Unit Unit where
  unitName := Lean.Name.str
    `D5.S3.Combinatorics.Polycubes.ThresholdSevenCommonAxes.four_private_axes_with_common_core_obstruction
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.ThresholdSevenCommonAxes.columnChanges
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
    owner := `D5.S3.Combinatorics.Polycubes.ThresholdSevenCommonAxes
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "domain",
        "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


private abbrev companionArena : Arena where
  signature := signature
  Law T := ∀ {k n r : ℕ} {w : Fin k → ℕ} {q : ℕ} (rows : Fin (n + 1) → Finset (Fin k))
    (_ : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (_ : ∀ j, T.readout () n (changes (fun i c => decide (c ∈ rows i)) j) ≤ 2)
    {A B C D K : Finset (Fin k)} {t : Fin k}
    (_ : B ∩ D = K) (_ : B ∪ D = univ) (_ : t ∉ K)
    (_ : A ∩ C = insert t K) (_ : A.card = K.card + 2) (_ : C.card = K.card + 6)
    (_ : B.card % 2 ≠ A.card % 2) (_ : D.card % 2 ≠ A.card % 2)
    (_ : minimalWinner w q A) (_ : minimalWinner w q B)
    (_ : minimalWinner w q C) (_ : minimalWinner w q D)
    (_ : ∀ U V, minimalWinner w q U → minimalWinner w q V →
      k + r * K.card ≤ carrierCost r U V), False

private def companionWeights : Fin 11 → ℕ := ![4,2,2,1,1,6,1,1,1,1,30]
private def smallRow : Finset (Fin 11) := {0,5,10}
private def largeRow : Finset (Fin 11) := {0,1,6,7,8,9,10}
private def leftAnchor : Finset (Fin 11) := {0,1,2,3,4,10}
private def rightAnchor : Finset (Fin 11) := {5,6,7,8,9,10}
private def commonAxis : Fin 11 := 10

local instance (S : Finset (Fin 11)) : Decidable (minimalWinner companionWeights 40 S) := by
  unfold minimalWinner winning
  infer_instance

private theorem companion_minimum {S T : Finset (Fin 11)}
    (sWin : winning companionWeights 40 S) (tWin : winning companionWeights 40 T) :
    11 + 11 * ({commonAxis} : Finset (Fin 11)).card ≤ carrierCost 11 S T := by
  classical
  have total : (∑ i : Fin 11, companionWeights i) = 50 := by decide +kernel
  have coreWeight : companionWeights commonAxis = 30 := by decide +kernel
  have positive : ∀ i : Fin 11, 0 < companionWeights i := by decide +kernel
  have containsCore {U : Finset (Fin 11)} (wins : winning companionWeights 40 U) :
      commonAxis ∈ U := by
    by_contra away
    have limited := sum_le_sum_of_subset_of_nonneg
      (subset_univ (insert commonAxis U)) (fun _ _ _ => Nat.zero_le _ : ∀ i ∈ univ,
        i ∉ insert commonAxis U → 0 ≤ companionWeights i)
    rw [sum_insert away,total,coreWeight] at limited
    unfold winning at wins
    omega
  have subset : {commonAxis} ⊆ S ∩ T :=
    singleton_subset_iff.mpr (mem_inter.mpr ⟨containsCore sWin,containsCore tWin⟩)
  have one := card_le_card subset
  rw [card_singleton] at one
  by_cases overlap : (S ∩ T).card = 1
  · have actual := (eq_of_subset_of_card_le subset (by simp [overlap])).symm
    have weights := sum_union_inter (s₁ := S) (s₂ := T) (f := companionWeights)
    rw [actual,sum_singleton,coreWeight] at weights
    have all : S ∪ T = univ := by
      apply eq_univ_of_forall
      intro i
      by_contra away
      have limited := sum_le_sum_of_subset_of_nonneg
        (subset_univ (insert i (S ∪ T))) (fun _ _ _ => Nat.zero_le _ : ∀ j ∈ univ,
          j ∉ insert i (S ∪ T) → 0 ≤ companionWeights j)
      rw [sum_insert away,total] at limited
      have pos := positive i
      unfold winning at sWin tWin
      omega
    simp [carrierCost,all,overlap]
  · simp only [card_singleton,carrierCost]
    omega

private theorem companion_matches_source
    (T : Realization signature)
    (observe : ∀ (n : ℕ) (indices : Finset (Fin n)), T.readout () n indices = indices.card) :
    companionArena.Law T ↔ (type_of% @three_seven_single_core_exclusion) := by
  simp only [observe]

private theorem rejects_companion_relaxation : ¬ companionArena.Law relaxedReadout := by
  intro law
  let Winning := {S : Finset (Fin 11) // minimalWinner companionWeights 40 S}
  let _ : Nonempty Winning := ⟨⟨smallRow, by decide +kernel⟩⟩
  classical
  have positive := Fintype.card_pos (α := Winning)
  let n := Fintype.card Winning - 1
  have size : n + 1 = Fintype.card Winning := by dsimp [n]; omega
  let e : Fin (n + 1) ≃ Winning := (finCongr size).trans (Fintype.equivFin Winning).symm
  have complete (S : Finset (Fin 11)) :
      minimalWinner companionWeights 40 S ↔ ∃ i, (e i).val = S := by
    constructor
    · intro win
      obtain ⟨i,hi⟩ := e.surjective ⟨S,win⟩
      exact ⟨i,congrArg Subtype.val hi⟩
    · rintro ⟨i,rfl⟩
      exact (e i).property
  exact law (r := 11) (fun i => (e i).val) complete (fun _ => Nat.zero_le _)
    (A := smallRow) (B := leftAnchor) (C := largeRow) (D := rightAnchor)
    (K := {commonAxis}) (t := 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun _ _ mS mT => companion_minimum mS.1 mT.1)

def companionChanges : Registration companionArena (type_of% @three_seven_single_core_exclusion) where
  actual := actualReadout
  bridge := (companion_matches_source actualReadout (fun _ _ => rfl)).symm
  variation := ⟨(companion_matches_source actualReadout (fun _ _ => rfl)).mpr
    (@three_seven_single_core_exclusion), relaxedReadout, rejects_companion_relaxation⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejects_companion_relaxation
  dependence := columnChanges.dependence

def companionRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@three_seven_single_core_exclusion) (Realization signature) Unit Unit where
  unitName := Lean.Name.str
    `D5.S3.Combinatorics.Polycubes.ThresholdSevenCommonAxes.three_seven_single_core_exclusion
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.ThresholdSevenCommonAxes.companionChanges
  realizationSource := none
  generated := false
  arena := .source ⟨companionArena⟩
  objectArena := .source ⟨companionArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source companionArena ⟨companionChanges⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ indices => indices.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.ThresholdSevenCommonAxes
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "domain",
        "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


private abbrev smallerWitnessArena : Arena where
  signature := signature
  Law T := ∀ {k n r : ℕ} {w : Fin k → ℕ} {q : ℕ} (rows : Fin (n + 1) → Finset (Fin k))
    (_ : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (_ : ∀ j, T.readout () n (changes (fun i c => decide (c ∈ rows i)) j) ≤ 2)
    {A B C D K : Finset (Fin k)} {t : Fin k}
    (_ : B ∩ D = K) (_ : B ∪ D = univ) (_ : t ∉ K)
    (_ : A ∩ C = insert t K) (_ : A.card = K.card + 2) (_ : K.card + 2 < C.card)
    (_ : A.card % 2 = C.card % 2)
    (_ : B.card % 2 ≠ A.card % 2) (_ : D.card % 2 ≠ A.card % 2)
    (_ : minimalWinner w q A) (_ : minimalWinner w q B)
    (_ : minimalWinner w q C) (_ : minimalWinner w q D)
    (_ : ∀ U V, minimalWinner w q U → minimalWinner w q V →
      k + r * K.card ≤ carrierCost r U V), False

private theorem smaller_witness_matches_source
    (T : Realization signature)
    (observe : ∀ (n : ℕ) (indices : Finset (Fin n)), T.readout () n indices = indices.card) :
    smallerWitnessArena.Law T ↔ (type_of% @smaller_witness_at_a_common_core) := by
  simp only [observe]

private theorem rejects_smaller_witness_relaxation : ¬ smallerWitnessArena.Law relaxedReadout := by
  intro law
  apply rejects_companion_relaxation
  intro k n r w q rows complete changes A B C D K t core cover tK meet aSize cSize
    bOdd dOdd mA mB mC mD lower
  exact law rows complete changes core cover tK meet aSize (by omega) (by omega)
    bOdd dOdd mA mB mC mD lower

def smallerWitnessChanges : Registration smallerWitnessArena (type_of% @smaller_witness_at_a_common_core) where
  actual := actualReadout
  bridge := (smaller_witness_matches_source actualReadout (fun _ _ => rfl)).symm
  variation := ⟨(smaller_witness_matches_source actualReadout (fun _ _ => rfl)).mpr
    (@smaller_witness_at_a_common_core), relaxedReadout, rejects_smaller_witness_relaxation⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejects_smaller_witness_relaxation
  dependence := columnChanges.dependence

def smallerWitnessRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@smaller_witness_at_a_common_core) (Realization signature) Unit Unit where
  unitName := Lean.Name.str
    `D5.S3.Combinatorics.Polycubes.ThresholdSevenCommonAxes.smaller_witness_at_a_common_core
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.ThresholdSevenCommonAxes.smallerWitnessChanges
  realizationSource := none
  generated := false
  arena := .source ⟨smallerWitnessArena⟩
  objectArena := .source ⟨smallerWitnessArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source smallerWitnessArena ⟨smallerWitnessChanges⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ indices => indices.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.ThresholdSevenCommonAxes
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "domain",
        "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


/-- The ten-axis witness also has opposite-parity minimizing pairs when it is listed without a change bound. -/
theorem relaxed_seven_axis_optima :
    ∃ (w : Fin 10 → ℕ) (q target n : ℕ) (rows : Fin (n + 1) → Finset (Fin 10)),
      (∀ S, minimalWinner w q S ↔ ∃ i, rows i = S) ∧
      (∀ S T, minimalWinner w q S → minimalWinner w q T → target ≤ carrierCost 3 S T) ∧
      (∃ A B C D, oppositeParityPairsAtCost (r := 3) w q target A B C D) := by
  obtain ⟨n,rows,complete⟩ := relaxed_listing
  refine ⟨weights,46,16,n,rows,complete,?_,A,B,C,D,?_⟩
  · intro S T mS mT
    exact (show 16 = 10 + 3 * K.card by decide +kernel) ▸ sample_winners_min_cost S T mS mT
  · exact ⟨sample_A,sample_B,sample_C,sample_D,
      by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

end
end Reg.D5.S3.Combinatorics.Polycubes.ThresholdSevenCommonAxes
