import D5.S3.Combinatorics.Polycubes.ThresholdTwoGainPrivateRows
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Column-change observations for the covering exclusions. -/

set_option autoImplicit false

open Finset
open D5.S3.Combinatorics.Polycubes
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open IntervalThresholdObstruction IntervalRowFiber ThresholdPairCarriers ThresholdComplementRows
open LeanInformationAudit

namespace Reg.D5.S3.Combinatorics.Polycubes.ThresholdTwoGainPrivateRows

open _root_.D5.S3.Combinatorics.Polycubes.ThresholdTwoGainPrivateRows

noncomputable section

namespace Fixtures

theorem weight_le_size_and_overlap {k lo surplus : ℕ} {w : Fin k → ℕ}
    (H S : Finset (Fin k)) (cap : ∀ i, w i ≤ lo + (if i ∈ H then surplus else 0)) :
    ∑ i ∈ S, w i ≤ lo * S.card + surplus * (S ∩ H).card := by
  calc
    _ ≤ ∑ i ∈ S, (lo + if i ∈ H then surplus else 0) := sum_le_sum fun i _ => cap i
    _ = _ := by
      rw [sum_add_distrib, ← sum_filter]
      simp [filter_mem_eq_inter, Nat.mul_comm]

theorem exact_weight_minimal {k q : ℕ} {w : Fin k → ℕ} {S : Finset (Fin k)}
    (pos : ∀ i, 0 < w i) (eq : ∑ i ∈ S, w i = q) : minimalWinner w q S := by
  refine ⟨by unfold winning; omega, ?_⟩
  intro T proper win
  obtain ⟨i, iS, iT⟩ : ∃ i ∈ S, i ∉ T := by
    by_contra! all
    exact proper.ne (subset_antisymm proper.subset all)
  have sub : insert i T ⊆ S := insert_subset_iff.mpr ⟨iS, proper.subset⟩
  have upper := sum_le_sum_of_subset_of_nonneg (f := w) sub (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert iT] at upper
  have hp := pos i
  unfold winning at win
  omega

theorem list_winners {k q : ℕ} {w : Fin k → ℕ} {A : Finset (Fin k)} (mA : minimalWinner w q A) :
    ∃ (n : ℕ) (rows : Fin (n + 1) → Finset (Fin k)), ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S := by
  classical
  let W := {S : Finset (Fin k) // minimalWinner w q S}
  let _ : Nonempty W := ⟨⟨A, mA⟩⟩
  have card_pos := Fintype.card_pos (α := W)
  let n := Fintype.card W - 1
  have size : n + 1 = Fintype.card W := by dsimp [n]; omega
  let e : Fin (n + 1) ≃ W := (finCongr size).trans (Fintype.equivFin W).symm
  refine ⟨n, fun i => (e i).val, fun S => ⟨?_, ?_⟩⟩
  · intro win
    obtain ⟨i, hi⟩ := e.surjective ⟨S, win⟩
    exact ⟨i, congrArg Subtype.val hi⟩
  · rintro ⟨i, rfl⟩
    exact (e i).property

theorem separated_winners_cover {k q : ℕ} {w : Fin k → ℕ} {S T : Finset (Fin k)}
    (pos : ∀ i, 0 < w i) (weight : ∑ i : Fin k, w i = q + q)
    (s : winning w q S) (t : winning w q T) (sep : S ∩ T = ∅) : S ∪ T = univ := by
  have coverSum := sum_union_inter (s₁ := S) (s₂ := T) (f := w)
  rw [sep, sum_empty, add_zero] at coverSum
  apply eq_univ_of_forall
  intro i
  by_contra missing
  have upper := sum_le_sum_of_subset_of_nonneg (f := w) (subset_univ (insert i (S ∪ T)))
    (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert missing, weight, coverSum] at upper
  have hi := pos i
  unfold winning at s t
  omega

theorem two_heavy_pair_cost {k p : ℕ} {w : Fin k → ℕ} {H : Finset (Fin k)}
    (width : k = 2*p+4) (heavy : H.card = 2) (pos : ∀ i, 0 < w i)
    (total : ∑ i : Fin k, w i = (2*p+6)+(2*p+6))
    (cap : ∀ i, w i ≤ 2 + (if i ∈ H then 3 else 0))
    {S T : Finset (Fin k)} (s : winning w (2*p+6) S) (t : winning w (2*p+6) T) :
    k ≤ carrierCost 3 S T := by
  classical
  have small {U : Finset (Fin k)} (win : winning w (2*p+6) U) :
      p ≤ U.card ∧ (U.card ≤ p+1 → H ⊆ U) := by
    have h := weight_le_size_and_overlap H U cap
    have upper : (U ∩ H).card ≤ 2 := heavy ▸ card_le_card inter_subset_right
    unfold winning at win
    refine ⟨by omega, fun sz => ?_⟩
    have full : U ∩ H = H := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact full ▸ inter_subset_left
  obtain ⟨sMin,sFull⟩ := small s
  obtain ⟨tMin,tFull⟩ := small t
  by_cases disjoint : S ∩ T = ∅
  · have full := separated_winners_cover pos total s t disjoint
    simp [carrierCost,disjoint,full]
  · by_contra! low
    have iPos := card_pos.mpr (nonempty_iff_ne_empty.mpr disjoint)
    have sum := card_union_add_card_inter S T
    unfold carrierCost at low
    have either : H ⊆ S ∩ T := subset_inter (sFull (by omega)) (tFull (by omega))
    have h := card_le_card either
    omega

theorem three_heavy_pair_cost {w : Fin 14 → ℕ} {H : Finset (Fin 14)}
    (heavy : H.card = 3) (pos : ∀ i, 0 < w i) (total : ∑ i : Fin 14, w i = 54)
    (cap : ∀ i, w i ≤ 3 + (if i ∈ H then 5 else 0))
    {S T : Finset (Fin 14)} (s : winning w 27 S) (t : winning w 27 T) :
    14 ≤ carrierCost 3 S T := by
  classical
  have small {U : Finset (Fin 14)} (win : winning w 27 U) :
      4 ≤ U.card ∧ (U.card ≤ 5 → H ⊆ U) ∧ (U.card ≤ 7 → 2 ≤ (U ∩ H).card) := by
    have h := weight_le_size_and_overlap H U cap
    have upper : (U ∩ H).card ≤ 3 := heavy ▸ card_le_card inter_subset_right
    have own := card_le_card (inter_subset_left : U ∩ H ⊆ U)
    unfold winning at win
    refine ⟨by omega, fun sz => ?_, by omega⟩
    have full : U ∩ H = H := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact full ▸ inter_subset_left
  obtain ⟨sMin,sFull,sTwo⟩ := small s
  obtain ⟨tMin,tFull,tTwo⟩ := small t
  by_cases disjoint : S ∩ T = ∅
  · have full := separated_winners_cover pos total s t disjoint
    simp [carrierCost,disjoint,full]
  · by_contra! low
    have iPos := card_pos.mpr (nonempty_iff_ne_empty.mpr disjoint)
    have sum := card_union_add_card_inter S T
    unfold carrierCost at low
    by_cases iOne : (S ∩ T).card = 1
    · rcases (show S.card ≤ 5 ∨ T.card ≤ 5 by omega) with sShort | tShort
      · have sub : T ∩ H ⊆ S ∩ T := fun i hi =>
          mem_inter.mpr ⟨sFull sShort (mem_inter.mp hi).2, (mem_inter.mp hi).1⟩
        have lower := tTwo (by omega)
        exact (by omega : ¬ (T ∩ H).card ≤ (S ∩ T).card) (card_le_card sub)
      · have sub : S ∩ H ⊆ S ∩ T := fun i hi =>
          mem_inter.mpr ⟨(mem_inter.mp hi).1, tFull tShort (mem_inter.mp hi).2⟩
        have lower := sTwo (by omega)
        exact (by omega : ¬ (S ∩ H).card ≤ (S ∩ T).card) (card_le_card sub)
    · have overlap : H ⊆ S ∩ T := subset_inter (sFull (by omega)) (tFull (by omega))
      have h := card_le_card overlap
      omega

end Fixtures

open Fixtures

namespace FourPrivate

private abbrev signature :=
  Reg.Support.SingleDependentReadout.signature ℕ (fun n => Finset (Fin n)) (fun _ => ℕ)

private def actualReadout : Realization signature :=
  realize signature (fun _ _ indices => indices.card) (fun e => nomatch e)

private def relaxedReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law T := ∀ {k n r : ℕ}
    {w : Fin k → ℕ} {q : ℕ}
    (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (_ : ∀ j, T.readout () n (changes (fun i c => decide (c ∈ rows i)) j) ≤ 2)
    {A B C D K : Finset (Fin k)} {t x : Fin k}
    (mA : minimalWinner w q A) (mB : minimalWinner w q B)
    (mC : minimalWinner w q C) (mD : minimalWinner w q D)
    (core : B ∩ D = K) (cover : B ∪ D = univ)
    (width : k = K.card + 2 * r + 6) (radius : 3 ≤ r) (odd : r % 2 = 1)
    (meet : A ∩ C = insert t (insert x K)) (tK : t ∉ K) (xK : x ∉ K) (tx : t ≠ x)
    (sizeA : K.card + 3 ≤ A.card) (sizeC : K.card + 3 ≤ C.card)
    (total : A.card + C.card = 2 * K.card + 8)
    (bOpp : B.card % 2 ≠ A.card % 2) (dOpp : D.card % 2 ≠ A.card % 2)
    (minimum : ∀ U V, minimalWinner w q U → minimalWinner w q V →
      k + r * K.card ≤ carrierCost r U V), False

/-! Two heavy axes and positive smaller weights give the twelve-axis relaxed-order case. -/

private def w : Fin 12 → ℕ := ![5,5,1,1,2,2,2,2,2,2,2,2]
private def A : Finset (Fin 12) := {0,1,4,5}
private def B : Finset (Fin 12) := {0,1,2,3,4}
private def C : Finset (Fin 12) := {0,1,6,7}
private def D : Finset (Fin 12) := {5,6,7,8,9,10,11}
private theorem positive : ∀ i, 0 < w i := by decide +kernel
private theorem mA : minimalWinner w 14 A := exact_weight_minimal positive (by decide +kernel)
private theorem mB : minimalWinner w 14 B := exact_weight_minimal positive (by decide +kernel)
private theorem mC : minimalWinner w 14 C := exact_weight_minimal positive (by decide +kernel)
private theorem mD : minimalWinner w 14 D := exact_weight_minimal positive (by decide +kernel)
private theorem minimum {S T : Finset (Fin 12)} (mS : minimalWinner w 14 S)
    (mT : minimalWinner w 14 T) : 12 ≤ carrierCost 3 S T := by
  exact two_heavy_pair_cost (p := 4) (H := {0,1}) rfl (by decide) positive
    (by decide +kernel) (by decide +kernel) mS.1 mT.1

private theorem observation_matches_source
    (T : Realization signature)
    (observe : ∀ (n : ℕ) (indices : Finset (Fin n)), T.readout () n indices = indices.card) :
    arena.Law T ↔ (type_of% @covering_two_gains_four_private_axes_excluded) := by
  simp only [observe]

private theorem rejects_relaxed_readout : ¬ arena.Law relaxedReadout := by
  intro law
  obtain ⟨n, rows, complete⟩ := list_winners mA
  apply law (r := 3) (K := ∅) (t := 0) (x := 1)
    rows complete (fun _ => Nat.zero_le _) mA mB mC mD
  all_goals first
    | exact fun _ _ mS mT => by simpa using minimum mS mT
    | decide +kernel

def columnChanges : Registration arena (type_of% @covering_two_gains_four_private_axes_excluded) where
  actual := actualReadout
  bridge := (observation_matches_source actualReadout (fun _ _ => rfl)).symm
  variation := ⟨(observation_matches_source actualReadout (fun _ _ => rfl)).mpr
    (@covering_two_gains_four_private_axes_excluded), relaxedReadout, rejects_relaxed_readout⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejects_relaxed_readout
  dependence := by
    intro _
    refine ⟨1, ∅, {0}, ?_⟩
    change (0 : ℕ) ≠ 1
    exact Nat.zero_ne_one

def changeRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@covering_two_gains_four_private_axes_excluded) (Realization signature) Unit Unit where
  unitName := Lean.Name.str
    `D5.S3.Combinatorics.Polycubes.ThresholdTwoGainPrivateRows.covering_two_gains_four_private_axes_excluded
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.ThresholdTwoGainPrivateRows.FourPrivate.columnChanges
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
    owner := `D5.S3.Combinatorics.Polycubes.ThresholdTwoGainPrivateRows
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

end FourPrivate

namespace SixPrivate

private abbrev signature :=
  Reg.Support.SingleDependentReadout.signature ℕ (fun n => Finset (Fin n)) (fun _ => ℕ)

private def actualReadout : Realization signature :=
  realize signature (fun _ _ indices => indices.card) (fun e => nomatch e)

private def relaxedReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law T := ∀ {k n r : ℕ}
    {w : Fin k → ℕ} {q : ℕ}
    (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (_ : ∀ j, T.readout () n (changes (fun i c => decide (c ∈ rows i)) j) ≤ 2)
    {A B C D K : Finset (Fin k)} {t x : Fin k}
    (mA : minimalWinner w q A) (mB : minimalWinner w q B)
    (mC : minimalWinner w q C) (mD : minimalWinner w q D)
    (core : B ∩ D = K) (cover : B ∪ D = univ)
    (width : k = K.card + 2 * r + 8) (radiusBound : r ≤ 5)
    (radius : 3 ≤ r) (odd : r % 2 = 1)
    (meet : A ∩ C = insert t (insert x K)) (tK : t ∉ K) (xK : x ∉ K) (tx : t ≠ x)
    (total : A.card + C.card = 2 * K.card + 10)
    (bOpp : B.card % 2 ≠ A.card % 2) (dOpp : D.card % 2 ≠ A.card % 2)
    (minimum : ∀ U V, minimalWinner w q U → minimalWinner w q V →
      k + r * K.card ≤ carrierCost r U V), False

/-! The same pair-cost argument gives the fourteen-axis order intervention. -/

private def w : Fin 14 → ℕ := ![5,5,1,1,2,2,2,2,2,2,2,2,2,2]
private def A : Finset (Fin 14) := {0,1,4,5,6}
private def B : Finset (Fin 14) := {0,1,2,3,4,5}
private def C : Finset (Fin 14) := {0,1,7,8,9}
private def D : Finset (Fin 14) := {6,7,8,9,10,11,12,13}
private theorem positive : ∀ i, 0 < w i := by decide +kernel
private theorem mA : minimalWinner w 16 A := exact_weight_minimal positive (by decide +kernel)
private theorem mB : minimalWinner w 16 B := exact_weight_minimal positive (by decide +kernel)
private theorem mC : minimalWinner w 16 C := exact_weight_minimal positive (by decide +kernel)
private theorem mD : minimalWinner w 16 D := exact_weight_minimal positive (by decide +kernel)
private theorem minimum {S T : Finset (Fin 14)} (mS : minimalWinner w 16 S)
    (mT : minimalWinner w 16 T) : 14 ≤ carrierCost 3 S T := by
  exact two_heavy_pair_cost (p := 5) (H := {0,1}) rfl (by decide) positive
    (by decide +kernel) (by decide +kernel) mS.1 mT.1

private theorem observation_matches_source
    (T : Realization signature)
    (observe : ∀ (n : ℕ) (indices : Finset (Fin n)), T.readout () n indices = indices.card) :
    arena.Law T ↔ (type_of% @covering_two_gains_six_private_axes_small_radius_excluded) := by
  simp only [observe]

private theorem rejects_relaxed_readout : ¬ arena.Law relaxedReadout := by
  intro law
  obtain ⟨n, rows, complete⟩ := list_winners mA
  apply law (r := 3) (K := ∅) (t := 0) (x := 1)
    rows complete (fun _ => Nat.zero_le _) mA mB mC mD
  all_goals first
    | exact fun _ _ mS mT => by simpa using minimum mS mT
    | decide +kernel

def columnChanges : Registration arena (type_of% @covering_two_gains_six_private_axes_small_radius_excluded) where
  actual := actualReadout
  bridge := (observation_matches_source actualReadout (fun _ _ => rfl)).symm
  variation := ⟨(observation_matches_source actualReadout (fun _ _ => rfl)).mpr
    (@covering_two_gains_six_private_axes_small_radius_excluded), relaxedReadout, rejects_relaxed_readout⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejects_relaxed_readout
  dependence := by
    intro _
    refine ⟨1, ∅, {0}, ?_⟩
    change (0 : ℕ) ≠ 1
    exact Nat.zero_ne_one

def changeRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@covering_two_gains_six_private_axes_small_radius_excluded) (Realization signature) Unit Unit where
  unitName := Lean.Name.str
    `D5.S3.Combinatorics.Polycubes.ThresholdTwoGainPrivateRows.covering_two_gains_six_private_axes_small_radius_excluded
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.ThresholdTwoGainPrivateRows.SixPrivate.columnChanges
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
    owner := `D5.S3.Combinatorics.Polycubes.ThresholdTwoGainPrivateRows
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

end SixPrivate

end
end Reg.D5.S3.Combinatorics.Polycubes.ThresholdTwoGainPrivateRows
