/- GID: D5/S3/Combinatorics/Polycubes/ThresholdEightTick
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/ThresholdEightTick
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.Finset.Card]
   utility: none
   digest: Threshold winners determine the odd-radius grouped tick through eight extra axes. -/

import D5.S3.Combinatorics.Polycubes.ThresholdSevenTick
import D5.S3.Combinatorics.Polycubes.ThresholdEightSingleAxis
import D5.S3.Combinatorics.Polycubes.ThresholdElevenAxisRows

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.ThresholdEightTick

open Finset
open IntervalThresholdObstruction IntervalRowFiber ThresholdPairCarriers ThresholdComplementRows
open ThresholdPairOptima ThresholdExtendedTick ThresholdRelaxedTick IntervalGroupedScore GroupedFillTick
open ThresholdSevenTick ThresholdSevenCommonAxes ThresholdEightSingleAxis ThresholdElevenAxisRows

private theorem radius_plus_eight_carrier_count {k r : ℕ} {w : Fin k → ℕ} {q : ℕ}
    {A B C D : Finset (Fin k)} (radius : 3 ≤ r) (odd : r % 2 = 1) (width : k = r + 8)
    (acNe : A ≠ C) (mA : minimalWinner w q A) (mC : minimalWinner w q C)
    (parity : A.card % 2 = C.card % 2) (cost : carrierCost r A C = carrierCost r B D)
    (unions : A ∪ C ⊆ B ∪ D) (intersections : B ∩ D ⊂ A ∩ C) :
    let I := ((A ∩ C) \ (B ∩ D)).card
    let P := (A \ C).card + (C \ A).card
    let remainder := (B ∩ D).card + (B ∪ D)ᶜ.card
    (I = 1 ∧ (P = 2 ∨ (P = 4 ∧ remainder = 3) ∨ (P = 6 ∧ remainder = 1))) ∨
      (r = 3 ∧ I = 2 ∧ P = 2 ∧ remainder = 1) := by
  classical
  let I := ((A ∩ C) \ (B ∩ D)).card
  let P := (A \ C).card + (C \ A).card
  let remainder := (B ∩ D).card + (B ∪ D)ᶜ.card
  change (I = 1 ∧ (P = 2 ∨ (P = 4 ∧ remainder = 3) ∨ (P = 6 ∧ remainder = 1))) ∨
    (r = 3 ∧ I = 2 ∧ P = 2 ∧ remainder = 1)
  have iPos : 0 < I := by
    have proper := card_lt_card intersections
    have balance := card_sdiff_add_card_eq_card intersections.subset
    omega
  have aGap := card_lt_card (show A ∩ C ⊂ A from Finset.ssubset_iff_subset_ne.mpr
    ⟨inter_subset_left, fun eq => mC.2 A
      (Finset.ssubset_iff_subset_ne.mpr ⟨eq ▸ inter_subset_right, acNe⟩) mA.1⟩)
  have cGap := card_lt_card (show A ∩ C ⊂ C from Finset.ssubset_iff_subset_ne.mpr
    ⟨inter_subset_right, fun eq => mA.2 C
      (Finset.ssubset_iff_subset_ne.mpr ⟨eq ▸ inter_subset_left, acNe.symm⟩) mC.1⟩)
  have common := card_sdiff_add_card_eq_card intersections.subset
  have a := card_sdiff_add_card_inter A C
  have c : (C \ A).card + (A ∩ C).card = C.card := by
    simpa only [inter_comm C A] using card_sdiff_add_card_inter C A
  have count := card_union_add_card_inter A C
  have gap := card_sdiff_add_card_eq_card unions
  rw [card_pair_optima_of_nested_carriers unions intersections.subset cost] at gap
  have rest : (B ∪ D).card + (B ∪ D)ᶜ.card = k := by
    simpa using card_add_card_compl (B ∪ D)
  change r * I + (A ∪ C).card = (B ∪ D).card at gap
  have total : (r + 1) * I + P + remainder = k := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have size : I ≤ 2 := by
    by_contra! hi
    have large := Nat.mul_le_mul_left (r + 1) hi
    rw [Nat.mul_comm (r + 1) 3, show 3 * (r + 1) = r + r + r + 3 by omega] at large
    omega
  by_cases iOne : I = 1
  · rw [iOne, Nat.mul_one] at total
    exact Or.inl ⟨iOne, by omega⟩
  · have iTwo : I = 2 := by omega
    rw [iTwo, Nat.mul_two] at total
    exact Or.inr ⟨by omega, iTwo, by omega, by omega⟩

private theorem nested_eight_excluded {k n r : ℕ} {w : Fin k → ℕ} {q target : ℕ}
    (rows : Fin (n+1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    (width : k = r+8) (radius : 3 ≤ r) (odd : r % 2 = 1)
    (minimum : ∀ S T, minimalWinner w q S → minimalWinner w q T →
      target ≤ carrierCost r S T)
    {A B C D : Finset (Fin k)}
    (opt : oppositeParityPairsAtCost (r := r) w q target A B C D)
    (acNe : A ≠ C) (unions : A ∪ C ⊆ B ∪ D) (intersections : B ∩ D ⊂ A ∩ C) : False := by
  classical
  by_cases cover : B ∪ D = univ
  swap
  · obtain ⟨x,hx⟩ : ∃ x : Fin k, x ∉ B ∪ D := by
      by_contra! all
      exact cover (eq_univ_of_forall all)
    have missing : x ∉ (A ∪ C) ∪ (B ∪ D) :=
      fun h => hx ((mem_union.mp h).elim (fun h' => unions h') id)
    exact no_opposite_optima_with_missing_axis (limit := r + 7) w q target
      rows complete bound minimum (by omega)
      (fun _ _ size weights selected all two lower witness =>
        seven_axis_exclusion weights q target selected all two lower size radius odd witness)
      missing opt
  obtain ⟨mA,mB,mC,mD,costAC,costBD,acPar,bdPar,abPar⟩ := opt
  have bOpp : B.card % 2 ≠ A.card % 2 := Ne.symm abPar
  have dOpp : D.card % 2 ≠ A.card % 2 := bdPar ▸ bOpp
  let K := B ∩ D
  have lower (S T) (s : minimalWinner w q S) (t : minimalWinner w q T) :
      k + r * K.card ≤ carrierCost r S T := by
    have same : carrierCost r B D = k + r * K.card := by simp [carrierCost,cover,K]
    rw [← same,costBD]
    exact minimum S T s t
  have numA := card_sdiff_add_card_inter A C
  have numC := card_sdiff_add_card_inter C A
  rw [inter_comm C A] at numC
  have gainCount := card_sdiff_add_card_eq_card intersections.subset
  have privateA : 0 < (A \ C).card := by
    refine card_pos.mpr ?_
    by_contra! eq
    have sub : A ⊆ C := sdiff_eq_empty_iff_subset.mp eq
    exact acNe (minimal_same_of_subset mC sub mA.1)
  have privateC : 0 < (C \ A).card := by
    refine card_pos.mpr ?_
    by_contra! eq
    have sub : C ⊆ A := sdiff_eq_empty_iff_subset.mp eq
    exact acNe ((minimal_same_of_subset mA sub mC.1).symm)
  have count := radius_plus_eight_carrier_count radius odd width acNe
    mA mC acPar (costAC.trans costBD.symm) unions intersections
  change (((A ∩ C) \ K).card = 1 ∧ ((A \ C).card + (C \ A).card = 2 ∨
      ((A \ C).card + (C \ A).card = 4 ∧ K.card + (B ∪ D)ᶜ.card = 3) ∨
      ((A \ C).card + (C \ A).card = 6 ∧ K.card + (B ∪ D)ᶜ.card = 1))) ∨
      (r = 3 ∧ ((A ∩ C) \ K).card = 2 ∧ (A \ C).card + (C \ A).card = 2 ∧
        K.card + (B ∪ D)ᶜ.card = 1) at count
  rw [cover,compl_univ,card_empty,Nat.add_zero] at count
  rcases count with ⟨gain,parts⟩ | ⟨rThree,gain,parts,cOne⟩
  · obtain ⟨t,tt⟩ := card_eq_one.mp gain
    have tGap : t ∈ (A ∩ C) \ K := tt.symm ▸ mem_singleton_self t
    have tK := (mem_sdiff.mp tGap).2
    have meet : A ∩ C = insert t K := by
      have h := sdiff_union_of_subset intersections.subset
      change ((A ∩ C) \ K) ∪ K = A ∩ C at h
      rw [tt,singleton_union] at h
      exact h.symm
    have size := card_insert_of_notMem (s := K) tK
    have sizeMeet : (A ∩ C).card = K.card + 1 := meet ▸ size
    rcases parts with small | ⟨four,three⟩ | ⟨six,one⟩
    · exact singleton_carriers_impossible w q rows complete bound A B C D unions intersections.subset
        gain (by omega) (by omega) bOpp dOpp mA mB mC mD
    · exact four_private_axes_with_common_core_obstruction rows complete bound
        (K := K) rfl cover (by omega) (by omega) tK meet (by omega)
        acPar bOpp dOpp mA mB mC mD lower
    · have total : A.card + C.card = 10 := by rw [meet] at numA numC; omega
      by_cases aSmall : A.card = 3
      · exact three_seven_single_core_exclusion rows complete bound
          (K := K) rfl cover tK meet (by omega) (by omega) bOpp dOpp mA mB mC mD lower
      by_cases cSmall : C.card = 3
      · exact three_seven_single_core_exclusion rows complete bound
          (K := K) rfl cover tK (by rwa [inter_comm C A]) (by omega) (by omega)
          (by simpa [acPar] using bOpp) (by simpa [acPar] using dOpp) mC mB mA mD lower
      obtain ⟨g,gCore⟩ := card_eq_one.mp one
      have gt : t ≠ g := fun e => tK (gCore.symm ▸ mem_singleton.mpr e)
      have meet' : A ∩ C = {g,t} := by rw [meet,gCore]; ext i; simp [or_comm]
      rw [meet] at numA numC
      exact wide_pair_single_common_axis_excluded rows complete bound
        mA mB mC mD gCore cover gt meet' (by omega) (by omega) total acPar bOpp dOpp width
        (by omega) (by simpa [one] using lower)
  · obtain ⟨g,gCore⟩ := card_eq_one.mp cOne
    obtain ⟨t,x,tx,hx⟩ := card_eq_two.mp gain
    have tGap : t ∈ (A ∩ C) \ K := hx.symm ▸ mem_insert_self t _
    have xGap : x ∈ (A ∩ C) \ K := hx.symm ▸ mem_insert_of_mem (mem_singleton_self x)
    have gt : g ≠ t := fun e => (mem_sdiff.mp tGap).2 (gCore.symm ▸ mem_singleton.mpr e.symm)
    have gx : g ≠ x := fun e => (mem_sdiff.mp xGap).2 (gCore.symm ▸ mem_singleton.mpr e.symm)
    have meet : A ∩ C = {g,t,x} := by
      have h := sdiff_union_of_subset intersections.subset
      change ((A ∩ C) \ K) ∪ K = A ∩ C at h
      rw [hx,gCore] at h
      rw [← h]
      ext i
      simp [or_comm,or_left_comm]
    change ((A ∩ C) \ K).card + K.card = (A ∩ C).card at gainCount
    have sizeA : A.card = 4 := by omega
    have sizeC : C.card = 4 := by omega
    have bOdd : B.card % 2 = 1 := by omega
    have dOdd : D.card % 2 = 1 := by omega
    subst r
    have k11 : k = 11 := by omega
    subst k
    have minimum' (S T) (s : minimalWinner w q S) (t : minimalWinner w q T) :
        14 ≤ carrierCost 3 S T := by simpa [cOne] using lower S T s t
    exact eleven_axis_two_gained_axes_excluded rows complete bound
      minimum' gCore cover meet gt gx tx sizeA sizeC bOdd dOdd mA mB mC mD

private theorem eight_axis_exclusion {k n r : ℕ} (w : Fin k → ℕ) (q target : ℕ)
    (rows : Fin (n+1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    (minimum : ∀ S T, minimalWinner w q S → minimalWinner w q T → target ≤ carrierCost r S T)
    (width : k ≤ r+8) (radius : 3 ≤ r) (odd : r % 2 = 1)
    (opt : ∃ A B C D, oppositeParityPairsAtCost (r := r) w q target A B C D) : False := by
  by_cases earlier : k ≤ r+7
  · exact seven_axis_exclusion w q target rows complete bound minimum earlier radius odd opt
  have eq : k = r+8 := by omega
  have lower := lower_bound_for_opposite_parity_minimal_winner_pairs
    (lower := r+9) w q target rows complete bound minimum opt radius odd
    (fun _ _ _ _ witness distinct unions intersections =>
      (nested_eight_excluded rows complete bound eq radius odd minimum witness distinct unions intersections).elim)
  omega

/-- The real grouped maximum gives the same floored tick through radius plus eight axes. -/
theorem threshold_equal_floored_tick_through_eight {k m r : ℕ}
    (w : Fin k → ℕ) (q D : ℕ)
    {M : Finset (Finset (Fin k))} (rows : Fin (m + 1) → ↥M) (onto : Function.Surjective rows)
    (threshold : ∀ S, S ∈ M ↔ minimalWinner w q S)
    (bound : ∀ g, (changes (groupMember rows) g).card ≤ 2)
    (radius : 3 ≤ r) (odd : r % 2 = 1) (width : k ≤ r + 8) :
    ∃ s : ℝ, IsGreatest (realScores M r rows) s ∧
      rectangleTick D r M rows = some (⌊(2 * ((r : ℝ) + 1) * D - (k : ℝ) * r + s) / 2⌋.toNat) := by
  apply threshold_equal_floored_tick_of_pair_exclusion w q D rows onto threshold bound odd
  intro target minimum opt
  let R i := (rows i).val
  have complete (S : Finset (Fin k)) : minimalWinner w q S ↔ ∃ i, R i = S := by
    rw [← threshold]
    constructor
    · intro h
      obtain ⟨i, hi⟩ := onto ⟨S, h⟩
      exact ⟨i, congrArg Subtype.val hi⟩
    · rintro ⟨i, rfl⟩
      exact (rows i).property
  exact eight_axis_exclusion w q target R complete (axis_changes_of_group_changes rows bound)
    minimum width radius odd opt

end D5.S3.Combinatorics.Polycubes.ThresholdEightTick
