/- GID: D5/S3/Combinatorics/Polycubes/ThresholdElevenTick
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/ThresholdElevenTick
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.Finset.Card]
   utility: none
   digest: Threshold winners determine the odd-radius grouped tick through eleven extra axes. -/

import D5.S3.Combinatorics.Polycubes.ThresholdTenTick
import D5.S3.Combinatorics.Polycubes.ThresholdTwoGainPrivateRows
import D5.S3.Combinatorics.Polycubes.ThresholdOddSingletonGains

/-! The grouped floor at odd radius through eleven extra axes. -/

open Finset
open D5.S3.Combinatorics.Polycubes
open IntervalThresholdObstruction ThresholdPairCarriers IntervalRowFiber ThresholdComplementRows

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.ThresholdElevenTick

open ThresholdPairOptima ThresholdExtendedTick ThresholdRelaxedTick IntervalGroupedScore GroupedFillTick ThresholdCoveringOneGain ThresholdCoveringTwoGain ThresholdTenTick ThresholdTwoGainPrivateRows ThresholdOddSingletonGains

private theorem radius_plus_eleven_carrier_count {k r : ℕ} {w : Fin k → ℕ} {q : ℕ}
    {A B C D : Finset (Fin k)} (radius : 3 ≤ r) (odd : r % 2 = 1) (width : k = r + 11)
    (acNe : A ≠ C) (mA : minimalWinner w q A) (mC : minimalWinner w q C)
    (parity : A.card % 2 = C.card % 2) (cost : carrierCost r A C = carrierCost r B D)
    (unions : A ∪ C ⊆ B ∪ D) (intersections : B ∩ D ⊂ A ∩ C) :
    let I := ((A ∩ C) \ (B ∩ D)).card
    let P := (A \ C).card + (C \ A).card
    let remainder := (B ∩ D).card + (B ∪ D)ᶜ.card
    I = 1 ∨
      (I = 2 ∧
        ((r = 3 ∧ ((P = 2 ∧ remainder = 4) ∨ (P = 4 ∧ remainder = 2) ∨
                   (P = 6 ∧ remainder = 0))) ∨
         (r = 5 ∧ ((P = 2 ∧ remainder = 2) ∨ (P = 4 ∧ remainder = 0))) ∨
         (r = 7 ∧ P = 2 ∧ remainder = 0))) ∨
      (I = 3 ∧ r = 3 ∧ P = 2 ∧ remainder = 0) := by
  classical
  let I := ((A ∩ C) \ (B ∩ D)).card
  let P := (A \ C).card + (C \ A).card
  let remainder := (B ∩ D).card + (B ∪ D)ᶜ.card
  change I = 1 ∨
      (I = 2 ∧
        ((r = 3 ∧ ((P = 2 ∧ remainder = 4) ∨ (P = 4 ∧ remainder = 2) ∨
                   (P = 6 ∧ remainder = 0))) ∨
         (r = 5 ∧ ((P = 2 ∧ remainder = 2) ∨ (P = 4 ∧ remainder = 0))) ∨
         (r = 7 ∧ P = 2 ∧ remainder = 0))) ∨
      (I = 3 ∧ r = 3 ∧ P = 2 ∧ remainder = 0)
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
  have size : I ≤ 3 := by
    by_contra! hi
    have large := Nat.mul_le_mul_left (r + 1) hi
    rw [Nat.mul_comm (r + 1) 4, show 4 * (r + 1) = r + r + r + r + 4 by omega] at large
    omega
  by_cases iOne : I = 1
  · exact Or.inl iOne
  by_cases iTwo : I = 2
  · rw [iTwo, Nat.mul_two] at total
    exact Or.inr (Or.inl ⟨iTwo, by omega⟩)
  have iThree : I = 3 := by omega
  rw [iThree, Nat.mul_comm (r + 1) 3,
    show 3 * (r + 1) = r + r + r + 3 by omega] at total
  exact Or.inr (Or.inr ⟨iThree,by omega,by omega,by omega⟩)

private theorem nested_eleven_excluded {k n r : ℕ} {w : Fin k → ℕ} {q target : ℕ}
    (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    (width : k = r + 11) (radius : 3 ≤ r) (odd : r % 2 = 1)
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
    exact no_opposite_optima_with_missing_axis (limit := r + 10) w q target
      rows complete bound minimum (by omega)
      (fun _ _ size weights selected all two lower witness =>
        ten_axis_exclusion weights q target selected all two lower size radius odd witness)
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
  have count := radius_plus_eleven_carrier_count radius odd width acNe mA mC acPar
    (costAC.trans costBD.symm) unions intersections
  dsimp only at count
  change ((A ∩ C) \ K).card = 1 ∨
    (((A ∩ C) \ K).card = 2 ∧
      ((r = 3 ∧ (((A \ C).card + (C \ A).card = 2 ∧ K.card + (B ∪ D)ᶜ.card = 4) ∨
        ((A \ C).card + (C \ A).card = 4 ∧ K.card + (B ∪ D)ᶜ.card = 2) ∨
        ((A \ C).card + (C \ A).card = 6 ∧ K.card + (B ∪ D)ᶜ.card = 0))) ∨
       (r = 5 ∧ (((A \ C).card + (C \ A).card = 2 ∧ K.card + (B ∪ D)ᶜ.card = 2) ∨
        ((A \ C).card + (C \ A).card = 4 ∧ K.card + (B ∪ D)ᶜ.card = 0))) ∨
       (r = 7 ∧ (A \ C).card + (C \ A).card = 2 ∧ K.card + (B ∪ D)ᶜ.card = 0))) ∨
    (((A ∩ C) \ K).card = 3 ∧ r = 3 ∧ (A \ C).card + (C \ A).card = 2 ∧
      K.card + (B ∪ D)ᶜ.card = 0) at count
  rw [cover,compl_univ,card_empty,Nat.add_zero] at count
  have gainSize : ((A ∩ C) \ K).card + K.card = (A ∩ C).card :=
    card_sdiff_add_card_eq_card intersections.subset
  rcases count with single | ⟨two,branch⟩ | ⟨three,rThree,privateTwo,coreEmpty⟩
  · obtain ⟨t,ht⟩ := card_eq_one.mp single
    have tK : t ∉ K := (mem_sdiff.mp (ht.symm ▸ mem_singleton_self t)).2
    have meet : A ∩ C = insert t K := by
      have h := sdiff_union_of_subset intersections.subset
      change ((A ∩ C) \ K) ∪ K = A ∩ C at h
      rw [ht,singleton_union] at h
      exact h.symm
    have reached : carrierCost r A C = k + r * K.card := by
      rw [costAC,← costBD]
      simp [carrierCost,cover,K]
    exact covering_one_gain_excludes_opposite_optima rows complete bound
      rfl cover tK meet acNe mA mB mC mD acPar bOpp dOpp (by omega) reached lower
  · obtain ⟨t,x,tx,eq⟩ := card_eq_two.mp two
    have tK : t ∉ K := (mem_sdiff.mp (eq.symm ▸ mem_insert_self t {x})).2
    have xK : x ∉ K := (mem_sdiff.mp (eq.symm ▸ mem_insert_of_mem (mem_singleton_self x))).2
    have meet : A ∩ C = insert t (insert x K) := by
      have h := sdiff_union_of_subset intersections.subset
      change ((A ∩ C) \ K) ∪ K = A ∩ C at h
      rw [eq,insert_union,singleton_union] at h
      exact h.symm
    have small (p : (A \ C).card + (C \ A).card = 2) (newWidth : k = K.card + 2 * r + 4) : False := by
      have aSize : A.card = K.card + 3 := by omega
      have cSize : C.card = K.card + 3 := by omega
      have coeff : (r + 1) * K.card = r * K.card + K.card := by rw [Nat.add_mul,Nat.one_mul]
      refine covering_two_gains_with_singleton_private_parts rows complete bound
        rfl cover newWidth radius odd ?_ tK xK tx meet aSize cSize
        (by rwa [← aSize]) mA mB mC mD
      intro U V mU mV
      have h := lower U V mU mV
      change (r + 1) * K.card + 2 * r + 4 ≤ carrierCost r U V
      rw [coeff]
      omega
    have meetSize : (A ∩ C).card = K.card + 2 := by omega
    have sizeA : K.card + 3 ≤ A.card := by omega
    have sizeC : K.card + 3 ≤ C.card := by omega
    have tied := costAC.trans costBD.symm
    have gap := card_sdiff_add_card_eq_card unions
    rw [card_pair_optima_of_nested_carriers unions intersections.subset tied,cover,
      card_univ,Fintype.card_fin,two,Nat.mul_two] at gap
    change r + r + (A ∪ C).card = k at gap
    have countAC := card_union_add_card_inter A C
    rcases branch with ⟨rThree,⟨short,coreFour⟩ | ⟨four,coreTwo⟩ | ⟨six,coreEmpty⟩⟩ |
        ⟨rFive,⟨short,coreTwo⟩ | ⟨four,coreEmpty⟩⟩ | ⟨rSeven,short,coreEmpty⟩
    · exact small short (by omega)
    · exact covering_two_gains_four_private_axes_excluded (K := K) rows complete bound
        mA mB mC mD rfl cover (by omega) radius odd meet tK xK tx sizeA sizeC (by omega) bOpp dOpp lower
    · exact covering_two_gains_six_private_axes_small_radius_excluded (K := K) rows complete bound
        mA mB mC mD rfl cover (by omega) (by omega) radius odd meet tK xK tx (by omega) bOpp dOpp lower
    · exact small short (by omega)
    · exact covering_two_gains_four_private_axes_excluded (K := K) rows complete bound
        mA mB mC mD rfl cover (by omega) radius odd meet tK xK tx sizeA sizeC (by omega) bOpp dOpp lower
    · exact small short (by omega)
  · subst r
    exact covering_gains_with_singleton_private_parts_odd_radius_excluded (K := K) (g := 3)
      rows complete bound mA mB mC mD rfl cover rfl (by omega) intersections.subset
      (by omega) (by omega) (by omega) (by omega) (by omega) bOpp dOpp lower

private theorem eleven_axis_exclusion {k n r : ℕ} (w : Fin k → ℕ) (q target : ℕ)
    (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    (minimum : ∀ S T, minimalWinner w q S → minimalWinner w q T → target ≤ carrierCost r S T)
    (width : k ≤ r + 11) (radius : 3 ≤ r) (odd : r % 2 = 1)
    (opt : ∃ A B C D, oppositeParityPairsAtCost (r := r) w q target A B C D) : False := by
  by_cases earlier : k ≤ r + 10
  · exact ten_axis_exclusion w q target rows complete bound minimum earlier radius odd opt
  have eq : k = r + 11 := by omega
  have lower := lower_bound_for_opposite_parity_minimal_winner_pairs
    (lower := r + 12) w q target rows complete bound minimum opt radius odd
    (fun _ _ _ _ witness distinct unions intersections =>
      (nested_eleven_excluded rows complete bound eq radius odd minimum witness distinct unions intersections).elim)
  omega

/-- The real grouped maximum gives the same floored tick through radius plus eleven axes. -/
theorem threshold_equal_floored_tick_through_eleven {k m r : ℕ}
    (w : Fin k → ℕ) (q D : ℕ)
    {M : Finset (Finset (Fin k))} (rows : Fin (m + 1) → ↥M) (onto : Function.Surjective rows)
    (threshold : ∀ S, S ∈ M ↔ minimalWinner w q S)
    (bound : ∀ g, (changes (groupMember rows) g).card ≤ 2)
    (radius : 3 ≤ r) (odd : r % 2 = 1) (width : k ≤ r + 11) :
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
  exact eleven_axis_exclusion w q target R complete (axis_changes_of_group_changes rows bound)
    minimum width radius odd opt

end D5.S3.Combinatorics.Polycubes.ThresholdElevenTick

namespace D5.S3.Combinatorics.Polycubes

export _root_.D5.S3.Combinatorics.Polycubes.ThresholdElevenTick (eleven_axis_exclusion)

end D5.S3.Combinatorics.Polycubes
