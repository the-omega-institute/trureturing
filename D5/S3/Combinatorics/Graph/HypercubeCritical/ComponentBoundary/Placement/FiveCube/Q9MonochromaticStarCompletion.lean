/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9MonochromaticStarCompletion
   generality: G
   mirror-B: none(waiver:covered-by-q9-inactive-contact-fibre-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Odd neighbourhood completion counts the cut of a coordinate star. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MonochromaticStarRows
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.BinaryCubeHalfKernel
import Mathlib.Data.Finset.Prod

/-! Completion of the chosen part of a five-dimensional coordinate star. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.CubeStarParity

open Finset
open scoped symmDiff
open BalancedCriticalSpectrum (Q)
local notation "flip" => BalancedCriticalSpectrum.flip
open BalancedCubeGirth (flip_comm)
open BalancedCubeComponentBoundary (directions flip_injective mem_directions)
open private oddBank flip_flip_flip_image_iff double_flip_in_oddBank_iff
  centre_in_oddBank_iff oddBank_full_star from D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MonochromaticStarRows

open Classical in
/-- On a selected star leaf, the odd-neighbour completion uses the unselected
axes, together with the centre exactly when the number of leaves is odd. -/
theorem directions_oddBank_at_star_leaf {n : ℕ} (c : Q n) (I : Finset (Fin n))
    {i : Fin n} (hi : i ∈ I) :
    directions (oddBank (I.image (flip c))) (flip c i) =
      if Odd I.card then insert i (univ \ I) else univ \ I := by
  ext j
  rw [mem_directions]
  by_cases hji : j = i
  · subst j
    rw [BalancedCriticalSpectrum.flip_flip, centre_in_oddBank_iff]
    by_cases h : Odd I.card <;> simp [h, hi]
  · rw [double_flip_in_oddBank_iff c I (Ne.symm hji) hi]
    by_cases h : Odd I.card <;> simp [h, hji]

open Classical in
/-- In particular, three leaves in the five-cube have degree three into their
own odd-neighbour completion. A saturated cubic fibre has no room for a
transverse neighbour incident to any of these leaves. -/
theorem directions_oddBank_card_at_star_leaf {n : ℕ} (c : Q n) (I : Finset (Fin n))
    {i : Fin n} (hi : i ∈ I) :
    (directions (oddBank (I.image (flip c))) (flip c i)).card =
      n - I.card + (I.card % 2) := by
  rw [directions_oddBank_at_star_leaf c I hi]
  have hcomp : (univ \ I).card = n - I.card := by
    rw [card_sdiff_of_subset (subset_univ I), card_univ, Fintype.card_fin]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp [hi]), hcomp]
    have hmod : I.card % 2 = 1 := Nat.odd_iff.mp h
    omega
  · rw [hcomp]
    have hmod : I.card % 2 ≠ 1 := fun hmod => h (Nat.odd_iff.mpr hmod)
    omega

open BinaryCubeHalfKernel (adjacency adjacency_add adjacency_involutive)

open Classical in
private def bankIndicator {n : ℕ} (S : Finset (Q n)) (x : Q n) : ZMod 2 :=
  if x ∈ S then 1 else 0

open Classical in
private theorem adjacency_bankIndicator {n : ℕ} (S : Finset (Q n)) :
    adjacency (bankIndicator S) = bankIndicator (oddBank S) := by
  funext x
  have hval : adjacency (bankIndicator S) x = ((directions S x).card : ZMod 2) := by
    simp only [adjacency, bankIndicator, BalancedCubeComponentBoundary.directions,
      card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [hval]
  by_cases hx : x ∈ oddBank S
  · have hodd : Odd (directions S x).card := by simpa [oddBank] using hx
    rw [bankIndicator, if_pos hx, ZMod.natCast_eq_one_iff_odd.mpr hodd]
  · have heven : Even (directions S x).card := by
      have hnot : ¬ Odd (directions S x).card := by simpa [oddBank] using hx
      exact Nat.not_odd_iff_even.mp hnot
    rw [bankIndicator, if_neg hx, ZMod.natCast_eq_zero_iff_even.mpr heven]

open Classical in
private theorem bankIndicator_injective {n : ℕ} :
    Function.Injective (@bankIndicator n) := by
  intro S T h
  ext x
  have hx := congrFun h x
  by_cases hS : x ∈ S <;> by_cases hT : x ∈ T <;>
    simp [bankIndicator, hS, hT] at hx ⊢

open Classical in
private theorem oddBank_involutive {n : ℕ} (hn : Odd n) :
    Function.Involutive (@oddBank n) := by
  intro S
  apply bankIndicator_injective
  rw [← adjacency_bankIndicator, ← adjacency_bankIndicator, adjacency_involutive hn]

private theorem double_flip_ne_iff {n : ℕ} (c : Q n)
    {i j : Fin n} (hij : i ≠ j) (k : Fin n) :
    flip (flip c i) j k ≠ c k ↔ k = i ∨ k = j := by
  by_cases hki : k = i
  · subst k
    rw [show flip (flip c i) j i = !(c i) from by
      simp [BalancedCriticalSpectrum.flip, hij]]
    cases c i <;> simp
  · by_cases hkj : k = j
    · subst k
      rw [show flip (flip c i) j j = !(c j) from by
        simp [BalancedCriticalSpectrum.flip, hij.symm]]
      cases c j <;> simp
    · simp [BalancedCriticalSpectrum.flip, hki, hkj]

open Classical in
/-- The odd completion of a partial coordinate star consists of the flips
across its cut in the axis set, plus the centre when the star size is odd. -/
private theorem oddBank_star_card {n : ℕ} (c : Q n) (I : Finset (Fin n)) :
    (oddBank (I.image (flip c))).card = I.card * (n - I.card) + I.card % 2 := by
  let J := univ \ I
  let move (a : Fin n × Fin n) := flip (flip c a.1) a.2
  let V := (I ×ˢ J).image move
  let C := if Odd I.card then ({c} : Finset (Q n)) else ∅
  have hIJ {a : Fin n × Fin n} (h : a ∈ I ×ˢ J) : a.1 ≠ a.2 := by
    intro he
    obtain ⟨hi, hj⟩ := mem_product.mp h
    exact (mem_sdiff.mp hj).2 (he ▸ hi)
  have hdis : Disjoint V C := by
    apply disjoint_left.mpr
    intro x hx hc
    have hxc : x = c := by
      by_cases h : Odd I.card <;> simp [C, h] at hc
      exact hc
    obtain ⟨a, ha, he⟩ := mem_image.mp hx
    have hne := (double_flip_ne_iff c (hIJ ha) a.1).mpr (Or.inl rfl)
    exact hne (congrFun (he.trans hxc) a.1)
  have hcut : oddBank (I.image (flip c)) = V ∪ C := by
    ext x
    constructor
    · intro hx
      by_cases hxc : x = c
      · subst x
        exact mem_union_right _ (by simp [C, (centre_in_oddBank_iff c I).mp hx])
      · have hodd : Odd (directions (I.image (flip c)) x).card := by
          simpa [oddBank] using hx
        have hpos : 0 < (directions (I.image (flip c)) x).card := by
          obtain ⟨l, hl⟩ := hodd
          omega
        obtain ⟨j, hj⟩ := card_pos.mp hpos
        obtain ⟨i, hi, he⟩ := mem_image.mp ((mem_directions _ _ _).mp hj)
        have hm : x = move (i,j) := by
          simpa only [move, BalancedCriticalSpectrum.flip_flip] using
            congrArg (fun y => flip y j) he.symm
        have hij : i ≠ j := by
          intro he
          subst j
          exact hxc (by simpa [move] using hm)
        have hjI : j ∉ I := by
          rw [hm] at hx
          exact (double_flip_in_oddBank_iff c I hij hi).mp hx
        exact mem_union_left _ (mem_image.mpr
          ⟨(i,j), mem_product.mpr ⟨hi, mem_sdiff.mpr ⟨mem_univ _, hjI⟩⟩, hm.symm⟩)
    · intro hx
      rcases mem_union.mp hx with hx | hx
      · obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
        obtain ⟨hi, hj⟩ := mem_product.mp ha
        exact (double_flip_in_oddBank_iff c I (hIJ ha) hi).mpr (mem_sdiff.mp hj).2
      · have h : Odd I.card ∧ x = c := by
          by_cases hodd : Odd I.card <;> simp [C, hodd] at hx ⊢
          exact hx
        exact h.2.symm ▸ (centre_in_oddBank_iff c I).mpr h.1
  have hinj : Set.InjOn move (↑(I ×ˢ J) : Set (Fin n × Fin n)) := by
    intro a ha b hb he
    change a ∈ I ×ˢ J at ha
    change b ∈ I ×ˢ J at hb
    obtain ⟨haI, haJ⟩ := mem_product.mp ha
    obtain ⟨hbI, hbJ⟩ := mem_product.mp hb
    have hi := (double_flip_ne_iff c (hIJ ha) a.1).mpr (Or.inl rfl)
    have hj := (double_flip_ne_iff c (hIJ ha) a.2).mpr (Or.inr rfl)
    change flip (flip c a.1) a.2 = flip (flip c b.1) b.2 at he
    rw [he, double_flip_ne_iff c (hIJ hb)] at hi hj
    exact Prod.ext (hi.resolve_right fun h => (mem_sdiff.mp hbJ).2 (h ▸ haI))
      (hj.resolve_left fun h => (mem_sdiff.mp haJ).2 (h.symm ▸ hbI))
  have hV : V.card = I.card * (n - I.card) := by
    rw [show V.card = (I ×ˢ J).card by exact card_image_of_injOn hinj,
      card_product, show J.card = n - I.card by
        simp [J, card_sdiff_of_subset (subset_univ I)]]
  rw [hcut, card_union_of_disjoint hdis, hV]
  by_cases hodd : Odd I.card
  · simp [C, hodd, Nat.odd_iff.mp hodd]
  · have hn : I.card % 2 ≠ 1 := fun h => hodd (Nat.odd_iff.mpr h)
    simp [C, hodd]
    omega

open Classical in
private theorem three_full_banks_eq {α : Type*} [DecidableEq α]
    (F G H : Finset α) (hF : F.card = 5) (hG : G.card = 5) (hH : H.card = 5)
    (hnoF : F ⊆ G ∪ H) (hnoG : G ⊆ F ∪ H) (hnoH : H ⊆ F ∪ G)
    (hFG : F ≠ G → (F ∩ G).card ≤ 2)
    (hFH : F ≠ H → (F ∩ H).card ≤ 2)
    (hGH : G ≠ H → (G ∩ H).card ≤ 2) :
    F = G ∧ G = H := by
  have cap (A B C : Finset α) (h : A ⊆ B ∪ C)
      (hB : (A ∩ B).card ≤ 2) (hC : (A ∩ C).card ≤ 2) : A.card ≤ 4 := by
    have h' : A ⊆ (A ∩ B) ∪ (A ∩ C) := by
      intro x hx
      rcases mem_union.mp (h hx) with hxB | hxC
      · exact mem_union_left _ (mem_inter.mpr ⟨hx, hxB⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨hx, hxC⟩)
    have h₁ := card_le_card h'
    have h₂ := card_union_le (A ∩ B) (A ∩ C)
    omega
  have hEq : F = G := by
    by_contra hne
    by_cases h : F = H
    · subst H
      have hcap := cap G F F hnoG
        (by simpa only [inter_comm] using hFG hne)
        (by simpa only [inter_comm] using hFG hne)
      omega
    · have hcap := cap F G H hnoF (hFG hne) (hFH h)
      omega
  refine ⟨hEq, ?_⟩
  by_contra hne
  have hg := hGH hne
  have hf := hFH (hEq.trans_ne hne)
  have hcap := cap H F G hnoH (by simpa only [inter_comm] using hf)
    (by simpa only [inter_comm] using hg)
  omega

open Classical in
private theorem completion_three_avoids_full_star (c r : Q 5)
    (I : Finset (Fin 5)) (hI : I.card = 3) :
    ¬ univ.image (flip r) ⊆ oddBank (I.image (flip c)) := by
  intro hsub
  let S := I.image (flip c)
  let F := univ.image (flip r)
  have hfull : directions (oddBank S) r = univ := by
    ext i
    simp only [mem_directions, mem_univ, iff_true]
    exact hsub (mem_image_of_mem _ (mem_univ _))
  have hr : r ∈ oddBank (oddBank S) := by
    change r ∈ univ.filter (fun x => Odd (directions (oddBank S) x).card)
    simp only [mem_filter, mem_univ, true_and, hfull, card_univ, Fintype.card_fin]
    decide
  rw [oddBank_involutive (by decide : Odd 5)] at hr
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hr
  have h := directions_oddBank_card_at_star_leaf c I hi
  rw [hI] at h
  rw [hfull, card_univ, Fintype.card_fin] at h
  omega

open Classical in
/-- In the disjoint-pair shape the top fibre sees two equal pairs of
transverse banks. Its own odd completion forbids either a full top bank
or a full paired bank touching a three-leaf top bank. -/
private theorem no_disjoint_pure_pair
    (c : Q 5) (I : Finset (Fin 5)) (X : Finset (Q 5))
    (hProfile : I.card = 5 ∨ I.card = 3 ∧ ∃ r : Q 5, X = univ.image (flip r))
    (hTopOpp : ∀ x ∈ oddBank (I.image (flip c)),
      (directions (I.image (flip c)) x).card ≤ 3)
    (hPairedOpp : ∀ x ∈ oddBank X ∆ I.image (flip c), (directions X x).card ≤ 3)
    (hTopChosen : ∀ x ∈ I.image (flip c),
      (directions (oddBank (I.image (flip c))) x).card +
      (if x ∈ oddBank X ∆ I.image (flip c) then 2 else 0) ≤ 3) :
    False := by
  have hFull (r : Q 5) : directions (univ.image (flip r)) r = univ := by
    ext i
    simp only [mem_directions, mem_univ, iff_true]
    exact mem_image_of_mem _ (mem_univ _)
  rcases hProfile with h5 | ⟨h3, r, rfl⟩
  · have hI : I = univ := eq_of_subset_of_card_le (subset_univ _) (by simp [h5])
    subst I
    have hc : c ∈ oddBank (univ.image (flip c)) := by
      rw [oddBank_full_star c (by decide : Odd 5)]
      exact mem_singleton_self _
    have h := hTopOpp c hc
    rw [hFull c, card_univ, Fintype.card_fin] at h
    omega
  · let Z := I.image (flip c)
    have hZsize : Z.card = 3 := by
      rw [card_image_of_injective _ (flip_injective c), h3]
    have hZ : r ∈ Z := by
      by_contra hn
      have hmem : r ∈ oddBank (univ.image (flip r)) ∆ Z := by
        rw [oddBank_full_star r (by decide : Odd 5)]
        exact mem_symmDiff.mpr (Or.inl ⟨mem_singleton_self _, hn⟩)
      have h := hPairedOpp r hmem
      rw [hFull r, card_univ, Fintype.card_fin] at h
      omega
    have h3' : 1 < Z.card := by omega
    obtain ⟨x, hx, hxr⟩ := exists_mem_ne h3' r
    have hmem : x ∈ oddBank (univ.image (flip r)) ∆ Z := by
      rw [oddBank_full_star r (by decide : Odd 5)]
      exact mem_symmDiff.mpr (Or.inr ⟨hx, by simpa using hxr⟩)
    have h := hTopChosen x hx
    rw [if_pos hmem] at h
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    have hLeaf := directions_oddBank_card_at_star_leaf c I hi
    rw [h3] at hLeaf
    omega

open Classical in
private theorem three_leaf_split_at_a_leaf
    (c : Q 5) (I : Finset (Fin 5)) (hI : I.card = 3)
    {i : Fin 5} (hi : i ∈ I) (j : Fin 5) :
    let E := I.image (flip c)
    let r := flip c i
    let v := flip r j
    (directions (E.erase r) v).card + (if v ∈ oddBank E then 1 else 0) =
      if j = i then 3 else 1 := by
  intro E r v
  have hr : r ∈ E := mem_image_of_mem _ hi
  have hv : flip v j = r := BalancedCriticalSpectrum.flip_flip r j
  have hj : j ∈ directions E v := (mem_directions _ _ _).mpr (hv.symm ▸ hr)
  have hErase : directions (E.erase r) v = (directions E v).erase j := by
    ext k
    simp only [mem_directions, mem_erase]
    exact and_congr_left fun _ => not_congr
      ⟨fun he => flip_injective v (he.trans hv.symm), fun he => he.symm ▸ hv⟩
  have hCount := card_erase_add_one hj
  rw [← hErase] at hCount
  by_cases hij : j = i
  · subst j
    have hvc : v = c := BalancedCriticalSpectrum.flip_flip c i
    have hdir : directions E v = I := by
      rw [hvc]
      ext k
      rw [mem_directions]
      exact ⟨fun h => by
        obtain ⟨l, hl, he⟩ := mem_image.mp h
        exact flip_injective c he ▸ hl, mem_image_of_mem _⟩
    have hmem : v ∈ oddBank E := by
      change v ∈ univ.filter (fun u => Odd (directions E u).card)
      simp only [mem_filter, mem_univ, true_and, hdir, hI]
      decide
    rw [hdir, hI] at hCount
    simp [hmem]
    omega
  · have hdir : directions E v = if j ∈ I then {i,j} else {j} := by
      ext k
      rw [mem_directions, flip_flip_flip_image_iff c I (Ne.symm hij) hi k]
      by_cases hjI : j ∈ I
      · simp [hjI, or_comm]
      · simp [hjI]
    by_cases hjI : j ∈ I
    · have hdirc : (directions E v).card = 2 := by rw [hdir, if_pos hjI, card_pair (Ne.symm hij)]
      have hmem : v ∉ oddBank E := by
        change v ∉ univ.filter (fun u => Odd (directions E u).card)
        simp only [mem_filter, mem_univ, true_and, hdirc]
        decide
      rw [hdirc] at hCount
      simp [hmem, hij]
      omega
    · have hdirc : (directions E v).card = 1 := by rw [hdir, if_neg hjI, card_singleton]
      have hmem : v ∈ oddBank E := by
        change v ∈ univ.filter (fun u => Odd (directions E u).card)
        simp only [mem_filter, mem_univ, true_and, hdirc]
        decide
      rw [hdirc] at hCount
      have hd : (directions (E.erase r) v).card = 0 := by omega
      rw [hd, if_pos hmem, if_neg hij]

open Classical in
private theorem cubic_full_star_forces_four
    (c : Q 5) (I : Finset (Fin 5)) (hI : I.card = 3)
    {i : Fin 5} (hi : i ∈ I) (A' : Finset (Q 5))
    (h : ∀ v ∈ univ.image (flip (flip c i)),
      (directions ((I.image (flip c)).erase (flip c i)) v).card +
        (if v ∈ oddBank (I.image (flip c)) then 1 else 0) +
        (if v ∈ A' then 2 else 0) = 3) :
    A' ∩ univ.image (flip (flip c i)) = (univ.image (flip (flip c i))).erase c := by
  ext v
  by_cases hF : v ∈ univ.image (flip (flip c i))
  · obtain ⟨j, _, rfl⟩ := mem_image.mp hF
    have he := h _ (mem_image_of_mem _ (mem_univ j))
    rw [three_leaf_split_at_a_leaf c I hI hi j] at he
    have hz : flip (flip c i) j = c ↔ j = i := by
      calc
        flip (flip c i) j = c ↔ flip (flip c i) j = flip (flip c i) i := by simp
        _ ↔ j = i := (flip_injective (flip c i)).eq_iff
    have hHere : flip (flip c i) j ∈ univ.image (flip (flip c i)) :=
      mem_image_of_mem _ (mem_univ j)
    simp only [mem_inter, mem_erase, hHere, and_true, ne_eq, hz]
    by_cases hA : flip (flip c i) j ∈ A' <;>
      simp only [hA, if_true, if_false] at he ⊢ <;>
      by_cases hji : j = i <;> simp_all
  · simp [hF]

open Classical in
/-- The two equal-size paired rows at 13 and 23 both have a prescribed
four-point intersection with the same full star. The opposite-side budget
then makes their entire banks equal, forcing a larger 123 bank. -/
private theorem equality_of_top_paired_banks_impossible
    (A B G F A' B' G' L K : Finset (Q 5))
    (hA : A' = oddBank A ∆ G ∆ F) (hB : B' = oddBank B ∆ G ∆ F)
    (hG : G' = oddBank G ∆ A ∆ B) (hGsize : (oddBank G).card = 4)
    (hAcard : A' ∩ F = K) (hBcard : B' ∩ F = K) (hK : K.card = 4)
    (hL : L.Nonempty) (hG' : 2 ≤ G'.card)
    (hSum : 33 = 7 + 4 + 2 * (A'.card + B'.card + G'.card + L.card)) :
    False := by
  have hKA : K ⊆ A' := hAcard ▸ inter_subset_left
  have hKB : K ⊆ B' := hBcard ▸ inter_subset_left
  have hAlo := card_le_card hKA
  have hBlo := card_le_card hKB
  have hLpos := card_pos.mpr hL
  have hAeq : A' = K := (eq_of_subset_of_card_le hKA (by omega)).symm
  have hBeq : B' = K := (eq_of_subset_of_card_le hKB (by omega)).symm
  have hEq : oddBank A ∆ G ∆ F = oddBank B ∆ G ∆ F :=
    hA.symm.trans (hAeq.trans (hBeq.symm.trans hB))
  have hAeqB : A = B := by
    have hCancel := congrArg (fun S => S ∆ F ∆ G) hEq
    simp only [symmDiff_symmDiff_cancel_right] at hCancel
    exact (oddBank_involutive (by decide : Odd 5)).injective hCancel
  rw [hAeqB, symmDiff_symmDiff_cancel_right] at hG
  have hGcard : G'.card = 4 := by rwa [hG]
  omega


end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.CubeStarParity
