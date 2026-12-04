/- GID: D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFour
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFour
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Attained Johnson–Ravi Problem 7.1 maxima at residue distance twenty-four. -/

import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFourPartition

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues

open Finset Module TwentyFourToTwentySeven TwentyFourToTwentySeven.FiberOccupancy
open Endpoint QuotientLoss WeightedBasis WrappedFibers
open scoped BigOperators symmDiff Classical

attribute [local instance] CappedAxes.submoduleFintype

/-- Partition lower bounds for the cap-23 profile in the ordinary branch. -/
private def ordinaryPartitionCost (total : ℕ) : ℕ :=
  (#[0, 4, 7, 9, 12, 14, 15, 17, 18, 18, 21, 23, 24, 26, 27, 27, 28, 28, 27, 29, 30, 30, 31, 31, 34, 36, 35, 36, 38, 38, 39, 39, 38, 39, 39, 38, 36, 38, 39, 39, 40, 44, 47, 49, 52, 54, 55, 57, 57, 58, 61, 63, 64, 64, 63, 65, 66, 66, 67] : Array ℕ).getD total 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem ordinary_partition_step (j : Fin 41) (w : Fin 59) :
    j.val + w.val ≤ 58 →
      ordinaryPartitionCost (j.val + w.val) ≤ (capCost 23) j.val + ordinaryPartitionCost w.val := by
  revert j w
  decide +kernel

private theorem ordinary_partition_le_sum {ι : Type*} (S : Finset ι) (z : ι → ℕ)
    (hz : ∀ w ∈ S, z w ≤ 40) (ht : (∑ w ∈ S, z w) ≤ 58) :
    ordinaryPartitionCost (∑ w ∈ S, z w) ≤ ∑ w ∈ S, (capCost 23) (z w) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    decide
  | @insert w S hw ih =>
    rw [sum_insert hw] at ht
    simp only [sum_insert hw]
    have hj := hz w (mem_insert_self _ _)
    have h := ordinary_partition_step ⟨z w, by omega⟩ ⟨∑ v ∈ S, z v, by omega⟩ ht
    refine le_trans ?_ (Nat.add_le_add_left
      (ih (fun v hv => hz v (mem_insert_of_mem hv)) (by omega)) _)
    exact h

private theorem ordinary_partition_edits {n : ℕ} {H : Submodule F (Ambient n)}
    (E : Finset (Ambient n)) (hE : E.card ≤ 58)
    (hcap : ∀ w, (productFiber (coordinates H).toAddEquiv E w).card ≤ 40) :
    ordinaryPartitionCost E.card ≤
      ∑ w, (capCost 23) (productFiber (coordinates H).toAddEquiv E w).card := by
  let e := (coordinates H).toAddEquiv
  have hcard := card_eq_sum_productFibers e E
  rw [hcard]
  exact ordinary_partition_le_sum univ _ (fun w _ => hcap w) (hcard ▸ hE)

private theorem ordinary24_overlap {y l : ℕ} (he : y + 24 + y ≤ 92)
    (hcost : ordinaryPartitionCost (y + 24) + ordinaryPartitionCost y ≤ 92) (hl : 28 ≤ l) :
    editOverlapCap l (y + 24) + editOverlapCap l y ≤ 576 + l * (2 * y) ∧
      (0 < y → editOverlapCap l (y + 24) + editOverlapCap l y + 6 ≤ 576 + l * (2 * y)) := by
  have hy : y ≤ 24 := by
    have hc : ∀ j : Fin 35,
        ordinaryPartitionCost (j.val + 24) + ordinaryPartitionCost j.val ≤ 92 →
        j.val ≤ 24 := by decide +kernel
    exact hc ⟨y, by omega⟩ hcost
  by_cases hx : y + 27 ≤ l
  · have hpair :
        editOverlapCap l (y + 24) + editOverlapCap l y ≤ 576 + (y + 24) * (2 * y) := by
      calc
        _ ≤ (y + 24) ^ 2 + y ^ 2 := Nat.add_le_add (min_le_left _ _) (min_le_left _ _)
        _ = _ := by ring
    have hmul := Nat.mul_le_mul_right (2 * y) hx
    rw [Nat.add_mul] at hmul
    rw [Nat.add_mul] at hpair
    exact ⟨by omega, fun hy0 => by omega⟩
  · have hc : ∀ (j : Fin 25) (k : Fin 24),
        let l := 28 + k.val
        editOverlapCap l (j.val + 24) + editOverlapCap l j.val ≤ 576 + l * (2 * j.val) ∧
          (0 < j.val → editOverlapCap l (j.val + 24) + editOverlapCap l j.val + 6 ≤
            576 + l * (2 * j.val)) := by decide +kernel
    have hc' := hc ⟨y, by omega⟩ ⟨l - 28, by omega⟩
    dsimp only at hc'
    rw [show 28 + (l - 28) = l by omega] at hc'
    exact hc'

private theorem ordinary24_loss {n : ℕ} {H : Submodule F (Ambient n)}
    (L X Y : Finset (Ambient n)) (hn : 4 ≤ n) (hlarge : 28 ≤ L.card)
    (hord : X.card = Y.card + 24)
    (hedit : X.card + Y.card ≤ 92)
    (hcap : ∀ w, (productFiber (coordinates H).toAddEquiv X w).card ≤ 40 ∧
      (productFiber (coordinates H).toAddEquiv Y w).card ≤ 40)
    (hcost : (∑ w, (capCost 23) (productFiber (coordinates H).toAddEquiv X w).card) +
      (∑ w, (capCost 23) (productFiber (coordinates H).toAddEquiv Y w).card) ≤ 92) :
    let loss := (∑ a ∈ L, (X.card - shiftCount X a)) + (∑ a ∈ L, (Y.card - shiftCount Y a))
    24 * (L.card - 24) ≤ loss ∧ (0 < Y.card → 24 * (L.card - 24) + 6 ≤ loss) := by
  have hpow : 81 ≤ 3 ^ n := Nat.pow_le_pow_right (by decide : 0 < 3) hn
  have hX := edit_overlap_le L X hn (by omega) (by omega)
  have hY := edit_overlap_le L Y hn (by omega) (by omega)
  have hx := ordinary_partition_edits (H := H) X (by omega) (fun w => (hcap w).1)
  have hy := ordinary_partition_edits (H := H) Y (by omega) (fun w => (hcap w).2)
  have hcost' := (Nat.add_le_add hx hy).trans hcost
  rw [hord] at hcost' hX
  have hc := ordinary24_overlap (by omega : Y.card + 24 + Y.card ≤ _) hcost' hlarge
  have hsumX := Twenty.sum_losses_eq L X
  have hsumY := Twenty.sum_losses_eq L Y
  rw [shiftTripleCount_eq_sum_shiftCount] at hsumX hsumY
  let q := 24
  have hsum : L.card * X.card + L.card * Y.card = L.card * q + L.card * (2 * Y.card) := by
    rw [← Nat.mul_add, show X.card + Y.card = q + 2 * Y.card by omega, Nat.mul_add]
  have hqsum : q * (L.card - q) + q ^ 2 = L.card * q := by
    rw [pow_two, ← Nat.mul_add, Nat.sub_add_cancel (show q ≤ L.card by omega), Nat.mul_comm]
  dsimp only [q] at hsum hqsum
  refine ⟨by have := hc.1; omega, fun hy0 => ?_⟩
  have := hc.2 hy0
  omega

private theorem mixed24_certificate {m u v : ℕ} (hm : m ≤ 40) (hu : u ≤ 40) (hv : v ≤ 40)
    (hmin : 58 ≤ m + min u v) (hsum : m + u + v ≤ 92) :
    94 ≤ (capCost 23) m + (capCost 23) u + (capCost 23) v := by
  have h : ∀ (i : Fin 17) (j k : Fin 23),
      58 ≤ (24 + i.val) + min (18 + j.val) (18 + k.val) →
      (24 + i.val) + (18 + j.val) + (18 + k.val) ≤ 92 →
      94 ≤ (capCost 23) (24 + i.val) + (capCost 23) (18 + j.val) + (capCost 23) (18 + k.val) := by
    decide +kernel
  have h' := h ⟨m - 24, by omega⟩ ⟨u - 18, by omega⟩ ⟨v - 18, by omega⟩
  dsimp only at h'
  rw [show 24 + (m - 24) = m by omega, show 18 + (u - 18) = u by omega,
    show 18 + (v - 18) = v by omega] at h'
  exact h' hmin hsum

private theorem mixed_occupancy_24 {x y z : ℕ}
    (hx : x ≤ 81) (hy : y ≤ 81) (hz : z ≤ 81)
    (hxy : x - y < 24) (hyx : y - x < 24)
    (hxz : x - z < 24) (hyz : y - z < 24)
    (hzx : z - x < 24) (hzy : z - y < 24)
    (hsize : min x (81 - x) + min y (81 - y) + min z (81 - z) ≤ 92)
    (hcost : (capCost 23) (min x (81 - x)) + (capCost 23) (min y (81 - y)) +
      (capCost 23) (min z (81 - z)) ≤ 92) :
    (81 < 2 * x ↔ 81 < 2 * y) := by
  by_cases hxf : 81 < 2 * x <;> by_cases hyf : 81 < 2 * y
  · simp [hxf, hyf]
  · exfalso
    by_cases hzf : 81 < 2 * z
    · rw [min_eq_right (show 81 - x ≤ x by omega), min_eq_left (show y ≤ 81 - y by omega),
        min_eq_right (show 81 - z ≤ z by omega)] at hsize hcost
      have := mixed24_certificate (m := y) (u := 81 - x) (v := 81 - z)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      omega
    · rw [min_eq_right (show 81 - x ≤ x by omega), min_eq_left (show y ≤ 81 - y by omega),
        min_eq_left (show z ≤ 81 - z by omega)] at hsize hcost
      have := mixed24_certificate (m := 81 - x) (u := y) (v := z)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      omega
  · exfalso
    by_cases hzf : 81 < 2 * z
    · rw [min_eq_left (show x ≤ 81 - x by omega), min_eq_right (show 81 - y ≤ y by omega),
        min_eq_right (show 81 - z ≤ z by omega)] at hsize hcost
      have := mixed24_certificate (m := x) (u := 81 - y) (v := 81 - z)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      omega
    · rw [min_eq_left (show x ≤ 81 - x by omega), min_eq_right (show 81 - y ≤ y by omega),
        min_eq_left (show z ≤ 81 - z by omega)] at hsize hcost
      have := mixed24_certificate (m := 81 - y) (u := x) (v := z)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      omega
  · simp [hxf, hyf]

private theorem low24_stabilizes_majority {n : ℕ} (B : Finset (Ambient n))
    (f : Fin 4 → Ambient n) (a : Ambient n)
    (hH : Nat.card (Submodule.span F (Set.range f)) = 81)
    (herr : (B ∆ majorityRound (Submodule.span F (Set.range f)) B).card ≤ 92)
    (hcost : let e := (coordinates (Submodule.span F (Set.range f))).toAddEquiv
      (∑ w, (capCost 23) (min (productFiber e B w).card (81 - (productFiber e B w).card))) ≤ 92)
    (hlow : B.card - shiftCount B a < 24) :
    ∀ x, a + x ∈ majorityRound (Submodule.span F (Set.range f)) B ↔
      x ∈ majorityRound (Submodule.span F (Set.range f)) B := by
  let H := Submodule.span F (Set.range f)
  let e := (coordinates H).toAddEquiv
  let d := (e a).2
  let m := fun w => (productFiber e B w).card
  change (∑ w, (capCost 23) (min (m w) (81 - m w))) ≤ 92 at hcost
  have hcard : Fintype.card H = 81 := by rw [← Nat.card_eq_fintype_card]; exact hH
  intro x
  rw [mem_majorityRound_iff_fiber B f, mem_majorityRound_iff_fiber B f]
  change (Fintype.card H < 2 * m ((e (a + x)).2) ↔ Fintype.card H < 2 * m (e x).2)
  rw [hcard, map_add, Prod.snd_add]
  let w := (e x).2
  change (81 < 2 * m (d + w) ↔ 81 < 2 * m w)
  by_cases hd : d = 0
  · simp [hd]
  have hcap (v) : m v ≤ 81 := (card_le_univ _).trans_eq hcard
  have hplus (v) : m v - m (d + v) < 24 := (card_fiber_drop B a v).trans_lt hlow
  have hminus (v) : m v - m (-d + v) < 24 := (card_fiber_drop_neg B a v).trans_lt hlow
  have hp (v) : d + (d + v) = -d + v := by rw [← add_assoc, add_eq_neg]
  have hm (v) : -d + (-d + v) = d + v := by
    rw [← add_assoc, show -d + -d = -(d + d) by abel, add_eq_neg, neg_neg]
  have hsum : (∑ v, min (m v) (81 - m v)) ≤ 92 := by
    rw [majority_error_eq_sum_minority B f] at herr
    change (∑ v, min (m v) (productFiber e B v)ᶜ.card) ≤ 92 at herr
    simpa only [card_compl, hcard] using herr
  exact (mixed_occupancy_24 (hcap w) (hcap (d + w)) (hcap (-d + w))
    (hplus w) (by simpa using hminus (d + w)) (hminus w)
    (by simpa only [hp] using hplus (d + w))
    (by simpa using hplus (-d + w))
    (by simpa only [hm] using hminus (-d + w))
    ((sum_three_le (fun v => min (m v) (81 - m v)) d w hd).trans hsum)
    ((sum_three_le (fun v => (capCost 23) (min (m v) (81 - m v))) d w hd).trans hcost)).symm

private theorem wrapped24_horizontal_loss {n : ℕ} {H : Submodule F (Ambient n)}
    (L X : Finset (Ambient n)) (hH : Nat.card H = 81)
    (hL : ∀ a ∈ L, a ∈ H) (hlarge : 28 ≤ L.card)
    (hxlo : 57 ≤ X.card) (hxhi : X.card ≤ 74)
    (hcap : ∀ w, (productFiber (coordinates H).toAddEquiv X w).card ≤ 40) :
    24 * (L.card - 24) + 5 ≤ ∑ a ∈ L, (X.card - shiftCount X a) := by
  let e := (coordinates H).toAddEquiv
  let z := fun w => (productFiber e X w).card
  let m := ∑ w, min (z w) 27
  let d := TwentyFourToTwentySeven.deficit 27 (X.card : ZMod 27)
  have h := horizontal_deficit_le L X hH hL hlarge hcap
  change d + (L.card - 27) * m ≤ _ at h
  have habsorb : X.card ≤ 2 * m := by
    dsimp only [m]
    rw [card_eq_sum_productFibers e X, mul_sum]
    exact sum_le_sum fun w _ => by have hh : z w ≤ 40 := hcap w; change z w ≤ _; omega
  have hc : ∀ j : Fin 18,
      101 ≤ TwentyFourToTwentySeven.deficit 27 ((57 + j.val : ℕ) : ZMod 27) +
        (57 + j.val + 1) / 2 := by decide +kernel
  have hbase := hc ⟨X.card - 57, by omega⟩
  dsimp only at hbase
  rw [show 57 + (X.card - 57) = X.card by omega] at hbase
  change 101 ≤ d + (X.card + 1) / 2 at hbase
  have hscale := Nat.mul_le_mul_left (L.card - 28) (show 24 ≤ m by omega)
  rw [show L.card - 24 = 4 + (L.card - 28) by omega, Nat.mul_add, Nat.mul_comm 24 (L.card - 28)]
  rw [show L.card - 27 = 1 + (L.card - 28) by omega, Nat.add_mul, one_mul] at h
  omega

section Transverse

variable {n : ℕ} (H : Submodule (ZMod 3) (Ambient n))
local notation "W" => Exists.choose (Submodule.exists_isCompl H)
local notation "e" => LinearEquiv.toAddEquiv (coordinates H)

/-- The three largest occupancies bound the loss of every transverse shift. -/
protected theorem exists_wrapped_top_three (X : Finset (Ambient n)) (a : Ambient n)
    (ha : a ∉ H)
    (hcap : ∀ w : ↥W, (productFiber e X w).card ≤ 40) :
    let z := fun w => (productFiber e X w).card
    ∃ i j k,
      i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      (z k ≤ z j ∧ z j ≤ z i ∧ z i ≤ 40) ∧
      (∀ w, w ∉ ({i, j, k} : Finset _) → z w ≤ z k) ∧ ∀ b : Ambient n, b ∉ H → z i - z k ≤ X.card - shiftCount X b := by
  classical
  intro z
  let d : ↥W := ((e) a).2
  have hd : d ≠ 0 := fun h =>
    ha ((Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero H W
      (Submodule.exists_isCompl H).choose_spec).mp h)
  obtain ⟨i, _, hi⟩ := exists_max_image univ z univ_nonempty
  have hp : d + i ≠ i := by simpa using hd
  have hm : -d + i ≠ i := by simpa using hd
  have hpm : d + i ≠ -d + i := by
    intro he
    have hde := add_right_cancel he
    have hthree : (3 : ℕ) • d = 0 := by
      rw [← Nat.cast_smul_eq_nsmul (ZMod 3), show ((3 : ℕ) : ZMod 3) = 0 by decide, zero_smul]
    rw [three_nsmul] at hthree
    have htwo : d + d = 0 := by nth_rw 1 [hde]; exact neg_add_cancel d
    apply hd
    simpa [← add_assoc, htwo] using hthree
  let J := (univ : Finset ↥W).erase i
  have hpJ : d + i ∈ J := mem_erase.mpr ⟨hp, mem_univ _⟩
  have hmJ : -d + i ∈ J := mem_erase.mpr ⟨hm, mem_univ _⟩
  obtain ⟨j, hj, hjMax⟩ := exists_max_image J z ⟨_, hpJ⟩
  let K := J.erase j
  have hK : d + i ∈ K ∨ -d + i ∈ K := by
    by_cases h : d + i = j
    · exact Or.inr (mem_erase.mpr ⟨fun he => hpm (h.trans he.symm), hmJ⟩)
    · exact Or.inl (mem_erase.mpr ⟨h, hpJ⟩)
  have hne : K.Nonempty := hK.elim (fun h => ⟨_, h⟩) (fun h => ⟨_, h⟩)
  obtain ⟨k, hk, hkMax⟩ := exists_max_image K z hne
  have hki := (mem_erase.mp (mem_of_mem_erase hk)).1
  have hji := (mem_erase.mp hj).1
  have hkj := (mem_erase.mp hk).1
  refine ⟨i, j, k, hji.symm, hki.symm, hkj.symm,
    ⟨hjMax _ (mem_of_mem_erase hk), hi _ (mem_univ _), hcap i⟩, ?_, ?_⟩
  · intro w hw
    simp only [mem_insert, mem_singleton, not_or] at hw
    exact hkMax _ (mem_erase.mpr ⟨hw.2.1, mem_erase.mpr ⟨hw.1, mem_univ _⟩⟩)
  · intro b hb
    let d' : ↥W := ((e) b).2
    have hd' : d' ≠ 0 := fun h =>
      hb ((Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero H W
        (Submodule.exists_isCompl H).choose_spec).mp h)
    have hp' : d' + i ≠ i := by simpa using hd'
    have hm' : -d' + i ≠ i := by simpa using hd'
    have hpm' : d' + i ≠ -d' + i := by
      intro he
      have hde := add_right_cancel he
      have hthree : (3 : ℕ) • d' = 0 := by
        rw [← Nat.cast_smul_eq_nsmul (ZMod 3), show ((3 : ℕ) : ZMod 3) = 0 by decide, zero_smul]
      rw [three_nsmul] at hthree
      have htwo : d' + d' = 0 := by nth_rw 1 [hde]; exact neg_add_cancel d'
      apply hd'
      simpa [← add_assoc, htwo] using hthree
    have hpJ' : d' + i ∈ J := mem_erase.mpr ⟨hp', mem_univ _⟩
    have hmJ' : -d' + i ∈ J := mem_erase.mpr ⟨hm', mem_univ _⟩
    have hK' : d' + i ∈ K ∨ -d' + i ∈ K := by
      by_cases h : d' + i = j
      · exact Or.inr (mem_erase.mpr ⟨fun he => hpm' (h.trans he.symm), hmJ'⟩)
      · exact Or.inl (mem_erase.mpr ⟨h, hpJ'⟩)
    have hdrop := QuotientLoss.card_fiber_drop (H := H) X b i
    have hdropNeg : z i - z (-d' + i) ≤ X.card - shiftCount X b := by
      simpa only [z, d', map_neg, Prod.snd_neg, shiftCount_neg] using QuotientLoss.card_fiber_drop (H := H) X (-b) i
    change z i - z (d' + i) ≤ _ at hdrop
    rcases hK' with hpK | hmK
    · have := hkMax _ hpK
      omega
    · have := hkMax _ hmK
      omega

/-- Outside shifts use only ordered pairs in different horizontal fibers. -/
protected theorem transverse_all_pair_overlap (L E : Finset (Ambient n)) :
    (by classical exact shiftTripleCount (L.filter fun a => a ∉ H) E) ≤
      E.card ^ 2 - ∑ w : ↥W, (productFiber e E w).card ^ 2 := by
  classical
  let A : Finset (Ambient n) := univ.filter fun a => a ∈ H
  let B : Finset (Ambient n) := L.filter fun a => a ∉ H
  have hB : B ⊆ univ \ A := by
    intro a ha
    simpa [A] using (mem_filter.mp ha).2
  have hA : horizontalShifts H (univ : Finset (Ambient n)) = univ := by
    ext a
    simp [horizontalShifts]
  have hscore := horizontal_score_eq_sum H (univ : Finset (Ambient n)) E
  rw [hA] at hscore
  simp only [shiftTripleCount_univ] at hscore
  have htotal := sum_sdiff (f := shiftCount E) (subset_univ A)
  simp only [← shiftTripleCount_eq_sum_shiftCount, shiftTripleCount_univ] at htotal
  have hmono : shiftTripleCount B E ≤ shiftTripleCount (univ \ A) E := by
    simp only [shiftTripleCount_eq_sum_shiftCount]
    exact sum_le_sum_of_subset hB
  change shiftTripleCount A E = _ at hscore
  change shiftTripleCount B E ≤ _
  omega

end Transverse

/-- The remaining wrapped transverse inequality on live majority edits. -/
private def WrappedTransverse24 : Prop :=
  ∀ {n : ℕ} (L B X Y : Finset (Ambient n)) (f : Fin 4 → Ambient n) (iMax : Fin 4),
    let loss := fun a => B.card - shiftCount B a
    let c := loss (f iMax)
    let H := Submodule.span F (Set.range f)
    let C := majorityRound H B
    let e := (coordinates H).toAddEquiv
    (∀ i, f i ∈ L) →
    LinearIndependent F f →
    (∀ g : Fin 4 → Ambient n, (∀ i, g i ∈ L) → LinearIndependent F g →
      (∑ i, loss (f i)) ≤ ∑ i, loss (g i)) →
    (∀ i, loss (f i) ≤ c) →
    (∀ a ∈ L, loss a ≤ 23) →
    (∀ a ∈ L, ∀ b, a + b ∈ C ↔ b ∈ C) →
    ((X = B \ C ∧ Y = C \ B) ∨ (X = C \ B ∧ Y = B \ C)) →
    28 ≤ L.card →
    (∃ a ∈ L, a ∉ H) →
    X.card = 57 + Y.card →
    X.card + Y.card ≤ 4 * c →
    (∀ w, (productFiber e X w).card ≤ 40 ∧ (productFiber e Y w).card ≤ 40) →
    ((∑ w, capCost c (productFiber e X w).card) +
      (∑ w, capCost c (productFiber e Y w).card) ≤ ∑ i, loss (f i)) →
    24 * (L.card - 24) ≤
      (∑ a ∈ L, (X.card - shiftCount X a)) + (∑ a ∈ L, (Y.card - shiftCount Y a))

set_option maxHeartbeats 2000000 in
/-- Reduce the many-low-shifts bound to the wrapped transverse inequality. -/
private theorem loss_of_many_low_twenty_four_of_transverse {n : ℕ} (A B : Finset (Ambient n))
    (htrans : WrappedTransverse24)
    (hn : 4 ≤ n) (hq : min (B.card % 81) (81 - B.card % 81) = 24)
    (hlarge : 27 < (A.filter fun a => B.card - shiftCount B a < 24).card) :
    let loss := fun a => B.card - shiftCount B a
    24 * (A.card - 24) ≤ ∑ a ∈ A, loss a := by
  let loss := fun a => B.card - shiftCount B a
  let L := A.filter fun a => loss a < 24
  change 27 < L.card at hlarge
  obtain ⟨f, iMax, hfL, hf, hmin, hmax, _⟩ :=
    exists_min_weight_independent_with_max (K := F) (by decide) L loss
      (exists_four_linearlyIndependent_of_card_gt_27 L hlarge)
  have hL (a : Ambient n) (ha : a ∈ L) : loss a ≤ 23 := by
    have h := (mem_filter.mp ha).2
    omega
  let c := loss (f iMax)
  have hc : c ≤ 23 := hL _ (hfL iMax)
  have hbudget : (∑ i, loss (f i)) ≤ 4 * c := by
    calc
      _ ≤ ∑ _ : Fin 4, c := sum_le_sum fun i _ => hmax i
      _ = _ := by simp
  let H := Submodule.span F (Set.range f)
  let C := majorityRound H B
  let e := (coordinates H).toAddEquiv
  let X := B \ C
  let Y := C \ B
  let cost (p : ℕ → ℕ) (U : Finset (Ambient n)) := ∑ w, p (productFiber e U w).card
  obtain ⟨hH, hC, herror⟩ := rankFour_majority_rounding_le_basis_loss B f hf
  change Nat.card H = 81 at hH
  change 81 ∣ C.card at hC
  change (B ∆ C).card ≤ ∑ i, loss (f i) at herror
  have herr := herror.trans hbudget
  have hedit : X.card + Y.card ≤ 4 * c := by
    rwa [Finset.symmDiff_def, card_union_of_disjoint disjoint_sdiff_sdiff] at herr
  have hprofile := capped_edit_fiber_profile B f hf
  have hcaps (w) : (productFiber e X w).card ≤ 40 ∧ (productFiber e Y w).card ≤ 40 := by
    have h := (hprofile.2.1 w).2.1
    change (productFiber e X w).card + (productFiber e Y w).card ≤ 40 at h
    omega
  have hcost : cost (capCost 23) X + cost (capCost 23) Y ≤ 92 :=
    (cap_edit_budget B f hf 23 (fun i => hL _ (hfL i))).trans (hbudget.trans (by omega))
  have hcard : Fintype.card H = 81 := by rw [← Nat.card_eq_fintype_card]; exact hH
  have hminor :
      (∑ w, (capCost 23) (min (productFiber e B w).card (81 - (productFiber e B w).card))) ≤ 92 := by
    refine le_trans ?_ hcost
    dsimp only [cost]
    rw [← sum_add_distrib]
    apply le_of_eq
    apply sum_congr rfl
    intro w _
    have h := (hprofile.2.1 w).1
    change ((productFiber e X w).card = _ ∧ (productFiber e Y w).card = 0) ∨
      ((productFiber e X w).card = 0 ∧ (productFiber e Y w).card = _) at h
    rw [card_compl, hcard] at h
    rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
      rw [hx, hy, show (capCost 23) 0 = 0 by decide] <;> simp only [add_zero, zero_add] <;> rfl
  have hround (a : Ambient n) (ha : a ∈ L) : ∀ b, a + b ∈ C ↔ b ∈ C :=
    low24_stabilizes_majority B f a hH (herr.trans (by omega)) hminor (Nat.lt_succ_of_le (hL a ha))
  have hsplit (a : Ambient n) (ha : a ∈ L) :
      loss a = (X.card - shiftCount X a) + (Y.card - shiftCount Y a) :=
    Rounding.loss_eq_loss_sdiff_add_loss_sdiff B C a (hround a ha)
  let totalLoss (U : Finset (Ambient n)) := ∑ a ∈ L, (U.card - shiftCount U a)
  have hsumL : (∑ a ∈ L, loss a) = totalLoss X + totalLoss Y := by
    dsimp only [totalLoss]
    rw [← sum_add_distrib]
    exact sum_congr rfl hsplit
  have hbalance : B.card + Y.card = C.card + X.card := by
    have h₁ := card_sdiff_add_card_inter B C
    have h₂ := card_sdiff_add_card_inter C B
    rw [inter_comm C B] at h₂
    change X.card + _ = _ at h₁
    change Y.card + _ = _ at h₂
    omega
  obtain ⟨d, hd⟩ := hC
  have hrem := Nat.mod_add_div B.card 81
  have hbranch : max X.card Y.card = min X.card Y.card + 24 ∨
      max X.card Y.card = min X.card Y.card + 57 := by omega
  have hdom (U V : Finset (Ambient n))
      (hbranch : U.card = V.card + 24 ∨ U.card = V.card + 57)
      (hedits : (U = X ∧ V = Y) ∨ (U = Y ∧ V = X)) :
      24 * (L.card - 24) ≤ totalLoss U + totalLoss V := by
    have he : U.card + V.card ≤ 4 * c := by
      rcases hedits with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have hcap (w) : (productFiber e U w).card ≤ 40 ∧ (productFiber e V w).card ≤ 40 := by
      rcases hedits with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hcaps w
      · exact (hcaps w).symm
    have hcostUV : cost (capCost 23) U + cost (capCost 23) V ≤ 92 := by
      rcases hedits with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hcost
      · rw [add_comm]
        exact hcost
    rcases hbranch with ho | hw
    · exact (ordinary24_loss (H := H) L U V hn (by omega) ho
        (by omega) hcap hcostUV).1
    · have hw' : U.card = 57 + V.card := by omega
      by_cases hHorz : ∀ a ∈ L, a ∈ H
      · have h := wrapped24_horizontal_loss L U hH hHorz (by omega)
            (by omega) (by omega) (fun w => (hcap w).1)
        change _ ≤ totalLoss U at h
        omega
      · push Not at hHorz
        have hcostCap := cap_edit_budget B f hf c hmax
        have hcostCapUV : cost (capCost c) U + cost (capCost c) V ≤ ∑ i, loss (f i) := by
          rcases hedits with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          · exact hcostCap
          · rw [add_comm]
            exact hcostCap
        exact htrans L B U V f iMax hfL hf hmin hmax hL hround hedits
          (by omega) hHorz hw' he hcap hcostCapUV
  have hlow : 24 * (L.card - 24) ≤ ∑ a ∈ L, loss a := by
    rw [hsumL]
    rcases le_total Y.card X.card with hXY | hYX
    · rw [max_eq_left hXY, min_eq_right hXY] at hbranch
      exact hdom X Y hbranch (Or.inl ⟨rfl, rfl⟩)
    · rw [max_eq_right hYX, min_eq_left hYX] at hbranch
      rw [add_comm]
      exact hdom Y X hbranch (Or.inr ⟨rfl, rfl⟩)
  have hLA : L ⊆ A := filter_subset _ _
  have hge (a) (ha : a ∈ A \ L) : 24 ≤ loss a := by
    by_contra! h
    exact (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨(mem_sdiff.mp ha).1, h⟩)
  have hconst : (∑ _ ∈ A \ L, (24 : ℕ)) = 24 * (A.card - L.card) := by
    simp [card_sdiff_of_subset hLA, Nat.mul_comm]
  have hrest := sum_le_sum hge
  have hcards := card_le_card hLA
  have htotal : (∑ a ∈ A \ L, loss a) + (∑ a ∈ L, loss a) = ∑ a ∈ A, loss a :=
    sum_sdiff hLA
  change 24 * (A.card - 24) ≤ ∑ a ∈ A, loss a
  omega

private theorem upper_twenty_four_of_transverse {n : ℕ} (A B : Finset (Ambient n)) (htrans : WrappedTransverse24) (hA : 27 ≤ A.card)
    (hq : min (B.card % 81) (81 - B.card % 81) = 24) :
    shiftTripleCount A B ≤ A.card * B.card - 24 * (A.card - 24) := by
  rcases ambient_rank hA (card_le_ambient A) with hn | ⟨rfl, hs⟩
  · have ht := lt_ambient_of_residue hn (card_le_ambient B) (by omega)
    have he := endpoint27_add_loss_of_le_twentyseven (t := B.card) (q := 24) (by decide) hq.symm
    exact upper_of_many_low_of_card A B hA (by decide)
      (fun S hS => loss_at_least_on_27_of_endpoint B S hn ht hS he)
      (fun h => loss_of_many_low_twenty_four_of_transverse A B htrans hn hq h)
  · rw [rankThree_count (card_le_ambient B) A B hs rfl, hs, hq]

/-- The attained natural maximum at residue distance twenty-four. -/
private theorem greatest_ordered_triple_count_twenty_four_of_transverse {n s t : ℕ}
    (htrans : WrappedTransverse24)
    (hs : 27 ≤ s) (hs' : s ≤ 81) (hfeas : s ≤ 3 ^ n) (ht : t ≤ 3 ^ n)
    (hq : min (t % 81) (81 - t % 81) = 24) :
    IsGreatest
      {k : ℕ | ∃ A B : Finset (Fin n → ZMod 3), A.card = s ∧ B.card = t ∧
        ((A ×ˢ B ×ˢ B).filter fun p => p.1 + p.2.1 = p.2.2).card = k}
      (s * t - 24 * (s - 24)) := by
  constructor
  · rcases ambient_rank hs hfeas with hn | ⟨rfl, rfl⟩
    · have ht' := lt_ambient_of_residue hn ht (by omega)
      by_cases h : s = 27
      · subst s
        have he := endpoint27_add_loss_of_le_twentyseven (t := t) (q := 24) (by decide) hq.symm
        have hmax := result_24_to_27_all_residues hn (s := 27) (by decide) le_rfl ht'
        rw [← endpoint_eq_published _ _ (by decide)] at hmax
        have hf : TwentyFourToTwentySeven.endpoint 27 t = 27 * t - 24 * (27 - 24) := by omega
        exact hf ▸ hmax.1
      · exact attainment hn (by omega) hs' ht' (by decide) hq.symm
    · obtain ⟨B, _, hB⟩ := exists_subset_card_eq (s := (univ : Finset (Ambient 3))) (by
        simpa [ZMod.card] using ht)
      exact ⟨univ, B, by simp [ZMod.card], hB,
        hq ▸ rankThree_count ht univ B (by simp [ZMod.card]) hB⟩
  · rintro k ⟨A, B, rfl, rfl, rfl⟩
    exact upper_twenty_four_of_transverse A B htrans hs hq

/-- The attained signed Problem 7.1 expression at residue distance twenty-four. -/
private theorem problem_7_1_twenty_four_of_transverse {n s t : ℕ}
    (htrans : WrappedTransverse24)
    (hs : 27 ≤ s) (hs' : s ≤ 81) (hfeas : s ≤ 3 ^ n) (ht : t ≤ 3 ^ n)
    (hq : min (t % 81) (81 - t % 81) = 24) :
    let r := t % 81
    IsGreatest
      {k : ℤ | ∃ A B : Finset (Fin n → ZMod 3), A.card = s ∧ B.card = t ∧
        (((A ×ˢ B ×ˢ B).filter fun p => p.1 + p.2.1 = p.2.2).card : ℤ) = k}
      ((s : ℤ) * ((t : ℤ) - r) + (r : ℤ) ^ 2 -
        (81 - (s : ℤ)) * max 0 (max ((r : ℤ) - 27) (2 * (r : ℤ) - 81))) := by
  intro r
  have hmax := greatest_ordered_triple_count_twenty_four_of_transverse htrans hs hs' hfeas ht hq
  rw [publishedInteger_eq_cast_of_le_twentyseven_of_le (q := 24)
    (by omega) (rfl : t % 81 = r) hq.symm (by decide)]
  constructor
  · obtain ⟨A, B, hA, hB, hcount⟩ := hmax.1
    exact ⟨A, B, hA, hB, congrArg (fun k : ℕ => (k : ℤ)) hcount⟩
  · rintro k ⟨A, B, hA, hB, rfl⟩
    exact_mod_cast hmax.2 ⟨A, B, hA, hB, rfl⟩

/-- The positive sorted occupancy list retains the ordering of its original indices. -/
protected theorem exists_sorted_fiber_indices {W : Type*} [Fintype W] [DecidableEq W]
    (z : W → ℕ) (i j k : W) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hkj : z k ≤ z j) (hji : z j ≤ z i)
    (htail : ∀ w, w ∉ ({i, j, k} : Finset W) → z w ≤ z k) :
    ∃ indices : List W, indices.Nodup ∧ indices.toFinset = univ.filter (fun w => 0 < z w) ∧
      (indices.map z).Pairwise (fun x y => y ≤ x) ∧
      topSpread (indices.map z) = z i - z k := by
  let R := fun x y => decide (z y ≤ z x)
  let tail := (univ \ {i, j, k}).toList.mergeSort R
  have htailSorted : tail.Pairwise (fun x y => z y ≤ z x) := by
    have h := List.pairwise_mergeSort (le := R)
      (fun x y w => by simp [R]; omega)
      (fun x y => by simp [R]; omega)
      (univ \ {i, j, k} : Finset W).toList
    simpa [R, tail] using h
  have htailNodup : tail.Nodup :=
    (List.mergeSort_perm _ _).nodup_iff.mpr (nodup_toList _)
  have hmem (w : W) : w ∈ tail ↔ w ∉ ({i, j, k} : Finset W) := by
    simp [tail]
  have hsorted : (i :: j :: k :: tail).Pairwise (fun x y => z y ≤ z x) := by
    have hle (w : W) (hw : w ∈ tail) := htail w ((hmem w).mp hw)
    simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp]
    exact ⟨⟨hji, hkj.trans hji, fun w hw => (hle w hw).trans (hkj.trans hji)⟩,
      ⟨hkj, fun w hw => (hle w hw).trans hkj⟩, hle, htailSorted⟩
  have hnodup : (i :: j :: k :: tail).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, not_or, hmem, not_not]
    exact ⟨⟨hij, hik, by simp⟩, ⟨hjk, by simp⟩, by simp, htailNodup⟩
  have hall (w : W) : w ∈ i :: j :: k :: tail := by
    simp only [List.mem_cons, hmem, mem_insert, mem_singleton]
    tauto
  let indices := (i :: j :: k :: tail).filter (fun w => decide (0 < z w))
  refine ⟨indices, hnodup.filter _, ?_, (hsorted.filter _).map z (fun _ _ h => h), ?_⟩
  · ext w
    simp only [indices, List.mem_toFinset, List.mem_filter, hall, true_and,
      decide_eq_true_eq, Finset.mem_filter, Finset.mem_univ]
  · change topSpread (((i :: j :: k :: tail).filter _).map z) = _
    by_cases hk : 0 < z k
    · have hj : 0 < z j := hk.trans_le hkj
      have hi : 0 < z i := hj.trans_le hji
      simp [hk, hj, hi, topSpread]
    · have hk0 : z k = 0 := by omega
      have hnil : tail.filter (fun w => decide (0 < z w)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro w hw
        have h := htail w ((hmem w).mp hw)
        simp [show ¬ 0 < z w by omega]
      by_cases hj : 0 < z j
      · have hi : 0 < z i := hj.trans_le hji
        simp [hj, hi, hnil, hk0, topSpread]
      · by_cases hi : 0 < z i <;>
          simp [hj, hi, hnil, hk0, topSpread]; omega

protected theorem sum_fiber_indices {W : Type*} [Fintype W] [DecidableEq W]
    (z : W → ℕ) (indices : List W) (hnd : indices.Nodup)
    (hsupport : indices.toFinset = univ.filter (fun w => 0 < z w))
    (g : ℕ → ℕ) (hg : g 0 = 0) :
    ((indices.map z).map g).sum = ∑ w, g (z w) := by
  rw [List.map_map, ← List.sum_toFinset (g ∘ z) hnd, hsupport]
  apply sum_subset (filter_subset _ _)
  intro w _ hw
  have hz : z w = 0 := by simpa using hw
  simpa [hz] using hg

private theorem sum_inl_inr {W : Type*} [DecidableEq W]
    (S T : Finset W) (g : Sum W W → ℕ) :
    (∑ w ∈ S.map (Function.Embedding.inl (β := W)) ∪
      T.map (Function.Embedding.inr (α := W)), g w) =
      (∑ w ∈ S, g (.inl w)) + ∑ w ∈ T, g (.inr w) := by
  have h : Disjoint (S.map (Function.Embedding.inl (β := W)))
      (T.map (Function.Embedding.inr (α := W))) := by
    rw [Finset.disjoint_left]
    simp
  rw [sum_union h, sum_map, sum_map]
  rfl

/-- The prefixes select actual disjoint sign-indexed fibers. -/
protected noncomputable def prefixFibers {W : Type*} [DecidableEq W]
    (xs ys : List W) (i j : ℕ) : Finset (Sum W W) :=
  ((xs.take i).toFinset.map (Function.Embedding.inl (β := W))) ∪
    ((ys.take j).toFinset.map (Function.Embedding.inr (α := W)))

protected theorem sum_prefix_fibers {W : Type*} [DecidableEq W]
    (x y : W → ℕ) (xs ys : List W) (hx : xs.Nodup) (hy : ys.Nodup) (i j : ℕ)
    (g : ℕ → ℕ) :
    (∑ w ∈ prefixFibers xs ys i j, g (Sum.elim x y w)) =
      ((((xs.map x).take i) ++ ((ys.map y).take j)).map g).sum := by
  unfold prefixFibers
  rw [sum_inl_inr, List.sum_toFinset _ (hx.sublist (List.take_sublist i xs)),
    List.sum_toFinset _ (hy.sublist (List.take_sublist j ys))]
  simp [List.map_take, List.map_map, Function.comp_def]

protected theorem sum_complement_fibers {W : Type*} [Fintype W] [DecidableEq W]
    (x y : W → ℕ) (xs ys : List W) (hx : xs.Nodup) (hy : ys.Nodup)
    (hsx : xs.toFinset = univ.filter (fun w => 0 < x w))
    (hsy : ys.toFinset = univ.filter (fun w => 0 < y w)) (i j : ℕ)
    (g : ℕ → ℕ) (hg : g 0 = 0) :
    (∑ w ∈ univ \ prefixFibers xs ys i j, g (Sum.elim x y w)) =
      ((((xs.map x).drop i) ++ ((ys.map y).drop j)).map g).sum := by
  have h := sum_sdiff (subset_univ (prefixFibers xs ys i j))
    (f := fun w => g (Sum.elim x y w))
  rw [sum_prefix_fibers x y xs ys hx hy i j g] at h
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    ← sum_fiber_indices x xs hx hsx g hg, ← sum_fiber_indices y ys hy hsy g hg] at h
  have split (l : List ℕ) (t : ℕ) :
      ((l.take t).map g).sum + ((l.drop t).map g).sum = (l.map g).sum := by
    rw [← List.sum_append, ← List.map_append, List.take_append_drop]
  simp only [List.map_append, List.sum_append] at h ⊢
  have hxsum := split (xs.map x) i
  have hysum := split (ys.map y) j
  omega

protected theorem sum_modThreeDefect (l : List ℕ) :
    (l.map modThreeDefect).sum =
      l.countP (fun z => decide (z % 3 ≠ 0)) := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    by_cases hz : z % 3 = 0 <;>
      simp [modThreeDefect, hz, ih, Nat.add_comm]

private theorem le_wrappedPartitionHorizontalCap (c h : ℕ) (a b : List ℕ) (score : ℕ)
    (hbase : score ≤ ((a ++ b).map (baselineBound h)).sum)
    (hrank : ∀ i ≤ a.length, ∀ j ≤ b.length, score ≤ wrappedPartitionRankBound c h a b i j) :
    score ≤ wrappedPartitionHorizontalCap c h a b := by
  have aux (xs : List ℕ) (base : ℕ) (hb : score ≤ base)
      (hx : ∀ x ∈ xs, score ≤ x) : score ≤ xs.foldl min base := by
    induction xs generalizing base with
    | nil => exact hb
    | cons x xs ih =>
      exact ih (min base x) (le_min hb (hx x (List.mem_cons_self ..)))
        (fun y hy => hx y (List.mem_cons_of_mem _ hy))
  apply aux _ _ hbase
  intro v hv
  simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hv
  obtain ⟨i, hi, j, hj, rfl⟩ := hv
  exact hrank i (by omega) j (by omega)

protected theorem capCost_zero {c : ℕ} (hlo : 14 ≤ c) (hhi : c ≤ 23) : capCost c 0 = 0 := by
  interval_cases c <;> decide

protected theorem positive_occupancies {W : Type*} [Fintype W] [DecidableEq W]
    (z : W → ℕ) (xs : List W)
    (hx : xs.toFinset = univ.filter (fun w => 0 < z w)) (hz : ∀ w, z w ≤ 40) :
    ∀ t ∈ xs.map z, 0 < t ∧ t ≤ 40 := by
  intro t ht
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ht
  have hm : w ∈ xs.toFinset := List.mem_toFinset.mpr hw
  rw [hx] at hm
  exact ⟨(mem_filter.mp hm).2, hz w⟩

protected theorem square_fiber_sum_le {n : ℕ} (H : Submodule F (Ambient n))
    (E : Finset (Ambient n)) :
    let e := (coordinates H).toAddEquiv
    (∑ w, (productFiber e E w).card ^ 2) ≤ E.card ^ 2 := by
  classical
  intro e
  have h := horizontal_score_eq_sum H (univ : Finset (Ambient n)) E
  have hu : horizontalShifts H (univ : Finset (Ambient n)) = univ := by
    ext a
    simp [horizontalShifts]
  rw [hu] at h
  simp only [shiftTripleCount_univ] at h
  rw [← h]
  exact all_pair_overlap E _

set_option maxHeartbeats 3000000 in
/-- Instantiate the numerical implication on the live edit fibers. -/
private theorem wrapped_transverse24_of_partition_implication
    (hnum : WrappedPartitionImplication24) : WrappedTransverse24 := by
  classical
  intro n L B X Y f iMax loss c H C e hfL hf hmin hmax hL hround hedits
    hcard houtside hmass hmassCap hfiber hprice
  let W := Exists.choose (Submodule.exists_isCompl H)
  let x : W → ℕ := fun w => (productFiber e X w).card
  let y : W → ℕ := fun w => (productFiber e Y w).card
  let D := horizontalShifts H L
  let Li := L.filter (fun u => u ∈ H)
  let Lo := L.filter (fun u => u ∉ H)
  let h := D.card
  let k := Lo.card
  have hcLo : 14 ≤ c := by omega
  have hcHi : c ≤ 23 := hL _ (hfL iMax)
  have hbasis : (∑ i, loss (f i)) ≤ 4 * c := by
    calc
      _ ≤ ∑ _ : Fin 4, c := sum_le_sum fun i _ => hmax i
      _ = _ := by simp
  have hsplit (u : Ambient n) (hu : u ∈ L) :
      loss u = (X.card - shiftCount X u) + (Y.card - shiftCount Y u) := by
    have he := Rounding.loss_eq_loss_sdiff_add_loss_sdiff B C u (hround u hu)
    rcases hedits with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · simpa only [hx, hy] using he
    · simpa only [hx, hy, add_comm] using he
  obtain ⟨u₀, hu₀L, hu₀H⟩ := houtside
  have hxcap (w : W) : x w ≤ 40 := (hfiber w).1
  have hycap (w : W) : y w ≤ 40 := (hfiber w).2
  obtain ⟨ix, jx, kx, hxij, hxik, hxjk, hxord, hxtail, hxloss⟩ :=
    exists_wrapped_top_three H X u₀ hu₀H hxcap
  obtain ⟨iy, jy, ky, hyij, hyik, hyjk, hyord, hytail, hyloss⟩ :=
    exists_wrapped_top_three H Y u₀ hu₀H hycap
  obtain ⟨xs, hxs, hsx, hsortA, hspreadA⟩ :=
    exists_sorted_fiber_indices x ix jx kx hxij hxik hxjk hxord.1 hxord.2.1 hxtail
  obtain ⟨ys, hys, hsy, hsortB, hspreadB⟩ :=
    exists_sorted_fiber_indices y iy jy ky hyij hyik hyjk hyord.1 hyord.2.1 hytail
  let a := xs.map x
  let b := ys.map y
  let p := partitionCost c a + partitionCost c b
  have haSum : a.sum = X.card := by
    rw [card_eq_sum_productFibers e X]
    simpa using sum_fiber_indices x xs hxs hsx id rfl
  have hbSum : b.sum = Y.card := by
    rw [card_eq_sum_productFibers e Y]
    simpa using sum_fiber_indices y ys hys hsy id rfl
  have hp : p ≤ ∑ i, loss (f i) := by
    change (a.map (capCost c)).sum + (b.map (capCost c)).sum ≤ _
    rw [sum_fiber_indices x xs hxs hsx _ (capCost_zero hcLo hcHi),
      sum_fiber_indices y ys hys hsy _ (capCost_zero hcLo hcHi)]
    exact hprice
  have hSpreadLoss (u : Ambient n) (huL : u ∈ L) (huH : u ∉ H) :
      topSpread a + topSpread b ≤ loss u := by
    rw [hspreadA, hspreadB, hsplit u huL]
    exact Nat.add_le_add (hxloss u huH) (hyloss u huH)
  have hcases :=
    (wrappedCases_complete hcLo hcHi a b).mpr
      ⟨positive_occupancies x xs hsx hxcap, positive_occupancies y ys hsy hycap,
        hsortA, hsortB, by rw [haSum, hbSum]; exact hmass, hp.trans hbasis,
        (hSpreadLoss u₀ hu₀L hu₀H).trans (hL u₀ hu₀L)⟩
  have hh : 4 ≤ h :=
    four_le_card_horizontalShifts H L f hf hfL (fun i => Submodule.subset_span ⟨i, rfl⟩)
  have hk : 1 ≤ k := card_pos.mpr ⟨u₀, mem_filter.mpr ⟨hu₀L, hu₀H⟩⟩
  have hLi : h = Li.card := by
    simpa only [card_map] using congrArg Finset.card (horizontalShifts_map H L)
  have hparts : h + k = L.card := by
    rw [hLi]
    simpa only [Li, Lo, k, sum_const, Nat.nsmul_eq_mul, Nat.mul_one] using
      (sum_filter_add_sum_filter_not L (fun u => u ∈ H) (fun _ => (1 : ℕ)))
  let inside := shiftTripleCount Li X + shiftTripleCount Li Y
  let outside := shiftTripleCount Lo X + shiftTripleCount Lo Y
  have hbase : inside ≤ ((a ++ b).map (baselineBound h)).sum := by
    change shiftTripleCount Li X + shiftTripleCount Li Y ≤ _
    simp only [List.map_append, List.sum_append]
    have hz : baselineBound h 0 = 0 := by simp [baselineBound]
    rw [sum_fiber_indices x xs hxs hsx _ hz, sum_fiber_indices y ys hys hsy _ hz]
    rw [horizontal_score_eq_sum H L X, horizontal_score_eq_sum H L Y]
    exact Nat.add_le_add (family_baseline D (productFiber e X) univ)
      (family_baseline D (productFiber e Y) univ)
  have hrank (i j : ℕ) : inside ≤ wrappedPartitionRankBound c h a b i j := by
    have hb := live_horizontal_rank_overlap L B X Y f iMax hfL hf hmin hmax p hp
      (fun u hu _ => (hsplit u hu).le) (prefixFibers xs ys i j)
    let occ (w : Sum W W) := (Sum.elim (productFiber e X) (productFiber e Y) w).card
    have hocc (w : Sum W W) : occ w = Sum.elim x y w := by
      cases w <;> rfl
    change inside ≤ rankGroupedBound h c p
      (∑ w ∈ prefixFibers xs ys i j, occ w)
      (∑ w ∈ prefixFibers xs ys i j, modThreeDefect (occ w))
      (∑ w ∈ univ \ prefixFibers xs ys i j, occ w)
      (∑ w ∈ univ \ prefixFibers xs ys i j, (occ w) ^ 2) at hb
    simp only [hocc] at hb
    rw [show (∑ w ∈ prefixFibers xs ys i j, Sum.elim x y w) =
      (a.take i ++ b.take j).sum by
        simpa using sum_prefix_fibers x y xs ys hxs hys i j id,
      sum_prefix_fibers x y xs ys hxs hys i j modThreeDefect, sum_modThreeDefect,
      show (∑ w ∈ univ \ prefixFibers xs ys i j, Sum.elim x y w) =
        (a.drop i ++ b.drop j).sum by
          simpa using sum_complement_fibers x y xs ys hxs hys hsx hsy i j id rfl,
      sum_complement_fibers x y xs ys hxs hys hsx hsy i j (fun z => z ^ 2) (by decide)] at hb
    exact hb
  let M := a.sum + b.sum
  let totalPairs := a.sum ^ 2 + b.sum ^ 2
  let crossPairs := totalPairs - wrappedPartitionSquares (a ++ b)
  let outsidePerShift := M - max c (topSpread a + topSpread b)
  have hOutsideShift (u : Ambient n) (hu : u ∈ Lo) :
      shiftCount X u + shiftCount Y u ≤ outsidePerShift := by
    obtain ⟨huL, huH⟩ := mem_filter.mp hu
    have hcLower : c ≤ loss u :=
      weight_le_of_notMem_span_omitting L loss iMax (fun j _ => hfL j) (hf.linearIndepOn _) hmin huL
        (fun hm => huH (Submodule.span_mono (Set.image_subset_range f _) hm))
    have huLoss := max_le hcLower (hSpreadLoss u huL huH)
    rw [hsplit u huL] at huLoss
    have hxBound := shiftCount_le_card X u
    have hyBound := shiftCount_le_card Y u
    dsimp only [outsidePerShift, M]
    rw [haSum, hbSum]
    omega
  have hOutsidePerShift : outside ≤ k * outsidePerShift := by
    change shiftTripleCount Lo X + shiftTripleCount Lo Y ≤ _
    simp only [shiftTripleCount_eq_sum_shiftCount, ← sum_add_distrib]
    calc
      _ ≤ ∑ _ ∈ Lo, outsidePerShift := sum_le_sum hOutsideShift
      _ = _ := by simp [k]
  have hOutsidePairs : outside ≤ crossPairs := by
    have hxPair := transverse_all_pair_overlap H L X
    have hyPair := transverse_all_pair_overlap H L Y
    have hxSq := square_fiber_sum_le H X
    have hySq := square_fiber_sum_le H Y
    have hsa : wrappedPartitionSquares a = ∑ w, x w ^ 2 :=
      sum_fiber_indices x xs hxs hsx (fun z => z ^ 2) (by decide)
    have hsb : wrappedPartitionSquares b = ∑ w, y w ^ 2 :=
      sum_fiber_indices y ys hys hsy (fun z => z ^ 2) (by decide)
    change shiftTripleCount Lo X ≤ X.card ^ 2 - ∑ w, x w ^ 2 at hxPair
    change shiftTripleCount Lo Y ≤ Y.card ^ 2 - ∑ w, y w ^ 2 at hyPair
    change (∑ w, x w ^ 2) ≤ X.card ^ 2 at hxSq
    change (∑ w, y w ^ 2) ≤ Y.card ^ 2 at hySq
    dsimp only [crossPairs, totalPairs]
    rw [haSum, hbSum, show wrappedPartitionSquares (a ++ b) =
      wrappedPartitionSquares a + wrappedPartitionSquares b by
        simp [wrappedPartitionSquares], hsa, hsb]
    change shiftTripleCount Lo X + shiftTripleCount Lo Y ≤ _
    omega
  have hscore (E : Finset (Ambient n)) :
      shiftTripleCount Li E + shiftTripleCount Lo E = shiftTripleCount L E := by
    simp only [shiftTripleCount_eq_sum_shiftCount]
    exact sum_filter_add_sum_filter_not L (fun u => u ∈ H) (shiftCount E)
  have htotal : inside + outside = shiftTripleCount L X + shiftTripleCount L Y := by
    dsimp only [inside, outside]
    have hxScore := hscore X
    have hyScore := hscore Y
    omega
  have htotalPairs : inside + outside ≤ totalPairs := by
    rw [htotal]
    rw [show totalPairs = X.card ^ 2 + Y.card ^ 2 by simp only [totalPairs, haSum, hbSum]]
    exact Nat.add_le_add (all_pair_overlap X L) (all_pair_overlap Y L)
  have hn := hnum c a b h k hcLo hcHi hcases hh hk (hparts ▸ hcard)
  change min (wrappedPartitionHorizontalCap c h a b + min (k * outsidePerShift) crossPairs)
    totalPairs ≤ (M - 24) * (h + k) + 576 at hn
  have hbound := (le_min (Nat.add_le_add
    (le_wrappedPartitionHorizontalCap c h a b inside hbase (fun i _ j _ => hrank i j))
    (le_min hOutsidePerShift hOutsidePairs)) htotalPairs).trans hn
  rw [htotal, hparts, show M = X.card + Y.card by simp only [M, haSum, hbSum]] at hbound
  have hloss (E : Finset (Ambient n)) :
      (∑ u ∈ L, (E.card - shiftCount E u)) + shiftTripleCount L E =
        L.card * E.card := by
    rw [shiftTripleCount_eq_sum_shiftCount, ← sum_add_distrib]
    simp_rw [Nat.sub_add_cancel (shiftCount_le_card E _)]
    simp
  have hLX := hloss X
  have hLY := hloss Y
  have hexpand : (X.card + Y.card - 24) * L.card + 24 * (L.card - 24) =
      L.card * X.card + L.card * Y.card - 576 := by
    have hm : 24 ≤ X.card + Y.card := by omega
    have hl : 24 ≤ L.card := by omega
    rw [Nat.sub_mul, Nat.mul_sub, Nat.add_mul]
    have h1 := Nat.mul_le_mul_right L.card hm
    have h2 := Nat.mul_le_mul_left 24 hl
    rw [Nat.add_mul, Nat.mul_comm X.card L.card, Nat.mul_comm Y.card L.card] at h1
    rw [Nat.mul_comm X.card L.card, Nat.mul_comm Y.card L.card]
    omega
  omega

/-- The attained natural maximum under the numerical partition implication. -/
private theorem greatest_ordered_triple_count_twenty_four_of_partition_implication {n s t : ℕ}
    (hnum : WrappedPartitionImplication24)
    (hs : 27 ≤ s) (hs' : s ≤ 81) (hfeas : s ≤ 3 ^ n) (ht : t ≤ 3 ^ n)
    (hq : min (t % 81) (81 - t % 81) = 24) :
    IsGreatest
      {k : ℕ | ∃ A B : Finset (Fin n → ZMod 3), A.card = s ∧ B.card = t ∧
        ((A ×ˢ B ×ˢ B).filter fun p => p.1 + p.2.1 = p.2.2).card = k}
      (s * t - 24 * (s - 24)) :=
  greatest_ordered_triple_count_twenty_four_of_transverse
    (wrapped_transverse24_of_partition_implication hnum) hs hs' hfeas ht hq

/-- The signed Problem 7.1 endpoint under the numerical partition implication. -/
private theorem problem_7_1_twenty_four_of_partition_implication {n s t : ℕ}
    (hnum : WrappedPartitionImplication24)
    (hs : 27 ≤ s) (hs' : s ≤ 81) (hfeas : s ≤ 3 ^ n) (ht : t ≤ 3 ^ n)
    (hq : min (t % 81) (81 - t % 81) = 24) :
    let r := t % 81
    IsGreatest
      {k : ℤ | ∃ A B : Finset (Fin n → ZMod 3), A.card = s ∧ B.card = t ∧
        (((A ×ˢ B ×ˢ B).filter fun p => p.1 + p.2.1 = p.2.2).card : ℤ) = k}
      ((s : ℤ) * ((t : ℤ) - r) + (r : ℤ) ^ 2 -
        (81 - (s : ℤ)) * max 0 (max ((r : ℤ) - 27) (2 * (r : ℤ) - 81))) :=
  problem_7_1_twenty_four_of_transverse
    (wrapped_transverse24_of_partition_implication hnum) hs hs' hfeas ht hq

theorem greatest_ordered_triple_count_twenty_four {n s t : ℕ}
    (hs : 27 ≤ s) (hs' : s ≤ 81) (hfeas : s ≤ 3 ^ n) (ht : t ≤ 3 ^ n)
    (hq : min (t % 81) (81 - t % 81) = 24) :
    IsGreatest
      {k : ℕ | ∃ A B : Finset (Fin n → ZMod 3), A.card = s ∧ B.card = t ∧
        ((A ×ˢ B ×ˢ B).filter fun p => p.1 + p.2.1 = p.2.2).card = k}
      (s * t - 24 * (s - 24)) :=
  greatest_ordered_triple_count_twenty_four_of_partition_implication
    wrapped_partition_implication24 hs hs' hfeas ht hq

theorem problem_7_1_twenty_four {n s t : ℕ}
    (hs : 27 ≤ s) (hs' : s ≤ 81) (hfeas : s ≤ 3 ^ n) (ht : t ≤ 3 ^ n)
    (hq : min (t % 81) (81 - t % 81) = 24) :
    let r := t % 81
    IsGreatest
      {k : ℤ | ∃ A B : Finset (Fin n → ZMod 3), A.card = s ∧ B.card = t ∧
        (((A ×ˢ B ×ˢ B).filter fun p => p.1 + p.2.1 = p.2.2).card : ℤ) = k}
      ((s : ℤ) * ((t : ℤ) - r) + (r : ℤ) ^ 2 -
        (81 - (s : ℤ)) * max 0 (max ((r : ℤ) - 27) (2 * (r : ℤ) - 81))) :=
  problem_7_1_twenty_four_of_partition_implication
    wrapped_partition_implication24 hs hs' hfeas ht hq

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues
