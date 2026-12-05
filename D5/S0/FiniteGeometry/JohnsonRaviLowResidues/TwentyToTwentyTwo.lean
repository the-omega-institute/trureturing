/- GID: D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyToTwentyTwo
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyToTwentyTwo
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Attained Johnson–Ravi Problem 7.1 maxima at residue distances 20 through 22. -/

import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.CappedFiberProfile
import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.Maximum
import D5.S0.FiniteGeometry.JohnsonRaviTwentyFourToTwentySeven.Maximum

/-! Johnson–Ravi Problem 7.1 for 27 through 81 shifts and residue distances 20 through 22. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues

open Finset Module TwentyFourToTwentySeven TwentyFourToTwentySeven.FiberOccupancy
open Endpoint QuotientLoss
open scoped BigOperators symmDiff Classical

private noncomputable local instance submoduleFintype {n : ℕ}
    (H : Submodule F (Ambient n)) : Fintype H := Fintype.ofFinite H

/-- Lower costs for partitions of a sign's total occupancy, with part sizes capped
at 22 or 40. Each row is checked against every admissible last part. -/
private def cappedPartitionCost (cap total : ℕ) : ℕ :=
  let row : Array ℕ :=
    if cap = 22 then
      #[0, 4, 7, 9, 12, 14, 15, 17, 18, 18, 21, 23, 24, 26, 27, 27, 28, 28, 27, 29,
        30, 30, 33, 37, 39, 42, 44, 45, 47, 48, 48, 51, 53, 54, 55, 55, 54, 56, 57, 57,
        59, 60, 60, 63, 66, 69, 72, 74, 75, 77, 78, 78, 81, 82, 81, 83, 84, 84, 86, 87,
        87, 89, 90, 90, 93, 96, 99, 102, 104, 105, 107, 108]
    else
      #[0, 4, 7, 9, 12, 14, 15, 17, 18, 18, 21, 23, 24, 26, 27, 27, 28, 28, 27, 29,
        30, 30, 33, 35, 36, 37, 37, 36, 38, 39, 39, 40, 40, 39, 39, 38, 36, 38, 39, 39,
        40, 44, 47, 49, 52, 54, 55, 57, 57, 58, 61, 63, 64, 64, 63, 65, 66, 66, 67, 69,
        69, 70, 73, 72, 74, 75, 75, 76, 76, 75, 75, 74]
  row.getD total 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
-- Check the two partition rows with kernel reduction.
private theorem capped_partition_step (j : Fin 41) (w : Fin 72) :
    (j.val ≤ 22 → j.val + w.val ≤ 71 →
      cappedPartitionCost 22 (j.val + w.val) ≤
        cappedProfile j.val + cappedPartitionCost 22 w.val) ∧
    (j.val + w.val ≤ 71 →
      cappedPartitionCost 40 (j.val + w.val) ≤ cappedProfile j.val + cappedPartitionCost 40 w.val) := by
  revert j w
  decide +kernel

private theorem capped_partition_le_sum {ι : Type*} (S : Finset ι) (z : ι → ℕ) {cap : ℕ}
    (hc : cap = 22 ∨ cap = 40)
    (hz : ∀ w ∈ S, z w ≤ cap) (ht : (∑ w ∈ S, z w) ≤ 71) :
    cappedPartitionCost cap (∑ w ∈ S, z w) ≤ ∑ w ∈ S, cappedProfile (z w) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    rcases hc with rfl | rfl <;> decide
  | @insert w S hw ih =>
    rw [sum_insert hw] at ht
    simp only [sum_insert hw]
    have hj := hz w (mem_insert_self _ _)
    have h := capped_partition_step ⟨z w, by omega⟩ ⟨∑ v ∈ S, z v, by omega⟩
    refine le_trans ?_ (Nat.add_le_add_left
      (ih (fun v hv => hz v (mem_insert_of_mem hv)) (by omega)) _)
    rcases hc with rfl | rfl
    · exact h.1 hj ht
    · exact h.2 ht

private theorem capped_partition_edits {n : ℕ} {H : Submodule F (Ambient n)}
    (E : Finset (Ambient n)) (hE : E.card ≤ 71)
    (hcap : ∀ w, (productFiber (coordinates H).toAddEquiv E w).card ≤ 40) :
    cappedPartitionCost 40 E.card ≤
      ∑ w, cappedProfile (productFiber (coordinates H).toAddEquiv E w).card := by
  let e := (coordinates H).toAddEquiv
  have hcard := card_eq_sum_productFibers e E
  rw [hcard]
  exact capped_partition_le_sum univ _ (Or.inr rfl) (fun w _ => hcap w) (hcard ▸ hE)

private theorem mixed_certificate {m u v : ℕ} (hm : m ≤ 40) (hu : u ≤ 40) (hv : v ≤ 40)
    (hmin : 60 ≤ m + min u v) (hsum : m + u + v ≤ 84) :
    99 ≤ cappedProfile m + cappedProfile u + cappedProfile v := by
  have h : ∀ i j k : Fin 5,
      60 ≤ (36 + i.val) + min (20 + j.val) (20 + k.val) →
      (36 + i.val) + (20 + j.val) + (20 + k.val) ≤ 84 →
      99 ≤ cappedProfile (36 + i.val) + cappedProfile (20 + j.val) +
        cappedProfile (20 + k.val) := by
    decide +kernel
  have h' := h ⟨m - 36, by omega⟩ ⟨u - 20, by omega⟩ ⟨v - 20, by omega⟩
  dsimp only at h'
  rw [show 36 + (m - 36) = m by omega, show 20 + (u - 20) = u by omega,
    show 20 + (v - 20) = v by omega] at h'
  exact h' hmin hsum

private theorem capped_mixed_occupancy {x y z q : ℕ} (hq : q ≤ 22)
    (hx : x ≤ 81) (hy : y ≤ 81) (hz : z ≤ 81)
    (hxy : x - y < q) (hyx : y - x < q)
    (hxz : x - z < q) (hyz : y - z < q)
    (hzx : z - x < q) (hzy : z - y < q)
    (hsize : min x (81 - x) + min y (81 - y) + min z (81 - z) ≤ 84)
    (hcost : cappedProfile (min x (81 - x)) + cappedProfile (min y (81 - y)) +
      cappedProfile (min z (81 - z)) ≤ 84) :
    (81 < 2 * x ↔ 81 < 2 * y) := by
  by_cases hxf : 81 < 2 * x <;> by_cases hyf : 81 < 2 * y
  · simp [hxf, hyf]
  · exfalso
    by_cases hzf : 81 < 2 * z
    · rw [min_eq_right (show 81 - x ≤ x by omega), min_eq_left (show y ≤ 81 - y by omega),
        min_eq_right (show 81 - z ≤ z by omega)] at hsize hcost
      have := mixed_certificate (m := y) (u := 81 - x) (v := 81 - z)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      omega
    · rw [min_eq_right (show 81 - x ≤ x by omega), min_eq_left (show y ≤ 81 - y by omega),
        min_eq_left (show z ≤ 81 - z by omega)] at hsize hcost
      have := mixed_certificate (m := 81 - x) (u := y) (v := z)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      omega
  · exfalso
    by_cases hzf : 81 < 2 * z
    · rw [min_eq_left (show x ≤ 81 - x by omega), min_eq_right (show 81 - y ≤ y by omega),
        min_eq_right (show 81 - z ≤ z by omega)] at hsize hcost
      have := mixed_certificate (m := x) (u := 81 - y) (v := 81 - z)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      omega
    · rw [min_eq_left (show x ≤ 81 - x by omega), min_eq_right (show 81 - y ≤ y by omega),
        min_eq_left (show z ≤ 81 - z by omega)] at hsize hcost
      have := mixed_certificate (m := 81 - y) (u := x) (v := z)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      omega
  · simp [hxf, hyf]

private theorem capped_low_stabilizes_majority {n q : ℕ} (B : Finset (Ambient n))
    (f : Fin 4 → Ambient n) (a : Ambient n) (hq : q ≤ 22)
    (hH : Nat.card (Submodule.span F (Set.range f)) = 81)
    (herr : (B ∆ majorityRound (Submodule.span F (Set.range f)) B).card ≤ 84)
    (hcost : let e := (coordinates (Submodule.span F (Set.range f))).toAddEquiv
      (∑ w, cappedProfile (min (productFiber e B w).card (81 - (productFiber e B w).card))) ≤ 84)
    (hlow : B.card - shiftCount B a < q) :
    ∀ x, a + x ∈ majorityRound (Submodule.span F (Set.range f)) B ↔
      x ∈ majorityRound (Submodule.span F (Set.range f)) B := by
  let H := Submodule.span F (Set.range f)
  let e := (coordinates H).toAddEquiv
  let d := (e a).2
  let m := fun w => (productFiber e B w).card
  change (∑ w, cappedProfile (min (m w) (81 - m w))) ≤ 84 at hcost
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
  have hplus (v) : m v - m (d + v) < q := (card_fiber_drop B a v).trans_lt hlow
  have hminus (v) : m v - m (-d + v) < q := (card_fiber_drop_neg B a v).trans_lt hlow
  have hp (v) : d + (d + v) = -d + v := by rw [← add_assoc, add_eq_neg]
  have hm (v) : -d + (-d + v) = d + v := by
    rw [← add_assoc, show -d + -d = -(d + d) by abel, add_eq_neg, neg_neg]
  have hsum : (∑ v, min (m v) (81 - m v)) ≤ 84 := by
    rw [majority_error_eq_sum_minority B f] at herr
    change (∑ v, min (m v) (productFiber e B v)ᶜ.card) ≤ 84 at herr
    simpa only [card_compl, hcard] using herr
  exact (capped_mixed_occupancy hq (hcap w) (hcap (d + w)) (hcap (-d + w))
    (hplus w) (by simpa using hminus (d + w)) (hminus w)
    (by simpa only [hp] using hplus (d + w))
    (by simpa using hplus (-d + w))
    (by simpa only [hm] using hminus (-d + w))
    ((sum_three_le (fun v => min (m v) (81 - m v)) d w hd).trans hsum)
    ((sum_three_le (fun v => cappedProfile (min (m v) (81 - m v))) d w hd).trans hcost)).symm

private def markedCost (x y M u v : ℕ) : ℕ :=
  cappedProfile M + cappedProfile u + cappedProfile v +
    cappedPartitionCost (if M ≤ 22 then 22 else 40) (x - (M + u + v)) +
    cappedPartitionCost 40 y

-- The whole-sign partition bound filters sizes before marking an orbit.
-- The two partners are enumerated in increasing order.
private def markedRow (q y M : ℕ) : Bool :=
  let x := y + (81 - q)
  let budget := 4 * (q - 1)
  if x + y ≤ budget ∧ cappedPartitionCost 40 x + cappedPartitionCost 40 y ≤ budget ∧
      0 < M ∧ 3 * M ≤ x + 2 * (q - 1) then
    let lower := M - (q - 1)
    (List.range (M + 1 - lower)).all fun i =>
      let u := lower + i
      (List.range (min M (x - M - u) + 1 - u)).all fun j =>
        let v := u + j
        decide ((if q = 20 then 89 else 87) ≤ markedCost x y M u v)
  else true

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
-- Check the filtered marked orbits with kernel reduction.
private theorem markedRow_true (q : Fin 3) (y : Fin 13) (M : Fin 41) :
    markedRow (20 + q.val) y.val M.val = true := by
  revert q y M
  decide +kernel

private theorem marked_certificate_capped {q x y M u v : ℕ} (hqlo : 20 ≤ q) (hqhi : q ≤ 22)
    (hwrap : x = y + (81 - q)) (hedit : x + y ≤ 4 * (q - 1))
    (hfilter : cappedPartitionCost 40 x + cappedPartitionCost 40 y ≤ 4 * (q - 1))
    (hM : M ≤ 40) (hpos : 0 < M) (hlo : M - u < q)
    (huv : u ≤ v) (hv : v ≤ M) (hthree : M + u + v ≤ x) :
    4 * (q - 1) < markedCost x y M u v := by
  have hr := markedRow_true ⟨q - 20, by omega⟩ ⟨y, by omega⟩ ⟨M, by omega⟩
  dsimp only at hr
  rw [show 20 + (q - 20) = q by omega] at hr
  unfold markedRow at hr
  rw [← hwrap, ite_eq_left ⟨hedit, hfilter, hpos, by omega⟩] at hr
  have hu := List.all_eq_true.mp hr (u - (M - (q - 1))) (List.mem_range.mpr (by omega))
  rw [show M - (q - 1) + (u - (M - (q - 1))) = u by omega] at hu
  have hv' := List.all_eq_true.mp hu (v - u) (List.mem_range.mpr (by omega))
  rw [show u + (v - u) = v by omega] at hv'
  have hc := of_decide_eq_true hv'
  split at hc <;> omega

private theorem capped_wrapped_no_transverse {n q : ℕ} {H : Submodule F (Ambient n)}
    (X Y : Finset (Ambient n)) (a : Ambient n)
    (hqlo : 20 ≤ q) (hqhi : q ≤ 22)
    (hwrap : X.card = Y.card + (81 - q))
    (hedit : X.card + Y.card ≤ 4 * (q - 1))
    (hcap : ∀ w, (productFiber (coordinates H).toAddEquiv X w).card ≤ 40 ∧
      (productFiber (coordinates H).toAddEquiv Y w).card ≤ 40)
    (hcost : (∑ w, cappedProfile (productFiber (coordinates H).toAddEquiv X w).card) +
      (∑ w, cappedProfile (productFiber (coordinates H).toAddEquiv Y w).card) ≤ 4 * (q - 1))
    (hlow : X.card - shiftCount X a < q) : a ∈ H := by
  let e := (coordinates H).toAddEquiv
  let d := (e a).2
  let z := fun w => (productFiber e X w).card
  let k := fun w => (productFiber e Y w).card
  change (∀ w, z w ≤ 40 ∧ k w ≤ 40) at hcap
  change (∑ w, cappedProfile (z w)) + (∑ w, cappedProfile (k w)) ≤ _ at hcost
  have hx : ∑ w, z w = X.card := (card_eq_sum_productFibers e X).symm
  have hxcost := capped_partition_edits (H := H) X (by omega) (fun w => (hcap w).1)
  have hycost := capped_partition_edits (H := H) Y (by omega) (fun w => (hcap w).2)
  change cappedPartitionCost 40 X.card ≤ ∑ w, cappedProfile (z w) at hxcost
  change cappedPartitionCost 40 Y.card ≤ ∑ w, cappedProfile (k w) at hycost
  have hfilter := (Nat.add_le_add hxcost hycost).trans hcost
  by_contra ha
  have hd : d ≠ 0 := fun h =>
    ha ((Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero H _
      (Submodule.exists_isCompl H).choose_spec).mp h)
  obtain ⟨w, _, hw⟩ := exists_mem_eq_sup univ (univ_nonempty : (univ : Finset _).Nonempty) z
  have hmax (v) : z v ≤ z w := hw ▸ le_sup (f := z) (mem_univ v)
  let M := z w
  let u := z (d + w)
  let v := z (-d + w)
  have hpos : 0 < M := by
    by_contra! he
    have hzero (v) : z v = 0 := Nat.eq_zero_of_le_zero ((hmax v).trans he)
    simp [hzero] at hx
    omega
  have hu : M - u < q := (card_fiber_drop X a w).trans_lt hlow
  have hv : M - v < q := (card_fiber_drop_neg X a w).trans_lt hlow
  have hthree : M + u + v ≤ X.card := (sum_three_le z d w hd).trans_eq hx
  obtain ⟨h₁, h₂, h₃⟩ := orbit_distinct d w hd
  let S := (((univ : Finset _).erase w).erase (d + w)).erase (-d + w)
  have hsplit (g : _ → ℕ) :
      (∑ i ∈ S, g i) + (g w + g (d + w) + g (-d + w)) = ∑ i, g i :=
    sum_erase_three univ g (mem_univ _) (mem_univ _) (mem_univ _) h₁ h₂ h₃.symm
  have hs : (∑ i ∈ S, z i) = X.card - (M + u + v) := by
    have h := hsplit z
    change _ + (M + u + v) = _ at h
    rw [hx] at h
    omega
  let cap := if M ≤ 22 then 22 else 40
  have hrow : cap = 22 ∨ cap = 40 := by dsimp [cap]; split <;> simp
  have hrest := capped_partition_le_sum S z hrow
    (fun i _ => by
      dsimp [cap]
      split
      · exact (hmax i).trans (by assumption)
      · exact (hcap i).1)
    (by rw [hs]; omega)
  rw [hs] at hrest
  have hparts := hsplit (fun i => cappedProfile (z i))
  change _ + (cappedProfile M + cappedProfile u + cappedProfile v) = _ at hparts
  have hcert : 4 * (q - 1) < markedCost X.card Y.card M u v := by
    rcases le_total u v with huv | hvu
    · exact marked_certificate_capped hqlo hqhi hwrap hedit hfilter (hcap w).1 hpos
        hu huv (hmax _) hthree
    · have h := marked_certificate_capped hqlo hqhi hwrap hedit hfilter (hcap w).1 hpos
        hv hvu (hmax _) (show M + v + u ≤ X.card by omega)
      simpa only [markedCost, add_right_comm _ u v, add_right_comm _ (cappedProfile u)
        (cappedProfile v)] using h
  change 4 * (q - 1) < cappedProfile M + cappedProfile u + cappedProfile v +
    cappedPartitionCost cap (X.card - (M + u + v)) + cappedPartitionCost 40 Y.card at hcert
  omega

private theorem capped_horizontal_loss {n q : ℕ} {H : Submodule F (Ambient n)}
    (L X : Finset (Ambient n)) (hH : Nat.card H = 81)
    (hL : ∀ a ∈ L, a ∈ H) (hlarge : 28 ≤ L.card)
    (hqlo : 20 ≤ q) (hqhi : q ≤ 22)
    (hxlo : 81 - q ≤ X.card) (hxhi : X.card ≤ 71)
    (hcap : ∀ w, (productFiber (coordinates H).toAddEquiv X w).card ≤ 40) :
    q * (L.card - q) < ∑ a ∈ L, (X.card - shiftCount X a) := by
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
  have hceil : (X.card + 1) / 2 ≤ m := by omega
  have hmq : q ≤ m := by omega
  let margin := if q = 20 then 11 else if q = 21 then 9 else 8
  have hbase : q * (28 - q) + margin ≤ d + (X.card + 1) / 2 := by
    have hc : ∀ (i : Fin 3) (j : Fin 13),
        let q := 20 + i.val
        let x := 59 + j.val
        81 - q ≤ x → q * (28 - q) + (if q = 20 then 11 else if q = 21 then 9 else 8) ≤
          TwentyFourToTwentySeven.deficit 27 (x : ZMod 27) + (x + 1) / 2 := by decide +kernel
    have hc' := hc ⟨q - 20, by omega⟩ ⟨X.card - 59, by omega⟩
    dsimp only at hc'
    rw [show 20 + (q - 20) = q by omega, show 59 + (X.card - 59) = X.card by omega] at hc'
    exact hc' hxlo
  have hmargin : 0 < margin := by
    dsimp [margin]
    split <;> (first | decide | split <;> decide)
  have hscale := Nat.mul_le_mul_left (L.card - 28) hmq
  rw [show L.card - q = (28 - q) + (L.card - 28) by omega, Nat.mul_add]
  rw [show L.card - 27 = 1 + (L.card - 28) by omega, Nat.add_mul, one_mul] at h
  rw [Nat.mul_comm q (L.card - 28)]
  omega

private theorem capped_ordinary_overlap {q y l : ℕ} (hqlo : 20 ≤ q) (hqhi : q ≤ 22)
    (he : y + q + y ≤ 4 * (q - 1))
    (hcost : cappedPartitionCost 40 (y + q) + cappedPartitionCost 40 y ≤ 4 * (q - 1))
    (hl : 28 ≤ l) :
    editOverlapCap l (y + q) + editOverlapCap l y ≤ q ^ 2 + l * (2 * y) ∧
      (0 < y → editOverlapCap l (y + q) + editOverlapCap l y < q ^ 2 + l * (2 * y)) := by
  have hy : y ≤ 21 := by
    have hc : ∀ (i : Fin 3) (j : Fin 32),
        let q := 20 + i.val
        j.val + q + j.val ≤ 4 * (q - 1) →
        cappedPartitionCost 40 (j.val + q) + cappedPartitionCost 40 j.val ≤ 4 * (q - 1) →
        j.val ≤ 21 := by decide +kernel
    have hc' := hc ⟨q - 20, by omega⟩ ⟨y, by omega⟩
    dsimp only at hc'
    rw [show 20 + (q - 20) = q by omega] at hc'
    exact hc' he hcost
  by_cases hx : y + q < l
  · have hpair :
        editOverlapCap l (y + q) + editOverlapCap l y ≤ q ^ 2 + (y + q) * (2 * y) := by
      calc
        _ ≤ (y + q) ^ 2 + y ^ 2 := Nat.add_le_add (min_le_left _ _) (min_le_left _ _)
        _ = q ^ 2 + (y + q) * (2 * y) := by ring
    refine ⟨hpair.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hx.le) _), fun hy0 => ?_⟩
    exact hpair.trans_lt (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hx (by omega)) _)
  · have hc : ∀ (i : Fin 3) (j : Fin 22) (k : Fin 16),
        let q := 20 + i.val
        let l := 28 + k.val
        l ≤ j.val + q →
        editOverlapCap l (j.val + q) + editOverlapCap l j.val <
          q ^ 2 + l * (2 * j.val) := by decide +kernel
    have hc' := hc ⟨q - 20, by omega⟩ ⟨y, by omega⟩ ⟨l - 28, by omega⟩
    dsimp only at hc'
    rw [show 20 + (q - 20) = q by omega, show 28 + (l - 28) = l by omega] at hc'
    exact ⟨(hc' (by omega)).le, fun _ => hc' (by omega)⟩

private theorem capped_ordinary_loss {n q : ℕ} {H : Submodule F (Ambient n)}
    (L X Y : Finset (Ambient n)) (hn : 4 ≤ n) (hlarge : 28 ≤ L.card)
    (hqlo : 20 ≤ q) (hqhi : q ≤ 22)
    (hord : X.card = Y.card + q)
    (hedit : X.card + Y.card ≤ 4 * (q - 1))
    (hcap : ∀ w, (productFiber (coordinates H).toAddEquiv X w).card ≤ 40 ∧
      (productFiber (coordinates H).toAddEquiv Y w).card ≤ 40)
    (hcost : (∑ w, cappedProfile (productFiber (coordinates H).toAddEquiv X w).card) +
      (∑ w, cappedProfile (productFiber (coordinates H).toAddEquiv Y w).card) ≤ 4 * (q - 1)) :
    let loss := (∑ a ∈ L, (X.card - shiftCount X a)) + (∑ a ∈ L, (Y.card - shiftCount Y a))
    q * (L.card - q) ≤ loss ∧ (0 < Y.card → q * (L.card - q) < loss) := by
  have hpow : 81 ≤ 3 ^ n := Nat.pow_le_pow_right (by decide : 0 < 3) hn
  have hX := edit_overlap_le L X hn (by omega) (by omega)
  have hY := edit_overlap_le L Y hn (by omega) (by omega)
  have hx := capped_partition_edits (H := H) X (by omega) (fun w => (hcap w).1)
  have hy := capped_partition_edits (H := H) Y (by omega) (fun w => (hcap w).2)
  have hcost' := (Nat.add_le_add hx hy).trans hcost
  rw [hord] at hcost' hX
  have hc := capped_ordinary_overlap hqlo hqhi (by omega : Y.card + q + Y.card ≤ _) hcost' hlarge
  have hsumX := Twenty.sum_losses_eq L X
  have hsumY := Twenty.sum_losses_eq L Y
  rw [shiftTripleCount_eq_sum_shiftCount] at hsumX hsumY
  have hsum : L.card * X.card + L.card * Y.card = L.card * q + L.card * (2 * Y.card) := by
    rw [← Nat.mul_add, show X.card + Y.card = q + 2 * Y.card by omega, Nat.mul_add]
  have hqsum : q * (L.card - q) + q ^ 2 = L.card * q := by
    rw [pow_two, ← Nat.mul_add, Nat.sub_add_cancel (show q ≤ L.card by omega), Nat.mul_comm]
  refine ⟨by have := hc.1; omega, fun hy0 => ?_⟩
  have := hc.2 hy0
  omega

private theorem loss_of_many_low_twenty_to_twenty_two {n q : ℕ} (A B : Finset (Ambient n))
    (hn : 4 ≤ n) (hqlo : 20 ≤ q) (hqhi : q ≤ 22)
    (hq : q = min (B.card % 81) (81 - B.card % 81))
    (hlarge : 27 < (A.filter fun a => B.card - shiftCount B a < q).card) :
    let loss := fun a => B.card - shiftCount B a
    let L := A.filter fun a => loss a < q
    (q * (A.card - q) ≤ ∑ a ∈ A, loss a) ∧
    ((∑ a ∈ A, loss a) = q * (A.card - q) →
      ∃ f : Fin 4 → Ambient n, (∀ i, f i ∈ L) ∧ LinearIndependent F f ∧
        let C := majorityRound (Submodule.span F (Set.range f)) B
        let E := if B.card % 81 = q then B \ C else C \ B
        E.card = q ∧ (if B.card % 81 = q then C \ B else B \ C) = ∅ ∧
        (∀ x ∈ E, ∀ y ∈ E, y - x ∈ L) ∧ (∀ a ∈ A \ L, loss a = q)) := by
  intro loss L
  change 27 < L.card at hlarge
  obtain ⟨f, hfL, hf⟩ := exists_four_linearlyIndependent_of_card_gt_27 L hlarge
  have hL (a : Ambient n) (ha : a ∈ L) : B.card - shiftCount B a < q :=
    (mem_filter.mp ha).2
  have hbasis (i : Fin 4) : B.card - shiftCount B (f i) ≤ q - 1 :=
    Nat.le_sub_one_of_lt (hL _ (hfL i))
  have hbudget : (∑ i, (B.card - shiftCount B (f i))) ≤ 4 * (q - 1) := by
    calc
      _ ≤ ∑ _ : Fin 4, (q - 1) := sum_le_sum fun i _ => hbasis i
      _ = _ := by simp
  let H := Submodule.span F (Set.range f)
  let C := majorityRound H B
  let e := (coordinates H).toAddEquiv
  let X := B \ C
  let Y := C \ B
  let x := fun w => (productFiber e X w).card
  let y := fun w => (productFiber e Y w).card
  obtain ⟨hH, hC, herror⟩ := rankFour_majority_rounding_le_basis_loss B f hf
  change Nat.card H = 81 at hH
  change 81 ∣ C.card at hC
  change (B ∆ C).card ≤ _ at herror
  have herr := herror.trans hbudget
  have hedit : X.card + Y.card ≤ 4 * (q - 1) := by
    rwa [Finset.symmDiff_def, card_union_of_disjoint disjoint_sdiff_sdiff] at herr
  have hprofile := capped_edit_fiber_profile B f hf
  have hcap (w) := (hprofile.2.1 w).2.1
  have hsum := hprofile.2.2 (fun i => (hbasis i).trans (by omega))
  change (∀ w, x w + y w ≤ 40) at hcap
  have hcaps (w) : x w ≤ 40 ∧ y w ≤ 40 := by
    have := hcap w
    omega
  change (∑ w, cappedProfile (x w)) + (∑ w, cappedProfile (y w)) ≤ _ at hsum
  have hcost := hsum.trans hbudget
  have hcard : Fintype.card H = 81 := by rw [← Nat.card_eq_fintype_card]; exact hH
  have hminor :
      (∑ w, cappedProfile (min (productFiber e B w).card (81 - (productFiber e B w).card))) ≤ 84 := by
    have hp : (∑ w, cappedProfile (min (productFiber e B w).card
        (81 - (productFiber e B w).card))) = (∑ w, cappedProfile (x w)) + (∑ w, cappedProfile (y w)) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro w _
      have hz : cappedProfile 0 = 0 := by decide
      have h := (hprofile.2.1 w).1
      change (x w = _ ∧ y w = 0) ∨ (x w = 0 ∧ y w = _) at h
      rw [card_compl, hcard] at h
      rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · rw [hx, hy, hz, add_zero]
      · rw [hx, hy, hz, zero_add]
    rw [hp]
    exact hcost.trans (by omega)
  have hsplit (a : Ambient n) (ha : a ∈ L) :
      B.card - shiftCount B a =
        (X.card - shiftCount X a) + (Y.card - shiftCount Y a) :=
    Rounding.loss_eq_loss_sdiff_add_loss_sdiff B C a
      (capped_low_stabilizes_majority B f a hqhi hH (herr.trans (by omega)) hminor (hL a ha))
  have hsumL : (∑ a ∈ L, (B.card - shiftCount B a)) =
      (∑ a ∈ L, (X.card - shiftCount X a)) + (∑ a ∈ L, (Y.card - shiftCount Y a)) := by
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
  have hbranch : max X.card Y.card = min X.card Y.card + q ∨
      max X.card Y.card = min X.card Y.card + (81 - q) := by omega
  have hdom (U V : Finset (Ambient n))
      (hbranch : U.card = V.card + q ∨ U.card = V.card + (81 - q))
      (he : U.card + V.card ≤ 4 * (q - 1))
      (hcap : ∀ w, (productFiber e U w).card ≤ 40 ∧ (productFiber e V w).card ≤ 40)
      (hc : (∑ w, cappedProfile (productFiber e U w).card) +
        (∑ w, cappedProfile (productFiber e V w).card) ≤ 4 * (q - 1))
      (hlow : ∀ a ∈ L, U.card - shiftCount U a < q) :
      let total := (∑ a ∈ L, (U.card - shiftCount U a)) + (∑ a ∈ L, (V.card - shiftCount V a))
      q * (L.card - q) ≤ total ∧
        (total = q * (L.card - q) → U.card = q ∧ V = ∅) := by
    intro total
    rcases hbranch with ho | hw
    · obtain ⟨hle, hstrict⟩ := capped_ordinary_loss L U V hn hlarge hqlo hqhi ho he hcap hc
      refine ⟨hle, fun heq => ?_⟩
      have hv : V.card = 0 := by
        by_contra! h
        have : q * (L.card - q) < total := hstrict (Nat.pos_of_ne_zero h)
        omega
      exact ⟨by omega, card_eq_zero.mp hv⟩
    · have hh (a : Ambient n) (ha : a ∈ L) : a ∈ H :=
        capped_wrapped_no_transverse U V a hqlo hqhi hw he hcap hc (hlow a ha)
      have hstrict : q * (L.card - q) < total :=
        (capped_horizontal_loss L U hH hh hlarge hqlo hqhi (by omega) (by omega)
          (fun w => (hcap w).1)).trans_le (Nat.le_add_right _ _)
      exact ⟨hstrict.le, fun heq => (hstrict.ne heq.symm).elim⟩
  have hlow :
      (q * (L.card - q) ≤ ∑ a ∈ L, loss a) ∧
      ((∑ a ∈ L, loss a) = q * (L.card - q) →
        X.card = q ∧ Y = ∅ ∨ Y.card = q ∧ X = ∅) := by
    change _ ∧ ((∑ a ∈ L, (B.card - shiftCount B a)) = _ → _)
    rw [hsumL]
    rcases le_total Y.card X.card with hXY | hYX
    · rw [max_eq_left hXY, min_eq_right hXY] at hbranch
      have h := hdom X Y hbranch hedit hcaps
        hcost (fun a ha => by have := hL a ha; have := hsplit a ha; omega)
      exact ⟨h.1, fun heq => Or.inl (h.2 heq)⟩
    · rw [max_eq_right hYX, min_eq_left hYX] at hbranch
      rw [add_comm]
      have h := hdom Y X hbranch (by omega)
        (fun w => (hcaps w).symm)
        (by rw [add_comm]; exact hcost)
        (fun a ha => by have := hL a ha; have := hsplit a ha; omega)
      exact ⟨h.1, fun heq => Or.inr (h.2 heq)⟩
  have hLA : L ⊆ A := filter_subset _ _
  have hge (a) (ha : a ∈ A \ L) : q ≤ loss a := by
    by_contra! h
    exact (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨(mem_sdiff.mp ha).1, h⟩)
  have hconst : (∑ _ ∈ A \ L, q) = (A.card - L.card) * q := by
    simp [card_sdiff_of_subset hLA]
  have hrest : (A.card - L.card) * q ≤ ∑ a ∈ A \ L, loss a :=
    hconst ▸ sum_le_sum hge
  have hcards := card_le_card hLA
  have hadd : A.card - q = (A.card - L.card) + (L.card - q) := by omega
  have htotal : (∑ a ∈ A \ L, loss a) + (∑ a ∈ L, loss a) = ∑ a ∈ A, loss a :=
    sum_sdiff hLA
  have hbound := congrArg (q * ·) hadd
  rw [Nat.mul_add, Nat.mul_comm q (A.card - L.card)] at hbound
  refine ⟨by have := hlow.1; omega, fun heq => ?_⟩
  have hEqL : (∑ a ∈ L, loss a) = q * (L.card - q) := by have := hlow.1; omega
  have hEqOutside : (∑ a ∈ A \ L, loss a) = ∑ _ ∈ A \ L, q := by
    omega
  have houtside (a) (ha : a ∈ A \ L) : loss a = q := by
    have hz : (∑ a ∈ A \ L, (loss a - q)) = 0 := by
      rw [sum_tsub_distrib _ (fun a ha => hge a ha), hEqOutside, Nat.sub_self]
    have hle := single_le_sum (f := fun a => loss a - q) (fun _ _ => Nat.zero_le _) ha
    rw [hz] at hle
    have := hge a ha
    omega
  have hdiff (E V : Finset (Ambient n)) (he : E.card = q) (hv : V = ∅)
      (h : (∑ a ∈ L, loss a) =
        (∑ a ∈ L, (E.card - shiftCount E a)) + (∑ a ∈ L, (V.card - shiftCount V a))) :
      ∀ x ∈ E, ∀ y ∈ E, y - x ∈ L := by
    have hcount := Twenty.sum_losses_eq L E
    rw [hEqL, hv] at h
    simp only [card_empty, Nat.zero_sub, sum_const_zero, add_zero, he] at h
    have hprod : q * (L.card - q) + q ^ 2 = L.card * q := by
      rw [pow_two, ← Nat.mul_add, Nat.sub_add_cancel (show q ≤ L.card by omega), Nat.mul_comm]
    rw [he] at hcount
    have hle := score_le_mul_card L E
    rw [he] at hle
    have hscore : shiftTripleCount L E = E.card ^ 2 := by rw [he]; omega
    have hzero : (∑ a ∈ univ \ L, shiftCount E a) = 0 := by
      have hall := sum_sdiff (f := shiftCount E) (subset_univ L)
      have hu := shiftTripleCount_univ E
      rw [shiftTripleCount_eq_sum_shiftCount] at hu hscore
      omega
    intro x hx y hy
    by_contra hmiss
    have ha : y - x ∈ (univ : Finset (Ambient n)) \ L := mem_sdiff.mpr ⟨mem_univ _, hmiss⟩
    have hle := single_le_sum (f := shiftCount E) (fun _ _ => Nat.zero_le _) ha
    rw [hzero] at hle
    have hmem : x ∈ E.filter (fun z => y - x + z ∈ E) :=
      mem_filter.mpr ⟨hx, by simpa only [sub_add_cancel] using hy⟩
    have hpos : 0 < shiftCount E (y - x) := card_pos.mpr ⟨x, hmem⟩
    omega
  refine ⟨f, hfL, hf, ?_⟩
  rcases hlow.2 hEqL with ⟨he, hv⟩ | ⟨he, hv⟩
  · have hc : B.card % 81 = q := by
      have hv' : Y.card = 0 := by simp [hv]
      omega
    simp only [ite_eq_left hc]
    exact ⟨he, hv, hdiff X Y he hv hsumL, houtside⟩
  · have hc : B.card % 81 ≠ q := by
      have hv' : X.card = 0 := by simp [hv]
      omega
    simp only [ite_eq_right hc]
    exact ⟨he, hv, hdiff Y X he hv (hsumL.trans (add_comm _ _)), houtside⟩

private theorem card_le_ambient {n : ℕ} (B : Finset (Ambient n)) : B.card ≤ 3 ^ n :=
  B.card_le_univ.trans_eq (by simp [ZMod.card])

private theorem lt_ambient_of_residue {n t : ℕ} (hn : 4 ≤ n) (ht : t ≤ 3 ^ n)
    (hlo : 20 ≤ min (t % 81) (81 - t % 81)) : t < 3 ^ n := by
  have hgrid : 81 ∣ 3 ^ n := ⟨3 ^ (n - 4), by
    change 3 ^ n = 3 ^ 4 * 3 ^ (n - 4)
    rw [← pow_add, show 4 + (n - 4) = n by omega]⟩
  exact lt_of_le_of_ne ht (fun h => by
    have hzero : t % 81 = 0 := Nat.mod_eq_zero_of_dvd (h.symm ▸ hgrid)
    omega)

private theorem ambient_rank {n s : ℕ} (hs : 27 ≤ s) (hfeas : s ≤ 3 ^ n) :
    4 ≤ n ∨ (n = 3 ∧ s = 27) := by
  by_cases hn : 4 ≤ n
  · exact Or.inl hn
  have hn' : 3 ≤ n := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 3) (show n ≤ 2 by omega)
    omega
  have h : n = 3 := by omega
  subst n
  exact Or.inr ⟨rfl, by omega⟩

private theorem rankThree_count {t : ℕ} (ht : t ≤ 3 ^ 3)
    (A B : Finset (Ambient 3)) (hA : A.card = 27) (hB : B.card = t) :
    shiftTripleCount A B = 27 * t - min (t % 81) (81 - t % 81) *
      (27 - min (t % 81) (81 - t % 81)) := by
  have hfull : A = univ := eq_of_subset_of_card_le (subset_univ _) (by simp [ZMod.card, hA])
  have hq : min (t % 81) (81 - t % 81) = t := by
    rw [Nat.mod_eq_of_lt (show t < 81 by omega), min_eq_left (by omega)]
  rw [hfull, shiftTripleCount_univ, hB, hq, Nat.mul_sub, Nat.mul_comm t 27]
  have hle := Nat.mul_le_mul_left t (show t ≤ 27 by omega)
  rw [Nat.mul_comm t 27] at hle
  rw [pow_two]
  omega

private theorem upper_twenty_to_twenty_two {n : ℕ} (A B : Finset (Ambient n)) (hA : 27 ≤ A.card)
    (hlo : 20 ≤ min (B.card % 81) (81 - B.card % 81))
    (hhi : min (B.card % 81) (81 - B.card % 81) ≤ 22) :
    shiftTripleCount A B ≤ A.card * B.card -
      min (B.card % 81) (81 - B.card % 81) * (A.card - min (B.card % 81) (81 - B.card % 81)) := by
  rcases ambient_rank hA (card_le_ambient A) with hn | ⟨rfl, hs⟩
  · have ht := lt_ambient_of_residue hn (card_le_ambient B) hlo
    have he := endpoint27_add_loss_of_le_twentyseven (t := B.card) (by omega) rfl
    exact upper_of_many_low_of_card A B hA (by omega)
      (fun S hS => loss_at_least_on_27_of_endpoint B S hn ht hS he)
      (fun h => (loss_of_many_low_twenty_to_twenty_two A B hn hlo hhi rfl h).1)
  · rw [rankThree_count (card_le_ambient B) A B hs rfl, hs]

/-- The attained natural maximum at residue distances twenty through twenty-two. -/
theorem greatest_ordered_triple_count_twenty_to_twenty_two {n s t : ℕ}
    (hs : 27 ≤ s) (hs' : s ≤ 81) (hfeas : s ≤ 3 ^ n)
    (ht : t ≤ 3 ^ n)
    (hlo : 20 ≤ min (t % 81) (81 - t % 81))
    (hhi : min (t % 81) (81 - t % 81) ≤ 22) :
    IsGreatest
      {k : ℕ | ∃ A B : Finset (Fin n → ZMod 3), A.card = s ∧ B.card = t ∧
        ((A ×ˢ B ×ˢ B).filter fun p => p.1 + p.2.1 = p.2.2).card = k}
      (s * t - min (t % 81) (81 - t % 81) * (s - min (t % 81) (81 - t % 81))) := by
  constructor
  · rcases ambient_rank hs hfeas with hn | ⟨rfl, rfl⟩
    · have ht' := lt_ambient_of_residue hn ht hlo
      by_cases h : s = 27
      · subst s
        have he := endpoint27_add_loss_of_le_twentyseven (t := t) (by omega) rfl
        have hmax := result_24_to_27_all_residues hn (s := 27) (by decide) le_rfl ht'
        rw [← endpoint_eq_published _ _ (by decide)] at hmax
        have hf : TwentyFourToTwentySeven.endpoint 27 t =
            27 * t - min (t % 81) (81 - t % 81) * (27 - min (t % 81) (81 - t % 81)) := by
          omega
        exact hf ▸ hmax.1
      · exact attainment hn (by omega) hs' ht' (by omega) rfl
    · obtain ⟨B, _, hB⟩ := exists_subset_card_eq (s := (univ : Finset (Ambient 3))) (by
        simpa [ZMod.card] using ht)
      exact ⟨univ, B, by simp [ZMod.card], hB, rankThree_count ht univ B (by simp [ZMod.card]) hB⟩
  · rintro k ⟨A, B, rfl, rfl, rfl⟩
    exact upper_twenty_to_twenty_two A B hs hlo hhi

/-- The signed expression in Problem 7.1 on the 81-point slice
at residue distances twenty through twenty-two. -/
theorem problem_7_1_twenty_to_twenty_two {n s t : ℕ}
    (hs : 27 ≤ s) (hs' : s ≤ 81) (hfeas : s ≤ 3 ^ n) (ht : t ≤ 3 ^ n)
    (hlo : 20 ≤ min (t % 81) (81 - t % 81))
    (hhi : min (t % 81) (81 - t % 81) ≤ 22) :
    let r := t % 81
    IsGreatest
      {k : ℤ | ∃ A B : Finset (Fin n → ZMod 3), A.card = s ∧ B.card = t ∧
        (((A ×ˢ B ×ˢ B).filter fun p => p.1 + p.2.1 = p.2.2).card : ℤ) = k}
      ((s : ℤ) * ((t : ℤ) - r) + (r : ℤ) ^ 2 -
        (81 - (s : ℤ)) * max 0 (max ((r : ℤ) - 27) (2 * (r : ℤ) - 81))) := by
  intro r
  have hmax := greatest_ordered_triple_count_twenty_to_twenty_two hs hs' hfeas ht hlo hhi
  rw [publishedInteger_eq_cast_of_le_twentyseven_of_le (by omega) (rfl : t % 81 = r) rfl (by omega)]
  constructor
  · obtain ⟨A, B, hA, hB, hcount⟩ := hmax.1
    exact ⟨A, B, hA, hB, congrArg (fun k : ℕ => (k : ℤ)) hcount⟩
  · rintro k ⟨A, B, hA, hB, rfl⟩
    exact_mod_cast hmax.2 ⟨A, B, hA, hB, rfl⟩

namespace Endpoint

export LowResidues (card_le_ambient lt_ambient_of_residue ambient_rank rankThree_count)

end Endpoint

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues
