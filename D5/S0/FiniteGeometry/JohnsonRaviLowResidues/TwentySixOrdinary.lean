/- GID: D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixOrdinary
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixOrdinary
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixLoss.low_loss26; instance=D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixOrdinary.ordinaryPartitionCost26
   digest: Ordinary and horizontal wrapped loss at residue distance twenty-six. -/

import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixEditProfile

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Edit

open Finset Module TwentyFourToTwentySeven TwentyFourToTwentySeven.FiberOccupancy
open Endpoint QuotientLoss WeightedBasis WrappedFibers CappedAxes
open scoped BigOperators symmDiff Classical

attribute [local instance] submoduleFintype

/-- Partition lower bound on total occupancies up to 63. -/
def ordinaryPartitionCost26 (total : ℕ) : ℕ :=
  (#[0, 4, 7, 9, 12, 14, 15, 17, 18, 18, 21, 23, 24, 26, 27, 27, 28, 28, 27, 29, 30, 30, 31, 31, 30, 30, 33, 35, 34, 36, 37, 35, 36, 36, 38, 38, 36, 38, 39, 39, 40, 44, 47, 49, 52, 54, 55, 57, 57, 58, 60, 63, 64, 64, 63, 65, 65, 66, 66, 67, 66, 66, 68, 69] : Array ℕ).getD total 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem ordinary_partition_step (j : Fin 41) (w : Fin 64) :
    j.val + w.val ≤ 63 →
      ordinaryPartitionCost26 (j.val + w.val) ≤ cap25Cost j.val + ordinaryPartitionCost26 w.val := by
  revert j w
  decide +kernel

private theorem ordinary_partition_le_sum {ι : Type*} (S : Finset ι) (z : ι → ℕ)
    (hz : ∀ w ∈ S, z w ≤ 40) (ht : (∑ w ∈ S, z w) ≤ 63) :
    ordinaryPartitionCost26 (∑ w ∈ S, z w) ≤ ∑ w ∈ S, cap25Cost (z w) := by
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
    (E : Finset (Ambient n)) (hE : E.card ≤ 63)
    (hcap : ∀ w, (productFiber (coordinates H).toAddEquiv E w).card ≤ 40) :
    ordinaryPartitionCost26 E.card ≤
      ∑ w, cap25Cost (productFiber (coordinates H).toAddEquiv E w).card := by
  let e := (coordinates H).toAddEquiv
  have hcard := card_eq_sum_productFibers e E
  rw [hcard]
  exact ordinary_partition_le_sum univ _ (fun w _ => hcap w) (hcard ▸ hE)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- The cap-25 budget leaves the ordinary overlap estimate exactly one edit size to resolve. -/
private theorem ordinary_numeric {y l : ℕ} (he : 26 + 2 * y ≤ 100)
    (hprice : ordinaryPartitionCost26 (y + 26) + ordinaryPartitionCost26 y ≤ 100)
    (hl : 28 ≤ l) :
    (676 + l * (2 * y) < editOverlapCap l (y + 26) + editOverlapCap l y) ↔
      y = 28 ∧ l ≤ 53 := by
  by_cases hlarge : y + 26 ≤ l
  · have hpair : editOverlapCap l (y + 26) + editOverlapCap l y ≤
        676 + (y + 26) * (2 * y) := by
      calc
        _ ≤ (y + 26) ^ 2 + y ^ 2 := Nat.add_le_add (min_le_left _ _) (min_le_left _ _)
        _ = _ := by ring
    have hmul := Nat.mul_le_mul_right (2 * y) hlarge
    omega
  · have hc : ∀ (j : Fin 38) (i : Fin 36),
        let y := j.val
        let l := 28 + i.val
        ordinaryPartitionCost26 (y + 26) + ordinaryPartitionCost26 y ≤ 100 →
        ((676 + l * (2 * y) < editOverlapCap l (y + 26) + editOverlapCap l y) ↔
          y = 28 ∧ l ≤ 53) := by decide +kernel
    have hr := hc ⟨y, by omega⟩ ⟨l - 28, by omega⟩
    dsimp only at hr
    rw [show 28 + (l - 28) = l by omega] at hr
    exact hr hprice

theorem wrapped26_horizontal_loss {n : ℕ} {H : Submodule F (Ambient n)}
    (L X : Finset (Ambient n)) (hH : Nat.card H = 81)
    (hL : ∀ a ∈ L, a ∈ H) (hlarge : 28 ≤ L.card)
    (hxlo : 55 ≤ X.card) (hxhi : X.card ≤ 80)
    (hcap : ∀ w, (productFiber (coordinates H).toAddEquiv X w).card ≤ 40) :
    68 + 42 * (L.card - 28) ≤ ∑ a ∈ L, (X.card - shiftCount X a) := by
  let e := (coordinates H).toAddEquiv
  let z := fun w => (productFiber e X w).card
  let m := ∑ w, min (z w) 27
  let d := TwentyFourToTwentySeven.deficit 27 (X.card : ZMod 27)
  have h := horizontal_deficit_le L X hH hL hlarge hcap
  change d + (L.card - 27) * m ≤ _ at h
  classical
  let heavy := univ.filter fun w => 27 < z w
  have hsplit : X.card ≤ m + 13 * heavy.card := by
    calc
      X.card = ∑ w, z w := card_eq_sum_productFibers e X
      _ ≤ ∑ w, (min (z w) 27 + if 27 < z w then 13 else 0) := by
        apply sum_le_sum
        intro w _
        have hw : z w ≤ 40 := hcap w
        split <;> omega
      _ = m + 13 * heavy.card := by
        rw [sum_add_distrib, ← sum_filter]
        simp [m, heavy, Nat.mul_comm]
  have hheavy : 27 * heavy.card ≤ m := by
    calc
      _ = ∑ _ ∈ heavy, (27 : ℕ) := by simp [Nat.mul_comm]
      _ = ∑ w ∈ heavy, min (z w) 27 := by
        apply sum_congr rfl
        intro w hw
        have hz : 27 < z w := (mem_filter.mp hw).2
        rw [min_eq_right hz.le]
      _ ≤ m := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  have hm : 42 ≤ m := by omega
  have hc : ∀ j : Fin 26,
      26 ≤ TwentyFourToTwentySeven.deficit 27 ((55 + j.val : ℕ) : ZMod 27) := by decide +kernel
  have hd := hc ⟨X.card - 55, by omega⟩
  change 26 ≤ TwentyFourToTwentySeven.deficit 27 ((55 + (X.card - 55) : ℕ) : ZMod 27) at hd
  rw [show 55 + (X.card - 55) = X.card by omega] at hd
  change 26 ≤ d at hd
  have hscale := Nat.mul_le_mul_left (L.card - 28) hm
  rw [Nat.mul_comm 42 (L.card - 28)]
  rw [show L.card - 27 = 1 + (L.card - 28) by omega, Nat.add_mul, one_mul] at h
  omega

/-- The horizontal geometry closes the troublesome ordinary masses. -/
private theorem ordinary_exception_horizontal {n : ℕ} {H : Submodule F (Ambient n)}
    (L X Y : Finset (Ambient n)) (hH : Nat.card H = 81)
    (hL : ∀ a ∈ L, a ∈ H) (hlarge : 28 ≤ L.card)
    (hx : X.card = 54) (hy : Y.card = 28)
    (hcapX : ∀ w, (productFiber (coordinates H).toAddEquiv X w).card ≤ 40)
    (hcapY : ∀ w, (productFiber (coordinates H).toAddEquiv Y w).card ≤ 40) :
    26 * (L.card - 26) ≤ (∑ a ∈ L, (X.card - shiftCount X a)) +
      ∑ a ∈ L, (Y.card - shiftCount Y a) := by
  let e := (coordinates H).toAddEquiv
  let mx := ∑ w, min (productFiber e X w).card 27
  let my := ∑ w, min (productFiber e Y w).card 27
  have hm (E : Finset (Ambient n))
      (hcap : ∀ w, (productFiber e E w).card ≤ 40) :
      E.card ≤ 2 * ∑ w, min (productFiber e E w).card 27 := by
    rw [card_eq_sum_productFibers e E, mul_sum]
    exact sum_le_sum fun w _ => by have hh := hcap w; omega
  have hmx : 27 ≤ mx := by have hh := hm X hcapX; omega
  have hmy : 14 ≤ my := by have hh := hm Y hcapY; omega
  have hX := horizontal_deficit_le L X hH hL hlarge hcapX
  have hY := horizontal_deficit_le L Y hH hL hlarge hcapY
  have hdy : TwentyFourToTwentySeven.deficit 27 (Y.card : ZMod 27) = 26 := by rw [hy]; decide
  rw [hdy] at hY
  change 26 + (L.card - 27) * my ≤ _ at hY
  have hxmul := Nat.mul_le_mul_left (L.card - 27) hmx
  have hymul := Nat.mul_le_mul_left (L.card - 27) hmy
  change _ + (L.card - 27) * mx ≤ _ at hX
  rw [Nat.mul_comm (L.card - 27) 27] at hxmul
  rw [Nat.mul_comm (L.card - 27) 14] at hymul
  rw [show L.card - 26 = (L.card - 27) + 1 by omega, Nat.mul_add, Nat.mul_one,
      Nat.mul_comm 26 (L.card - 27)]
  have hm26 := Nat.mul_le_mul_left (L.card - 27) (show 26 ≤ mx from hmx.trans' (by decide))
  omega

/-- At the exceptional masses the smaller sign occupies a single quotient fiber. -/
private theorem ordinary_exception_single_fiber {n : ℕ} {H : Submodule F (Ambient n)}
    (X Y : Finset (Ambient n)) (hx : X.card = 54) (hy : Y.card = 28)
    (hcapX : ∀ w, (productFiber (coordinates H).toAddEquiv X w).card ≤ 40)
    (hcapY : ∀ w, (productFiber (coordinates H).toAddEquiv Y w).card ≤ 40)
    (hp : (∑ w, cap25Cost (productFiber (coordinates H).toAddEquiv X w).card) +
      (∑ w, cap25Cost (productFiber (coordinates H).toAddEquiv Y w).card) ≤ 100) :
    ∃ w, (productFiber (coordinates H).toAddEquiv Y w).card = 28 := by
  classical
  let e := (coordinates H).toAddEquiv
  let z := fun w => (productFiber e Y w).card
  have hpriceX := ordinary_partition_edits (H := H) X (by omega) hcapX
  rw [hx] at hpriceX
  change 63 ≤ _ at hpriceX
  have hsum : ∑ w, z w = 28 := (card_eq_sum_productFibers e Y).symm.trans hy
  have hsome : ∃ w, 0 < z w := by
    by_contra! hh
    simp [show ∀ w, z w = 0 from fun w => Nat.eq_zero_of_le_zero (hh w)] at hsum
  obtain ⟨w, hw⟩ := hsome
  refine ⟨w, ?_⟩
  have hesplit : (∑ v ∈ univ.erase w, z v) + z w = 28 := by
    rw [sum_erase_add _ _ (mem_univ w), hsum]
  have hcsplit : (∑ v ∈ univ.erase w, cap25Cost (z v)) + cap25Cost (z w) =
      ∑ v, cap25Cost (z v) := sum_erase_add _ _ (mem_univ w)
  have hrest := ordinary_partition_le_sum (univ.erase w) z (fun v _ => hcapY v)
    (by omega)
  have hcheck : ∀ i : Fin 27,
      39 ≤ cap25Cost (i.val+1) + ordinaryPartitionCost26 (28-(i.val+1)) := by decide +kernel
  change z w = 28
  by_contra hne
  have hbound := hcheck ⟨z w - 1, by omega⟩
  dsimp only at hbound
  rw [show z w - 1 + 1 = z w by omega,
    show 28 - z w = ∑ v ∈ univ.erase w, z v by omega] at hbound
  change _ + (∑ v, cap25Cost (z v)) ≤ 100 at hp
  omega

private theorem ordinary_exception_forces_horizontal {n : ℕ} {H : Submodule F (Ambient n)}
    (L Y : Finset (Ambient n)) (hy : Y.card = 28)
    (hcap : ∀ w, (productFiber (coordinates H).toAddEquiv Y w).card ≤ 40)
    (hsingle : ∃ w, (productFiber (coordinates H).toAddEquiv Y w).card = 28)
    (hloss : ∀ a ∈ L, Y.card - shiftCount Y a ≤ 25) :
    ∀ a ∈ L, a ∈ H := by
  classical
  let e := (coordinates H).toAddEquiv
  let z := fun w => (productFiber e Y w).card
  obtain ⟨w, hw⟩ := hsingle
  change z w = 28 at hw
  have hsum : ∑ v, z v = 28 := (card_eq_sum_productFibers e Y).symm.trans hy
  have hother (v : _) (hv : v ≠ w) : z v = 0 := by
    have h1 := sum_erase_add (s := univ) z (mem_univ w)
    have h2 := single_le_sum (f := z) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hv, mem_univ v⟩)
    omega
  intro a ha
  by_contra han
  obtain ⟨i, j, k, hij, hik, hjk, hord, htail, hh⟩ := exists_wrapped_top_three H Y a han hcap
  change z k ≤ z j ∧ z j ≤ z i ∧ z i ≤ 40 at hord
  change (∀ v, v ∉ ({i,j,k} : Finset _) → z v ≤ z k) at htail
  have hmax : 28 ≤ z i := by
    by_cases hmem : w ∈ ({i,j,k} : Finset _)
    · simp only [mem_insert, mem_singleton] at hmem
      rcases hmem with hi | hj | hk
      · simpa only [hi] using hw.symm.le
      · have he : z j = 28 := hj ▸ hw
        omega
      · have he : z k = 28 := hk ▸ hw
        omega
    · have hh' := htail w hmem
      omega
  have hi : i = w := by
    by_contra hne
    have he := hother i hne
    omega
  have hk := hother k (hi ▸ hik.symm)
  have hh' := hh a han
  change z i - z k ≤ Y.card - shiftCount Y a at hh'
  have ht := hloss a ha
  omega

theorem ordinary26_loss {n : ℕ} {H : Submodule F (Ambient n)}
    (L X Y : Finset (Ambient n)) (hH : Nat.card H = 81)
    (hlarge : 28 ≤ L.card) (hord : X.card = Y.card + 26) (hedit : X.card + Y.card ≤ 100)
    (hxcap : ∀ w, (productFiber (coordinates H).toAddEquiv X w).card ≤ 40)
    (hcost : (∑ w, cap25Cost (productFiber (coordinates H).toAddEquiv X w).card) +
      (∑ w, cap25Cost (productFiber (coordinates H).toAddEquiv Y w).card) ≤ 100)
    (hloss : ∀ a ∈ L, Y.card - shiftCount Y a ≤ 25) :
    26 * (L.card - 26) ≤ (∑ a ∈ L, (X.card - shiftCount X a)) +
      ∑ a ∈ L, (Y.card - shiftCount Y a) := by
  have hpow : 81 ≤ 3 ^ n := by
    have hcard := Nat.card_le_card_of_injective (fun a : H => (a : Ambient n))
      Subtype.val_injective
    rw [hH] at hcard
    simpa [Nat.card_eq_fintype_card, Fintype.card_fun] using hcard
  have hn : 4 ≤ n := by
    by_contra! h
    have hp := Nat.pow_le_pow_right (by decide : 0 < 3) (show n ≤ 3 by omega)
    omega
  have hycap w : (productFiber (coordinates H).toAddEquiv Y w).card ≤ 40 := by
    have hle : (productFiber (coordinates H).toAddEquiv Y w).card ≤ Y.card := by
      rw [card_eq_sum_productFibers (coordinates H).toAddEquiv Y]
      exact Finset.single_le_sum (f := fun u => (productFiber (coordinates H).toAddEquiv Y u).card)
        (fun _ _ => Nat.zero_le _) (mem_univ w)
    omega
  have hX := edit_overlap_le L X hn (by omega) (by omega)
  have hY := edit_overlap_le L Y hn (by omega) (by omega)
  have hx := ordinary_partition_edits (H := H) X (by omega) hxcap
  have hy := ordinary_partition_edits (H := H) Y (by omega) hycap
  have hprice := (Nat.add_le_add hx hy).trans hcost
  rw [hord] at hprice hX
  have hc := ordinary_numeric (by omega : 26 + 2 * Y.card ≤ 100) hprice hlarge
  by_cases hbad : Y.card = 28 ∧ L.card ≤ 53
  · have hx54 : X.card = 54 := by omega
    have hsingle := ordinary_exception_single_fiber X Y hx54 hbad.1 hxcap hycap hcost
    exact ordinary_exception_horizontal L X Y hH
      (ordinary_exception_forces_horizontal L Y hbad.1 hycap hsingle hloss)
      hlarge hx54 hbad.1 hxcap hycap
  · have hscore := Nat.le_of_not_gt (fun hh => hbad (hc.mp hh))
    have hsumX := Twenty.sum_losses_eq L X
    have hsumY := Twenty.sum_losses_eq L Y
    rw [shiftTripleCount_eq_sum_shiftCount] at hsumX hsumY
    have hsum : L.card * X.card + L.card * Y.card =
        L.card * 26 + L.card * (2 * Y.card) := by rw [hord]; ring
    have hqsum : 26 * (L.card - 26) + 676 = L.card * 26 := by
      rw [Nat.mul_sub, Nat.mul_comm 26 L.card]
      omega
    omega


end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Edit
