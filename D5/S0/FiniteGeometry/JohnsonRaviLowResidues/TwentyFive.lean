/- GID: D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFive
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFive
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Attained Johnson–Ravi Problem 7.1 maxima at residue distance twenty-five. -/

import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFiveStability
import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFiveWrapped

section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance25.Ordinary

open Finset Module TwentyFourToTwentySeven TwentyFourToTwentySeven.FiberOccupancy
open Endpoint QuotientLoss WeightedBasis WrappedFibers CappedAxes
open scoped BigOperators symmDiff Classical

attribute [local instance] submoduleFintype

private def cap24Cost (z : ℕ) : ℕ :=
  (#[0, 4, 7, 9, 12, 14, 15, 17, 18, 18, 21, 23, 24, 26, 27, 27, 28, 28, 27, 29, 30, 30, 31, 31, 30, 33, 35, 35, 37, 38, 37, 38, 38, 36, 38, 38, 36, 38, 39, 39, 40] : Array ℕ).getD z 0

private def sliceBound (a b c : ℕ) : ℕ :=
  let Q := profileThree a + profileThree b + profileThree c
  max (profileFour (a + b + c)) (max (Q + spread a b c) ((4 * Q + 2) / 3))

-- Each row enumerates just the sorted triples satisfying the size and spread bounds.
private def sliceRow (a : ℕ) : Bool :=
  (List.range (min 27 ((40 - a) / 2) + 1 - a)).all fun i =>
    let b := a + i
    (List.range (min 27 (min (a + 24) (40 - a - b)) + 1 - b)).all fun j =>
      let c := b + j
      decide (cap24Cost (a + b + c) ≤ sliceBound a b c)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
-- Check the bounded rows with kernel reduction.
private theorem sliceRow_true (a : Fin 14) :
    sliceRow a.val = true := by
  revert a
  decide +kernel

private theorem slice_certificate_ordered {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (hc : c ≤ 27) (hsize : a + b + c ≤ 40) (hspread : spread a b c ≤ 24) :
    cap24Cost (a + b + c) ≤ sliceBound a b c := by
  have hca : c - a ≤ 24 := by
    simpa [spread, max_eq_right hab, max_eq_right hbc, min_eq_left hab, min_eq_left hbc]
      using hspread
  have h := sliceRow_true ⟨a, by omega⟩
  simp only [sliceRow] at h
  have hb := List.all_eq_true.mp h (b - a) (List.mem_range.mpr (by omega))
  rw [show a + (b - a) = b by omega] at hb
  have hc' := List.all_eq_true.mp hb (c - b) (List.mem_range.mpr (by omega))
  rw [show b + (c - b) = c by omega] at hc'
  exact of_decide_eq_true hc'

private theorem slice_certificate {a b c : ℕ} (ha : a ≤ 27) (hb : b ≤ 27) (hc : c ≤ 27)
    (hsize : a + b + c ≤ 40) (hspread : spread a b c ≤ 24) :
    cap24Cost (a + b + c) ≤ sliceBound a b c := by
  have permute (x y z : ℕ) (hxy : x ≤ y) (hyz : y ≤ z) (hz : z ≤ 27)
      (ht : x + y + z = a + b + c) (hs : spread x y z = spread a b c)
      (hp : profileThree x + profileThree y + profileThree z =
        profileThree a + profileThree b + profileThree c) :
      cap24Cost (a + b + c) ≤ sliceBound a b c := by
    have h := slice_certificate_ordered hxy hyz hz (ht ▸ hsize) (hs ▸ hspread)
    unfold sliceBound at h ⊢
    simpa only [ht, hs, hp] using h
  rcases (show (a ≤ b ∧ b ≤ c) ∨ (a ≤ c ∧ c ≤ b) ∨ (b ≤ a ∧ a ≤ c) ∨
    (b ≤ c ∧ c ≤ a) ∨ (c ≤ a ∧ a ≤ b) ∨ (c ≤ b ∧ b ≤ a) by omega) with
    ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact slice_certificate_ordered h₁ h₂ hc hsize hspread
  · apply permute a c b h₁ h₂ hb
    all_goals (try unfold spread); ac_rfl
  · apply permute b a c h₁ h₂ hc
    all_goals (try unfold spread); ac_rfl
  · apply permute b c a h₁ h₂ ha
    all_goals (try unfold spread); ac_rfl
  · apply permute c a b h₁ h₂ hb
    all_goals (try unfold spread); ac_rfl
  · apply permute c b a h₁ h₂ ha
    all_goals (try unfold spread); ac_rfl

private theorem cap24Cost_le_of_last_largest (B : Finset (Ambient 4)) (hsize : B.card ≤ 40)
    (hcap : spread (coordinateSlice B 0).card (coordinateSlice B 1).card
      (coordinateSlice B 2).card ≤ 24)
    (hmax : ∀ i : Fin 4, B.card - shiftCount B (coordinateAxis i) ≤
      B.card - shiftCount B (coordinateAxis (Fin.last 3))) :
    cap24Cost B.card ≤ basisLoss B coordinateAxis := by
  let S := coordinateSlice B
  let Q := profileThree (S 0).card + profileThree (S 1).card + profileThree (S 2).card
  let spread' := spread (S 0).card (S 1).card (S 2).card
  let D := basisLoss B coordinateAxis
  let ell := B.card - shiftCount B (coordinateAxis (Fin.last 3))
  have hcard : B.card = (S 0).card + (S 1).card + (S 2).card := by
    rw [card_eq_sum_productFibers (splitLast 3), ternary_sum]
  have hspread : spread' ≤ ell := lastAxis_loss_ge_spread B
  have hQ : Q + ell ≤ D := by
    have hpieces :
        basisLoss B (fun i : Fin 3 => coordinateAxis i.castSucc) =
          basisLoss (S 0) coordinateAxis + basisLoss (S 1) coordinateAxis +
            basisLoss (S 2) coordinateAxis := by
      rw [basisLoss_eq_sum_fibers (splitLast 3) B _ coordinateAxis splitLast_castSucc, ternary_sum]
    have hsplit : D = basisLoss B (fun i : Fin 3 => coordinateAxis i.castSucc) + ell :=
      Fin.sum_univ_castSucc _
    have h₀ : profileThree (S 0).card ≤ basisLoss (S 0) coordinateAxis :=
      coordinateBasisLoss_three (S 0)
    have h₁ : profileThree (S 1).card ≤ basisLoss (S 1) coordinateAxis :=
      coordinateBasisLoss_three (S 1)
    have h₂ : profileThree (S 2).card ≤ basisLoss (S 2) coordinateAxis :=
      coordinateBasisLoss_three (S 2)
    rw [hsplit, hpieces]
    dsimp only [Q]
    omega
  have hD : D ≤ 4 * ell := by
    calc
      D ≤ ∑ _ : Fin 4, ell := sum_le_sum fun i _ => hmax i
      _ = _ := by simp
  have hp := coordinateBasisLoss_four B
  rw [hcard] at hp ⊢
  have hcert := slice_certificate (slice_card_bound B 0) (slice_card_bound B 1)
    (slice_card_bound B 2) (hcard ▸ hsize) hcap
  apply hcert.trans
  change max _ (max (Q + spread') ((4 * Q + 2) / 3)) ≤ D
  exact max_le hp (max_le (by omega) (by omega))

private theorem cap24Cost_le_basisLoss (B : Finset (Ambient 4))
    (hsize : B.card ≤ 40)
    (hcap : ∀ i, axisLoss B i ≤ 24) : cap24Cost B.card ≤ basisLoss B coordinateAxis := by
  obtain ⟨i, _, hi⟩ := exists_mem_eq_sup univ
    (univ_nonempty : (univ : Finset (Fin 4)).Nonempty) (axisLoss B)
  let T := B.map (axisToLast i).toEquiv.toEmbedding
  have hcard : T.card = B.card := card_map _
  have hlast : axisLoss T (Fin.last 3) = axisLoss B i := by rw [axisLoss_move, Equiv.swap_apply_left]
  have hspread := (lastAxis_loss_ge_spread T).trans (hlast.symm ▸ hcap i)
  have h := cap24Cost_le_of_last_largest T (hcard ▸ hsize) hspread
    (fun j => by
      change axisLoss T j ≤ axisLoss T (Fin.last 3)
      rw [axisLoss_move, hlast, ← hi]
      exact le_sup (mem_univ _))
  rw [hcard] at h
  refine h.trans_eq ?_
  change (∑ j, axisLoss T j) = ∑ j, axisLoss B j
  simp only [T, axisLoss_move]
  exact Equiv.sum_comp (Equiv.swap (Fin.last 3) i) (axisLoss B)

/-- The cap-specific charges for the two majority edits add within the original
basis loss, using the predecessor's directional decomposition. -/
private theorem cap24_edit_budget {n : ℕ} (B : Finset (Ambient n))
    (f : Fin 4 → Ambient n) (hf : LinearIndependent F f)
    (hbasis : ∀ i, B.card - shiftCount B (f i) ≤ 24) :
    let H := Submodule.span F (Set.range f)
    let C := majorityRound H B
    let e := (coordinates H).toAddEquiv
    (∑ w, cap24Cost (productFiber e (B \ C) w).card) +
      (∑ w, cap24Cost (productFiber e (C \ B) w).card) ≤
      ∑ i, (B.card - shiftCount B (f i)) := by
  intro H C e
  let X := fun w => productFiber e (B \ C) w
  let Y := fun w => productFiber e (C \ B) w
  let loss := fun (D : Finset H) i => D.card - shiftCount D (basisDirection f i)
  have hprev := capped_edit_fiber_profile B f hf
  have hsplit (i : Fin 4) :
      B.card - shiftCount B (f i) = ∑ w, (loss (X w) i + loss (Y w) i) := hprev.1 i
  have hpart (w) (i : Fin 4) : loss (X w) i + loss (Y w) i ≤ B.card - shiftCount B (f i) :=
    (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ w)).trans_eq (hsplit i).symm
  have charge (E : Finset (Ambient n)) (w) (hsize : (productFiber e E w).card ≤ 40)
      (hcap : ∀ i, loss (productFiber e E w) i ≤ 24) :
      cap24Cost (productFiber e E w).card ≤ ∑ i, loss (productFiber e E w) i := by
    let T := (productFiber e E w).map (Module.Basis.span hf).equivFun.toEquiv.toEmbedding
    have hcard : T.card = (productFiber e E w).card := card_map _
    have haxis := (spanFiber_transport_axis E f hf w).2.2
    have h := cap24Cost_le_basisLoss T (hcard ▸ hsize)
      (fun i => (haxis i).trans_le (hcap i))
    rw [hcard] at h
    exact h.trans_eq (sum_congr rfl fun i _ => haxis i)
  have hsize (w) : (X w).card + (Y w).card ≤ 40 := (hprev.2.1 w).2.1
  change (∑ w, cap24Cost (X w).card) + (∑ w, cap24Cost (Y w).card) ≤ _
  have hsum := sum_congr (s₁ := (univ : Finset (Fin 4))) rfl (fun i _ => hsplit i)
  rw [← sum_add_distrib, hsum, sum_comm]
  refine sum_le_sum fun w _ => ?_
  rw [sum_add_distrib]
  exact Nat.add_le_add
    (charge (B \ C) w (by have := hsize w; change (X w).card ≤ 40; omega)
      (fun i => (Nat.le_add_right _ _).trans ((hpart w i).trans (hbasis i))))
    (charge (C \ B) w (by have := hsize w; change (Y w).card ≤ 40; omega)
      (fun i => (Nat.le_add_left _ _).trans ((hpart w i).trans (hbasis i))))

/-- Partition lower bound on total occupancies up to 60. -/
private def ordinaryPartitionCost25 (total : ℕ) : ℕ :=
  (#[0, 4, 7, 9, 12, 14, 15, 17, 18, 18, 21, 23, 24, 26, 27, 27, 28, 28, 27, 29, 30, 30, 31, 31, 30, 33, 35, 35, 37, 38, 37, 38, 38, 36, 38, 38, 36, 38, 39, 39, 40, 44, 47, 49, 52, 54, 55, 57, 57, 58, 61, 63, 64, 64, 63, 65, 66, 66, 67, 67, 66] : Array ℕ).getD total 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem ordinary_partition_step (j : Fin 41) (w : Fin 61) :
    j.val + w.val ≤ 60 →
      ordinaryPartitionCost25 (j.val + w.val) ≤ cap24Cost j.val + ordinaryPartitionCost25 w.val := by
  revert j w
  decide +kernel

private theorem ordinary_partition_le_sum {ι : Type*} (S : Finset ι) (z : ι → ℕ)
    (hz : ∀ w ∈ S, z w ≤ 40) (ht : (∑ w ∈ S, z w) ≤ 60) :
    ordinaryPartitionCost25 (∑ w ∈ S, z w) ≤ ∑ w ∈ S, cap24Cost (z w) := by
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
    (E : Finset (Ambient n)) (hE : E.card ≤ 60)
    (hcap : ∀ w, (productFiber (coordinates H).toAddEquiv E w).card ≤ 40) :
    ordinaryPartitionCost25 E.card ≤
      ∑ w, cap24Cost (productFiber (coordinates H).toAddEquiv E w).card := by
  let e := (coordinates H).toAddEquiv
  have hcard := card_eq_sum_productFibers e E
  rw [hcard]
  exact ordinary_partition_le_sum univ _ (fun w _ => hcap w) (hcard ▸ hE)

/-- Numerical implication of the cap-24 partition budget, including positive-edit slack. -/
private theorem ordinary25_overlap {y l : ℕ} (he : y + 25 + y ≤ 96)
    (hcost : ordinaryPartitionCost25 (y + 25) + ordinaryPartitionCost25 y ≤ 96) (hl : 28 ≤ l) :
    editOverlapCap l (y + 25) + editOverlapCap l y ≤ 625 + l * (2 * y) ∧
      (0 < y → editOverlapCap l (y + 25) + editOverlapCap l y + 4 ≤ 625 + l * (2 * y)) := by
  have hy : y ≤ 25 := by
    have hc : ∀ j : Fin 36,
        ordinaryPartitionCost25 (j.val + 25) + ordinaryPartitionCost25 j.val ≤ 96 →
        j.val ≤ 25 := by decide +kernel
    exact hc ⟨y, by omega⟩ hcost
  by_cases hx : y + 27 ≤ l
  · have hpair :
        editOverlapCap l (y + 25) + editOverlapCap l y ≤ 625 + (y + 25) * (2 * y) := by
      calc
        _ ≤ (y + 25) ^ 2 + y ^ 2 := Nat.add_le_add (min_le_left _ _) (min_le_left _ _)
        _ = _ := by ring
    have hmul := Nat.mul_le_mul_right (2 * y) hx
    rw [Nat.add_mul] at hmul
    rw [Nat.add_mul] at hpair
    exact ⟨by omega, fun hy0 => by omega⟩
  · have hc : ∀ (j : Fin 26) (k : Fin 24),
        let l := 28 + k.val
        editOverlapCap l (j.val + 25) + editOverlapCap l j.val ≤ 625 + l * (2 * j.val) ∧
          (0 < j.val → editOverlapCap l (j.val + 25) + editOverlapCap l j.val + 4 ≤
            625 + l * (2 * j.val)) := by decide +kernel
    have hc' := hc ⟨y, by omega⟩ ⟨l - 28, by omega⟩
    dsimp only at hc'
    rw [show 28 + (l - 28) = l by omega] at hc'
    exact hc'

private theorem ordinary25_loss {n : ℕ} {H : Submodule F (Ambient n)}
    (L X Y : Finset (Ambient n)) (hn : 4 ≤ n) (hlarge : 28 ≤ L.card)
    (hord : X.card = Y.card + 25)
    (hedit : X.card + Y.card ≤ 96)
    (hcap : ∀ w, (productFiber (coordinates H).toAddEquiv X w).card ≤ 40 ∧
      (productFiber (coordinates H).toAddEquiv Y w).card ≤ 40)
    (hcost : (∑ w, (cap24Cost) (productFiber (coordinates H).toAddEquiv X w).card) +
      (∑ w, (cap24Cost) (productFiber (coordinates H).toAddEquiv Y w).card) ≤ 96) :
    let loss := (∑ a ∈ L, (X.card - shiftCount X a)) + (∑ a ∈ L, (Y.card - shiftCount Y a))
    25 * (L.card - 25) ≤ loss ∧ (0 < Y.card → 25 * (L.card - 25) + 4 ≤ loss) := by
  have hpow : 81 ≤ 3 ^ n := Nat.pow_le_pow_right (by decide : 0 < 3) hn
  have hX := edit_overlap_le L X hn (by omega) (by omega)
  have hY := edit_overlap_le L Y hn (by omega) (by omega)
  have hx := ordinary_partition_edits (H := H) X (by omega) (fun w => (hcap w).1)
  have hy := ordinary_partition_edits (H := H) Y (by omega) (fun w => (hcap w).2)
  have hcost' := (Nat.add_le_add hx hy).trans hcost
  rw [hord] at hcost' hX
  have hc := ordinary25_overlap (by omega : Y.card + 25 + Y.card ≤ _) hcost' hlarge
  have hsumX := Twenty.sum_losses_eq L X
  have hsumY := Twenty.sum_losses_eq L Y
  rw [shiftTripleCount_eq_sum_shiftCount] at hsumX hsumY
  let q := 25
  have hsum : L.card * X.card + L.card * Y.card = L.card * q + L.card * (2 * Y.card) := by
    rw [← Nat.mul_add, show X.card + Y.card = q + 2 * Y.card by omega, Nat.mul_add]
  have hqsum : q * (L.card - q) + q ^ 2 = L.card * q := by
    rw [pow_two, ← Nat.mul_add, Nat.sub_add_cancel (show q ≤ L.card by omega), Nat.mul_comm]
  dsimp only [q] at hsum hqsum
  refine ⟨by have := hc.1; omega, fun hy0 => ?_⟩
  have := hc.2 hy0
  omega

private theorem wrapped25_horizontal_loss {n : ℕ} {H : Submodule F (Ambient n)}
    (L X : Finset (Ambient n)) (hH : Nat.card H = 81)
    (hL : ∀ a ∈ L, a ∈ H) (hlarge : 28 ≤ L.card)
    (hxlo : 56 ≤ X.card) (hxhi : X.card ≤ 76)
    (hcap : ∀ w, (productFiber (coordinates H).toAddEquiv X w).card ≤ 40) :
    25 * (L.card - 25) + 3 ≤ ∑ a ∈ L, (X.card - shiftCount X a) := by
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
  have hc : ∀ j : Fin 21,
      78 ≤ TwentyFourToTwentySeven.deficit 27 ((56 + j.val : ℕ) : ZMod 27) +
        (56 + j.val + 1) / 2 := by decide +kernel
  have hbase := hc ⟨X.card - 56, by omega⟩
  dsimp only at hbase
  rw [show 56 + (X.card - 56) = X.card by omega] at hbase
  change 78 ≤ d + (X.card + 1) / 2 at hbase
  have hscale := Nat.mul_le_mul_left (L.card - 28) (show 25 ≤ m by omega)
  rw [show L.card - 25 = 3 + (L.card - 28) by omega, Nat.mul_add, Nat.mul_comm 25 (L.card - 28)]
  rw [show L.card - 27 = 1 + (L.card - 28) by omega, Nat.add_mul, one_mul] at h
  omega

/-- The two covered branches for majority rounding, given stability on the
low-shift set. The branch condition is symmetric in the two edit signs. -/
private theorem majority25_ordinary_or_wrapped_horizontal {n : ℕ}
    (L B : Finset (Ambient n)) (f : Fin 4 → Ambient n)
    (hf : LinearIndependent F f) (hn : 4 ≤ n)
    (hlarge : 28 ≤ L.card) (hbasis : ∀ i, B.card - shiftCount B (f i) ≤ 24)
    (hround : let C := majorityRound (Submodule.span F (Set.range f)) B
      ∀ a ∈ L, ∀ b, a + b ∈ C ↔ b ∈ C)
    (hbranch : let H := Submodule.span F (Set.range f)
      let C := majorityRound H B
      let X := B \ C
      let Y := C \ B
      max X.card Y.card = min X.card Y.card + 25 ∨
        (max X.card Y.card = min X.card Y.card + 56 ∧ ∀ a ∈ L, a ∈ H)) :
    25 * (L.card - 25) ≤ ∑ a ∈ L, (B.card - shiftCount B a) := by
  let H := Submodule.span F (Set.range f)
  let C := majorityRound H B
  let e := (coordinates H).toAddEquiv
  let X := B \ C
  let Y := C \ B
  let totalLoss (U : Finset (Ambient n)) := ∑ a ∈ L, (U.card - shiftCount U a)
  have hbudget : (∑ i, (B.card - shiftCount B (f i))) ≤ 96 := by
    calc
      _ ≤ ∑ _ : Fin 4, (24 : ℕ) := sum_le_sum fun i _ => hbasis i
      _ = _ := by decide
  obtain ⟨hH, _, herror⟩ := rankFour_majority_rounding_le_basis_loss B f hf
  change Nat.card H = 81 at hH
  change (B ∆ C).card ≤ ∑ i, (B.card - shiftCount B (f i)) at herror
  have herr := herror.trans hbudget
  have hedit : X.card + Y.card ≤ 96 := by
    rwa [Finset.symmDiff_def, card_union_of_disjoint disjoint_sdiff_sdiff] at herr
  have hprofile := capped_edit_fiber_profile B f hf
  have hcap (w) : (productFiber e X w).card ≤ 40 ∧ (productFiber e Y w).card ≤ 40 := by
    have h := (hprofile.2.1 w).2.1
    change (productFiber e X w).card + (productFiber e Y w).card ≤ 40 at h
    omega
  have hcost : (∑ w, cap24Cost (productFiber e X w).card) +
      (∑ w, cap24Cost (productFiber e Y w).card) ≤ 96 :=
    (cap24_edit_budget B f hf hbasis).trans hbudget
  have hsplit (a : Ambient n) (ha : a ∈ L) :
      B.card - shiftCount B a = (X.card - shiftCount X a) + (Y.card - shiftCount Y a) :=
    Rounding.loss_eq_loss_sdiff_add_loss_sdiff B C a (hround a ha)
  have hsum : (∑ a ∈ L, (B.card - shiftCount B a)) = totalLoss X + totalLoss Y := by
    dsimp only [totalLoss]
    rw [← sum_add_distrib]
    exact sum_congr rfl hsplit
  have hdom (U V : Finset (Ambient n))
      (he : U.card + V.card ≤ 96)
      (hc : ∀ w, (productFiber e U w).card ≤ 40 ∧ (productFiber e V w).card ≤ 40)
      (hp : (∑ w, cap24Cost (productFiber e U w).card) +
        (∑ w, cap24Cost (productFiber e V w).card) ≤ 96)
      (hbr : U.card = V.card + 25 ∨
        (U.card = V.card + 56 ∧ ∀ a ∈ L, a ∈ H)) :
      25 * (L.card - 25) ≤ totalLoss U + totalLoss V := by
    rcases hbr with ho | ⟨hw, hh⟩
    · exact (ordinary25_loss (H := H) L U V hn hlarge ho he hc hp).1
    · have h := wrapped25_horizontal_loss L U hH hh hlarge
        (by omega) (by omega) (fun w => (hc w).1)
      change _ ≤ totalLoss U at h
      omega
  rw [hsum]
  change max X.card Y.card = min X.card Y.card + 25 ∨
    (max X.card Y.card = min X.card Y.card + 56 ∧ ∀ a ∈ L, a ∈ H) at hbranch
  rcases le_total Y.card X.card with h | h
  · rw [max_eq_left h, min_eq_right h] at hbranch
    exact hdom X Y hedit hcap hcost hbranch
  · rw [max_eq_right h, min_eq_left h] at hbranch
    rw [add_comm]
    exact hdom Y X (by omega) (fun w => (hcap w).symm)
      (by rw [add_comm]; exact hcost) hbranch

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance25.Ordinary

end

section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues

open Finset Module TwentyFourToTwentySeven TwentyFourToTwentySeven.FiberOccupancy
open Endpoint QuotientLoss WeightedBasis WrappedFibers
open Distance25.Ordinary (cap24Cost cap24_edit_budget majority25_ordinary_or_wrapped_horizontal)
open scoped BigOperators symmDiff Classical

attribute [local instance] CappedAxes.submoduleFintype

/-- A low shift preserves the majority rounding along four independent low shifts. -/
private def AmbientLowShiftMajorityStability25 : Prop :=
  ∀ {n : ℕ} (B : Finset (Ambient n)) (f : Fin 4 → Ambient n) (a : Ambient n),
    LinearIndependent F f →
    (∀ i, B.card - shiftCount B (f i) ≤ 24) →
    B.card - shiftCount B a < 25 →
    ∀ b, a + b ∈ majorityRound (Submodule.span F (Set.range f)) B ↔
      b ∈ majorityRound (Submodule.span F (Set.range f)) B

/-- The cap-dependent edit charge uses the distance-25 certificate at cap 24. -/
private def capCost25 (c z : ℕ) : ℕ :=
  if c = 24 then cap24Cost z else capCost c z

/-- The wrapped transverse inequality on live majority edits in decreasing size order. -/
private def WrappedTransverse25 : Prop :=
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
    (∀ a ∈ L, loss a ≤ 24) →
    (∀ a ∈ L, ∀ b, a + b ∈ C ↔ b ∈ C) →
    ((X = B \ C ∧ Y = C \ B) ∨ (X = C \ B ∧ Y = B \ C)) →
    28 ≤ L.card →
    (∃ a ∈ L, a ∉ H) →
    X.card = 56 + Y.card →
    X.card + Y.card ≤ 4 * c →
    (∀ w, (productFiber e X w).card ≤ 40 ∧ (productFiber e Y w).card ≤ 40) →
    ((∑ w, capCost25 c (productFiber e X w).card) +
      (∑ w, capCost25 c (productFiber e Y w).card) ≤ ∑ i, loss (f i)) →
    25 * (L.card - 25) ≤
      (∑ a ∈ L, (X.card - shiftCount X a)) + (∑ a ∈ L, (Y.card - shiftCount Y a))

/-- Both cap regimes charge the majority edits within the original basis loss. -/
private theorem cap_edit_budget25 {n : ℕ} (B : Finset (Ambient n)) (f : Fin 4 → Ambient n)
    (hf : LinearIndependent F f) (c : ℕ) (hbasis : ∀ i, B.card - shiftCount B (f i) ≤ c) :
    let H := Submodule.span F (Set.range f)
    let C := majorityRound H B
    let e := (coordinates H).toAddEquiv
    (∑ w, capCost25 c (productFiber e (B \ C) w).card) +
      (∑ w, capCost25 c (productFiber e (C \ B) w).card) ≤
      ∑ i, (B.card - shiftCount B (f i)) := by
  by_cases hc : c = 24
  · subst c
    simpa only [capCost25, ite_true] using cap24_edit_budget B f hf hbasis
  · simpa only [capCost25, ite_eq_right hc] using cap_edit_budget B f hf c hbasis

set_option maxHeartbeats 2000000 in
/-- Route the low shifts to the ordinary, wrapped horizontal, or wrapped transverse bound. -/
private theorem loss_of_many_low_twenty_five {n : ℕ} (A B : Finset (Ambient n))
    (hstable : AmbientLowShiftMajorityStability25) (htrans : WrappedTransverse25)
    (hn : 4 ≤ n) (hq : min (B.card % 81) (81 - B.card % 81) = 25)
    (hlarge : 27 < (A.filter fun a => B.card - shiftCount B a < 25).card) :
    25 * (A.card - 25) ≤ ∑ a ∈ A, (B.card - shiftCount B a) := by
  let loss := fun a => B.card - shiftCount B a
  let L := A.filter fun a => loss a < 25
  change 27 < L.card at hlarge
  obtain ⟨f, iMax, hfL, hf, hmin, hmax, _⟩ :=
    exists_min_weight_independent_with_max (K := F) (by decide) L loss
      (exists_four_linearlyIndependent_of_card_gt_27 L hlarge)
  have hlow (a : Ambient n) (ha : a ∈ L) : loss a ≤ 24 :=
    Nat.le_of_lt_succ (mem_filter.mp ha).2
  have hbasis (i : Fin 4) : loss (f i) ≤ 24 := hlow _ (hfL i)
  let c := loss (f iMax)
  have hc : c ≤ 24 := hbasis iMax
  have hbudget : (∑ i, loss (f i)) ≤ 4 * c := by
    calc
      _ ≤ ∑ _ : Fin 4, c := sum_le_sum fun i _ => hmax i
      _ = _ := by simp
  let H := Submodule.span F (Set.range f)
  let C := majorityRound H B
  let e := (coordinates H).toAddEquiv
  let X := B \ C
  let Y := C \ B
  obtain ⟨_, hC, herror⟩ := rankFour_majority_rounding_le_basis_loss B f hf
  change 81 ∣ C.card at hC
  change (B ∆ C).card ≤ ∑ i, loss (f i) at herror
  have herror' := herror.trans hbudget
  have hedit : X.card + Y.card ≤ 4 * c := by
    rwa [Finset.symmDiff_def, card_union_of_disjoint disjoint_sdiff_sdiff] at herror'
  have hround (a : Ambient n) (ha : a ∈ L) : ∀ b, a + b ∈ C ↔ b ∈ C :=
    hstable B f a hf hbasis (mem_filter.mp ha).2
  have hbalance : B.card + Y.card = C.card + X.card := by
    have hX := card_sdiff_add_card_inter B C
    have hY := card_sdiff_add_card_inter C B
    rw [inter_comm C B] at hY
    change X.card + _ = _ at hX
    change Y.card + _ = _ at hY
    omega
  obtain ⟨d, hd⟩ := hC
  have hrem := Nat.mod_add_div B.card 81
  have hbranch : max X.card Y.card = min X.card Y.card + 25 ∨
      max X.card Y.card = min X.card Y.card + 56 := by omega
  have hsmall : 25 * (L.card - 25) ≤ ∑ a ∈ L, loss a := by
    by_cases hHorz : ∀ a ∈ L, a ∈ H
    · exact majority25_ordinary_or_wrapped_horizontal L B f hf hn (by omega) hbasis hround
        (hbranch.imp_right fun h => ⟨h, hHorz⟩)
    rcases hbranch with hord | hwrap
    · exact majority25_ordinary_or_wrapped_horizontal L B f hf hn (by omega) hbasis hround
        (Or.inl hord)
    push Not at hHorz
    have hprofile := capped_edit_fiber_profile B f hf
    have hcaps (w) : (productFiber e X w).card ≤ 40 ∧ (productFiber e Y w).card ≤ 40 := by
      have h := (hprofile.2.1 w).2.1
      change (productFiber e X w).card + (productFiber e Y w).card ≤ 40 at h
      omega
    have hcost := cap_edit_budget25 B f hf c hmax
    change (∑ w, capCost25 c (productFiber e X w).card) +
      (∑ w, capCost25 c (productFiber e Y w).card) ≤ ∑ i, loss (f i) at hcost
    let totalLoss (U : Finset (Ambient n)) := ∑ a ∈ L, (U.card - shiftCount U a)
    have hsplit : (∑ a ∈ L, loss a) = totalLoss X + totalLoss Y := by
      dsimp only [totalLoss]
      rw [← sum_add_distrib]
      exact sum_congr rfl fun a ha =>
        Rounding.loss_eq_loss_sdiff_add_loss_sdiff B C a (hround a ha)
    rw [hsplit]
    rcases le_total Y.card X.card with hYX | hXY
    · rw [max_eq_left hYX, min_eq_right hYX, add_comm _ 56] at hwrap
      exact htrans L B X Y f iMax hfL hf hmin hmax hlow hround (Or.inl ⟨rfl, rfl⟩)
        (by omega) hHorz hwrap hedit hcaps hcost
    · rw [max_eq_right hXY, min_eq_left hXY, add_comm _ 56] at hwrap
      have hedit' : Y.card + X.card ≤ 4 * c := (Nat.add_comm _ _).le.trans hedit
      have hcost' : (∑ w, capCost25 c (productFiber e Y w).card) +
          (∑ w, capCost25 c (productFiber e X w).card) ≤ ∑ i, loss (f i) :=
        (Nat.add_comm _ _).le.trans hcost
      rw [Nat.add_comm (totalLoss X) (totalLoss Y)]
      exact htrans L B Y X f iMax hfL hf hmin hmax hlow hround (Or.inr ⟨rfl, rfl⟩)
        (by omega) hHorz hwrap hedit' (fun w => (hcaps w).symm) hcost'
  have hLA : L ⊆ A := filter_subset _ _
  have hrest : (∑ _ ∈ A \ L, (25 : ℕ)) ≤ ∑ a ∈ A \ L, loss a := by
    refine sum_le_sum fun a ha => Nat.le_of_not_gt fun h => ?_
    exact (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨(mem_sdiff.mp ha).1, h⟩)
  have hcards := card_le_card hLA
  rw [sum_const, smul_eq_mul, card_sdiff_of_subset hLA] at hrest
  rw [← sum_sdiff (f := loss) hLA]
  omega

private theorem upper_twenty_five {n : ℕ} (A B : Finset (Ambient n))
    (hstable : AmbientLowShiftMajorityStability25) (htrans : WrappedTransverse25)
    (hA : 27 ≤ A.card) (hq : min (B.card % 81) (81 - B.card % 81) = 25) :
    shiftTripleCount A B ≤ A.card * B.card - 25 * (A.card - 25) := by
  rcases ambient_rank hA (card_le_ambient A) with hn | ⟨rfl, hs⟩
  · have ht := lt_ambient_of_residue hn (card_le_ambient B) (by omega)
    have he := endpoint27_add_loss_of_le_twentyseven (t := B.card) (q := 25) (by decide) hq.symm
    exact upper_of_many_low_of_card A B hA (by decide)
      (fun S hS => loss_at_least_on_27_of_endpoint B S hn ht hS he)
      (loss_of_many_low_twenty_five A B hstable htrans hn hq)
  · rw [rankThree_count (card_le_ambient B) A B hs rfl, hs, hq]

private theorem distance25_of_residue {t : ℕ} (hr : t % 81 = 25 ∨ t % 81 = 56) :
    min (t % 81) (81 - t % 81) = 25 := by
  rcases hr with h | h <;> rw [h] <;> decide

/-- The natural target is attained under the size and residue hypotheses. -/
private theorem attainment_twenty_five {n s t : ℕ}
    (hs : 27 ≤ s) (hs' : s ≤ 81) (hfeas : s ≤ 3 ^ n) (ht : t ≤ 3 ^ n)
    (hr : t % 81 = 25 ∨ t % 81 = 56) :
    ∃ A B : Finset (Ambient n), A.card = s ∧ B.card = t ∧
      shiftTripleCount A B = s * t - 25 * (s - 25) := by
  have hq := distance25_of_residue hr
  rcases ambient_rank hs hfeas with hn | ⟨rfl, rfl⟩
  · have ht' := lt_ambient_of_residue hn ht (by omega)
    by_cases h : s = 27
    · subst s
      have he := endpoint27_add_loss_of_le_twentyseven (t := t) (q := 25) (by decide) hq.symm
      have hmax := result_24_to_27_all_residues hn (s := 27) (by decide) le_rfl ht'
      rw [← endpoint_eq_published _ _ (by decide)] at hmax
      have htarget : TwentyFourToTwentySeven.endpoint 27 t = 27 * t - 25 * (27 - 25) := by
        omega
      exact htarget ▸ hmax.1
    · exact attainment hn (by omega) hs' ht' (by decide) hq.symm
  · obtain ⟨B, _, hB⟩ := exists_subset_card_eq (s := (univ : Finset (Ambient 3))) (by
      simpa [ZMod.card] using ht)
    exact ⟨univ, B, by simp [ZMod.card], hB,
      hq ▸ rankThree_count ht univ B (by simp [ZMod.card]) hB⟩

/-- The natural maximum conditional on majority stability and the wrapped transverse bound. -/
private theorem greatest_ordered_triple_count_twenty_five {n s t : ℕ}
    (hstable : AmbientLowShiftMajorityStability25) (htrans : WrappedTransverse25)
    (hs : 27 ≤ s) (hs' : s ≤ 81) (hfeas : s ≤ 3 ^ n) (ht : t ≤ 3 ^ n)
    (hr : t % 81 = 25 ∨ t % 81 = 56) :
    IsGreatest
      {k : ℕ | ∃ A B : Finset (Fin n → ZMod 3), A.card = s ∧ B.card = t ∧
        ((A ×ˢ B ×ˢ B).filter fun p => p.1 + p.2.1 = p.2.2).card = k}
      (s * t - 25 * (s - 25)) := by
  refine ⟨attainment_twenty_five hs hs' hfeas ht hr, ?_⟩
  rintro k ⟨A, B, rfl, rfl, rfl⟩
  exact upper_twenty_five A B hstable htrans hs (distance25_of_residue hr)

/-- The published signed endpoint under the same two hypotheses. -/
private theorem problem_7_1_twenty_five {n s t : ℕ}
    (hstable : AmbientLowShiftMajorityStability25) (htrans : WrappedTransverse25)
    (hs : 27 ≤ s) (hs' : s ≤ 81) (hfeas : s ≤ 3 ^ n) (ht : t ≤ 3 ^ n)
    (hr : t % 81 = 25 ∨ t % 81 = 56) :
    let r := t % 81
    IsGreatest
      {k : ℤ | ∃ A B : Finset (Fin n → ZMod 3), A.card = s ∧ B.card = t ∧
        (((A ×ˢ B ×ˢ B).filter fun p => p.1 + p.2.1 = p.2.2).card : ℤ) = k}
      ((s : ℤ) * ((t : ℤ) - r) + (r : ℤ) ^ 2 -
        (81 - (s : ℤ)) * max 0 (max ((r : ℤ) - 27) (2 * (r : ℤ) - 81))) := by
  intro r
  rw [publishedInteger_eq_cast_of_le_twentyseven_of_le (q := 25)
    (by omega) (rfl : t % 81 = r) (distance25_of_residue hr).symm (by decide)]
  have hmax := greatest_ordered_triple_count_twenty_five hstable htrans hs hs' hfeas ht hr
  constructor
  · obtain ⟨A, B, hA, hB, hcount⟩ := hmax.1
    exact ⟨A, B, hA, hB, congrArg (fun k : ℕ => (k : ℤ)) hcount⟩
  · rintro k ⟨A, B, hA, hB, rfl⟩
    exact_mod_cast hmax.2 ⟨A, B, hA, hB, rfl⟩

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues

end

section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues

open Finset
open scoped Classical

private theorem ambientLowShiftMajorityStability25 : AmbientLowShiftMajorityStability25 := by
  intro n B f a hf hcap ha
  exact Residue25.majority_stable_of_cap24 B hf hcap (Nat.le_of_lt_succ ha)

private theorem wrappedTransverse25 : WrappedTransverse25 := by
  intro n L B X Y f iMax loss c H C e hfL hf hmin hmax hL hround hedits hcard
    houtside hmass _hmassCap _hfiber _hcharge
  exact LowResidues.wrapped_transverse25 L B X Y f iMax hfL hf hmin hmax hL hround hedits
    (Nat.le_trans (by decide : 27 ≤ 28) hcard) houtside hmass

/-- The maximum ordered triple count at residue distance 25 modulo 81. -/
theorem greatest_ordered_triple_count_twenty_five_unconditional {n s t : ℕ}
    (hs : 27 ≤ s) (hs' : s ≤ 81) (hfeas : s ≤ 3 ^ n) (ht : t ≤ 3 ^ n)
    (hr : t % 81 = 25 ∨ t % 81 = 56) :
    IsGreatest
      {k : ℕ | ∃ A B : Finset (Fin n → ZMod 3), A.card = s ∧ B.card = t ∧
        ((A ×ˢ B ×ˢ B).filter fun p => p.1 + p.2.1 = p.2.2).card = k}
      (s * t - 25 * (s - 25)) :=
  greatest_ordered_triple_count_twenty_five ambientLowShiftMajorityStability25
    wrappedTransverse25 hs hs' hfeas ht hr

/-- The same maximum in the published integer form of Problem 7.1. -/
theorem problem_7_1_twenty_five_unconditional {n s t : ℕ}
    (hs : 27 ≤ s) (hs' : s ≤ 81) (hfeas : s ≤ 3 ^ n) (ht : t ≤ 3 ^ n)
    (hr : t % 81 = 25 ∨ t % 81 = 56) :
    let r := t % 81
    IsGreatest
      {k : ℤ | ∃ A B : Finset (Fin n → ZMod 3), A.card = s ∧ B.card = t ∧
        (((A ×ˢ B ×ˢ B).filter fun p => p.1 + p.2.1 = p.2.2).card : ℤ) = k}
      ((s : ℤ) * ((t : ℤ) - r) + (r : ℤ) ^ 2 -
        (81 - (s : ℤ)) * max 0 (max ((r : ℤ) - 27) (2 * (r : ℤ) - 81))) :=
  problem_7_1_twenty_five ambientLowShiftMajorityStability25 wrappedTransverse25
    hs hs' hfeas ht hr

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues

end
