/- GID: D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyThree
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyThree
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Attained Johnson–Ravi Problem 7.1 maxima at residue distance twenty-three. -/

import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyThreeWrapped
import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyToTwentyTwo

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues

open Finset Module TwentyFourToTwentySeven TwentyFourToTwentySeven.FiberOccupancy
open CappedAxes Endpoint QuotientLoss
open scoped BigOperators symmDiff Classical

attribute [local instance] CappedAxes.submoduleFintype

private theorem linearIndependent_update_of_notMem_span
    {K V ι : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [DecidableEq ι]
    {f : ι → V} (hf : LinearIndependent K f) (i : ι) {u : V}
    (hu : u ∉ Submodule.span K (Set.range f)) :
    LinearIndependent K (Function.update f i u) := by
  let s : Set ι := {j | j ≠ i}
  let g := Function.update f i u
  have hEq : Set.EqOn f g s := fun _ hj => (Function.update_of_ne hj u f).symm
  have hrest : LinearIndepOn K g s :=
    ((linearIndepOn_univ_iff.mpr hf).mono (Set.subset_univ s)).congr hEq
  have hsubset : g '' s ⊆ Set.range f := by
    rintro _ ⟨j, hj, rfl⟩
    exact ⟨j, hEq hj⟩
  have hnew : g i ∉ Submodule.span K (g '' s) := by
    simpa [g] using (fun hv => hu (Submodule.span_mono hsubset hv) :
      u ∉ Submodule.span K (g '' s))
  have hall : insert i s = Set.univ := by
    ext j
    simp [s, em (j = i)]
  exact linearIndepOn_univ_iff.mp (hall ▸ hrest.insert hnew)

/-- A minimum-total-weight independent family has no heavier member than an outside candidate. -/
private theorem exists_min_weight_independent
    {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    {k : ℕ} (L : Finset V) (weight : V → ℕ)
    (hex : ∃ f : Fin k → V, (∀ i, f i ∈ L) ∧ LinearIndependent K f) :
    ∃ f : Fin k → V, (∀ i, f i ∈ L) ∧ LinearIndependent K f ∧
      (∀ g : Fin k → V, (∀ i, g i ∈ L) → LinearIndependent K g →
        (∑ i, weight (f i)) ≤ ∑ i, weight (g i)) ∧
      (∀ u ∈ L, u ∉ Submodule.span K (Set.range f) → ∀ i, weight (f i) ≤ weight u) := by
  classical
  let candidates : Set (Fin k → V) := {f | (∀ i, f i ∈ L) ∧ LinearIndependent K f}
  have hfinite : candidates.Finite :=
    (Set.Finite.pi fun _ : Fin k => L.finite_toSet).subset (fun _ hf => by simpa only [Set.mem_univ_pi, Finset.mem_coe] using hf.1)
  obtain ⟨f, ⟨hfL, hf⟩, hmin⟩ :=
    Set.exists_min_image candidates (fun g => ∑ i, weight (g i)) hfinite hex
  refine ⟨f, hfL, hf, fun g hgL hg => hmin g ⟨hgL, hg⟩, ?_⟩
  intro u huL hu i
  let g := Function.update f i u
  have hgL (j : Fin k) : g j ∈ L := by
    by_cases hj : j = i
    · simpa [g, hj] using huL
    · simpa [g, Function.update_of_ne hj] using hfL j
  have hle := hmin g ⟨hgL, linearIndependent_update_of_notMem_span hf i hu⟩
  have hsum : (∑ j ∈ Finset.univ.erase i, weight (f j)) =
      ∑ j ∈ Finset.univ.erase i, weight (g j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [show g j = f j from Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      ← Finset.sum_erase_add _ (fun j => weight (g j)) (Finset.mem_univ i), ← hsum] at hle
  simpa [g] using hle

/-- At positive rank the minimizing family can be returned with a maximum-weight index. -/
private theorem exists_min_weight_independent_with_max
    {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    {k : ℕ} (hk : 0 < k) (L : Finset V) (weight : V → ℕ)
    (hex : ∃ f : Fin k → V, (∀ i, f i ∈ L) ∧ LinearIndependent K f) :
    ∃ (f : Fin k → V) (iMax : Fin k), (∀ i, f i ∈ L) ∧ LinearIndependent K f ∧
      (∀ g : Fin k → V, (∀ i, g i ∈ L) → LinearIndependent K g →
        (∑ i, weight (f i)) ≤ ∑ i, weight (g i)) ∧
      (∀ i, weight (f i) ≤ weight (f iMax)) ∧
      (∀ u ∈ L, u ∉ Submodule.span K (Set.range f) → ∀ i, weight (f i) ≤ weight u) := by
  obtain ⟨f, hfL, hf, hmin, hout⟩ := exists_min_weight_independent L weight hex
  obtain ⟨iMax, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => weight (f i))
    ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  exact ⟨f, iMax, hfL, hf, hmin, fun i => hmax i (Finset.mem_univ i), hout⟩

private def sliceBound (a b c : ℕ) : ℕ :=
  let Q := profileThree a + profileThree b + profileThree c
  max (profileFour (a + b + c)) (max (Q + spread a b c) ((4 * Q + 2) / 3))

-- Each row enumerates just the sorted triples satisfying the size and spread bounds.
private def sliceRow (a : ℕ) : Bool :=
  (List.range (min 27 ((40 - a) / 2) + 1 - a)).all fun i =>
    let b := a + i
    (List.range (min 27 (min (a + 22) (40 - a - b)) + 1 - b)).all fun j =>
      let c := b + j
      decide (cap22Cost (a + b + c) ≤ sliceBound a b c)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
-- Check the bounded rows with kernel reduction.
private theorem sliceRow_true (a : Fin 14) : sliceRow a.val = true := by
  revert a
  decide +kernel

private theorem slice_certificate_ordered {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (hc : c ≤ 27) (hsize : a + b + c ≤ 40) (hspread : spread a b c ≤ 22) :
    cap22Cost (a + b + c) ≤ sliceBound a b c := by
  have hca : c - a ≤ 22 := by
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
    (hsize : a + b + c ≤ 40) (hspread : spread a b c ≤ 22) :
    cap22Cost (a + b + c) ≤ sliceBound a b c := by
  have permute (x y z : ℕ) (hxy : x ≤ y) (hyz : y ≤ z) (hz : z ≤ 27)
      (ht : x + y + z = a + b + c) (hs : spread x y z = spread a b c)
      (hp : profileThree x + profileThree y + profileThree z =
        profileThree a + profileThree b + profileThree c) :
      cap22Cost (a + b + c) ≤ sliceBound a b c := by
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

private theorem cap22Cost_le_of_last_largest (B : Finset (Ambient 4)) (hsize : B.card ≤ 40)
    (hcap : spread (coordinateSlice B 0).card (coordinateSlice B 1).card
      (coordinateSlice B 2).card ≤ 22)
    (hmax : ∀ i : Fin 4, B.card - shiftCount B (coordinateAxis i) ≤
      B.card - shiftCount B (coordinateAxis (Fin.last 3))) :
    cap22Cost B.card ≤ basisLoss B coordinateAxis := by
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

private theorem cap22Cost_le_basisLoss (B : Finset (Ambient 4)) (hsize : B.card ≤ 40)
    (hcap : ∀ i, axisLoss B i ≤ 22) : cap22Cost B.card ≤ basisLoss B coordinateAxis := by
  obtain ⟨i, _, hi⟩ := exists_mem_eq_sup univ
    (univ_nonempty : (univ : Finset (Fin 4)).Nonempty) (axisLoss B)
  let T := B.map (axisToLast i).toEquiv.toEmbedding
  have hcard : T.card = B.card := card_map _
  have hlast : axisLoss T (Fin.last 3) = axisLoss B i := by rw [axisLoss_move, Equiv.swap_apply_left]
  have hspread := (lastAxis_loss_ge_spread T).trans (hlast.symm ▸ hcap i)
  have h := cap22Cost_le_of_last_largest T (hcard ▸ hsize) hspread
    (fun j => by
      change axisLoss T j ≤ axisLoss T (Fin.last 3)
      rw [axisLoss_move, hlast, ← hi]
      exact le_sup (mem_univ _))
  rw [hcard] at h
  refine h.trans_eq ?_
  change (∑ j, axisLoss T j) = ∑ j, axisLoss B j
  simp only [T, axisLoss_move]
  exact Equiv.sum_comp (Equiv.swap (Fin.last 3) i) (axisLoss B)

/-- The cap-22 charges for the two majority edits add within the original
basis loss, using the predecessor's directional decomposition. -/
private theorem cap22_edit_budget {n : ℕ} (B : Finset (Ambient n))
    (f : Fin 4 → Ambient n) (hf : LinearIndependent F f)
    (hbasis : ∀ i, B.card - shiftCount B (f i) ≤ 22) :
    let H := Submodule.span F (Set.range f)
    let C := majorityRound H B
    let e := (coordinates H).toAddEquiv
    (∑ w, cap22Cost (productFiber e (B \ C) w).card) +
      (∑ w, cap22Cost (productFiber e (C \ B) w).card) ≤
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
      (hcap : ∀ i, loss (productFiber e E w) i ≤ 22) :
      cap22Cost (productFiber e E w).card ≤ ∑ i, loss (productFiber e E w) i := by
    let T := (productFiber e E w).map (Module.Basis.span hf).equivFun.toEquiv.toEmbedding
    have hcard : T.card = (productFiber e E w).card := card_map _
    have haxis := (spanFiber_transport_axis E f hf w).2.2
    have h := cap22Cost_le_basisLoss T (hcard ▸ hsize)
      (fun i => (haxis i).trans_le (hcap i))
    rw [hcard] at h
    exact h.trans_eq (sum_congr rfl fun i _ => haxis i)
  have hsize (w) : (X w).card + (Y w).card ≤ 40 := (hprev.2.1 w).2.1
  change (∑ w, cap22Cost (X w).card) + (∑ w, cap22Cost (Y w).card) ≤ _
  have hsum := sum_congr (s₁ := (univ : Finset (Fin 4))) rfl (fun i _ => hsplit i)
  rw [← sum_add_distrib, hsum, sum_comm]
  refine sum_le_sum fun w _ => ?_
  rw [sum_add_distrib]
  exact Nat.add_le_add
    (charge (B \ C) w (by have := hsize w; change (X w).card ≤ 40; omega)
      (fun i => (Nat.le_add_right _ _).trans ((hpart w i).trans (hbasis i))))
    (charge (C \ B) w (by have := hsize w; change (Y w).card ≤ 40; omega)
      (fun i => (Nat.le_add_left _ _).trans ((hpart w i).trans (hbasis i))))

/-- Partition lower bounds for the cap-22 profile in the ordinary branch. -/
private def ordinaryPartitionCost (total : ℕ) : ℕ :=
  (#[0, 4, 7, 9, 12, 14, 15, 17, 18, 18, 21, 23, 24, 26, 27, 27, 28, 28, 27, 29,
    30, 30, 31, 34, 36, 36, 37, 36, 38, 39, 39, 39, 40, 39, 39, 38, 36, 38, 39, 39,
    40, 44, 47, 49, 52, 54, 55, 57, 57, 58, 61, 63, 64, 64, 63, 65] : Array ℕ).getD total 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem ordinary_partition_step (j : Fin 41) (w : Fin 56) :
    j.val + w.val ≤ 55 →
      ordinaryPartitionCost (j.val + w.val) ≤ cap22Cost j.val + ordinaryPartitionCost w.val := by
  revert j w
  decide +kernel

private theorem ordinary_partition_le_sum {ι : Type*} (S : Finset ι) (z : ι → ℕ)
    (hz : ∀ w ∈ S, z w ≤ 40) (ht : (∑ w ∈ S, z w) ≤ 55) :
    ordinaryPartitionCost (∑ w ∈ S, z w) ≤ ∑ w ∈ S, cap22Cost (z w) := by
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
    (E : Finset (Ambient n)) (hE : E.card ≤ 55)
    (hcap : ∀ w, (productFiber (coordinates H).toAddEquiv E w).card ≤ 40) :
    ordinaryPartitionCost E.card ≤
      ∑ w, cap22Cost (productFiber (coordinates H).toAddEquiv E w).card := by
  let e := (coordinates H).toAddEquiv
  have hcard := card_eq_sum_productFibers e E
  rw [hcard]
  exact ordinary_partition_le_sum univ _ (fun w _ => hcap w) (hcard ▸ hE)

private theorem ordinary23_overlap {y l : ℕ} (he : y + 23 + y ≤ 88)
    (hcost : ordinaryPartitionCost (y + 23) + ordinaryPartitionCost y ≤ 88) (hl : 28 ≤ l) :
    editOverlapCap l (y + 23) + editOverlapCap l y ≤ 529 + l * (2 * y) ∧
      (0 < y → editOverlapCap l (y + 23) + editOverlapCap l y < 529 + l * (2 * y)) := by
  have hy : y ≤ 22 := by
    have hc : ∀ j : Fin 33,
        ordinaryPartitionCost (j.val + 23) + ordinaryPartitionCost j.val ≤ 88 →
        j.val ≤ 22 := by decide +kernel
    exact hc ⟨y, by omega⟩ hcost
  by_cases hx : y + 23 < l
  · have hpair :
        editOverlapCap l (y + 23) + editOverlapCap l y ≤ 529 + (y + 23) * (2 * y) := by
      calc
        _ ≤ (y + 23) ^ 2 + y ^ 2 := Nat.add_le_add (min_le_left _ _) (min_le_left _ _)
        _ = _ := by ring
    refine ⟨hpair.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hx.le) _), fun hy0 => ?_⟩
    exact hpair.trans_lt (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hx (by omega)) _)
  · have hc : ∀ (j : Fin 23) (k : Fin 18),
        let l := 28 + k.val
        l ≤ j.val + 23 →
        editOverlapCap l (j.val + 23) + editOverlapCap l j.val <
          529 + l * (2 * j.val) := by decide +kernel
    have hc' := hc ⟨y, by omega⟩ ⟨l - 28, by omega⟩
    dsimp only at hc'
    rw [show 28 + (l - 28) = l by omega] at hc'
    exact ⟨(hc' (by omega)).le, fun _ => hc' (by omega)⟩

private theorem ordinary23_loss {n : ℕ} {H : Submodule F (Ambient n)}
    (L X Y : Finset (Ambient n)) (hn : 4 ≤ n) (hlarge : 28 ≤ L.card)
    (hord : X.card = Y.card + 23)
    (hedit : X.card + Y.card ≤ 88)
    (hcap : ∀ w, (productFiber (coordinates H).toAddEquiv X w).card ≤ 40 ∧
      (productFiber (coordinates H).toAddEquiv Y w).card ≤ 40)
    (hcost : (∑ w, cap22Cost (productFiber (coordinates H).toAddEquiv X w).card) +
      (∑ w, cap22Cost (productFiber (coordinates H).toAddEquiv Y w).card) ≤ 88) :
    let loss := (∑ a ∈ L, (X.card - shiftCount X a)) + (∑ a ∈ L, (Y.card - shiftCount Y a))
    23 * (L.card - 23) ≤ loss ∧ (0 < Y.card → 23 * (L.card - 23) < loss) := by
  have hpow : 81 ≤ 3 ^ n := Nat.pow_le_pow_right (by decide : 0 < 3) hn
  have hX := edit_overlap_le L X hn (by omega) (by omega)
  have hY := edit_overlap_le L Y hn (by omega) (by omega)
  have hx := ordinary_partition_edits (H := H) X (by omega) (fun w => (hcap w).1)
  have hy := ordinary_partition_edits (H := H) Y (by omega) (fun w => (hcap w).2)
  have hcost' := (Nat.add_le_add hx hy).trans hcost
  rw [hord] at hcost' hX
  have hc := ordinary23_overlap (by omega : Y.card + 23 + Y.card ≤ _) hcost' hlarge
  have hsumX := Twenty.sum_losses_eq L X
  have hsumY := Twenty.sum_losses_eq L Y
  rw [shiftTripleCount_eq_sum_shiftCount] at hsumX hsumY
  let q := 23
  have hsum : L.card * X.card + L.card * Y.card = L.card * q + L.card * (2 * Y.card) := by
    rw [← Nat.mul_add, show X.card + Y.card = q + 2 * Y.card by omega, Nat.mul_add]
  have hqsum : q * (L.card - q) + q ^ 2 = L.card * q := by
    rw [pow_two, ← Nat.mul_add, Nat.sub_add_cancel (show q ≤ L.card by omega), Nat.mul_comm]
  dsimp only [q] at hsum hqsum
  refine ⟨by have := hc.1; omega, fun hy0 => ?_⟩
  have := hc.2 hy0
  omega

private theorem mixed23_certificate {m u v : ℕ} (hm : m ≤ 40) (hu : u ≤ 40) (hv : v ≤ 40)
    (hmin : 59 ≤ m + min u v) (hsum : m + u + v ≤ 88) :
    98 ≤ cap22Cost m + cap22Cost u + cap22Cost v := by
  have h : ∀ (i j k : Fin 11),
      59 ≤ (30 + i.val) + min (19 + j.val) (19 + k.val) →
      (30 + i.val) + (19 + j.val) + (19 + k.val) ≤ 88 →
      98 ≤ cap22Cost (30 + i.val) + cap22Cost (19 + j.val) + cap22Cost (19 + k.val) := by
    decide +kernel
  have h' := h ⟨m - 30, by omega⟩ ⟨u - 19, by omega⟩ ⟨v - 19, by omega⟩
  dsimp only at h'
  rw [show 30 + (m - 30) = m by omega, show 19 + (u - 19) = u by omega,
    show 19 + (v - 19) = v by omega] at h'
  exact h' hmin hsum

private theorem mixed_occupancy_23 {x y z : ℕ}
    (hx : x ≤ 81) (hy : y ≤ 81) (hz : z ≤ 81)
    (hxy : x - y < 23) (hyx : y - x < 23)
    (hxz : x - z < 23) (hyz : y - z < 23)
    (hzx : z - x < 23) (hzy : z - y < 23)
    (hsize : min x (81 - x) + min y (81 - y) + min z (81 - z) ≤ 88)
    (hcost : cap22Cost (min x (81 - x)) + cap22Cost (min y (81 - y)) +
      cap22Cost (min z (81 - z)) ≤ 88) :
    (81 < 2 * x ↔ 81 < 2 * y) := by
  by_cases hxf : 81 < 2 * x <;> by_cases hyf : 81 < 2 * y
  · simp [hxf, hyf]
  · exfalso
    by_cases hzf : 81 < 2 * z
    · rw [min_eq_right (show 81 - x ≤ x by omega), min_eq_left (show y ≤ 81 - y by omega),
        min_eq_right (show 81 - z ≤ z by omega)] at hsize hcost
      have := mixed23_certificate (m := y) (u := 81 - x) (v := 81 - z)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      omega
    · rw [min_eq_right (show 81 - x ≤ x by omega), min_eq_left (show y ≤ 81 - y by omega),
        min_eq_left (show z ≤ 81 - z by omega)] at hsize hcost
      have := mixed23_certificate (m := 81 - x) (u := y) (v := z)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      omega
  · exfalso
    by_cases hzf : 81 < 2 * z
    · rw [min_eq_left (show x ≤ 81 - x by omega), min_eq_right (show 81 - y ≤ y by omega),
        min_eq_right (show 81 - z ≤ z by omega)] at hsize hcost
      have := mixed23_certificate (m := x) (u := 81 - y) (v := 81 - z)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      omega
    · rw [min_eq_left (show x ≤ 81 - x by omega), min_eq_right (show 81 - y ≤ y by omega),
        min_eq_left (show z ≤ 81 - z by omega)] at hsize hcost
      have := mixed23_certificate (m := 81 - y) (u := x) (v := z)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      omega
  · simp [hxf, hyf]

private theorem low23_stabilizes_majority {n : ℕ} (B : Finset (Ambient n))
    (f : Fin 4 → Ambient n) (a : Ambient n)
    (hH : Nat.card (Submodule.span F (Set.range f)) = 81)
    (herr : (B ∆ majorityRound (Submodule.span F (Set.range f)) B).card ≤ 88)
    (hcost : let e := (coordinates (Submodule.span F (Set.range f))).toAddEquiv
      (∑ w, cap22Cost (min (productFiber e B w).card (81 - (productFiber e B w).card))) ≤ 88)
    (hlow : B.card - shiftCount B a < 23) :
    ∀ x, a + x ∈ majorityRound (Submodule.span F (Set.range f)) B ↔
      x ∈ majorityRound (Submodule.span F (Set.range f)) B := by
  let H := Submodule.span F (Set.range f)
  let e := (coordinates H).toAddEquiv
  let d := (e a).2
  let m := fun w => (productFiber e B w).card
  change (∑ w, cap22Cost (min (m w) (81 - m w))) ≤ 88 at hcost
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
  have hplus (v) : m v - m (d + v) < 23 := (card_fiber_drop B a v).trans_lt hlow
  have hminus (v) : m v - m (-d + v) < 23 := (card_fiber_drop_neg B a v).trans_lt hlow
  have hp (v) : d + (d + v) = -d + v := by rw [← add_assoc, add_eq_neg]
  have hm (v) : -d + (-d + v) = d + v := by
    rw [← add_assoc, show -d + -d = -(d + d) by abel, add_eq_neg, neg_neg]
  have hsum : (∑ v, min (m v) (81 - m v)) ≤ 88 := by
    rw [majority_error_eq_sum_minority B f] at herr
    change (∑ v, min (m v) (productFiber e B v)ᶜ.card) ≤ 88 at herr
    simpa only [card_compl, hcard] using herr
  exact (mixed_occupancy_23 (hcap w) (hcap (d + w)) (hcap (-d + w))
    (hplus w) (by simpa using hminus (d + w)) (hminus w)
    (by simpa only [hp] using hplus (d + w))
    (by simpa using hplus (-d + w))
    (by simpa only [hm] using hminus (-d + w))
    ((sum_three_le (fun v => min (m v) (81 - m v)) d w hd).trans hsum)
    ((sum_three_le (fun v => cap22Cost (min (m v) (81 - m v))) d w hd).trans hcost)).symm

private theorem wrapped23_horizontal_loss {n : ℕ} {H : Submodule F (Ambient n)}
    (L X : Finset (Ambient n)) (hH : Nat.card H = 81)
    (hL : ∀ a ∈ L, a ∈ H) (hlarge : 28 ≤ L.card)
    (hxlo : 58 ≤ X.card) (hxhi : X.card ≤ 73)
    (hcap : ∀ w, (productFiber (coordinates H).toAddEquiv X w).card ≤ 40) :
    23 * (L.card - 23) + 6 ≤ ∑ a ∈ L, (X.card - shiftCount X a) := by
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
  have hc : ∀ j : Fin 16,
      121 ≤ TwentyFourToTwentySeven.deficit 27 ((58 + j.val : ℕ) : ZMod 27) +
        (58 + j.val + 1) / 2 := by decide +kernel
  have hbase := hc ⟨X.card - 58, by omega⟩
  dsimp only at hbase
  rw [show 58 + (X.card - 58) = X.card by omega] at hbase
  change 121 ≤ d + (X.card + 1) / 2 at hbase
  have hscale := Nat.mul_le_mul_left (L.card - 28) (show 23 ≤ m by omega)
  rw [show L.card - 23 = 5 + (L.card - 28) by omega, Nat.mul_add, Nat.mul_comm 23 (L.card - 28)]
  rw [show L.card - 27 = 1 + (L.card - 28) by omega, Nat.add_mul, one_mul] at h
  omega

private theorem differences_of_full_overlap {n : ℕ} (L E : Finset (Ambient n))
    (hscore : shiftTripleCount L E = E.card ^ 2) :
    ∀ x ∈ E, ∀ y ∈ E, y - x ∈ L := by
  rw [shiftTripleCount_eq_sum_shiftCount] at hscore
  have hall := shiftTripleCount_univ E
  rw [shiftTripleCount_eq_sum_shiftCount, ← sum_sdiff (f := shiftCount E) (subset_univ L),
    hscore] at hall
  have hzero : (∑ a ∈ univ \ L, shiftCount E a) = 0 := by omega
  intro x hx y hy
  by_contra hmiss
  have ha : y - x ∈ (univ : Finset (Ambient n)) \ L := mem_sdiff.mpr ⟨mem_univ _, hmiss⟩
  have hle := single_le_sum (f := shiftCount E) (fun _ _ => Nat.zero_le _) ha
  rw [hzero] at hle
  exact (Nat.not_lt_zero _)
    ((card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, by simpa only [sub_add_cancel] using hy⟩⟩ :
      0 < shiftCount E (y - x)).trans_le hle)

set_option maxHeartbeats 2000000 in
/-- More than 27 low shifts force the loss bound. At equality the rounding
has a single 23-point edit sign, with every ordered difference in the low set. -/
private theorem loss_of_many_low_twenty_three {n : ℕ} (A B : Finset (Ambient n))
    (hn : 4 ≤ n) (hq : min (B.card % 81) (81 - B.card % 81) = 23)
    (hlarge : 27 < (A.filter fun a => B.card - shiftCount B a < 23).card) :
    let loss := fun a => B.card - shiftCount B a
    let L := A.filter fun a => loss a < 23
    (23 * (A.card - 23) ≤ ∑ a ∈ A, loss a) ∧
    ((∑ a ∈ A, loss a) = 23 * (A.card - 23) →
      ∃ f : Fin 4 → Ambient n, (∀ i, f i ∈ L) ∧ LinearIndependent F f ∧
        let C := majorityRound (Submodule.span F (Set.range f)) B
        let E := if B.card % 81 = 23 then B \ C else C \ B
        E.card = 23 ∧ (if B.card % 81 = 23 then C \ B else B \ C) = ∅ ∧
        (∀ x ∈ E, ∀ y ∈ E, y - x ∈ L) ∧ (∀ a ∈ A \ L, loss a = 23)) := by
  intro loss L
  change 27 < L.card at hlarge
  obtain ⟨f, iMax, hfL, hf, _, hmax, hexc⟩ :=
    exists_min_weight_independent_with_max (K := F) (by decide) L loss
      (exists_four_linearlyIndependent_of_card_gt_27 L hlarge)
  have hL (a : Ambient n) (ha : a ∈ L) : loss a ≤ 22 := by
    have h := (mem_filter.mp ha).2
    omega
  let c := loss (f iMax)
  have hc : c ≤ 22 := hL _ (hfL iMax)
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
  have hcost : cost cap22Cost X + cost cap22Cost Y ≤ 88 :=
    (cap22_edit_budget B f hf (fun i => hL _ (hfL i))).trans (hbudget.trans (by omega))
  have hcost21 (hc21 : c ≤ 21) : cost cappedProfile X + cost cappedProfile Y ≤ 84 :=
    (hprofile.2.2 (fun i => (hmax i).trans hc21)).trans (hbudget.trans (by omega))
  have hcard : Fintype.card H = 81 := by rw [← Nat.card_eq_fintype_card]; exact hH
  have hminor :
      (∑ w, cap22Cost (min (productFiber e B w).card (81 - (productFiber e B w).card))) ≤ 88 := by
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
      rw [hx, hy, show cap22Cost 0 = 0 by decide] <;> simp only [add_zero, zero_add] <;> rfl
  have hround (a : Ambient n) (ha : a ∈ L) : ∀ b, a + b ∈ C ↔ b ∈ C :=
    low23_stabilizes_majority B f a hH (herr.trans (by omega)) hminor (Nat.lt_succ_of_le (hL a ha))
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
  have hbranch : max X.card Y.card = min X.card Y.card + 23 ∨
      max X.card Y.card = min X.card Y.card + 58 := by omega
  have hdom (U V : Finset (Ambient n))
      (hbranch : U.card = V.card + 23 ∨ U.card = V.card + 58)
      (hedits : (U = X ∧ V = Y) ∨ (U = Y ∧ V = X)) :
      23 * (L.card - 23) ≤ totalLoss U + totalLoss V ∧
        (totalLoss U + totalLoss V = 23 * (L.card - 23) → U.card = 23 ∧ V = ∅) := by
    have he : U.card + V.card ≤ 4 * c := by
      rcases hedits with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have hcap (w) : (productFiber e U w).card ≤ 40 ∧ (productFiber e V w).card ≤ 40 := by
      rcases hedits with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hcaps w
      · exact (hcaps w).symm
    have hcostUV : cost cap22Cost U + cost cap22Cost V ≤ 88 := by
      rcases hedits with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hcost
      · rw [add_comm]
        exact hcost
    rcases hbranch with ho | hw
    · obtain ⟨hle, hstrict⟩ := ordinary23_loss (H := H) L U V hn (by omega) ho
        (by omega) hcap hcostUV
      refine ⟨hle, fun heq => ?_⟩
      have hv : V.card = 0 := by
        by_contra! h
        exact (hstrict (Nat.pos_of_ne_zero h)).ne heq.symm
      exact ⟨by omega, card_eq_zero.mp hv⟩
    · have hw' : U.card = 58 + V.card := by omega
      have hs : 23 * (L.card - 23) < totalLoss U + totalLoss V := by
        by_cases hHorz : ∀ a ∈ L, a ∈ H
        · have h := wrapped23_horizontal_loss L U hH hHorz (by omega)
            (by omega) (by omega) (fun w => (hcap w).1)
          change _ ≤ totalLoss U at h
          omega
        · push Not at hHorz
          obtain ⟨a, haL, haH⟩ := hHorz
          have halow : U.card - shiftCount U a ≤ 22 := by
            have ha : loss a ≤ 22 := hL a haL
            have hs := hsplit a haL
            rcases hedits with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
          by_cases hc21 : c ≤ 21
          · have hcUV : cost cappedProfile U + cost cappedProfile V ≤ 84 := by
              rcases hedits with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hcost21 hc21
              · rw [add_comm]
                exact hcost21 hc21
            exact (haH (cap21_wrapped_no_transverse (H := H) U V a hw' hcap hcUV halow)).elim
          · have hmark : B.card - shiftCount B (f iMax) = 22 := by
              change c = 22
              omega
            obtain ⟨hy0, hscore⟩ :=
              wrapped_transverse_of_live_rounding L B C U V f iMax hf hfL
                (fun a ha haH => hexc a ha haH iMax) hmark hround hedits hw' a haL haH
                (hL a haL) hcap hcostUV
            have hoverlap : shiftTripleCount L U ≤ 35 * L.card + 523 := by
              by_cases hl : L.card ≤ 81
              · have h := hscore.trans (min_le_left _ _)
                omega
              · have h := hscore.trans (min_le_right _ _)
                norm_num at h
                omega
            have hsum := Twenty.sum_losses_eq L U
            change totalLoss U = L.card * U.card - shiftTripleCount L U at hsum
            rw [show U.card = 58 by omega, Nat.mul_comm L.card 58] at hsum
            omega
      exact ⟨hs.le, fun heq => (hs.ne heq.symm).elim⟩
  have hlow : 23 * (L.card - 23) ≤ ∑ a ∈ L, loss a ∧
      ((∑ a ∈ L, loss a) = 23 * (L.card - 23) →
        X.card = 23 ∧ Y = ∅ ∨ Y.card = 23 ∧ X = ∅) := by
    rw [hsumL]
    rcases le_total Y.card X.card with hXY | hYX
    · rw [max_eq_left hXY, min_eq_right hXY] at hbranch
      have h := hdom X Y hbranch (Or.inl ⟨rfl, rfl⟩)
      exact ⟨h.1, fun heq => Or.inl (h.2 heq)⟩
    · rw [max_eq_right hYX, min_eq_left hYX] at hbranch
      rw [add_comm]
      have h := hdom Y X hbranch (Or.inr ⟨rfl, rfl⟩)
      exact ⟨h.1, fun heq => Or.inr (h.2 heq)⟩
  have hLA : L ⊆ A := filter_subset _ _
  have hge (a) (ha : a ∈ A \ L) : 23 ≤ loss a := by
    by_contra! h
    exact (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨(mem_sdiff.mp ha).1, h⟩)
  have hconst : (∑ _ ∈ A \ L, (23 : ℕ)) = 23 * (A.card - L.card) := by
    simp [card_sdiff_of_subset hLA, Nat.mul_comm]
  have hrest := sum_le_sum hge
  have hcards := card_le_card hLA
  have htotal : (∑ a ∈ A \ L, loss a) + (∑ a ∈ L, loss a) = ∑ a ∈ A, loss a :=
    sum_sdiff hLA
  refine ⟨by have := hlow.1; omega, fun heq => ?_⟩
  have hEqL : (∑ a ∈ L, loss a) = 23 * (L.card - 23) := by have := hlow.1; omega
  have hEqOutside : (∑ a ∈ A \ L, loss a) = ∑ _ ∈ A \ L, (23 : ℕ) := by
    omega
  have houtside (a) (ha : a ∈ A \ L) : loss a = 23 := by
    have hz : (∑ a ∈ A \ L, (loss a - 23)) = 0 := by
      rw [sum_tsub_distrib _ (fun a ha => hge a ha), hEqOutside, Nat.sub_self]
    have hle := single_le_sum (f := fun a => loss a - 23) (fun _ _ => Nat.zero_le _) ha
    rw [hz] at hle
    have := hge a ha
    omega
  have hdiff (E V : Finset (Ambient n)) (he : E.card = 23) (hv : V = ∅)
      (hloss : (∑ a ∈ L, loss a) = totalLoss E + totalLoss V) :
      ∀ x ∈ E, ∀ y ∈ E, y - x ∈ L := by
    apply differences_of_full_overlap
    have hcount := Twenty.sum_losses_eq L E
    change totalLoss E = L.card * E.card - shiftTripleCount L E at hcount
    rw [hEqL, hv] at hloss
    simp only [totalLoss, card_empty, Nat.zero_sub, sum_const_zero, add_zero] at hloss
    dsimp only [totalLoss] at hcount
    rw [he] at hloss hcount ⊢
    omega
  refine ⟨f, hfL, hf, ?_⟩
  rcases hlow.2 hEqL with ⟨he, hv⟩ | ⟨he, hv⟩
  · have hr : B.card % 81 = 23 := by
      have hv' : Y.card = 0 := by simp [hv]
      omega
    simp only [ite_eq_left hr]
    exact ⟨he, hv, hdiff X Y he hv hsumL, houtside⟩
  · have hr : B.card % 81 ≠ 23 := by
      have hv' : X.card = 0 := by simp [hv]
      omega
    simp only [ite_eq_right hr]
    exact ⟨he, hv, hdiff Y X he hv (hsumL.trans (add_comm _ _)), houtside⟩

private theorem upper_twenty_three {n : ℕ} (A B : Finset (Ambient n)) (hA : 27 ≤ A.card)
    (hq : min (B.card % 81) (81 - B.card % 81) = 23) :
    shiftTripleCount A B ≤ A.card * B.card - 23 * (A.card - 23) := by
  rcases ambient_rank hA (card_le_ambient A) with hn | ⟨rfl, hs⟩
  · have ht := lt_ambient_of_residue hn (card_le_ambient B) (by omega)
    have he := endpoint27_add_loss_of_le_twentyseven (t := B.card) (q := 23) (by decide) hq.symm
    exact upper_of_many_low_of_card A B hA (by decide)
      (fun S hS => loss_at_least_on_27_of_endpoint B S hn ht hS he)
      (fun h => (loss_of_many_low_twenty_three A B hn hq h).1)
  · rw [rankThree_count (card_le_ambient B) A B hs rfl, hs, hq]

/-- The attained natural maximum at residue distance twenty-three. -/
theorem greatest_ordered_triple_count_twenty_three {n s t : ℕ}
    (hs : 27 ≤ s) (hs' : s ≤ 81) (hfeas : s ≤ 3 ^ n) (ht : t ≤ 3 ^ n)
    (hq : min (t % 81) (81 - t % 81) = 23) :
    IsGreatest
      {k : ℕ | ∃ A B : Finset (Fin n → ZMod 3), A.card = s ∧ B.card = t ∧
        ((A ×ˢ B ×ˢ B).filter fun p => p.1 + p.2.1 = p.2.2).card = k}
      (s * t - 23 * (s - 23)) := by
  constructor
  · rcases ambient_rank hs hfeas with hn | ⟨rfl, rfl⟩
    · have ht' := lt_ambient_of_residue hn ht (by omega)
      by_cases h : s = 27
      · subst s
        have he := endpoint27_add_loss_of_le_twentyseven (t := t) (q := 23) (by decide) hq.symm
        have hmax := result_24_to_27_all_residues hn (s := 27) (by decide) le_rfl ht'
        rw [← endpoint_eq_published _ _ (by decide)] at hmax
        have hf : TwentyFourToTwentySeven.endpoint 27 t = 27 * t - 23 * (27 - 23) := by omega
        exact hf ▸ hmax.1
      · exact attainment hn (by omega) hs' ht' (by decide) hq.symm
    · obtain ⟨B, _, hB⟩ := exists_subset_card_eq (s := (univ : Finset (Ambient 3))) (by
        simpa [ZMod.card] using ht)
      exact ⟨univ, B, by simp [ZMod.card], hB,
        hq ▸ rankThree_count ht univ B (by simp [ZMod.card]) hB⟩
  · rintro k ⟨A, B, rfl, rfl, rfl⟩
    exact upper_twenty_three A B hs hq

/-- The attained signed Problem 7.1 expression at residue distance twenty-three. -/
theorem problem_7_1_twenty_three {n s t : ℕ}
    (hs : 27 ≤ s) (hs' : s ≤ 81) (hfeas : s ≤ 3 ^ n) (ht : t ≤ 3 ^ n)
    (hq : min (t % 81) (81 - t % 81) = 23) :
    let r := t % 81
    IsGreatest
      {k : ℤ | ∃ A B : Finset (Fin n → ZMod 3), A.card = s ∧ B.card = t ∧
        (((A ×ˢ B ×ˢ B).filter fun p => p.1 + p.2.1 = p.2.2).card : ℤ) = k}
      ((s : ℤ) * ((t : ℤ) - r) + (r : ℤ) ^ 2 -
        (81 - (s : ℤ)) * max 0 (max ((r : ℤ) - 27) (2 * (r : ℤ) - 81))) := by
  intro r
  have hmax := greatest_ordered_triple_count_twenty_three hs hs' hfeas ht hq
  rw [publishedInteger_eq_cast_of_le_twentyseven_of_le (q := 23)
    (by omega) (rfl : t % 81 = r) hq.symm (by decide)]
  constructor
  · obtain ⟨A, B, hA, hB, hcount⟩ := hmax.1
    exact ⟨A, B, hA, hB, congrArg (fun k : ℕ => (k : ℤ)) hcount⟩
  · rintro k ⟨A, B, hA, hB, rfl⟩
    exact_mod_cast hmax.2 ⟨A, B, hA, hB, rfl⟩

namespace WeightedBasis

export LowResidues
  (linearIndependent_update_of_notMem_span exists_min_weight_independent_with_max)

end WeightedBasis

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues
