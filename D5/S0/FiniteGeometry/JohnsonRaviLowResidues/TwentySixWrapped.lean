/- GID: D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixWrapped
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixWrapped
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Ambient transverse wrapped loss at residue distance twenty-six. -/

import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixWrappedCertificate
import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixEditProfile
import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFour

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues

open Finset Module TwentyFourToTwentySeven TwentyFourToTwentySeven.FiberOccupancy
open Endpoint QuotientLoss WeightedBasis WrappedFibers
open Distance25.Wrapped (totalPairs crossPairs outsidePerShift)
open scoped BigOperators symmDiff Classical

attribute [local instance] CappedAxes.submoduleFintype

open LowResidues (exists_wrapped_top_three transverse_all_pair_overlap
  exists_sorted_fiber_indices sum_fiber_indices prefixFibers sum_prefix_fibers
  sum_complement_fibers sum_modThreeDefect capCost_zero positive_occupancies
  square_fiber_sum_le)

private theorem weak_cap25_le_strong (z : Fin 41) :
    Distance26Wrapped.capCost26 25 z.val ≤ Distance26Edit.cap25Cost z.val := by
  revert z
  decide +kernel

set_option maxHeartbeats 3000000 in
/-- The transverse wrapped majority edits at residue distance 26 in ambient coordinates. -/
theorem wrapped_transverse26 {n : ℕ}
    (L B X Y : Finset (Ambient n)) (f : Fin 4 → Ambient n) (iMax : Fin 4) :
    let loss := fun a => B.card - shiftCount B a
    let c := loss (f iMax)
    let H := Submodule.span F (Set.range f)
    let C := majorityRound H B
    (∀ i, f i ∈ L) →
    LinearIndependent F f →
    (∀ g : Fin 4 → Ambient n, (∀ i, g i ∈ L) → LinearIndependent F g →
      (∑ i, loss (f i)) ≤ ∑ i, loss (g i)) →
    (∀ i, loss (f i) ≤ c) →
    (∀ a ∈ L, loss a ≤ 25) →
    (∀ a ∈ L, ∀ b, a + b ∈ C ↔ b ∈ C) →
    ((X = B \ C ∧ Y = C \ B) ∨ (X = C \ B ∧ Y = B \ C)) →
    28 ≤ L.card →
    (∃ a ∈ L, a ∉ H) →
    X.card = 55 + Y.card →
    26 * (L.card - 26) ≤
      (∑ a ∈ L, (X.card - shiftCount X a)) + (∑ a ∈ L, (Y.card - shiftCount Y a)) := by
  classical
  intro loss c H C hfL hf hmin hmax hL hround hedits hcard houtside hmass
  let e := (coordinates H).toAddEquiv
  let W := Exists.choose (Submodule.exists_isCompl H)
  let x : W → ℕ := fun w => (productFiber e X w).card
  let y : W → ℕ := fun w => (productFiber e Y w).card
  let D := horizontalShifts H L
  let Li := L.filter (fun u => u ∈ H)
  let Lo := L.filter (fun u => u ∉ H)
  let h := D.card
  let k := Lo.card
  have hcHi : c ≤ 25 := hL _ (hfL iMax)
  have hbasis : (∑ i, loss (f i)) ≤ 4 * c := by
    calc
      _ ≤ ∑ _ : Fin 4, c := sum_le_sum fun i _ => hmax i
      _ = _ := by simp
  obtain ⟨_, _, herr⟩ := rankFour_majority_rounding_le_basis_loss B f hf
  change (B ∆ C).card ≤ ∑ i, loss (f i) at herr
  rw [Finset.symmDiff_def, card_union_of_disjoint disjoint_sdiff_sdiff] at herr
  have hmassCap : X.card + Y.card ≤ 4 * c := by
    rcases hedits with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hcLo : 14 ≤ c := by omega
  have hfiber (w : W) : x w ≤ 40 ∧ y w ≤ 40 := by
    have hfib := ((capped_edit_fiber_profile B f hf).2.1 w).2.1
    change (productFiber e (B \ C) w).card + (productFiber e (C \ B) w).card ≤ 40 at hfib
    rcases hedits with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> constructor <;> dsimp only [x, y] <;> omega
  have hprice :
      (∑ w, Distance26Wrapped.capCost26 c (x w)) + (∑ w, Distance26Wrapped.capCost26 c (y w)) ≤
        ∑ i, loss (f i) := by
    by_cases hc : c = 25
    · have lower (z : ℕ) (hz : z ≤ 40) :
          Distance26Wrapped.capCost26 c z ≤ Distance26Edit.cap25Cost z := by
        rw [hc]
        exact weak_cap25_le_strong ⟨z, by omega⟩
      have hbudget := Distance26Edit.cap25_edit_budget B f hf (fun i => (hmax i).trans hcHi)
      have hs :
          (∑ w, Distance26Edit.cap25Cost (x w)) +
            (∑ w, Distance26Edit.cap25Cost (y w)) ≤ ∑ i, loss (f i) := by
        rcases hedits with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hbudget
        · rw [add_comm]
          exact hbudget
      exact (Nat.add_le_add
        (sum_le_sum fun w _ => lower (x w) (hfiber w).1)
        (sum_le_sum fun w _ => lower (y w) (hfiber w).2)).trans hs
    · have hbudget := Distance25.Wrapped.cap_edit_budget25 B f hf c hmax
      rcases hedits with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simpa only [Distance26Wrapped.capCost26, ite_eq_right hc] using hbudget
      · rw [add_comm]
        simpa only [Distance26Wrapped.capCost26, ite_eq_right hc] using hbudget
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
  let p := Distance26Wrapped.partitionCost c a + Distance26Wrapped.partitionCost c b
  have haSum : a.sum = X.card := by
    rw [card_eq_sum_productFibers e X]
    simpa using sum_fiber_indices x xs hxs hsx id rfl
  have hbSum : b.sum = Y.card := by
    rw [card_eq_sum_productFibers e Y]
    simpa using sum_fiber_indices y ys hys hsy id rfl
  have hp : p ≤ ∑ i, loss (f i) := by
    have hz : Distance26Wrapped.capCost26 c 0 = 0 := by
      by_cases hc : c = 25
      · rw [hc]
        decide
      · rw [Distance26Wrapped.capCost26, ite_eq_right hc]
        by_cases hd : c = 24
        · rw [hd]
          decide
        · rw [Distance25.Wrapped.capCost25, ite_eq_right hd]
          exact capCost_zero hcLo (by omega)
    change (a.map (Distance26Wrapped.capCost26 c)).sum + (b.map (Distance26Wrapped.capCost26 c)).sum ≤ _
    rw [sum_fiber_indices x xs hxs hsx _ hz, sum_fiber_indices y ys hys hsy _ hz]
    exact hprice
  have hSpreadLoss (u : Ambient n) (huL : u ∈ L) (huH : u ∉ H) :
      topSpread a + topSpread b ≤ loss u := by
    rw [hspreadA, hspreadB, hsplit u huL]
    exact Nat.add_le_add (hxloss u huH) (hyloss u huH)
  have haMass : a.sum = 55 + b.sum := by rwa [haSum, hbSum]
  have hspread : topSpread a + topSpread b ≤ 25 :=
    (hSpreadLoss u₀ hu₀L hu₀H).trans (hL u₀ hu₀L)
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
  have hrank (i j : ℕ) :
      inside ≤ rankGroupedBound h c p (a.take i ++ b.take j).sum
        ((a.take i ++ b.take j).filter (fun z => z % 3 != 0)).length
        (a.drop i ++ b.drop j).sum (wrappedPartitionSquares (a.drop i ++ b.drop j)) := by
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
    have hpred : (fun z : ℕ => decide (z % 3 ≠ 0)) = (fun z : ℕ => z % 3 != 0) := by
      funext z
      by_cases hz : z % 3 = 0 <;> simp [hz]
    simpa only [List.countP_eq_length_filter, hpred, a, b, wrappedPartitionSquares] using hb
  have hHorizontal : inside ≤ Distance26Wrapped.horizontalCap h c a b := by
    unfold Distance26Wrapped.horizontalCap
    apply (List.le_min?_iff List.min?_cons').mpr
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hbase
    · simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hv
      obtain ⟨i, _, j, _, rfl⟩ := hv
      exact hrank i j
  let M := a.sum + b.sum
  let totalPairs := Distance25.Wrapped.totalPairs a b
  let crossPairs := Distance25.Wrapped.crossPairs a b
  let outsidePerShift := Distance25.Wrapped.outsidePerShift c a b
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
    dsimp only [outsidePerShift, Distance25.Wrapped.outsidePerShift]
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
    change outside ≤ a.sum ^ 2 + b.sum ^ 2 - wrappedPartitionSquares (a ++ b)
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
    rw [show totalPairs = X.card ^ 2 + Y.card ^ 2 by simp only [totalPairs, Distance25.Wrapped.totalPairs, haSum, hbSum]]
    exact Nat.add_le_add (all_pair_overlap X L) (all_pair_overlap Y L)
  have hn := Distance26Wrapped.wrapped_transverse_numeric26 hcLo hcHi
    (positive_occupancies x xs hsx hxcap) (positive_occupancies y ys hsy hycap)
    hsortA hsortB haMass (hp.trans hbasis) hspread hh hk (hparts ▸ hcard)
  change min (Distance26Wrapped.horizontalCap h c a b + min (k * outsidePerShift) crossPairs)
    totalPairs ≤ (M - 26) * (h + k) + 676 at hn
  have hbound := (le_min (Nat.add_le_add hHorizontal
    (le_min hOutsidePerShift hOutsidePairs)) htotalPairs).trans hn
  rw [htotal, hparts, show M = X.card + Y.card by simp only [M, haSum, hbSum]] at hbound
  have hLX := Twenty.sum_losses_eq L X
  have hLY := Twenty.sum_losses_eq L Y
  have hbudget_eq :
      (X.card + Y.card - 26) * L.card + 26 * (L.card - 26) + 676 =
        L.card * X.card + L.card * Y.card := by
    have hm : 26 ≤ X.card + Y.card := by omega
    have hl : 26 ≤ L.card := by omega
    have hm' := congrArg (L.card * ·) (Nat.sub_add_cancel hm)
    have hl' := congrArg (26 * ·) (Nat.sub_add_cancel hl)
    rw [Nat.mul_add, Nat.mul_add] at hm'
    rw [Nat.mul_add, Nat.mul_comm 26 L.card] at hl'
    rw [Nat.mul_comm (X.card + Y.card - 26) L.card]
    omega
  omega


end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues
