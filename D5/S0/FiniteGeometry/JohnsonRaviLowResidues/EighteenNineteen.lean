/- GID: D5/S0/FiniteGeometry/JohnsonRaviLowResidues/EighteenNineteen
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviLowResidues/EighteenNineteen
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Quotient comparison and wrapped edit loss at residue distances 18 and 19. -/

import D5.S0.FiniteGeometry.JohnsonRaviTwentyFourToTwentySeven.FiberOccupancy
import D5.S0.FiniteGeometry.JohnsonRaviTwentyFourToTwentySeven.OddUpperBounds

/-! Quotient orbits and fiber losses for the two wrapped residue distances. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues

open Finset Module TwentyFourToTwentySeven
open TwentyFourToTwentySeven.FiberOccupancy
open scoped BigOperators symmDiff Classical

/-- Partition-cost rows for the recurrence P_M(w+j) ≤ P_M(w)+p(j).
Only caps used by the wrapped-case certificates are stored. -/
private def partitionCost (cap total : ℕ) : ℕ :=
  let row : Array ℕ :=
    match cap with
    | 32 => #[0, 4, 7, 9, 12, 14, 15, 17, 18, 18, 21, 23, 24, 26, 27, 27, 28,
        28, 27, 29, 30, 30, 31, 31, 30, 30, 29, 27, 30, 32, 33, 35, 36, 40,
        43, 45, 45, 48, 50, 51, 53, 54, 54, 55, 55, 54, 56, 57, 57, 58, 58,
        57, 57, 56, 54, 57, 59, 60, 62, 63, 66, 68, 69, 71, 72, 76, 78, 80]
    | 33 => #[0, 4, 7, 9, 12, 14, 15, 17, 18, 18, 21, 23, 24, 26, 27, 27, 28,
        28, 27, 29, 30, 30, 31, 31, 30, 30, 29, 27, 30, 32, 33, 35, 36, 36,
        40, 43, 45, 48, 50, 51, 53, 54, 54, 55, 55, 54, 56, 57, 57, 58, 58,
        57, 57, 56, 54, 57, 59, 60, 62, 63, 63, 66, 68, 69, 71, 72, 72, 76]
    | 34 => #[0, 4, 7, 9, 12, 14, 15, 17, 18, 18, 21, 23, 24, 26, 27, 27, 28,
        28, 27, 29, 30, 30, 31, 31, 30, 30, 29, 27, 30, 32, 33, 35, 36, 36,
        37, 41, 44, 46, 49, 51, 52, 54, 54, 55, 55, 54, 56, 57, 57, 58, 58,
        57, 57, 56, 54, 57, 59, 60, 62, 63, 63, 64, 67, 69, 70, 72, 72, 73]
    | _ => #[0, 4, 7, 9, 12, 14, 15, 17, 18, 18, 21, 23, 24, 26, 27, 27, 28,
        28, 27, 29, 30, 30, 31, 31, 30, 30, 29, 27, 30, 32, 33, 35, 36, 36,
        37, 37, 36, 38, 39, 39, 40, 44, 47, 49, 52, 54, 55, 57, 57, 58, 58,
        57, 57, 56, 54, 57, 59, 60, 62, 63, 63, 64, 64, 63, 65, 66, 66, 67]
  row.getD total 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
-- Verify each stored recurrence row against all its possible last parts.
private theorem partition_step (j : Fin 41) (w : Fin 68) :
    (j.val ≤ 32 → j.val + w.val ≤ 67 →
      partitionCost 32 (j.val + w.val) ≤ profileFour j.val + partitionCost 32 w.val) ∧
    (j.val ≤ 33 → j.val + w.val ≤ 67 →
      partitionCost 33 (j.val + w.val) ≤ profileFour j.val + partitionCost 33 w.val) ∧
    (j.val ≤ 34 → j.val + w.val ≤ 67 →
      partitionCost 34 (j.val + w.val) ≤ profileFour j.val + partitionCost 34 w.val) ∧
    (j.val + w.val ≤ 67 →
      partitionCost 40 (j.val + w.val) ≤ profileFour j.val + partitionCost 40 w.val) := by
  revert j w
  decide +kernel

private theorem partitionCost_le_sum {ι : Type*} (S : Finset ι) (z : ι → ℕ) {cap : ℕ}
    (hc : cap = 32 ∨ cap = 33 ∨ cap = 34 ∨ cap = 40)
    (hz : ∀ w ∈ S, z w ≤ cap) (ht : (∑ w ∈ S, z w) ≤ 67) :
    partitionCost cap (∑ w ∈ S, z w) ≤ ∑ w ∈ S, profileFour (z w) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    rcases hc with rfl | rfl | rfl | rfl <;> decide
  | @insert w S hw ih =>
    rw [sum_insert hw] at ht
    simp only [sum_insert hw]
    have hj := hz w (mem_insert_self _ _)
    have h := partition_step ⟨z w, by omega⟩ ⟨∑ v ∈ S, z v, by omega⟩
    refine le_trans ?_ (Nat.add_le_add_left
      (ih (fun v hv => hz v (mem_insert_of_mem hv)) (by omega)) _)
    rcases hc with rfl | rfl | rfl | rfl
    · exact h.1 hj ht
    · exact h.2.1 hj ht
    · exact h.2.2.1 hj ht
    · exact h.2.2.2 ht

private theorem profileFour_twice_le (z : ℕ) (hz : z ≤ 8) : 2 * z ≤ profileFour z := by
  have h : ∀ i : Fin 9, 2 * i.val ≤ profileFour i.val := by decide +kernel
  exact h ⟨z, by omega⟩

private def wrappedCap (x : ℕ) : ℕ := (x + 36) / 3

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
-- Check the bounded occupancies in the three marked fibers.
private theorem marked_certificate (i : Fin 6) (m : Fin 26) (a b : Fin 19) :
    let x := 62 + i.val
    let M := 9 + m.val
    let u := (M - 18) + a.val
    let v := (M - 18) + b.val
    M ≤ wrappedCap x → v ≤ u → u ≤ M → M + u + v ≤ x →
      72 < profileFour M + profileFour u + profileFour v +
        partitionCost (wrappedCap x) (x - (M + u + v)) + partitionCost 40 i.val := by
  revert i m a b
  decide +kernel

private noncomputable local instance submoduleFintype {n : ℕ}
    (H : Submodule F (Ambient n)) : Fintype H := Fintype.ofFinite H

section Quotient

variable {n : ℕ} {H : Submodule F (Ambient n)}
local notation "W" => Exists.choose (Submodule.exists_isCompl H)
local notation "e" => LinearEquiv.toAddEquiv (coordinates H)

private theorem card_fiber_drop (B : Finset (Ambient n)) (a : Ambient n) (w : ↥W) :
    (productFiber e B w).card - (productFiber e B ((e a).2 + w)).card ≤
      B.card - shiftCount B a := by
  let D := B.map (e).toEquiv.toEmbedding
  have hf (v : ↥W) : productFiber (AddEquiv.refl (↥H × ↥W)) D v = productFiber e B v := by
    ext h
    simp [D, mem_productFiber, Finset.mem_map_equiv]
  have h := Twenty.across_le_loss D (e a) w
  have hshift : shiftCount D (e a) = shiftCount B a := shiftCount_map (e) B a
  change (productFiber (AddEquiv.refl _) D w).card -
    (productFiber (AddEquiv.refl _) D ((e a).2 + w)).card ≤
      D.card - shiftCount D (e a) at h
  rwa [hf w, hf ((e a).2 + w), hshift, show D.card = B.card by simp [D]] at h

private theorem card_fiber_drop_neg (B : Finset (Ambient n)) (a : Ambient n) (w : ↥W) :
    (productFiber e B w).card - (productFiber e B (-(e a).2 + w)).card ≤
      B.card - shiftCount B a := by
  simpa only [map_neg, Prod.snd_neg, shiftCount_neg] using card_fiber_drop B (-a) w

private theorem add_eq_neg (d : ↥W) : d + d = -d := by
  have ht : (3 : ℕ) • d = 0 := by
    rw [← Nat.cast_smul_eq_nsmul F, show ((3 : ℕ) : F) = 0 by decide, zero_smul]
  rw [three_nsmul] at ht
  exact eq_neg_of_add_eq_zero_left (by simpa only [add_assoc] using ht)

private theorem orbit_distinct (d w : ↥W) (h : d ≠ 0) :
    d + w ≠ w ∧ -d + w ≠ w ∧ d + w ≠ -d + w := by
  refine ⟨by simpa using h, by simpa using h, ?_⟩
  intro he
  have hh := add_right_cancel he
  apply h
  have hz : (d + d) + d = 0 := by rw [add_eq_neg, neg_add_cancel]
  calc
    d = ((-d) + d) + d := by simp
    _ = (d + d) + d := by rw [← hh]
    _ = 0 := hz

private theorem sum_three_le (z : ↥W → ℕ) (d w : ↥W) (hd : d ≠ 0) :
    z w + z (d + w) + z (-d + w) ≤ ∑ v, z v := by
  obtain ⟨h₁, h₂, h₃⟩ := orbit_distinct d w hd
  simpa [h₁.symm, h₂.symm, h₃, add_assoc] using
    (sum_le_sum_of_subset_of_nonneg (f := z)
      (subset_univ ({w, d + w, -d + w} : Finset ↥W)) fun _ _ _ => Nat.zero_le _)

end Quotient

private theorem mixed_occupancy {x y z q : ℕ} (hq : q ≤ 19)
    (hx : x ≤ 81) (hy : y ≤ 81) (hz : z ≤ 81)
    (hxy : x - y < q) (hyx : y - x < q)
    (hxz : x - z < q) (hyz : y - z < q)
    (hzx : z - x < q) (hzy : z - y < q)
    (hbudget : min x (81 - x) + min y (81 - y) + min z (81 - z) ≤ 72) :
    (81 < 2 * x ↔ 81 < 2 * y) := by
  by_cases hxf : 81 < 2 * x <;> by_cases hyf : 81 < 2 * y <;>
    by_cases hzf : 81 < 2 * z
  all_goals omega

private theorem low_stabilizes_majority {n q : ℕ} (B : Finset (Ambient n))
    (f : Fin 4 → Ambient n) (a : Ambient n) (hq : q ≤ 19)
    (hH : Nat.card (Submodule.span F (Set.range f)) = 81)
    (herr : (B ∆ majorityRound (Submodule.span F (Set.range f)) B).card ≤ 72)
    (hlow : B.card - shiftCount B a < q) :
    ∀ x, a + x ∈ majorityRound (Submodule.span F (Set.range f)) B ↔
      x ∈ majorityRound (Submodule.span F (Set.range f)) B := by
  let H := Submodule.span F (Set.range f)
  let e := (coordinates H).toAddEquiv
  let d := (e a).2
  let m := fun w => (productFiber e B w).card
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
  have hsum : (∑ v, min (m v) (81 - m v)) ≤ 72 := by
    rw [majority_error_eq_sum_minority B f] at herr
    change (∑ v, min (m v) (productFiber e B v)ᶜ.card) ≤ 72 at herr
    simpa only [card_compl, hcard] using herr
  apply (mixed_occupancy hq (hcap w) (hcap (d + w)) (hcap (-d + w))
    (hplus w) (by simpa using hminus (d + w)) (hminus w)
    (by simpa only [hp] using hplus (d + w))
    (by simpa using hplus (-d + w))
    (by simpa only [hm] using hminus (-d + w)) ?_).symm
  exact (sum_three_le (fun v => min (m v) (81 - m v)) d w hd).trans hsum

private theorem sum_erase_three {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (z : ι → ℕ) {a b c : ι} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hba : b ≠ a) (hca : c ≠ a) (hcb : c ≠ b) :
    (∑ v ∈ ((S.erase a).erase b).erase c, z v) + (z a + z b + z c) = ∑ v ∈ S, z v := by
  have h₁ := sum_erase_add S z ha
  have h₂ := sum_erase_add (S.erase a) z (mem_erase.mpr ⟨hba, hb⟩)
  have h₃ := sum_erase_add ((S.erase a).erase b) z (mem_erase.mpr ⟨hcb, mem_erase.mpr ⟨hca, hc⟩⟩)
  omega

private theorem wrapped_eighteen_sizes {n : ℕ} {H : Submodule F (Ambient n)}
    (X Y : Finset (Ambient n)) (hwrap : X.card = Y.card + 63)
    (hedit : X.card + Y.card ≤ 68)
    (hcap : ∀ w, (productFiber (coordinates H).toAddEquiv X w).card ≤ 40 ∧
      (productFiber (coordinates H).toAddEquiv Y w).card ≤ 40)
    (hcost : (∑ w, profileFour (productFiber (coordinates H).toAddEquiv X w).card) +
      (∑ w, profileFour (productFiber (coordinates H).toAddEquiv Y w).card) ≤ 68) :
    X.card = 63 ∧ Y.card = 0 := by
  let e := (coordinates H).toAddEquiv
  change (∑ w, profileFour (productFiber e X w).card) +
    (∑ w, profileFour (productFiber e Y w).card) ≤ 68 at hcost
  have hx : partitionCost 40 X.card ≤ ∑ w, profileFour (productFiber e X w).card := by
    rw [card_eq_sum_productFibers e X]
    exact partitionCost_le_sum univ _ (by decide) (fun w _ => (hcap w).1)
      (by rw [← card_eq_sum_productFibers e X]; omega)
  have hy : partitionCost 40 Y.card ≤ ∑ w, profileFour (productFiber e Y w).card := by
    rw [card_eq_sum_productFibers e Y]
    exact partitionCost_le_sum univ _ (by decide) (fun w _ => (hcap w).2)
      (by rw [← card_eq_sum_productFibers e Y]; omega)
  by_contra hne
  have h : ∀ y : Fin 3, 0 < y.val →
      68 < partitionCost 40 (63 + y.val) + partitionCost 40 y.val := by decide +kernel
  have h' := h ⟨Y.card, by omega⟩ (by dsimp; omega)
  dsimp only at h'
  rw [show 63 + Y.card = X.card by omega] at h'
  omega

private theorem wrapped_no_transverse {n q : ℕ} {H : Submodule F (Ambient n)}
    (X Y : Finset (Ambient n)) (a : Ambient n)
    (hqlo : 18 ≤ q) (hqhi : q ≤ 19)
    (hwrap : X.card = Y.card + (81 - q))
    (hedit : X.card + Y.card ≤ 4 * (q - 1))
    (hcap : ∀ w, (productFiber (coordinates H).toAddEquiv X w).card ≤ 40 ∧
      (productFiber (coordinates H).toAddEquiv Y w).card ≤ 40)
    (hcost : (∑ w, profileFour (productFiber (coordinates H).toAddEquiv X w).card) +
      (∑ w, profileFour (productFiber (coordinates H).toAddEquiv Y w).card) ≤ 4 * (q - 1))
    (hsize : q = 18 → X.card = 63)
    (hlow : X.card - shiftCount X a < q) : a ∈ H := by
  let e := (coordinates H).toAddEquiv
  let d := (e a).2
  let z := fun w => (productFiber e X w).card
  let k := fun w => (productFiber e Y w).card
  change (∀ w, z w ≤ 40 ∧ k w ≤ 40) at hcap
  change (∑ w, profileFour (z w)) + (∑ w, profileFour (k w)) ≤ _ at hcost
  have hx : ∑ w, z w = X.card := (card_eq_sum_productFibers e X).symm
  have hy : ∑ w, k w = Y.card := (card_eq_sum_productFibers e Y).symm
  by_contra ha
  have hd : d ≠ 0 := fun h =>
    ha ((Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero H _
      (Submodule.exists_isCompl H).choose_spec).mp h)
  obtain ⟨w, _, hw⟩ := exists_mem_eq_sup univ (univ_nonempty : (univ : Finset _).Nonempty) z
  have hmax (v) : z v ≤ z w := hw ▸ le_sup (f := z) (mem_univ v)
  let M := z w
  let u := z (d + w)
  let v := z (-d + w)
  have hu : M - u < q := (card_fiber_drop X a w).trans_lt hlow
  have hv : M - v < q := (card_fiber_drop_neg X a w).trans_lt hlow
  have hthree : M + u + v ≤ X.card := (sum_three_le z d w hd).trans_eq hx
  have hM : M ≤ 40 := (hcap w).1
  have huM : u ≤ M := hmax _
  have hvM : v ≤ M := hmax _
  have hycost : partitionCost 40 Y.card ≤ ∑ w, profileFour (k w) := by
    rw [← hy]
    exact partitionCost_le_sum univ k (by decide) (fun w _ => (hcap w).2) (by omega)
  rcases (show q = 18 ∨ q = 19 by omega) with rfl | rfl
  · have hx63 := hsize rfl
    have hcost32 : partitionCost 32 X.card ≤ ∑ w, profileFour (z w) := by
      rw [← hx]
      exact partitionCost_le_sum univ z (by decide)
        (fun v _ => (hmax v).trans (by omega)) (by omega)
    rw [hx63, show partitionCost 32 63 = 71 by decide] at hcost32
    omega
  · let x := X.card
    have hxd : 62 ≤ x ∧ x ≤ 67 := by dsimp [x]; omega
    by_cases hsmall : M ≤ 8
    · have h₂ : 2 * X.card ≤ ∑ w, profileFour (z w) := by
        rw [← hx, mul_sum]
        exact sum_le_sum fun v _ => profileFour_twice_le _ ((hmax v).trans hsmall)
      omega
    have hcapM : M ≤ wrappedCap x := by unfold wrappedCap; change M ≤ (X.card + 36) / 3; omega
    have hrow : wrappedCap x = 32 ∨ wrappedCap x = 33 ∨ wrappedCap x = 34 ∨
        wrappedCap x = 40 := by unfold wrappedCap; omega
    obtain ⟨h₁, h₂, h₃⟩ := orbit_distinct d w hd
    let S := (((univ : Finset _).erase w).erase (d + w)).erase (-d + w)
    have hsplit (g : _ → ℕ) :
        (∑ i ∈ S, g i) + (g w + g (d + w) + g (-d + w)) = ∑ i, g i :=
      sum_erase_three univ g (mem_univ _) (mem_univ _) (mem_univ _) h₁ h₂ h₃.symm
    have hs : (∑ i ∈ S, z i) = x - (M + u + v) := by
      have h := hsplit z
      change _ + (M + u + v) = _ at h
      rw [hx] at h
      dsimp [x]
      omega
    have hrest := partitionCost_le_sum S z hrow (fun i _ => (hmax i).trans hcapM)
      (by rw [hs]; omega)
    rw [hs] at hrest
    have hparts := hsplit (fun i => profileFour (z i))
    change _ + (profileFour M + profileFour u + profileFour v) = _ at hparts
    have hcert (u' v' : ℕ) (horder : v' ≤ u') (huM : u' ≤ M)
        (hu' : M - u' < 19) (hv' : M - v' < 19) (hsum : M + u' + v' ≤ x) :
        72 < profileFour M + profileFour u' + profileFour v' +
          partitionCost (wrappedCap x) (x - (M + u' + v')) + partitionCost 40 Y.card := by
      have hcap : wrappedCap x ≤ 34 := by unfold wrappedCap; omega
      have h := marked_certificate ⟨x - 62, by omega⟩ ⟨M - 9, by omega⟩
        ⟨u' - (M - 18), by omega⟩ ⟨v' - (M - 18), by omega⟩
      dsimp only at h
      rw [show 62 + (x - 62) = x by omega, show 9 + (M - 9) = M by omega,
        show M - 18 + (u' - (M - 18)) = u' by omega,
        show M - 18 + (v' - (M - 18)) = v' by omega,
        show x - 62 = Y.card by dsimp [x]; omega] at h
      exact h hcapM horder huM hsum
    by_cases huv : v ≤ u
    · have h := hcert u v huv huM hu hv hthree
      omega
    · have h := hcert v u (by omega) hvM hv hu (by omega)
      rw [show M + v + u = M + u + v by omega] at h
      omega

set_option maxHeartbeats 1000000 in
-- Check the omitted-shift identity on the bounded fiber sizes and shift counts.
private theorem fiber_deficit_identity (l : Fin 54) (z : Fin 41) :
    TwentyFourToTwentySeven.deficit 27 (z.val : ZMod 27) + (l.val + 1) * min z.val 27 + z.val ^ 2 =
      (l.val + 28) * z.val + (81 - (l.val + 28)) * omittedOverlapMin 81 z.val := by
  revert l z
  decide +kernel

private theorem horizontal_deficit_le {n : ℕ} {H : Submodule F (Ambient n)}
    (L X : Finset (Ambient n)) (hH : Nat.card H = 81)
    (hL : ∀ a ∈ L, a ∈ H) (hlarge : 28 ≤ L.card)
    (hcap : ∀ w, (productFiber (coordinates H).toAddEquiv X w).card ≤ 40) :
    TwentyFourToTwentySeven.deficit 27 (X.card : ZMod 27) +
          (L.card - 27) * (∑ w, min (productFiber (coordinates H).toAddEquiv X w).card 27) ≤
        ∑ a ∈ L, (X.card - shiftCount X a) := by
  let e := (coordinates H).toAddEquiv
  let j : L ↪ H :=
    ⟨fun a => ⟨a.val, hL _ a.property⟩,
      fun _ _ h => Subtype.ext (congrArg (fun x : H => (x : Ambient n)) h)⟩
  let D := L.attach.map j
  have hD : D.card = L.card := by simp [D]
  have h81 : Fintype.card H = 81 := by rw [← Nat.card_eq_fintype_card]; exact hH
  have hDhi : D.card ≤ 81 := D.card_le_univ.trans_eq h81
  have hDlo : 28 ≤ D.card := by rwa [hD]
  have hmap : D.map (liftProductShift e) = L := by
    have hj : j.trans (liftProductShift e) = Function.Embedding.subtype (· ∈ L) := by
      apply Function.Embedding.ext
      intro a
      change e.symm ((⟨a.val, hL _ a.property⟩ : H), 0) = a.val
      rw [← horizontal_of_mem H a.val (hL _ a.property)]
      exact e.symm_apply_apply a.val
    simp only [D, map_map, hj, attach_map_val]
  let z := fun w => (productFiber e X w).card
  let m := fun w => min (z w) 27
  have hz : ∑ w, z w = X.card := (card_eq_sum_productFibers e X).symm
  have hdefsum : TwentyFourToTwentySeven.deficit 27 (X.card : ZMod 27) ≤
      ∑ w, TwentyFourToTwentySeven.deficit 27 (z w : ZMod 27) := by
    rw [← hz, Nat.cast_sum]
    exact Finset.le_sum_of_subadditive _ (by decide)
      (TwentyFourToTwentySeven.OddUpperBounds.deficit_subadditive 27 (Or.inr rfl)) univ _
  have hlocal (w) : shiftTripleCount D (productFiber e X w) +
      (TwentyFourToTwentySeven.deficit 27 (z w : ZMod 27) + (D.card - 27) * m w) ≤
        D.card * z w := by
    have h := shiftTripleCount_add_omittedOverlapMin_le D (productFiber e X w)
    rw [h81] at h
    change _ + (81 - D.card) * omittedOverlapMin 81 (z w) ≤ (z w) ^ 2 at h
    have hcap' : z w ≤ 40 := hcap w
    have h' := fiber_deficit_identity ⟨D.card - 28, by omega⟩ ⟨z w, by omega⟩
    dsimp only at h'
    rw [show D.card - 28 + 28 = D.card by omega,
      show D.card - 28 + 1 = D.card - 27 by omega] at h'
    change _ + (TwentyFourToTwentySeven.deficit 27 (z w : ZMod 27) + (D.card - 27) * min (z w) 27) ≤ _
    omega
  have hsum := sum_le_sum (s := univ) fun w _ => hlocal w
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, hz,
    ← shiftTripleCount_liftProductShift e D X, hmap, hD] at hsum
  have htotal := Twenty.sum_losses_eq L X
  change _ + (L.card - 27) * (∑ w, m w) ≤ _
  omega

private theorem horizontal_loss {n : ℕ} {H : Submodule F (Ambient n)}
    (L X : Finset (Ambient n)) (hH : Nat.card H = 81)
    (hL : ∀ a ∈ L, a ∈ H) (hlarge : 28 ≤ L.card)
    (hxlo : 62 ≤ X.card) (hxhi : X.card ≤ 67)
    (hcap : ∀ w, (productFiber (coordinates H).toAddEquiv X w).card ≤ 40) :
    TwentyFourToTwentySeven.deficit 27 (X.card : ZMod 27) +
          (L.card - 27) * (∑ w, min (productFiber (coordinates H).toAddEquiv X w).card 27) ≤
        ∑ a ∈ L, (X.card - shiftCount X a) ∧
      183 + 31 * (L.card - 28) ≤ ∑ a ∈ L, (X.card - shiftCount X a) := by
  let e := (coordinates H).toAddEquiv
  let m := ∑ w, min (productFiber e X w).card 27
  have h := horizontal_deficit_le L X hH hL hlarge hcap
  have habsorb : X.card ≤ 2 * m := by
    dsimp only [m]
    rw [card_eq_sum_productFibers e X, mul_sum]
    exact sum_le_sum fun w _ => by
      have hh := hcap w
      change (productFiber e X w).card ≤ 40 at hh
      omega
  have h152 : 152 ≤ TwentyFourToTwentySeven.deficit 27 (X.card : ZMod 27) := by
    have h : ∀ t : Fin 6, 152 ≤ TwentyFourToTwentySeven.deficit 27 ((62 + t.val : ℕ) : ZMod 27) := by decide +kernel
    have h' := h ⟨X.card - 62, by omega⟩
    change 152 ≤ TwentyFourToTwentySeven.deficit 27 ((62 + (X.card - 62) : ℕ) : ZMod 27) at h'
    rwa [show 62 + (X.card - 62) = X.card by omega] at h'
  have hweighted := Nat.mul_le_mul_left (L.card - 27) (show 31 ≤ m by omega)
  refine ⟨h, ?_⟩
  change _ + (L.card - 27) * m ≤ _ at h
  rw [show 183 + 31 * (L.card - 28) = 152 + (L.card - 27) * 31 by omega]
  omega

/-- At residue distances eighteen and nineteen, each low-loss shift stabilizes
the rank-four majority rounding and its loss splits over the two edit signs.
The wrapped branch forces horizontal shifts and gives a strict lower bound
on the dominant sign's loss when there are at least 28 low shifts. -/
theorem rankFour_low_shift_loss {n q : ℕ} (L B : Finset (Ambient n))
    (f : Fin 4 → Ambient n) (hf : LinearIndependent F f)
    (hqlo : 18 ≤ q) (hqhi : q ≤ 19)
    (hq : q = min (B.card % 81) (81 - B.card % 81))
    (hL : ∀ a ∈ L, B.card - shiftCount B a < q)
    (hbudget : (∑ i, (B.card - shiftCount B (f i))) ≤ 4 * (q - 1)) :
    let C := majorityRound (Submodule.span F (Set.range f)) B
    let X := B \ C
    let Y := C \ B
    (∀ a ∈ L, (∀ x, a + x ∈ C ↔ x ∈ C) ∧
      B.card - shiftCount B a = (X.card - shiftCount X a) + (Y.card - shiftCount Y a)) ∧
    (∑ a ∈ L, (B.card - shiftCount B a)) =
      (∑ a ∈ L, (X.card - shiftCount X a)) + (∑ a ∈ L, (Y.card - shiftCount Y a)) ∧
    X.card + Y.card ≤ 4 * (q - 1) ∧
    (max X.card Y.card = min X.card Y.card + q ∨
      max X.card Y.card = min X.card Y.card + (81 - q) ∧
      (∀ a ∈ L, a ∈ Submodule.span F (Set.range f)) ∧
      (q = 18 → max X.card Y.card = 63 ∧ min X.card Y.card = 0) ∧
      (28 ≤ L.card → ∀ U : Finset (Ambient n), (U = X ∨ U = Y) →
        U.card = max X.card Y.card →
        let e := (coordinates (Submodule.span F (Set.range f))).toAddEquiv
        let loss := ∑ a ∈ L, (U.card - shiftCount U a)
        TwentyFourToTwentySeven.deficit 27 (U.card : ZMod 27) +
            (L.card - 27) * (∑ w, min (productFiber e U w).card 27) ≤ loss ∧
          183 + 31 * (L.card - 28) ≤ loss ∧ q * (L.card - q) < loss)) := by
  intro C X Y
  let H := Submodule.span F (Set.range f)
  obtain ⟨hH, hC, herror⟩ := rankFour_majority_rounding_le_basis_loss B f hf
  change Nat.card H = 81 at hH
  change 81 ∣ C.card at hC
  change (B ∆ C).card ≤ _ at herror
  have herr := herror.trans hbudget
  have herr72 : (B ∆ C).card ≤ 72 := by omega
  have he : X.card + Y.card ≤ 4 * (q - 1) := by
    have hc : (B ∆ C).card = X.card + Y.card := by
      rw [Finset.symmDiff_def, card_union_of_disjoint disjoint_sdiff_sdiff]
    omega
  have hstable (a : Ambient n) (ha : a ∈ L) : ∀ x, a + x ∈ C ↔ x ∈ C :=
    low_stabilizes_majority B f a hqhi hH herr72 (hL a ha)
  have hsplit (a : Ambient n) (ha : a ∈ L) :
      B.card - shiftCount B a =
        (X.card - shiftCount X a) + (Y.card - shiftCount Y a) :=
    Rounding.loss_eq_loss_sdiff_add_loss_sdiff B C a
      (hstable a ha)
  have hsum : (∑ a ∈ L, (B.card - shiftCount B a)) =
      (∑ a ∈ L, (X.card - shiftCount X a)) + (∑ a ∈ L, (Y.card - shiftCount Y a)) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl hsplit
  refine ⟨fun a ha => ⟨hstable a ha, hsplit a ha⟩, hsum, he, ?_⟩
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
  rcases hbranch with h | h
  · exact Or.inl h
  refine Or.inr ⟨h, ?_⟩
  obtain ⟨hlocal, hcost⟩ := rankFour_edit_fiber_profile B f hf
  let e := (coordinates H).toAddEquiv
  have hcap (w) : (productFiber e X w).card ≤ 40 ∧ (productFiber e Y w).card ≤ 40 := by
    have hc := (hlocal w).2.1
    change (productFiber e X w).card + (productFiber e Y w).card ≤ 40 at hc
    omega
  change (∑ w, profileFour (productFiber e X w).card) +
    (∑ w, profileFour (productFiber e Y w).card) ≤ _ at hcost
  have hdom (U V : Finset (Ambient n)) (hw : U.card = V.card + (81 - q))
      (he : U.card + V.card ≤ 4 * (q - 1))
      (hcap : ∀ w, (productFiber e U w).card ≤ 40 ∧ (productFiber e V w).card ≤ 40)
      (hcost : (∑ w, profileFour (productFiber e U w).card) +
        (∑ w, profileFour (productFiber e V w).card) ≤ 4 * (q - 1))
      (hlow : ∀ a ∈ L, U.card - shiftCount U a < q) :
      (∀ a ∈ L, a ∈ H) ∧ (q = 18 → U.card = 63 ∧ V.card = 0) ∧
      (28 ≤ L.card →
        let loss := ∑ a ∈ L, (U.card - shiftCount U a)
        TwentyFourToTwentySeven.deficit 27 (U.card : ZMod 27) +
            (L.card - 27) * (∑ w, min (productFiber e U w).card 27) ≤ loss ∧
          183 + 31 * (L.card - 28) ≤ loss ∧ q * (L.card - q) < loss) := by
    have hsize (h18 : q = 18) : U.card = 63 ∧ V.card = 0 := by
      rw [h18] at hw he
      exact wrapped_eighteen_sizes U V hw he hcap (by simpa only [h18] using hcost)
    have hhorizontal : ∀ a ∈ L, a ∈ H := fun a ha =>
      wrapped_no_transverse U V a hqlo hqhi hw he hcap hcost
        (fun h => (hsize h).1) (hlow a ha)
    refine ⟨hhorizontal, hsize, fun hlarge => ?_⟩
    obtain ⟨hdef, hlinear⟩ := horizontal_loss L U hH hhorizontal hlarge
      (by omega) (by omega) (fun w => (hcap w).1)
    refine ⟨hdef, hlinear, ?_⟩
    rcases (show q = 18 ∨ q = 19 by omega) with rfl | rfl <;> omega
  by_cases hXY : Y.card ≤ X.card
  · rw [max_eq_left hXY, min_eq_right hXY] at h ⊢
    obtain ⟨hhorizontal, hsize, hbound⟩ := hdom X Y h he hcap (hcost.trans hbudget)
      (fun a ha => by have h₁ := hsplit a ha; have h₂ := hL a ha; omega)
    refine ⟨hhorizontal, hsize, ?_⟩
    rintro hlarge U (rfl | rfl) hcard
    · exact hbound hlarge
    · omega
  · have hYX : X.card ≤ Y.card := by omega
    rw [max_eq_right hYX, min_eq_left hYX] at h ⊢
    have hc : _ ≤ 4 * (q - 1) := hcost.trans hbudget
    rw [add_comm] at hc
    obtain ⟨hhorizontal, hsize, hbound⟩ := hdom Y X h (by omega) (fun w => (hcap w).symm) hc
      (fun a ha => by have h₁ := hsplit a ha; have h₂ := hL a ha; omega)
    refine ⟨hhorizontal, hsize, ?_⟩
    rintro hlarge U (rfl | rfl) hcard
    · omega
    · exact hbound hlarge

namespace QuotientLoss

export LowResidues
  (card_fiber_drop card_fiber_drop_neg add_eq_neg orbit_distinct sum_three_le
   sum_erase_three fiber_deficit_identity horizontal_deficit_le)

end QuotientLoss

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues
