/- GID: D5/S0/FiniteGeometry/JohnsonRaviTransverseCubeFibers
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviTransverseCubeFibers
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Horizontal deficit and directional cap accounting across transverse cube fibers. -/

import D5.S0.FiniteGeometry.JohnsonRaviSeventeenCertificate

/-! # Transverse cube fibers and seven-shift coordinate bounds -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum

open scoped BigOperators
open Finset SeventeenCertificate

/-- The three independent coordinate pairs and zero. -/
def cubeSevenShifts : Finset Cube :=
  insertOppositePair (insertOppositePair (insertOppositePair {0} cubeFirst) cubeSecond) cubeThird

/-- The slice cardinals are a permutation of (0,3,3) or (24,24,27). -/
private def exceptionalSevenOccupancy (a b c : ℕ) : Prop :=
  (a + b + c = 6 ∧ min a (min b c) = 0 ∧ max a (max b c) = 3) ∨
    (a + b + c = 75 ∧ min a (min b c) = 24 ∧ max a (max b c) = 27)

def exceptionalSliceScore (S : Finset Cube) : ℕ :=
  shiftCount S cubeFirst + shiftCount S cubeSecond + shiftCount S cubeThird

def exceptionalSliceSupport (S : Finset Cube) : ℕ :=
  min 1 (shiftCount S cubeFirst) + min 1 (shiftCount S cubeSecond) +
    min 1 (shiftCount S cubeThird)

private theorem exceptional_slice_score_le (S : Finset Cube)
    (hm : S.card = 0 ∨ S.card = 3) : exceptionalSliceScore S ≤ S.card := by
  have h := independent_triple_cube S
  have hprofile : independentTripleDeficit (S.card : ZMod 27) = 4 * S.card := by
    rcases hm with h0 | h3
    · rw [h0]
      decide
    · rw [h3]
      decide
  rw [hprofile] at h
  unfold exceptionalSliceScore
  omega

private theorem exceptional_shiftCount_translate (S : Finset Cube) (t u : Cube) :
    shiftCount (S.map (Equiv.addRight t).toEmbedding) u = shiftCount S u := by
  rw [shiftCount, Finset.filter_map, Finset.card_map, shiftCount]
  congr 1
  ext p
  simp [Finset.mem_map_equiv, add_assoc]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
-- Kernel reduction checks all pairs of translated vertices.
/-- A saturated triangle has edges in only one coordinate direction.
Translate one vertex to zero, leaving just 27² ordered pairs to check. -/
private theorem exceptional_normalized_triangle :
    ∀ q r : Cube, exceptionalSliceScore {0, q, r} = 3 →
      exceptionalSliceSupport {0, q, r} ≤ 1 := by
  decide +kernel

theorem exceptional_slice_support (S : Finset Cube)
    (hm : S.card = 0 ∨ S.card = 3) (hsat : exceptionalSliceScore S = S.card) :
    exceptionalSliceSupport S ≤ S.card / 3 := by
  rcases hm with h0 | h3
  · have hS := Finset.card_eq_zero.mp h0
    subst S
    decide
  · rw [h3] at hsat ⊢
    obtain ⟨p, q, r, _, _, _, rfl⟩ := Finset.card_eq_three.mp h3
    have hm : ({p, q, r} : Finset Cube).map (Equiv.addRight (-p)).toEmbedding =
        {0, q - p, r - p} := by
      simp [sub_eq_add_neg]
    have h := exceptional_normalized_triangle (q - p) (r - p)
    rw [← hm] at h
    simp only [exceptionalSliceScore, exceptionalSliceSupport,
      exceptional_shiftCount_translate] at hsat h ⊢
    exact h hsat

private theorem exceptional_small_fiber (C : Finset (Cube × F))
    (hocc : (slice C 0).card + (slice C 1).card + (slice C 2).card = 6 ∧
      min (slice C 0).card (min (slice C 1).card (slice C 2).card) = 0 ∧
      max (slice C 0).card (max (slice C 1).card (slice C 2).card) = 3)
    (hFirst : C.card - shiftCount C (cubeFirst, 0) ≤ 4)
    (hSecond : C.card - shiftCount C (cubeSecond, 0) ≤ 4)
    (hThird : C.card - shiftCount C (cubeThird, 0) ≤ 4) :
    24 < 2 * ((C.card - shiftCount C (cubeFirst, 0)) +
      (C.card - shiftCount C (cubeSecond, 0)) +
      (C.card - shiftCount C (cubeThird, 0))) := by
  have hcard : C.card = (slice C 0).card + (slice C 1).card + (slice C 2).card := by
    rw [card_eq_sum_productFibers (AddEquiv.refl (Cube × F)), ternary_sum]
    rfl
  have hhorizontal (u : Cube) : shiftCount C (u, 0) =
      shiftCount (slice C 0) u + shiftCount (slice C 1) u + shiftCount (slice C 2) u := by
    rw [shiftCount_eq_sum_productFibers (AddEquiv.refl (Cube × F)) C (u, 0) u rfl, ternary_sum]
    rfl
  obtain ⟨htotal, hmin, hmax⟩ := hocc
  have hm0 : (slice C 0).card = 0 ∨ (slice C 0).card = 3 := by omega
  have hm1 : (slice C 1).card = 0 ∨ (slice C 1).card = 3 := by omega
  have hm2 : (slice C 2).card = 0 ∨ (slice C 2).card = 3 := by omega
  clear hmin hmax
  have h0 := exceptional_slice_score_le (slice C 0) hm0
  have h1 := exceptional_slice_score_le (slice C 1) hm1
  have h2 := exceptional_slice_score_le (slice C 2) hm2
  by_contra! hbad
  -- The horizontal bound is saturated in both three-point slices.
  have hsat : exceptionalSliceScore (slice C 0) + exceptionalSliceScore (slice C 1) +
      exceptionalSliceScore (slice C 2) = 6 := by
    rw [hhorizontal cubeFirst, hhorizontal cubeSecond, hhorizontal cubeThird] at hbad
    unfold exceptionalSliceScore at h0 h1 h2 ⊢
    omega
  have hsupport0 := exceptional_slice_support (slice C 0) hm0 (by omega)
  have hsupport1 := exceptional_slice_support (slice C 1) hm1 (by omega)
  have hsupport2 := exceptional_slice_support (slice C 2) hm2 (by omega)
  -- Each capped deficit requires positive overlap in its direction.
  have hone (u : Cube) (hu : C.card - shiftCount C (u, 0) ≤ 4) :
      1 ≤ min 1 (shiftCount (slice C 0) u) + min 1 (shiftCount (slice C 1) u) +
        min 1 (shiftCount (slice C 2) u) := by
    rw [hhorizontal u] at hu
    omega
  have hFirst' := hone cubeFirst hFirst
  have hSecond' := hone cubeSecond hSecond
  have hThird' := hone cubeThird hThird
  -- The two saturated nonempty slices can support at most two axes.
  have hsupport : exceptionalSliceSupport (slice C 0) +
      exceptionalSliceSupport (slice C 1) + exceptionalSliceSupport (slice C 2) ≤ 2 := by
    omega
  unfold exceptionalSliceSupport at hsupport
  omega -splitMinMax

theorem exceptional_slice_compl_card (C : Finset (Cube × F)) (z : F) :
    (slice Cᶜ z).card = 27 - (slice C z).card := by
  classical
  have h : slice Cᶜ z = (slice C z)ᶜ := by
    ext p
    have hmem (D : Finset (Cube × F)) : p ∈ slice D z ↔ (p, z) ∈ D := by
      unfold slice productFiber
      rw [@Finset.mem_filter]
      exact and_iff_right (Finset.mem_univ p)
    simp only [Finset.mem_compl, hmem]
  rw [h, Finset.card_compl, card_cube]

/-- Under the three horizontal caps, the exceptional occupancy has total
horizontal deficit strictly greater than 24. Complementing the fiber
preserves each directional deficit. -/
private theorem exceptional_seven_fiber_deficit (C : Finset (Cube × F))
    (hocc : exceptionalSevenOccupancy (slice C 0).card (slice C 1).card (slice C 2).card)
    (hFirst : C.card - shiftCount C (cubeFirst, 0) ≤ 4)
    (hSecond : C.card - shiftCount C (cubeSecond, 0) ≤ 4)
    (hThird : C.card - shiftCount C (cubeThird, 0) ≤ 4) :
    24 < 2 * ((C.card - shiftCount C (cubeFirst, 0)) +
      (C.card - shiftCount C (cubeSecond, 0)) +
      (C.card - shiftCount C (cubeThird, 0))) := by
  rcases hocc with hsmall | ⟨htotal, hmin, hmax⟩
  · exact exceptional_small_fiber C hsmall hFirst hSecond hThird
  have hocc' : (slice Cᶜ 0).card + (slice Cᶜ 1).card + (slice Cᶜ 2).card = 6 ∧
      min (slice Cᶜ 0).card (min (slice Cᶜ 1).card (slice Cᶜ 2).card) = 0 ∧
      max (slice Cᶜ 0).card (max (slice Cᶜ 1).card (slice Cᶜ 2).card) = 3 := by
    simp only [exceptional_slice_compl_card]
    omega
  have hcard : Cᶜ.card = 81 - C.card := by
    rw [Finset.card_compl, show Fintype.card (Cube × F) = 81 by decide]
  have hC : C.card ≤ 81 := C.card_le_univ.trans_eq (by decide)
  have hinvariance (u : Cube × F) :
      Cᶜ.card - shiftCount Cᶜ u = C.card - shiftCount C u := by
    have := complement_shiftCount C u
    omega
  have h := exceptional_small_fiber Cᶜ hocc'
    (by rwa [hinvariance]) (by rwa [hinvariance]) (by rwa [hinvariance])
  simpa only [hinvariance] using h

theorem cubeSeven_score {G : Type*} [AddCommGroup G] [DecidableEq G]
    (C : Finset G) (f : Cube ↪ G) (h0 : f 0 = 0) (hneg : ∀ p, f (-p) = -f p) :
    shiftTripleCount (cubeSevenShifts.map f) C =
      C.card + 2 * (shiftCount C (f cubeFirst) + shiftCount C (f cubeSecond) +
        shiftCount C (f cubeThird)) := by
  rw [shiftTripleCount_eq_sum_shiftCount, Finset.sum_map]
  unfold cubeSevenShifts insertOppositePair
  repeat first | rw [Finset.sum_insert (by decide)] | rw [Finset.sum_singleton]
  simp only [hneg, h0, shiftCount_neg, shiftCount_zero]
  omega

theorem cubeSeven_subset (D : Finset Cube)
    (h0 : 0 ∈ D) (hneg : ∀ p ∈ D, -p ∈ D)
    (h1 : cubeFirst ∈ D) (h2 : cubeSecond ∈ D) (h3 : cubeThird ∈ D) :
    cubeSevenShifts ⊆ D := by
  intro p hp
  simp only [cubeSevenShifts, insertOppositePair, mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h3
  · exact hneg _ h3
  · exact h2
  · exact hneg _ h2
  · exact h1
  · exact hneg _ h1
  · exact h0

/-- The exceptional seven-shift occupancy costs at least 26 under cap four. -/
theorem seven_exceptional_horizontal_deficit (C : Finset (Cube × F)) (a b c : Fin 28)
    (ha : a.val = (slice C 0).card) (hb : b.val = (slice C 1).card)
    (hc : c.val = (slice C 2).card) (hpattern : Exceptional a b c)
    (hcap : ∀ d ∈ cubeSevenShifts, C.card - shiftCount C (d, 0) ≤ 4) :
    26 ≤ 7 * C.card - shiftTripleCount (cubeHorizontal cubeSevenShifts) C := by
  have hocc : exceptionalSevenOccupancy (slice C 0).card (slice C 1).card (slice C 2).card := by
    simp only [Exceptional, Fin.ext_iff, ha, hb, hc] at hpattern
    unfold exceptionalSevenOccupancy
    rcases hpattern with h | h | h | h | h | h <;>
      rcases h with ⟨h₀, h₁, h₂⟩ <;> simp [h₀, h₁, h₂]
  have hex := exceptional_seven_fiber_deficit C hocc
    (hcap cubeFirst (by decide)) (hcap cubeSecond (by decide)) (hcap cubeThird (by decide))
  have hneg (p : Cube) :
      liftProductShift (AddEquiv.refl (Cube × F)) (-p) =
        -liftProductShift (AddEquiv.refl (Cube × F)) p := by
    change (-p, (0 : F)) = -(p, (0 : F))
    simp
  rw [cubeHorizontal, cubeSeven_score _ _ (by rfl) hneg]
  change 26 ≤ 7 * C.card - (C.card + 2 *
    (shiftCount C (cubeFirst, 0) + shiftCount C (cubeSecond, 0) + shiftCount C (cubeThird, 0)))
  have hFirst := shiftCount_le_card C (cubeFirst, 0)
  have hSecond := shiftCount_le_card C (cubeSecond, 0)
  have hThird := shiftCount_le_card C (cubeThird, 0)
  omega

theorem score_le_mul_card {G : Type*} [AddCommGroup G] [DecidableEq G]
    (S B : Finset G) : shiftTripleCount S B ≤ S.card * B.card := by
  rw [shiftTripleCount_eq_sum_shiftCount]
  calc
    _ ≤ ∑ _a ∈ S, B.card := Finset.sum_le_sum fun a _ => shiftCount_le_card B a
    _ = _ := by simp

/-- Transfer the horizontal deficit, the transverse spread, and each directional cap
to cube slices of the four-dimensional fibers. -/
theorem with_transverse_cube_fibers
    {n : ℕ} (S B : Finset (Ambient n)) (s : ℕ)
    (hS : S.card = s) (hneg : ∀ p ∈ S, -p ∈ S) (h0 : 0 ∈ S)
    (u v w z : Ambient n) (hLI : LinearIndependent F ![u, v, w])
    (hspan : ∀ p ∈ S, p ∈ Submodule.span F (Set.range ![u, v, w]))
    (hz : z ∉ Submodule.span F (Set.range ![u, v, w]))
    (hInside : ∀ p ∈ S, shiftCount B z ≤ shiftCount B p)
    (finish : ∀ (W : Submodule F (Ambient n)) [Fintype W]
      (D : Finset Cube) (C : W → Finset (Cube × F)) (a b c : W → Fin 28),
      D.card = s → 0 ∈ D → (∀ p ∈ D, -p ∈ D) →
      (u ∈ S → cubeFirst ∈ D) → (v ∈ S → cubeSecond ∈ D) → (w ∈ S → cubeThird ∈ D) →
      (∀ i, (a i).val = (slice (C i) 0).card) →
      (∀ i, (b i).val = (slice (C i) 1).card) →
      (∀ i, (c i).val = (slice (C i) 2).card) →
      (∀ i p, p ∈ D → (C i).card - shiftCount (C i) (p, 0) ≤ B.card - shiftCount B z) →
      (∑ i : W, tripleResidue (a i) (b i) (c i)) = (B.card : ZMod 27) →
      (∑ i : W, spread (a i).val (b i).val (c i).val) ≤ B.card - shiftCount B z →
      (∑ i : W, (s * (C i).card - shiftTripleCount (cubeHorizontal D) (C i))) =
        s * B.card - shiftTripleCount S B → False) : False := by
  classical
  obtain ⟨W, e, D, hmap, eu, ev, ew, ez⟩ :=
    exists_transverse_cube_coordinates S u v w z hLI hspan hz
  let : Fintype W := Fintype.ofFinite W
  let f := e.toAddEquiv
  let C := productFiber f B
  let q := B.card - shiftCount B z
  let E := fun i : W => s * (C i).card - shiftTripleCount (cubeHorizontal D) (C i)
  let V := fun i : W => (C i).card - shiftCount (C i) (0, 1)
  have hD : D.card = s := by
    simpa only [cubeHorizontal, Finset.card_map, hS] using congrArg Finset.card hmap
  have hlift (p : Cube) : (liftProductShift f (p, 0)) ∈ S ↔ p ∈ D := by
    rw [← hmap, Finset.mem_map', cubeHorizontal]
    exact Finset.mem_map' (liftProductShift (AddEquiv.refl (Cube × F)))
  have hmem (p : Ambient n) (d : Cube) (hp : p ∈ S) (he : e p = ((d, 0), 0)) : d ∈ D := by
    apply (hlift d).1
    have he' : liftProductShift f (d, 0) = p := f.symm_apply_eq.mpr he.symm
    rwa [he']
  have hDz := hmem 0 0 h0 (map_zero e)
  have hDn (p : Cube) (hp : p ∈ D) : -p ∈ D := by
    have hn := hneg _ ((hlift p).2 hp)
    apply (hlift (-p)).1
    change f.symm ((-p, 0), 0) ∈ S
    have he : ((-p, (0 : F)), (0 : W)) = -((p, (0 : F)), (0 : W)) := by simp
    rw [he, map_neg]
    exact hn
  have hc (i : W) : (C i).card = (slice (C i) 0).card + (slice (C i) 1).card +
      (slice (C i) 2).card := by
    rw [card_eq_sum_productFibers (AddEquiv.refl (Cube × F)), ternary_sum]
    rfl
  have hCard (i : W) (p : F) : (slice (C i) p).card < 28 :=
    ((slice (C i) p).card_le_univ.trans_eq card_cube).trans_lt (by decide)
  let a := fun i => (⟨(slice (C i) 0).card, hCard i 0⟩ : Fin 28)
  let b := fun i => (⟨(slice (C i) 1).card, hCard i 1⟩ : Fin 28)
  let c := fun i => (⟨(slice (C i) 2).card, hCard i 2⟩ : Fin 28)
  have hLocalV (i : W) : spread (a i).val (b i).val (c i).val ≤ V i := by
    have hv := fourth_le_pairwise_min (C i)
    unfold V
    rw [hc i]
    dsimp only [a, b, c, Fin.val_mk]
    unfold spread
    omega
  have hSumH : ∑ i : W, E i = s * B.card - shiftTripleCount S B := by
    rw [← hmap, shiftTripleCount_liftProductShift, card_eq_sum_productFibers f B, Finset.mul_sum]
    unfold E C
    rw [Finset.sum_tsub_distrib _ (fun i _ => by
      simpa only [cubeHorizontal, Finset.card_map, hD] using
        score_le_mul_card (cubeHorizontal D) (productFiber f B i))]
  have hSumV : ∑ i : W, V i = q := by
    unfold q V C
    rw [card_eq_sum_productFibers f B, shiftCount_eq_sum_productFibers f B z (0, 1) ez,
      Finset.sum_tsub_distrib _ (fun i _ => shiftCount_le_card (productFiber f B i) (0, 1))]
  have hG : (∑ i : W, spread (a i).val (b i).val (c i).val) ≤ q := by
    rw [← hSumV]
    exact Finset.sum_le_sum fun i _ => hLocalV i
  have hr : (∑ i : W, tripleResidue (a i) (b i) (c i)) = (B.card : ZMod 27) := by
    simp only [tripleResidue, ← Nat.cast_sum]
    congr 1
    rw [card_eq_sum_productFibers f B]
    exact Finset.sum_congr rfl fun i _ => (hc i).symm
  have hdir (i : W) (p : Cube) (hp : p ∈ D) :
      (C i).card - shiftCount (C i) (p, 0) ≤ q := by
    let x := liftProductShift f (p, 0)
    have hx := (hlift p).2 hp
    have hxq : B.card - shiftCount B x ≤ q := Nat.sub_le_sub_left (hInside x hx) _
    have he : f x = ((p, 0), 0) := f.apply_symm_apply _
    rw [card_eq_sum_productFibers f B, shiftCount_eq_sum_productFibers f B x (p, 0) he,
      ← Finset.sum_tsub_distrib _ (fun j _ => shiftCount_le_card (C j) (p, 0))] at hxq
    exact (Finset.single_le_sum (f := fun j : W => (C j).card - shiftCount (C j) (p, 0))
      (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hxq
  exact finish W D C a b c hD hDz hDn (fun h => hmem u _ h eu) (fun h => hmem v _ h ev)
    (fun h => hmem w _ h ew) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hdir hr hG hSumH

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum
