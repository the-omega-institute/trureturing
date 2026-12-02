/- GID: D5/S0/FiniteGeometry/JohnsonRaviSeventeenShiftMaximum
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviSeventeenShiftMaximum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp ternary additive-triple maximum for seventeen shifts at every residue. -/

import D5.S0.FiniteGeometry.JohnsonRaviSixteenShiftMaximum

import D5.S0.FiniteGeometry.JohnsonRaviSeventeenCertificate

/-! # The ternary additive-triple maximum for seventeen shifts

The sixteen-shift bound and parity cap the eighth greedy opposite pair.
For a transverse direction the joint occupancy bound leaves one local case,
which the individual directional caps exclude.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum

open scoped BigOperators
open Finset

open SeventeenCertificate

private def predecessorDeficit (r : ZMod 27) : ℕ :=
  16 * r.val + 11 * omittedMin r.val - r.val ^ 2

private theorem seventeen_subadditive : ∀ a b : ZMod 27,
    seventeenDeficit (a + b) ≤ seventeenDeficit a + seventeenDeficit b := by
  decide +kernel

private theorem seventeen_increment : ∀ r : ZMod 27,
    seventeenDeficit r = predecessorDeficit r + min (cyclicDistance r) 9 ∧
    seventeenDeficit r % 2 = 0 := by
  decide +kernel

private theorem seventeen_formula (t : ℕ) :
    17 * t - seventeenDeficit (t : ZMod 27) =
      17 * (t - t % 27) + (t % 27) ^ 2 -
        10 * max (t % 27 - 9) (2 * (t % 27) - 27) := by
  have h := (by decide +kernel : ∀ r : ZMod 27,
    r.val ^ 2 + seventeenDeficit r = 17 * r.val + 10 * omittedMin r.val) (t : ZMod 27)
  rw [ZMod.val_natCast, omittedMin] at h
  have := Nat.mod_le t 27
  omega

private theorem seventeen_cube_upper (D C : Finset Cube) (hD : D.card = 17) :
    shiftTripleCount D C + seventeenDeficit (C.card : ZMod 27) ≤ 17 * C.card := by
  have hC : C.card < 28 := (C.card_le_univ.trans_eq card_cube).trans_lt (by decide)
  have hOcc := (by decide +kernel : ∀ m : Fin 28,
    m.val ^ 2 + seventeenDeficit (m.val : ZMod 27) = 17 * m.val + 10 * omittedMin m.val)
      ⟨C.card, hC⟩
  have h := cube_omitted_upper D C
  rw [hD] at h
  change _ + 10 * omittedMin C.card ≤ _ at h
  dsimp only at hOcc
  omega

private theorem sixteen_deficit_upper {n : ℕ} (A B : Finset (Ambient n))
    (hA : A.card = 16) (hn : 4 ≤ n) (hB : B.card < 3 ^ n) :
    shiftTripleCount A B + predecessorDeficit (B.card : ZMod 27) ≤ 16 * B.card := by
  have h := (result_sixteen hn hB).2 (show shiftTripleCount A B ∈ _ from
    ⟨A, B, hA, rfl, rfl⟩)
  change shiftTripleCount A B ≤
    16 * (B.card - B.card % 27) + (B.card % 27) ^ 2 - 11 * omittedMin (B.card % 27) at h
  have hdef := (by decide +kernel : ∀ r : ZMod 27,
    r.val ^ 2 + predecessorDeficit r = 16 * r.val + 11 * omittedMin r.val) (B.card : ZMod 27)
  rw [ZMod.val_natCast] at hdef
  have hle := (by decide +kernel : ∀ r : ZMod 27, predecessorDeficit r ≤ 16 * r.val)
    (B.card : ZMod 27)
  rw [ZMod.val_natCast] at hle
  have := Nat.mod_le B.card 27
  omega

private theorem seventeen_residue_attainment : ∀ r : ZMod 27,
    (cubeInitialSegment r.val).card = r.val ∧
      shiftTripleCount (cubeInitialSegment 17) (cubeInitialSegment r.val) +
        seventeenDeficit r = 17 * r.val := by
  decide +kernel

private theorem seventeen_attainment {n t : ℕ} (hn : 4 ≤ n) (ht : t < 3 ^ n) :
    ∃ A B : Finset (Ambient n), A.card = 17 ∧ B.card = t ∧
      shiftTripleCount A B = 17 * t - seventeenDeficit (t : ZMod 27) := by
  have hR := seventeen_residue_attainment (t : ZMod 27)
  rw [ZMod.val_natCast] at hR
  obtain ⟨A, B, hA, hB, hscore⟩ :=
    exists_lifted_cube_attainment (by omega) ht (cubeInitialSegment 17) _ hR.1
  have hcard : (cubeInitialSegment 17).card = 17 := by decide +kernel
  rw [hcard] at hA hscore
  exact ⟨A, B, hA, hB, by omega⟩


private abbrev SeventeenBranch (s : ℕ) : Prop :=
  s = 7 ∨ s = 9 ∨ s = 11 ∨ s = 13 ∨ s = 15

/-- The three independent coordinate pairs and zero. -/
private def cubeSevenShifts : Finset Cube :=
  insertOppositePair (insertOppositePair (insertOppositePair {0} cubeFirst) cubeSecond) cubeThird

/-- The slice cardinals are a permutation of (0,3,3) or (24,24,27). -/
private def exceptionalSevenOccupancy (a b c : ℕ) : Prop :=
  (a + b + c = 6 ∧ min a (min b c) = 0 ∧ max a (max b c) = 3) ∨
    (a + b + c = 75 ∧ min a (min b c) = 24 ∧ max a (max b c) = 27)

private def exceptionalSliceScore (S : Finset Cube) : ℕ :=
  shiftCount S cubeFirst + shiftCount S cubeSecond + shiftCount S cubeThird

private def exceptionalSliceSupport (S : Finset Cube) : ℕ :=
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

private theorem exceptional_slice_support (S : Finset Cube)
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

private theorem exceptional_slice_compl_card (C : Finset (Cube × F)) (z : F) :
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

private theorem cubeSeven_score {G : Type*} [AddCommGroup G] [DecidableEq G]
    (C : Finset G) (f : Cube ↪ G) (h0 : f 0 = 0) (hneg : ∀ p, f (-p) = -f p) :
    shiftTripleCount (cubeSevenShifts.map f) C =
      C.card + 2 * (shiftCount C (f cubeFirst) + shiftCount C (f cubeSecond) +
        shiftCount C (f cubeThird)) := by
  rw [shiftTripleCount_eq_sum_shiftCount, Finset.sum_map]
  unfold cubeSevenShifts insertOppositePair
  repeat first | rw [Finset.sum_insert (by decide)] | rw [Finset.sum_singleton]
  simp only [hneg, h0, shiftCount_neg, shiftCount_zero]
  omega

private theorem cubeSeven_subset (D : Finset Cube)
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

private theorem seventeen_horizontal_cube (s : ℕ) (hs : SeventeenBranch s) (D C : Finset Cube)
    (hD : D.card = s) (h7 : s = 7 → D = cubeSevenShifts) :
    shiftTripleCount D C + horizontal s C.card ≤ s * C.card := by
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · rw [h7 rfl]
    have hscore := cubeSeven_score C (Function.Embedding.refl Cube) (by rfl) (fun _ => rfl)
    simp only [Finset.map_refl, Function.Embedding.refl_apply] at hscore
    rw [hscore]
    have h := independent_triple_cube C
    change _ + independentTripleDeficit (C.card : ZMod 27) ≤ _
    omega
  · exact nine_cube_upper D C hD
  · exact eleven_cube_upper D C hD
  · simpa only [horizontal, ite_true, eq_self] using cube_upper 13 (Or.inl rfl) D C hD
  · exact fifteen_cube_upper D C hD


private theorem score_le_mul_card {G : Type*} [AddCommGroup G] [DecidableEq G]
    (S B : Finset G) : shiftTripleCount S B ≤ S.card * B.card := by
  rw [shiftTripleCount_eq_sum_shiftCount]
  calc
    _ ≤ ∑ _a ∈ S, B.card := Finset.sum_le_sum fun a _ => shiftCount_le_card B a
    _ = _ := by simp

private theorem horizontal_cap {n : ℕ} (S B : Finset (Ambient n))
    (hzero : (0 : Ambient n) ∈ S) (q : ℕ)
    (hcap : ∀ a ∈ S, B.card - shiftCount B a ≤ q) :
    S.card * B.card - shiftTripleCount S B ≤ (S.card - 1) * q := by
  have hfull : (∑ _a ∈ S, B.card) = S.card * B.card := by simp
  rw [shiftTripleCount_eq_sum_shiftCount, ← hfull,
    ← Finset.sum_tsub_distrib S (fun a _ => shiftCount_le_card B a),
    ← Finset.sum_erase_add S (fun a => B.card - shiftCount B a) hzero]
  simp only [shiftCount_zero, Nat.sub_self, Nat.add_zero]
  calc
    _ ≤ ∑ _a ∈ S.erase 0, q :=
      Finset.sum_le_sum fun a ha => hcap a (Finset.mem_of_mem_erase ha)
    _ = _ := by simp [Finset.card_erase_of_mem hzero]

private theorem transverse_contradiction
    {n : ℕ} (S B : Finset (Ambient n)) (s : ℕ) (hs : SeventeenBranch s)
    (hS : S.card = s) (hneg : ∀ p ∈ S, -p ∈ S) (h0 : 0 ∈ S)
    (u v w z : Ambient n) (hLI : LinearIndependent F ![u, v, w])
    (hspan : ∀ p ∈ S, p ∈ Submodule.span F (Set.range ![u, v, w]))
    (hz : z ∉ Submodule.span F (Set.range ![u, v, w]))
    (h7 : s = 7 → u ∈ S ∧ v ∈ S ∧ w ∈ S)
    (h9 : s = 9 → cyclicDistance (B.card : ZMod 27) ≤ 6)
    (hInside : ∀ p ∈ S, shiftCount B z ≤ shiftCount B p)
    (hq : (B.card - shiftCount B z) + 2 ≤ min (cyclicDistance (B.card : ZMod 27)) 9)
    (hbad : s * B.card - shiftTripleCount S B + (17 - s) * (B.card - shiftCount B z) <
      seventeenDeficit (B.card : ZMod 27)) : False := by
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
  have hD7 (h : s = 7) : D = cubeSevenShifts := by
    obtain ⟨hu, hv, hw⟩ := h7 h
    have hDz := hmem 0 0 h0 (map_zero e)
    have hDn (p : Cube) (hp : p ∈ D) : -p ∈ D := by
      have hn := hneg _ ((hlift p).2 hp)
      apply (hlift (-p)).1
      change f.symm ((-p, 0), 0) ∈ S
      have he : ((-p, (0 : F)), (0 : W)) = -((p, (0 : F)), (0 : W)) := by simp
      rw [he, map_neg]
      exact hn
    exact (Finset.eq_of_subset_of_card_le
      (cubeSeven_subset D hDz hDn (hmem u _ hu eu) (hmem v _ hv ev) (hmem w _ hw ew))
      (by rw [hD, h]; decide)).symm
  have hc (i : W) : (C i).card = (slice (C i) 0).card + (slice (C i) 1).card +
      (slice (C i) 2).card := by
    rw [card_eq_sum_productFibers (AddEquiv.refl (Cube × F)), ternary_sum]
    rfl
  have hCard (i : W) (p : F) : (slice (C i) p).card < 28 :=
    ((slice (C i) p).card_le_univ.trans_eq card_cube).trans_lt (by decide)
  let a := fun i => (⟨(slice (C i) 0).card, hCard i 0⟩ : Fin 28)
  let b := fun i => (⟨(slice (C i) 1).card, hCard i 1⟩ : Fin 28)
  let c := fun i => (⟨(slice (C i) 2).card, hCard i 2⟩ : Fin 28)
  have hLocalH (i : W) : tripleHorizontal s (a i) (b i) (c i) ≤ E i := by
    have h₀ := seventeen_horizontal_cube s hs D (slice (C i) 0) hD hD7
    have h₁ := seventeen_horizontal_cube s hs D (slice (C i) 1) hD hD7
    have h₂ := seventeen_horizontal_cube s hs D (slice (C i) 2) hD hD7
    unfold E tripleHorizontal
    rw [cubeHorizontal, shiftTripleCount_liftProductShift, ternary_sum, hc i]
    dsimp only [a, b, c, Fin.val_mk]
    change _ ≤ s * _ - (shiftTripleCount D (slice (C i) 0) +
      shiftTripleCount D (slice (C i) 1) + shiftTripleCount D (slice (C i) 2))
    simp only [Nat.mul_add]
    omega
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
  have hH : (∑ i : W, tripleHorizontal s (a i) (b i) (c i)) ≤ ∑ i : W, E i :=
    Finset.sum_le_sum fun i _ => hLocalH i
  have hG : (∑ i : W, spread (a i).val (b i).val (c i).val) ≤ q := by
    rw [← hSumV]
    exact Finset.sum_le_sum fun i _ => hLocalV i
  have hcap := horizontal_cap S B h0 q
    (fun p hp => Nat.sub_le_sub_left (hInside p hp) _)
  rw [hS, ← hSumH] at hcap
  have hr : (∑ i : W, tripleResidue (a i) (b i) (c i)) = (B.card : ZMod 27) := by
    simp only [tripleResidue, ← Nat.cast_sum]
    congr 1
    rw [card_eq_sum_productFibers f B]
    exact Finset.sum_congr rfl fun i _ => (hc i).symm
  obtain ⟨hseven, _, hfour, i, hi, hpattern⟩ :=
    strict_deficit_forces_exceptional univ a b c s q (∑ i : W, E i) q _ hs hr hH hG h9
      (by omega) hcap le_rfl (hSumH.symm ▸ hbad)
  have hdir (p : Ambient n) (d : Cube) (hp : p ∈ S)
      (hep : f p = ((d, 0), 0)) : (C i).card - shiftCount (C i) (d, 0) ≤ 4 := by
    have hpq : B.card - shiftCount B p ≤ q := Nat.sub_le_sub_left (hInside p hp) _
    rw [card_eq_sum_productFibers f B, shiftCount_eq_sum_productFibers f B p (d, 0) hep,
      ← Finset.sum_tsub_distrib _ (fun j _ => shiftCount_le_card (C j) (d, 0))] at hpq
    have hle := Finset.single_le_sum
      (f := fun j : W => (C j).card - shiftCount (C j) (d, 0))
      (fun _ _ => Nat.zero_le _) hi
    rw [hfour] at hpq
    exact hle.trans hpq
  obtain ⟨hu, hv, hw⟩ := h7 hseven
  have hocc : exceptionalSevenOccupancy (slice (C i) 0).card (slice (C i) 1).card
      (slice (C i) 2).card := by
    have hpattern' := hpattern
    simp only [Exceptional, Fin.ext_iff, a, b, c] at hpattern'
    unfold exceptionalSevenOccupancy
    rcases hpattern' with h | h | h | h | h | h <;>
      rcases h with ⟨h₀, h₁, h₂⟩ <;> simp [h₀, h₁, h₂]
  have hFirst := hdir u _ hu eu
  have hSecond := hdir v _ hv ev
  have hThird := hdir w _ hw ew
  have hex := exceptional_seven_fiber_deficit (C i) hocc hFirst hSecond hThird
  have hle : E i ≤ ∑ j : W, E j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
  rw [hseven, hfour] at hcap
  have hle' := hle.trans hcap
  dsimp only [E] at hle'
  rw [hD7 hseven, hseven] at hle'
  have hneg' (p : Cube) :
      liftProductShift (AddEquiv.refl (Cube × F)) (-p) =
        -liftProductShift (AddEquiv.refl (Cube × F)) p := by
    change (-p, (0 : F)) = -(p, (0 : F))
    simp
  rw [cubeHorizontal, cubeSeven_score _ _ (by rfl) hneg'] at hle'
  change 7 * (C i).card - ((C i).card + 2 *
    (shiftCount (C i) (cubeFirst, 0) + shiftCount (C i) (cubeSecond, 0) +
      shiftCount (C i) (cubeThird, 0))) ≤ _ at hle'
  have hFirstCard := shiftCount_le_card (C i) (cubeFirst, 0)
  have hSecondCard := shiftCount_le_card (C i) (cubeSecond, 0)
  have hThirdCard := shiftCount_le_card (C i) (cubeThird, 0)
  omega


private structure GreedyPrefix {n : ℕ} (B : Finset (Ambient n)) (k : ℕ) where
  shifts : Finset (Ambient n)
  card_eq : shifts.card = 2 * k + 1
  zero_mem : 0 ∈ shifts
  neg_mem : ∀ a ∈ shifts, -a ∈ shifts
  scores : ∀ a ∈ shifts, ∀ b, b ∉ shifts → shiftCount B b ≤ shiftCount B a
  parity : shiftTripleCount shifts B % 2 = B.card % 2

private def GreedyPrefix.start {n : ℕ} (B : Finset (Ambient n)) : GreedyPrefix B 0 where
  shifts := {0}
  card_eq := by simp
  zero_mem := mem_singleton_self 0
  neg_mem := by simp
  scores := by
    intro a ha b _
    have he : a = 0 := mem_singleton.mp ha
    rw [he, shiftCount_zero]
    exact shiftCount_le_card B b
  parity := by
    rw [shiftTripleCount_eq_sum_shiftCount]
    simp

private theorem adjoin_pair_score {n : ℕ} (B : Finset (Ambient n))
    {P : Finset (Ambient n)} {z : Ambient n}
    (hn : ∀ a ∈ P, -a ∈ P) (h0 : 0 ∈ P) (hz : z ∉ P) :
    shiftTripleCount (adjoinOpposite P z) B = shiftTripleCount P B + 2 * shiftCount B z := by
  rw [shiftTripleCount_eq_sum_shiftCount, sum_adjoin_opposite hn h0 hz,
    shiftCount_neg, ← shiftTripleCount_eq_sum_shiftCount]
  omega

private theorem GreedyPrefix.step {n k : ℕ} {B : Finset (Ambient n)} (P : GreedyPrefix B k)
    (hroom : 2 * k + 1 < 3 ^ n) :
    ∃ (z : Ambient n) (Q : GreedyPrefix B (k + 1)),
      z ∉ P.shifts ∧ (∀ b, b ∉ P.shifts → shiftCount B b ≤ shiftCount B z) ∧
      Q.shifts = adjoinOpposite P.shifts z := by
  have hfull : (univ : Finset (Ambient n)).card = 3 ^ n := by simp [Ambient, ZMod.card]
  obtain ⟨z, _, hz, hmax⟩ := choose_shift univ B P.shifts (by rwa [P.card_eq, hfull])
  have hzmax (a : Ambient n) (ha : a ∉ P.shifts) : shiftCount B a ≤ shiftCount B z :=
    hmax a (mem_univ _) ha
  have hsub := subset_adjoin P.shifts z
  refine ⟨z, ⟨adjoinOpposite P.shifts z, ?_, hsub P.zero_mem, adjoin_neg_closed P.neg_mem,
    ?_, ?_⟩, hz, hzmax, rfl⟩
  · rw [card_adjoin_opposite P.neg_mem P.zero_mem hz, P.card_eq]
    omega
  · intro a ha b hb
    have hb' : b ∉ P.shifts := fun hb' => hb (hsub hb')
    simp only [adjoinOpposite, mem_insert] at ha
    rcases ha with rfl | rfl | ha
    · exact hzmax b hb'
    · simpa only [shiftCount_neg] using hzmax b hb'
    · exact P.scores a ha b hb'
  · have hpar := P.parity
    rw [adjoin_pair_score B P.neg_mem P.zero_mem hz]
    omega

private theorem score_add_tail_bound {n : ℕ} (A S B : Finset (Ambient n)) (z : Ambient n)
    (hsub : S ⊆ A) (hmax : ∀ p ∉ S, shiftCount B p ≤ shiftCount B z) :
    shiftTripleCount A B ≤ shiftTripleCount S B + (A.card - S.card) * shiftCount B z := by
  have hsum := Finset.sum_sdiff (f := shiftCount B) hsub
  have hle : (∑ p ∈ A \ S, shiftCount B p) ≤ (A.card - S.card) * shiftCount B z := calc
    _ ≤ ∑ _p ∈ A \ S, shiftCount B z :=
      Finset.sum_le_sum fun p hp => hmax p (Finset.mem_sdiff.mp hp).2
    _ = _ := by simp [Finset.card_sdiff_of_subset hsub]
  simp only [shiftTripleCount_eq_sum_shiftCount]
  omega

private theorem seventeen_upper
    {n : ℕ} (A B : Finset (Ambient n)) (hA : A.card = 17)
    (hn : 4 ≤ n) (hB : B.card < 3 ^ n) :
    shiftTripleCount A B + seventeenDeficit (B.card : ZMod 27) ≤ 17 * B.card := by
  classical
  have hroom : 17 ≤ 3 ^ n := (show 17 ≤ 3 ^ 4 by decide).trans
    (Nat.pow_le_pow_right (by decide) hn)
  -- These prefixes contain zero and the greedy opposite pairs in order.
  let P₀ := GreedyPrefix.start B
  obtain ⟨u, P₁, hu, _, hP₁⟩ := P₀.step (by omega)
  obtain ⟨v, P₂, hv, _, hP₂⟩ := P₁.step (by omega)
  obtain ⟨w, P₃, _, _, hP₃⟩ := P₂.step (by omega)
  obtain ⟨x, P₄, hx, hxmax, hP₄⟩ := P₃.step (by omega)
  obtain ⟨y, P₅, hy, hymax, hP₅⟩ := P₄.step (by omega)
  obtain ⟨z, P₆, hz, hzmax, hP₆⟩ := P₅.step (by omega)
  obtain ⟨l, P₇, hl, hlmax, hP₇⟩ := P₆.step (by omega)
  obtain ⟨m, P₈, hm, hmmax, hP₈⟩ := P₇.step (by omega)
  have step_subset {k j : ℕ} {P : GreedyPrefix B k} {Q : GreedyPrefix B j} {p : Ambient n}
      (h : Q.shifts = adjoinOpposite P.shifts p) : P.shifts ⊆ Q.shifts :=
    h ▸ subset_adjoin _ _
  have step_mem {k j : ℕ} {P : GreedyPrefix B k} {Q : GreedyPrefix B j} {p : Ambient n}
      (h : Q.shifts = adjoinOpposite P.shifts p) : p ∈ Q.shifts := by
    simp [h, adjoinOpposite]
  have h12 := step_subset hP₂
  have h23 := step_subset hP₃
  have h34 := step_subset hP₄
  have h45 := step_subset hP₅
  have h56 := step_subset hP₆
  have h67 := step_subset hP₇
  have h78 := step_subset hP₈
  have h8le (p : Ambient n) (hp : p ∈ P₈.shifts) : shiftCount B m ≤ shiftCount B p := by
    rw [hP₈] at hp
    simp only [adjoinOpposite, mem_insert] at hp
    rcases hp with rfl | rfl | hp
    · rfl
    · rw [shiftCount_neg]
    · exact P₇.scores p hp m hm
  have h8card : P₈.shifts.card = 17 := P₈.card_eq
  have hcompare := shiftTripleCount_le_of_threshold A P₈.shifts B (shiftCount B m)
    (fun a _ ha => hmmax a (fun h => ha (h78 h))) h8le
  rw [hA, h8card] at hcompare
  have hscore : shiftTripleCount A B ≤ shiftTripleCount P₈.shifts B := by omega
  apply (Nat.add_le_add_right hscore _).trans
  by_contra! hbad
  let r : ZMod 27 := B.card
  -- Deletion of one sign of the last pair, followed by parity.
  have hdeleteCard : (insert m P₇.shifts).card = 16 := by
    rw [Finset.card_insert_of_notMem hm, P₇.card_eq]
  have h16 := sixteen_deficit_upper (insert m P₇.shifts) B hdeleteCard hn hB
  rw [shiftTripleCount_eq_sum_shiftCount, Finset.sum_insert hm,
    ← shiftTripleCount_eq_sum_shiftCount] at h16
  have h8score : shiftTripleCount P₈.shifts B =
      shiftTripleCount P₇.shifts B + 2 * shiftCount B m := by
    rw [hP₈]
    exact adjoin_pair_score B P₇.neg_mem P₇.zero_mem hm
  have hpar := P₈.parity
  obtain ⟨hinc, heven⟩ := seventeen_increment r
  change _ + predecessorDeficit r ≤ _ at h16
  change 17 * B.card < _ + seventeenDeficit r at hbad
  have h8cap : B.card - shiftCount B m + 2 ≤ min (cyclicDistance r) 9 := by
    have := shiftCount_le_card B m
    omega
  have tail_case {k : ℕ} (P : GreedyPrefix B k) (p : Ambient n)
      (hsub : P.shifts ⊆ P₈.shifts) (hp : p ∈ P₈.shifts)
      (hpnot : p ∉ P.shifts) (hpmax : ∀ a ∉ P.shifts, shiftCount B a ≤ shiftCount B p)
      (hs : SeventeenBranch P.shifts.card)
      (a b c : Ambient n) (habc : LinearIndependent F ![a, b, c])
      (ha : a ∈ P.shifts) (hb : b ∈ P.shifts) (hc : c ∈ P.shifts)
      (hspan : ∀ a' ∈ P.shifts, a' ∈ Submodule.span F (Set.range ![a, b, c]))
      (htrans : p ∉ Submodule.span F (Set.range ![a, b, c])) : False := by
    let s := P.shifts.card
    have htail := score_add_tail_bound P₈.shifts P.shifts B p hsub hpmax
    rw [h8card] at htail
    change _ ≤ _ + (17 - s) * shiftCount B p at htail
    have hInside (d : Ambient n) (hd : d ∈ P.shifts) : shiftCount B p ≤ shiftCount B d :=
      P.scores d hd p hpnot
    have hq : B.card - shiftCount B p + 2 ≤ min (cyclicDistance r) 9 :=
      (Nat.add_le_add_right (Nat.sub_le_sub_left (h8le _ hp) _) _).trans h8cap
    by_cases h5 : s = 9 ∧ 7 ≤ cyclicDistance r
    · have hround := (by decide +kernel : ∀ r : ZMod 27, 7 ≤ cyclicDistance r →
        seventeenDeficit r ≤ 2 * fourDirectionDeficit r +
          4 * ((fourDirectionDeficit r + 3) / 4) + 2 * ((fourDirectionDeficit r + 1) / 2)) r h5.2
      have h := weighted_fifth_rank_deficit P.shifts B h5.1 P.neg_mem P.zero_mem a b c p
        habc ha hb hc hspan htrans hInside 8 (seventeenDeficit r) (by decide) hround
      rw [h5.1] at htail
      omega
    · have hstrict : s * B.card - shiftTripleCount P.shifts B + (17 - s) *
          (B.card - shiftCount B p) < seventeenDeficit r := by
        have hsB := score_le_mul_card P.shifts B
        have hpB := shiftCount_le_card B p
        have hsle := Finset.card_le_card hsub
        rw [h8card] at hsle
        have hsplit : s * B.card + (17 - s) * B.card = 17 * B.card := by
          rw [← Nat.add_mul, Nat.add_sub_cancel' hsle]
        have hmul := Nat.mul_le_mul_left (17 - s) hpB
        change shiftTripleCount P.shifts B ≤ s * B.card at hsB
        have hbad' : 17 * B.card <
            shiftTripleCount P.shifts B + (17 - s) * shiftCount B p +
              seventeenDeficit r := by
          omega
        rw [Nat.mul_sub_left_distrib]
        omega
      exact transverse_contradiction P.shifts B s hs rfl P.neg_mem P.zero_mem
        a b c p habc hspan htrans (fun _ => ⟨ha, hb, hc⟩)
        (fun hs9 => by by_contra! h; exact h5 ⟨hs9, h⟩) hInside hq hstrict
  -- Once a cube basis exists, the first subsequent direction outside it is transverse.
  have cube_tail (a b c : Ambient n) (habc : LinearIndependent F ![a, b, c])
      (ha : a ∈ P₅.shifts) (hb : b ∈ P₅.shifts) (hc : c ∈ P₅.shifts)
      (hspan : ∀ p ∈ P₅.shifts, p ∈ Submodule.span F (Set.range ![a, b, c])) : False := by
    let U := Submodule.span F (Set.range ![a, b, c])
    by_cases hzU : z ∈ U
    · have hspan6 : ∀ p ∈ P₆.shifts, p ∈ U := hP₆ ▸ adjoin_subset_submodule U hspan hzU
      by_cases hlU : l ∈ U
      · have hspan7 : ∀ p ∈ P₇.shifts, p ∈ U := hP₇ ▸ adjoin_subset_submodule U hspan6 hlU
        by_cases hmU : m ∈ U
        · have hspan8 : ∀ p ∈ P₈.shifts, p ∈ U := hP₈ ▸ adjoin_subset_submodule U hspan7 hmU
          exact (not_lt_of_ge (cube_span_upper P₈.shifts B h8card a b c habc hspan8
            seventeenDeficit (by decide) seventeen_subadditive seventeen_cube_upper)) hbad
        · exact tail_case P₇ m h78 (step_mem hP₈) hm hmmax (by rw [P₇.card_eq]; decide)
            a b c habc (h67 (h56 ha)) (h67 (h56 hb)) (h67 (h56 hc)) hspan7 hmU
      · exact tail_case P₆ l (h67.trans h78) (h78 (step_mem hP₇)) hl hlmax
          (by rw [P₆.card_eq]; decide) a b c habc (h56 ha) (h56 hb) (h56 hc) hspan6 hlU
    · exact tail_case P₅ z (h56.trans (h67.trans h78)) (h78 (h67 (step_mem hP₆))) hz hzmax
        (by rw [P₅.card_eq]; decide) a b c habc ha hb hc hspan hzU
  have fourth_tail (a b c : Ambient n) (habc : LinearIndependent F ![a, b, c])
      (ha : a ∈ P₄.shifts) (hb : b ∈ P₄.shifts) (hc : c ∈ P₄.shifts)
      (hspan : ∀ p ∈ P₄.shifts, p ∈ Submodule.span F (Set.range ![a, b, c])) : False := by
    let U := Submodule.span F (Set.range ![a, b, c])
    by_cases hyU : y ∈ U
    · exact cube_tail a b c habc (h45 ha) (h45 hb) (h45 hc)
        (hP₅ ▸ adjoin_subset_submodule U hspan hyU)
    · exact tail_case P₄ y (h45.trans (h56.trans (h67.trans h78)))
        (h78 (h67 (h56 (step_mem hP₅)))) hy hymax (by rw [P₄.card_eq]; decide)
        a b c habc ha hb hc hspan hyU
  have huv : LinearIndependent F ![u, v] := by
    apply linearIndependent_of_ne_zero_of_ne_of_ne_neg
    · exact fun h => hu (h ▸ P₀.zero_mem)
    · exact fun h => hv (h ▸ P₁.zero_mem)
    · exact fun h => hv (h ▸ step_mem hP₁)
    · exact fun h => hv (h ▸ P₁.neg_mem u (step_mem hP₁))
  have span₃ (U : Submodule F (Ambient n)) (hu : u ∈ U) (hv : v ∈ U) (hw : w ∈ U) :
      ∀ p ∈ P₃.shifts, p ∈ U := hP₃ ▸ adjoin_subset_submodule U
    (hP₂ ▸ adjoin_subset_submodule U
      (hP₁ ▸ adjoin_subset_submodule U (by simp [P₀, GreedyPrefix.start]) hu) hv) hw
  let L := Submodule.span F (Set.range ![u, v])
  have huL : u ∈ L := Submodule.subset_span ⟨0, rfl⟩
  have hvL : v ∈ L := Submodule.subset_span ⟨1, rfl⟩
  have pair_le (a : Ambient n) : L ≤ Submodule.span F (Set.range ![u, v, a]) := by
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  have third_mem (a : Ambient n) : a ∈ Submodule.span F (Set.range ![u, v, a]) :=
    Submodule.subset_span ⟨2, rfl⟩
  have hu3 := h23 (h12 (step_mem hP₁))
  have hv3 := h23 (step_mem hP₂)
  have hw3 := step_mem hP₃
  by_cases hwL : w ∈ L
  · by_cases hxL : x ∈ L
    · have hspan4 : ∀ p ∈ P₄.shifts, p ∈ L :=
        hP₄ ▸ adjoin_subset_submodule L (span₃ L huL hvL hwL) hxL
      have hyL : y ∉ L := by
        intro hyL
        have h := plane_card_bound huv P₅.shifts
          (hP₅ ▸ adjoin_subset_submodule L hspan4 hyL)
        rw [P₅.card_eq] at h
        omega
      exact cube_tail u v y (independent_three huv hyL) (h45 (h34 hu3)) (h45 (h34 hv3))
        (step_mem hP₅) (hP₅ ▸ adjoin_subset_submodule _ (fun p hp => pair_le y (hspan4 p hp))
          (third_mem y))
    · exact fourth_tail u v x (independent_three huv hxL) (h34 hu3) (h34 hv3) (step_mem hP₄)
        (hP₄ ▸ adjoin_subset_submodule _ (fun p hp => pair_le x (span₃ L huL hvL hwL p hp))
          (third_mem x))
  · let U := Submodule.span F (Set.range ![u, v, w])
    have huvw := independent_three huv hwL
    have hspan3 := span₃ U (pair_le w huL) (pair_le w hvL) (third_mem w)
    by_cases hxU : x ∈ U
    · exact fourth_tail u v w huvw (h34 hu3) (h34 hv3) (h34 hw3)
        (hP₄ ▸ adjoin_subset_submodule U hspan3 hxU)
    · exact tail_case P₃ x (h34.trans (h45.trans (h56.trans (h67.trans h78))))
        (h78 (h67 (h56 (h45 (step_mem hP₄))))) hx hxmax (by rw [P₃.card_eq]; decide)
        u v w huvw hu3 hv3 hw3 hspan3 hxU

/-- Exact ordered additive-triple maximum for seventeen shifts at every residue modulo 27. -/
theorem result_seventeen
    {n t : ℕ} (hn : 4 ≤ n) (ht : t < 3 ^ n) :
    IsGreatest
      {k : ℕ | ∃ A B : Finset (Fin n → ZMod 3), A.card = 17 ∧ B.card = t ∧
        ((A ×ˢ B ×ˢ B).filter fun p => p.1 + p.2.1 = p.2.2).card = k}
      (17 * (t - t % 27) + (t % 27) ^ 2 -
        10 * max (t % 27 - 9) (2 * (t % 27) - 27)) := by
  rw [← seventeen_formula]
  constructor
  · obtain ⟨A, B, hA, hB, hscore⟩ := seventeen_attainment hn ht
    exact ⟨A, B, hA, hB, hscore⟩
  · rintro k ⟨A, B, hA, hB, rfl⟩
    change shiftTripleCount A B ≤ _
    have h := seventeen_upper A B hA hn (hB ▸ ht)
    rw [hB] at h
    exact Nat.le_sub_of_add_le h

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum
