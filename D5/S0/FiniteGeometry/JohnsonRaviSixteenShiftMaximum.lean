/- GID: D5/S0/FiniteGeometry/JohnsonRaviSixteenShiftMaximum
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviSixteenShiftMaximum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp ternary additive-triple maximum for sixteen shifts at every residue. -/

import D5.S0.FiniteGeometry.JohnsonRaviFifteenShiftMaximum

/-! # The ternary additive-triple maximum for sixteen shifts

Seven greedy opposite pairs and one singleton reduce the upper bound to the
first direction outside a three-dimensional span. The cap on the eighth
deficit restricts the horizontal occupancies in the sixth-direction cases.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum

open scoped BigOperators
open Finset

private def sixteenDeficit (r : ZMod 27) : ℕ :=
  16 * r.val + 11 * omittedMin r.val - r.val ^ 2

private theorem sixteen_subadditive (a b : ZMod 27) :
    sixteenDeficit (a + b) ≤ sixteenDeficit a + sixteenDeficit b := by
  revert a b
  decide +kernel

private def sixthCap40Profile (r : ZMod 27) : ℕ :=
  match cyclicDistance r with
  | 2 => 25
  | 3 => 30
  | 4 => 43
  | _ => sixteenDeficit r

private def sixthCap50Profile (r : ZMod 27) : ℕ :=
  if cyclicDistance r = 5 then 51 else sixthCap40Profile r

private def sixthProfile (r : ZMod 27) : ℕ :=
  if cyclicDistance r = 6 then 54 else sixthCap50Profile r

private def seventhProfile (r : ZMod 27) : ℕ :=
  match cyclicDistance r with
  | 2 => 27
  | 3 => 36
  | _ => sixteenDeficit r

private theorem sixth_cap40_subadditive :
    ∀ a b : ZMod 27, sixthCap40Profile (a + b) ≤ sixthCap40Profile a + sixthCap40Profile b := by
  decide +kernel

private theorem sixth_cap50_subadditive :
    ∀ a b : ZMod 27, sixthCap50Profile (a + b) ≤ sixthCap50Profile a + sixthCap50Profile b := by
  decide +kernel

private theorem sixth_subadditive :
    ∀ a b : ZMod 27, sixthProfile (a + b) ≤ sixthProfile a + sixthProfile b := by
  decide +kernel

private theorem seventh_subadditive :
    ∀ a b : ZMod 27, seventhProfile (a + b) ≤ seventhProfile a + seventhProfile b := by
  decide +kernel

private theorem sixteen_cube_upper (D C : Finset Cube) (hD : D.card = 16) :
    shiftTripleCount D C + sixteenDeficit (C.card : ZMod 27) ≤ 16 * C.card := by
  have hC : C.card < 28 := (C.card_le_univ.trans_eq card_cube).trans_lt (by decide)
  have hOcc := (by decide +kernel : ∀ m : Fin 28,
    m.val ^ 2 + sixteenDeficit (m.val : ZMod 27) = 16 * m.val + 11 * omittedMin m.val)
      ⟨C.card, hC⟩
  have h := cube_omitted_upper D C
  rw [hD] at h
  change _ + 11 * omittedMin C.card ≤ _ at h
  dsimp only at hOcc
  omega

private def horizontalOccupancyDeficit (deficit : ZMod 27 → ℕ) (a b c : Fin 28) : ℕ :=
  deficit (a.val : ZMod 27) + deficit (b.val : ZMod 27) + deficit (c.val : ZMod 27)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem sixth_slice_cap40 (a b c : Fin 28) :
    horizontalOccupancyDeficit elevenDeficit a b c ≤ 40 →
    sixthCap40Profile ((a.val + b.val + c.val : ℕ) : ZMod 27) ≤
      horizontalOccupancyDeficit elevenDeficit a b c + 5 * spread a.val b.val c.val := by
  fin_cases a <;> (revert b c; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem sixth_slice_cap50 (a b c : Fin 28) :
    horizontalOccupancyDeficit elevenDeficit a b c ≤ 50 →
    sixthCap50Profile ((a.val + b.val + c.val : ℕ) : ZMod 27) ≤
      horizontalOccupancyDeficit elevenDeficit a b c + 5 * spread a.val b.val c.val := by
  fin_cases a <;> (revert b c; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem sixth_slice (a b c : Fin 28) :
    sixthProfile ((a.val + b.val + c.val : ℕ) : ZMod 27) ≤
      horizontalOccupancyDeficit elevenDeficit a b c + 5 * spread a.val b.val c.val := by
  fin_cases a <;> (revert b c; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem seventh_slice (a b c : Fin 28) :
    seventhProfile ((a.val + b.val + c.val : ℕ) : ZMod 27) ≤
      horizontalOccupancyDeficit thirteenProfile a b c + 3 * spread a.val b.val c.val := by
  fin_cases a <;> (revert b c; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem eighth_slice (a b c : Fin 28) :
    sixteenDeficit ((a.val + b.val + c.val : ℕ) : ZMod 27) ≤
      horizontalOccupancyDeficit fifteenDeficit a b c + 1 * spread a.val b.val c.val := by
  fin_cases a <;> (revert b c; decide +kernel)

private theorem sixteen_transverse_upper {n : ℕ} (S B : Finset (Ambient n))
    (s weight : ℕ) (hS : S.card = s)
    (a b c z : Ambient n) (habc : LinearIndependent F ![a, b, c])
    (hspan : ∀ p ∈ S, p ∈ Submodule.span F (Set.range ![a, b, c]))
    (hz : z ∉ Submodule.span F (Set.range ![a, b, c]))
    (localDeficit deficit : ZMod 27 → ℕ) (hzero : deficit 0 = 0)
    (hsub : ∀ x y, deficit (x + y) ≤ deficit x + deficit y)
    (hlocal : ∀ D C : Finset Cube, D.card = s →
      shiftTripleCount D C + localDeficit (C.card : ZMod 27) ≤ s * C.card)
    (cap : ℕ → Prop) (hcap_mono : ∀ {a b : ℕ}, a ≤ b → cap b → cap a)
    (hcap : cap (s * B.card - shiftTripleCount S B))
    (hocc : ∀ a b c : Fin 28, cap (horizontalOccupancyDeficit localDeficit a b c) →
      deficit ((a.val + b.val + c.val : ℕ) : ZMod 27) ≤
        horizontalOccupancyDeficit localDeficit a b c + weight * spread a.val b.val c.val) :
    shiftTripleCount S B + weight * shiftCount B z + deficit (B.card : ZMod 27) ≤
      (s + weight) * B.card := by
  obtain ⟨W, e, D, hmap, _, _, _, hz'⟩ :=
    exists_transverse_cube_coordinates S a b c z habc hspan hz
  let : Fintype W := Fintype.ofFinite W
  let f := e.toAddEquiv
  have hD : D.card = s := by
    simpa only [cubeHorizontal, Finset.card_map, hS] using congrArg Finset.card hmap
  have hhorizontal : (cubeHorizontal D).card = s := by simpa using hD
  have hbounded (C : Finset (Cube × F)) :
      shiftTripleCount (cubeHorizontal D) C ≤ s * C.card := by
    rw [shiftTripleCount_eq_sum_shiftCount]
    calc
      _ ≤ ∑ _a ∈ cubeHorizontal D, C.card :=
        Finset.sum_le_sum fun a _ => shiftCount_le_card C a
      _ = s * C.card := by simp [hhorizontal]
  have hfiber (i : W) :
      cap (s * (productFiber f B i).card - shiftTripleCount (cubeHorizontal D) (productFiber f B i)) := by
    apply hcap_mono _ hcap
    rw [← hmap, shiftTripleCount_liftProductShift f (cubeHorizontal D) B,
      card_eq_sum_productFibers f B, Finset.mul_sum,
      ← Finset.sum_tsub_distrib univ (fun i _ => hbounded (productFiber f B i))]
    exact Finset.single_le_sum
      (f := fun j : W => s * (productFiber f B j).card -
        shiftTripleCount (cubeHorizontal D) (productFiber f B j))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  exact transverse_score_upper_of_fibers e S B z D hmap hz' s weight deficit hzero hsub
    (fun i => transverse_fiber_upper_of_cap D (productFiber f B i) s weight
      (fun m => localDeficit (m : ZMod 27)) deficit (fun T => hlocal D T hD)
      cap hcap_mono (hfiber i) hocc)

private def capFourDirectionDeficit (k : ℕ) (r : ZMod 27) : ℕ :=
  fourDirectionDeficit r + if cyclicDistance r = k then 1 else 0

private def sliceBasisDeficit (m : ℕ) : ℕ :=
  independentTripleDeficit (m : ZMod 27) / 2

private def horizontalScore (S : Finset Cube) : ℕ :=
  shiftCount S cubeFirst + shiftCount S cubeSecond + shiftCount S cubeThird

private def horizontalSupport (S : Finset Cube) : ℕ :=
  min 1 (shiftCount S cubeFirst) + min 1 (shiftCount S cubeSecond) +
    min 1 (shiftCount S cubeThird)

private theorem horizontal_score_le (S : Finset Cube) :
    horizontalScore S + sliceBasisDeficit S.card ≤ 3 * S.card := by
  have h := independent_triple_cube S
  unfold horizontalScore sliceBasisDeficit
  omega

private theorem shiftCount_translate (S : Finset Cube) (t a : Cube) :
    shiftCount (S.map (Equiv.addRight t).toEmbedding) a = shiftCount S a := by
  rw [shiftCount, Finset.filter_map, Finset.card_map, shiftCount]
  congr 1
  ext p
  simp [Finset.mem_map_equiv, add_assoc]

private theorem horizontal_support_small (S : Finset Cube) (hS : S.card ≤ 1) :
    horizontalSupport S = 0 := by
  have h := horizontal_score_le S
  have hval : sliceBasisDeficit S.card = 3 * S.card := by
    interval_cases S.card <;> decide
  rw [hval] at h
  unfold horizontalSupport horizontalScore at *
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
-- Translate the first vertex to zero. Only the two remaining labeled vertices vary.
private theorem horizontal_trace :
    (∀ q : Cube, horizontalSupport {0, q} ≤ 1) ∧
    (∀ q r : Cube, horizontalScore {0, q, r} = 3 → horizontalSupport {0, q, r} ≤ 1) := by
  decide +kernel

private theorem horizontal_support_two (S : Finset Cube) (hS : S.card = 2) :
    horizontalSupport S ≤ 1 := by
  obtain ⟨p, q, _, rfl⟩ := Finset.card_eq_two.mp hS
  have hm : ({p, q} : Finset Cube).map (Equiv.addRight (-p)).toEmbedding = {0, q - p} := by
    simp [sub_eq_add_neg]
  have h := horizontal_trace.1 (q - p)
  rw [← hm] at h
  simpa only [horizontalSupport, shiftCount_translate] using h

private theorem horizontal_support_three (S : Finset Cube) (hS : S.card = 3)
    (hscore : horizontalScore S = 3) : horizontalSupport S ≤ 1 := by
  obtain ⟨p, q, r, _, _, _, rfl⟩ := Finset.card_eq_three.mp hS
  have hm : ({p, q, r} : Finset Cube).map (Equiv.addRight (-p)).toEmbedding =
      {0, q - p, r - p} := by
    simp [sub_eq_add_neg]
  have h := horizontal_trace.2 (q - p) (r - p)
  rw [← hm] at h
  exact (by simpa only [horizontalSupport, horizontalScore, shiftCount_translate] using h :
    horizontalScore {p, q, r} = 3 → horizontalSupport {p, q, r} ≤ 1) hscore

private theorem horizontal_support_of_saturation (S : Finset Cube) (hS : S.card ≤ 3)
    (hscore : horizontalScore S + sliceBasisDeficit S.card = 3 * S.card) :
    horizontalSupport S ≤ 1 := by
  by_cases hsmall : S.card ≤ 1
  · simp [horizontal_support_small S hsmall]
  by_cases htwo : S.card = 2
  · exact horizontal_support_two S htwo
  have hthree : S.card = 3 := by omega
  rw [hthree] at hscore
  have hval : sliceBasisDeficit 3 = 6 := by decide
  exact horizontal_support_three S hthree (by omega)

private theorem mem_vertical_slice (C : Finset (Cube × F)) (z : F) (p : Cube) :
    p ∈ slice C z ↔ (p, z) ∈ C := by
  classical
  unfold slice productFiber
  rw [@Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ p)

private theorem fourth_count_eq_intersections (C : Finset (Cube × F)) :
    shiftCount C (0, 1) = (slice C 0 ∩ slice C 1).card +
      (slice C 1 ∩ slice C 2).card + (slice C 2 ∩ slice C 0).card := by
  have hFibers (z : F) :
      slice (C.filter fun p => (0, 1) + p ∈ C) z = slice C z ∩ slice C (1 + z) := by
    ext p
    simp only [Finset.mem_inter, mem_vertical_slice, Finset.mem_filter,
      Prod.mk_add_mk, zero_add]
  unfold shiftCount
  rw [card_eq_sum_productFibers (AddEquiv.refl (Cube × F))]
  change (∑ z : F, (slice (C.filter fun p => (0, 1) + p ∈ C) z).card) = _
  simp only [hFibers, ternary_sum, show (1 + 0 : F) = 1 by decide,
    show (1 + 1 : F) = 2 by decide, show (1 + 2 : F) = 0 by decide]

private theorem equal_slices_of_full_fourth_count (C : Finset (Cube × F))
    (h0 : (slice C 0).card = 2) (h1 : (slice C 1).card = 2) (h2 : (slice C 2).card = 2)
    (hfull : shiftCount C (0, 1) = 6) :
    slice C 0 = slice C 1 ∧ slice C 1 = slice C 2 := by
  rw [fourth_count_eq_intersections] at hfull
  have h01 := Finset.card_le_card (inter_subset_left (s₁ := slice C 0) (s₂ := slice C 1))
  have h12 := Finset.card_le_card (inter_subset_left (s₁ := slice C 1) (s₂ := slice C 2))
  have h20 := Finset.card_le_card (inter_subset_left (s₁ := slice C 2) (s₂ := slice C 0))
  have eq_of_inter (X Y : Finset Cube) (hX : X.card = 2) (hY : Y.card = 2)
      (h : (X ∩ Y).card = 2) : X = Y :=
    (Finset.eq_of_subset_of_card_le inter_subset_left (by omega)).symm.trans
      (Finset.eq_of_subset_of_card_le inter_subset_right (by omega))
  exact ⟨eq_of_inter _ _ h0 h1 (by omega), eq_of_inter _ _ h1 h2 (by omega)⟩

private theorem cap_profile_neg (k : ℕ) (hk : k = 5 ∨ k = 6) (r : ZMod 27) :
    capFourDirectionDeficit k (-r) = capFourDirectionDeficit k r := by
  rcases hk with rfl | rfl <;> (revert r; decide +kernel)

private theorem complement_shiftCount_sixteen (C : Finset (Cube × F)) (a : Cube × F) :
    shiftCount Cᶜ a + 2 * C.card = 81 + shiftCount C a := by
  let U := C.map (Equiv.addLeft (-a)).toEmbedding
  have hU (p : Cube × F) : p ∈ U ↔ a + p ∈ C := by
    simp [U, Finset.mem_map_equiv]
  have hInter : C ∩ U = C.filter (fun p => a + p ∈ C) := by
    ext p
    simp [hU]
  have hCompl : (C ∪ U)ᶜ = Cᶜ.filter (fun p => a + p ∈ Cᶜ) := by
    ext p
    simp [hU]
  have h := Finset.card_union_add_card_inter C U
  rw [hInter, show U.card = C.card from Finset.card_map _] at h
  have hcard := Finset.card_compl (C ∪ U)
  rw [hCompl, show Fintype.card (Cube × F) = 81 by decide] at hcard
  have hle : (C ∪ U).card ≤ 81 := (C ∪ U).card_le_univ.trans_eq (by decide)
  unfold shiftCount
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
-- Split the 28³ occupancy triples by their first entry. Complement handles large fibers.
private theorem cap_slice_occupancy (k : ℕ) (hk : k = 5 ∨ k = 6) (a b c : Fin 28) :
    let total := a.val + b.val + c.val
    let width := spread a.val b.val c.val
    let lower := sliceBasisDeficit a.val + sliceBasisDeficit b.val + sliceBasisDeficit c.val + width
    let target := capFourDirectionDeficit k (total : ZMod 27)
    total ≤ 40 → width ≤ k - 1 →
      target ≤ lower ∨
        (target = lower + 1 ∧ total = k ∧ a.val ≤ 3 ∧ b.val ≤ 3 ∧ c.val ≤ 3 ∧
          ((k = 5 ∧ min a.val (min b.val c.val) ≤ 1) ∨
            (k = 6 ∧ (min a.val (min b.val c.val) = 0 ∨
              (a.val = 2 ∧ b.val = 2 ∧ c.val = 2))))) := by
  rcases hk with rfl | rfl <;> fin_cases a <;> (revert b c; decide +kernel)

private theorem three_le_horizontal_support (C : Finset (Cube × F))
    (hs : ∀ u : Cube, shiftCount C (u, 0) =
      shiftCount (slice C 0) u + shiftCount (slice C 1) u + shiftCount (slice C 2) u)
    (hFirst : 0 < shiftCount C (cubeFirst, 0))
    (hSecond : 0 < shiftCount C (cubeSecond, 0))
    (hThird : 0 < shiftCount C (cubeThird, 0)) :
    3 ≤ horizontalSupport (slice C 0) + horizontalSupport (slice C 1) +
      horizontalSupport (slice C 2) := by
  have one_le (u : Cube) (hu : 0 < shiftCount C (u, 0)) :
      1 ≤ min 1 (shiftCount (slice C 0) u) + min 1 (shiftCount (slice C 1) u) +
        min 1 (shiftCount (slice C 2) u) := by
    rw [hs] at hu
    omega
  have h₁ := one_le cubeFirst hFirst
  have h₂ := one_le cubeSecond hSecond
  have h₃ := one_le cubeThird hThird
  unfold horizontalSupport
  -- Treat each truncated overlap as a natural number in the final sum.
  omega -splitMinMax

private theorem cap_four_fiber_upper_small (k : ℕ) (hk : k = 5 ∨ k = 6)
    (C : Finset (Cube × F)) (hsmall : C.card ≤ 40)
    (hFirst : C.card - shiftCount C (cubeFirst, 0) ≤ k - 1)
    (hSecond : C.card - shiftCount C (cubeSecond, 0) ≤ k - 1)
    (hThird : C.card - shiftCount C (cubeThird, 0) ≤ k - 1)
    (hFourth : C.card - shiftCount C (0, 1) ≤ k - 1) :
    shiftCount C (cubeFirst, 0) + shiftCount C (cubeSecond, 0) +
      shiftCount C (cubeThird, 0) + shiftCount C (0, 1) +
      capFourDirectionDeficit k (C.card : ZMod 27) ≤ 4 * C.card := by
  let a := (slice C 0).card
  let b := (slice C 1).card
  let c := (slice C 2).card
  have hcard : C.card = a + b + c := by
    rw [card_eq_sum_productFibers (AddEquiv.refl (Cube × F)), ternary_sum]
    rfl
  have hhorizontal (u : Cube) : shiftCount C (u, 0) =
      shiftCount (slice C 0) u + shiftCount (slice C 1) u + shiftCount (slice C 2) u := by
    rw [shiftCount_eq_sum_productFibers (AddEquiv.refl (Cube × F)) C (u, 0) u rfl, ternary_sum]
    rfl
  have hslice (z : F) : (slice C z).card < 28 :=
    ((slice C z).card_le_univ.trans_eq card_cube).trans_lt (by decide)
  have h0 := horizontal_score_le (slice C 0)
  have h1 := horizontal_score_le (slice C 1)
  have h2 := horizontal_score_le (slice C 2)
  change horizontalScore (slice C 0) + sliceBasisDeficit a ≤ 3 * a at h0
  change horizontalScore (slice C 1) + sliceBasisDeficit b ≤ 3 * b at h1
  change horizontalScore (slice C 2) + sliceBasisDeficit c ≤ 3 * c at h2
  have hvertical : shiftCount C (0, 1) + spread a b c ≤ C.card := by
    have hshift := fourth_le_pairwise_min C
    change shiftCount C (0, 1) ≤ min a b + min b c + min c a at hshift
    have hspread : min a b + min b c + min c a + spread a b c = a + b + c := by
      unfold spread
      omega
    omega
  have hocc := cap_slice_occupancy k hk ⟨a, hslice 0⟩ ⟨b, hslice 1⟩ ⟨c, hslice 2⟩
    (show a + b + c ≤ 40 by omega) (show spread a b c ≤ k - 1 by omega)
  dsimp only [Fin.val_mk] at hocc
  rw [← hcard] at hocc
  by_contra! hbad
  have hbad' : 4 * C.card < horizontalScore (slice C 0) + horizontalScore (slice C 1) +
      horizontalScore (slice C 2) + shiftCount C (0, 1) +
        capFourDirectionDeficit k (C.card : ZMod 27) := by
    rw [hhorizontal cubeFirst, hhorizontal cubeSecond, hhorizontal cubeThird] at hbad
    unfold horizontalScore
    omega
  rcases hocc with hbound | ⟨hbound, htotal, ha, hb, hc, hpatterns⟩
  · omega
  -- Failure can only occur when the original horizontal and vertical bounds are equalities.
  have hsat0 : horizontalScore (slice C 0) + sliceBasisDeficit a = 3 * a := by omega
  have hsat1 : horizontalScore (slice C 1) + sliceBasisDeficit b = 3 * b := by omega
  have hsat2 : horizontalScore (slice C 2) + sliceBasisDeficit c = 3 * c := by omega
  have hsatV : shiftCount C (0, 1) + spread a b c = C.card := by omega
  have hpos₁ : 0 < shiftCount C (cubeFirst, 0) := by omega
  have hpos₂ : 0 < shiftCount C (cubeSecond, 0) := by omega
  have hpos₃ : 0 < shiftCount C (cubeThird, 0) := by omega
  have hsupport₀ := horizontal_support_of_saturation (slice C 0) ha hsat0
  have hsupport₁ := horizontal_support_of_saturation (slice C 1) hb hsat1
  have hsupport₂ := horizontal_support_of_saturation (slice C 2) hc hsat2
  have hsupport := three_le_horizontal_support C hhorizontal hpos₁ hpos₂ hpos₃
  have hcases : a ≤ 1 ∨ b ≤ 1 ∨ c ≤ 1 ∨ (a = 2 ∧ b = 2 ∧ c = 2) := by
    rcases hpatterns with ⟨_, hmin⟩ | ⟨_, hmin | hall⟩
    · omega
    · omega
    · exact Or.inr (Or.inr (Or.inr hall))
  rcases hcases with hsmall₀ | hsmall₁ | hsmall₂ | ⟨ha', hb', hc'⟩
  · have := horizontal_support_small (slice C 0) hsmall₀
    omega
  · have := horizontal_support_small (slice C 1) hsmall₁
    omega
  · have := horizontal_support_small (slice C 2) hsmall₂
    omega
  · have hwidth : spread a b c = 0 := by rw [ha', hb', hc']; decide
    obtain ⟨h01, h12⟩ := equal_slices_of_full_fourth_count C ha' hb' hc' (by omega)
    have hs (u : Cube) (hu : 0 < shiftCount C (u, 0)) :
        min 1 (shiftCount (slice C 0) u) = 1 := by
      rw [hhorizontal u, ← h12, ← h01] at hu
      omega
    unfold horizontalSupport at hsupport₀
    rw [hs cubeFirst hpos₁, hs cubeSecond hpos₂, hs cubeThird hpos₃] at hsupport₀
    omega

/-- The stronger profile on a four-dimensional fiber with its four coordinate shifts. -/
private theorem cap_four_fiber_upper (k : ℕ) (hk : k = 5 ∨ k = 6)
    (C : Finset (Cube × F))
    (hFirst : C.card - shiftCount C (cubeFirst, 0) ≤ k - 1)
    (hSecond : C.card - shiftCount C (cubeSecond, 0) ≤ k - 1)
    (hThird : C.card - shiftCount C (cubeThird, 0) ≤ k - 1)
    (hFourth : C.card - shiftCount C (0, 1) ≤ k - 1) :
    shiftCount C (cubeFirst, 0) + shiftCount C (cubeSecond, 0) +
      shiftCount C (cubeThird, 0) + shiftCount C (0, 1) +
      capFourDirectionDeficit k (C.card : ZMod 27) ≤ 4 * C.card := by
  by_cases hsmall : C.card ≤ 40
  · exact cap_four_fiber_upper_small k hk C hsmall hFirst hSecond hThird hFourth
  have hcard : Cᶜ.card = 81 - C.card := by
    rw [Finset.card_compl, show Fintype.card (Cube × F) = 81 by decide]
  have hle : C.card ≤ 81 := C.card_le_univ.trans_eq (by decide)
  have hres : (Cᶜ.card : ZMod 27) = -(C.card : ZMod 27) := by
    rw [hcard, Nat.cast_sub hle, show ((81 : ℕ) : ZMod 27) = 0 by decide, zero_sub]
  have h₁ := complement_shiftCount_sixteen C (cubeFirst, 0)
  have h₂ := complement_shiftCount_sixteen C (cubeSecond, 0)
  have h₃ := complement_shiftCount_sixteen C (cubeThird, 0)
  have h₄ := complement_shiftCount_sixteen C (0, 1)
  have h := cap_four_fiber_upper_small k hk Cᶜ (by omega)
    (by omega) (by omega) (by omega) (by omega)
  rw [hres, cap_profile_neg k hk] at h
  omega

private theorem cap_profile_zero (k : ℕ) (hk : k = 5 ∨ k = 6) :
    capFourDirectionDeficit k 0 = 0 := by
  rcases hk with rfl | rfl <;> decide

private theorem cap_profile_subadditive (k : ℕ) (hk : k = 5 ∨ k = 6) (a b : ZMod 27) :
    capFourDirectionDeficit k (a + b) ≤ capFourDirectionDeficit k a + capFourDirectionDeficit k b := by
  rcases hk with rfl | rfl <;> (revert a b; decide +kernel)

/-- Score form of the cap-strengthened four-direction deficit in any ambient dimension. -/
private theorem cap_four_direction_upper
    {n : ℕ} (k : ℕ) (hk : k = 5 ∨ k = 6)
    (B : Finset (Ambient n)) (u v w z : Ambient n)
    (hLI : LinearIndependent F ![u, v, w, z])
    (hu : B.card - shiftCount B u ≤ k - 1) (hv : B.card - shiftCount B v ≤ k - 1)
    (hw : B.card - shiftCount B w ≤ k - 1) (hz : B.card - shiftCount B z ≤ k - 1) :
    shiftCount B u + shiftCount B v + shiftCount B w + shiftCount B z +
      capFourDirectionDeficit k (B.card : ZMod 27) ≤ 4 * B.card := by
  classical
  obtain ⟨W, e, eu, ev, ew, ez⟩ := exists_four_coordinates u v w z hLI
  let : Fintype W := Fintype.ofFinite W
  let f := e.toAddEquiv
  have hlocal (a : Ambient n) (p : Cube × F) (ha : f a = (p, 0))
      (hd : B.card - shiftCount B a ≤ k - 1) (c : W) :
      (productFiber f B c).card - shiftCount (productFiber f B c) p ≤ k - 1 := by
    rw [card_eq_sum_productFibers f B, shiftCount_eq_sum_productFibers f B a p ha,
      ← Finset.sum_tsub_distrib _ (fun i _ => shiftCount_le_card (productFiber f B i) p)] at hd
    exact (Finset.single_le_sum (fun i _ => Nat.zero_le
      ((productFiber f B i).card - shiftCount (productFiber f B i) p)) (mem_univ c)).trans hd
  rw [card_eq_sum_productFibers f B,
    shiftCount_eq_sum_productFibers f B u _ eu, shiftCount_eq_sum_productFibers f B v _ ev,
    shiftCount_eq_sum_productFibers f B w _ ew, shiftCount_eq_sum_productFibers f B z _ ez]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  have hdef : capFourDirectionDeficit k (↑(∑ c : W, (productFiber f B c).card) : ZMod 27) ≤
      ∑ c : W, capFourDirectionDeficit k ((productFiber f B c).card : ZMod 27) := by
    rw [Nat.cast_sum]
    exact Finset.le_sum_of_subadditive _ (cap_profile_zero k hk).le
      (cap_profile_subadditive k hk) univ _
  refine (Nat.add_le_add_left hdef _).trans ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun c _ => cap_four_fiber_upper k hk _
    (hlocal u _ eu hu c) (hlocal v _ ev hv c) (hlocal w _ ew hw c) (hlocal z _ ez hz c)

/-- The sum of four capped independent directional deficits dominates the strengthened profile. -/
private theorem cap_four_direction_deficit_le
    {n : ℕ} (k : ℕ) (hk : k = 5 ∨ k = 6)
    (B : Finset (Ambient n)) (u v w z : Ambient n)
    (hLI : LinearIndependent F ![u, v, w, z])
    (hu : B.card - shiftCount B u ≤ k - 1) (hv : B.card - shiftCount B v ≤ k - 1)
    (hw : B.card - shiftCount B w ≤ k - 1) (hz : B.card - shiftCount B z ≤ k - 1) :
    fourDirectionDeficit (B.card : ZMod 27) +
      (if cyclicDistance (B.card : ZMod 27) = k then 1 else 0) ≤
        (B.card - shiftCount B u) + (B.card - shiftCount B v) +
          (B.card - shiftCount B w) + (B.card - shiftCount B z) := by
  have h := cap_four_direction_upper k hk B u v w z hLI hu hv hw hz
  have hu' := shiftCount_le_card B u
  have hv' := shiftCount_le_card B v
  have hw' := shiftCount_le_card B w
  have hz' := shiftCount_le_card B z
  unfold capFourDirectionDeficit at h
  omega -splitMinMax

private def earlyRankProfile (r : ZMod 27) : ℕ :=
  fourDirectionDeficit r + (if cyclicDistance r = 5 ∨ cyclicDistance r = 6 then 1 else 0)

private theorem early_rank_basis_bound
    {n : ℕ} (B : Finset (Ambient n)) (a b c d : Ambient n)
    (hLI : LinearIndependent F ![a, b, c, d])
    (ha : B.card - shiftCount B a < cyclicDistance (B.card : ZMod 27))
    (hb : B.card - shiftCount B b < cyclicDistance (B.card : ZMod 27))
    (hc : B.card - shiftCount B c < cyclicDistance (B.card : ZMod 27))
    (hd : B.card - shiftCount B d < cyclicDistance (B.card : ZMod 27)) :
    earlyRankProfile (B.card : ZMod 27) ≤
      (B.card - shiftCount B a) + (B.card - shiftCount B b) +
        (B.card - shiftCount B c) + (B.card - shiftCount B d) := by
  let k := cyclicDistance (B.card : ZMod 27)
  by_cases hk : k = 5 ∨ k = 6
  · simpa [earlyRankProfile, k, show cyclicDistance (B.card : ZMod 27) = 5 ∨
        cyclicDistance (B.card : ZMod 27) = 6 from hk] using
      cap_four_direction_deficit_le k hk B a b c d hLI (by omega) (by omega) (by omega) (by omega)
  · have h := four_direction_upper B a b c d hLI
    have := shiftCount_le_card B a
    have := shiftCount_le_card B b
    have := shiftCount_le_card B c
    have := shiftCount_le_card B d
    simp only [earlyRankProfile, ite_eq_right (show ¬ (cyclicDistance (B.card : ZMod 27) = 5 ∨
      cyclicDistance (B.card : ZMod 27) = 6) from hk), Nat.add_zero]
    omega

private theorem horizontal_deficit_le {n : ℕ} (S B : Finset (Ambient n))
    (hzero : (0 : Ambient n) ∈ S) (cap : ℕ)
    (hcap : ∀ a ∈ S, B.card - shiftCount B a ≤ cap) :
    S.card * B.card - shiftTripleCount S B ≤ (S.card - 1) * cap := by
  have hfull : (∑ _a ∈ S, B.card) = S.card * B.card := by simp
  rw [shiftTripleCount_eq_sum_shiftCount, ← hfull,
    ← Finset.sum_tsub_distrib S (fun a _ => shiftCount_le_card B a),
    ← Finset.sum_erase_add S (fun a => B.card - shiftCount B a) hzero]
  simp only [shiftCount_zero, Nat.sub_self, Nat.add_zero]
  calc
    _ ≤ ∑ _a ∈ S.erase 0, cap :=
      Finset.sum_le_sum fun a ha => hcap a (Finset.mem_of_mem_erase ha)
    _ = _ := by simp [Finset.card_erase_of_mem hzero]

private theorem sixteen_upper {n : ℕ}
    (A B : Finset (Ambient n)) (hA : A.card = 16)
    (hn : 4 ≤ n) (hB : B.card < 3 ^ n) :
    shiftTripleCount A B + sixteenDeficit (B.card : ZMod 27) ≤ 16 * B.card := by
  classical
  let all : Finset (Ambient n) := univ
  have hall : 16 ≤ all.card := calc
    16 ≤ 3 ^ 4 := by decide
    _ ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) hn
    _ = all.card := by simp [all, Ambient, ZMod.card]
  obtain ⟨u, v, w, x, y, S, hS, hTcard, hmembers, hnegS, hzeroS, hquad, hpairs,
    hInside, hymax, hrank⟩ := exists_five_greedy_pairs all B (by omega)
  let T := adjoinOpposite S y
  change T.card = 11 at hTcard
  have hST : S ⊆ T := subset_adjoin _ _
  have hnegT : ∀ a ∈ T, -a ∈ T := adjoin_neg_closed hnegS
  have hzeroT : 0 ∈ T := hST hzeroS
  obtain ⟨z, hzA, hzT, hzmax⟩ := choose_shift all B T (by omega)
  let U := adjoinOpposite T z
  have hTU : T ⊆ U := subset_adjoin _ _
  have hUcard : U.card = 13 := by
    rw [show U = adjoinOpposite T z from rfl, card_adjoin_opposite hnegT hzeroT hzT, hTcard]
  have hnegU : ∀ a ∈ U, -a ∈ U := adjoin_neg_closed hnegT
  have hzeroU : 0 ∈ U := hTU hzeroT
  obtain ⟨last, hlastA, hlastU, hlastmax⟩ := choose_shift all B U (by omega)
  let V := adjoinOpposite U last
  have hUV : U ⊆ V := subset_adjoin _ _
  have hVcard : V.card = 15 := by
    rw [show V = adjoinOpposite U last from rfl, card_adjoin_opposite hnegU hzeroU hlastU, hUcard]
  obtain ⟨eighth, heighthA, heighthV, heighthmax⟩ := choose_shift all B V (by omega)
  have hzy : shiftCount B z ≤ shiftCount B y := hymax z hzA fun h => hzT (hST h)
  have hlastz : shiftCount B last ≤ shiftCount B z := hzmax last hlastA fun h => hlastU (hTU h)
  have heighthlast : shiftCount B eighth ≤ shiftCount B last :=
    hlastmax eighth heighthA fun h => heighthV (hUV h)
  have extend_threshold {P : Finset (Ambient n)} {p q : Ambient n}
      (hle : shiftCount B q ≤ shiftCount B p) (hP : ∀ a ∈ P, shiftCount B p ≤ shiftCount B a) :
      ∀ a ∈ adjoinOpposite P p, shiftCount B q ≤ shiftCount B a := by
    intro a ha
    simp only [adjoinOpposite, Finset.mem_insert] at ha
    rcases ha with rfl | rfl | ha
    · exact hle
    · simpa only [shiftCount_neg] using hle
    · exact hle.trans (hP a ha)
  have hInsideT := extend_threshold hzy hInside
  have hInsideU := extend_threshold hlastz hInsideT
  have hInsideV := extend_threshold heighthlast hInsideU
  have hcompare := shiftTripleCount_le_of_threshold A V B (shiftCount B eighth)
    (fun a _ => heighthmax a (mem_univ a)) hInsideV
  rw [hA, hVcard] at hcompare
  have add_pair_score {P : Finset (Ambient n)} {p : Ambient n}
      (hneg : ∀ a ∈ P, -a ∈ P) (hzero : 0 ∈ P) (hp : p ∉ P) :
      shiftTripleCount (adjoinOpposite P p) B = shiftTripleCount P B + 2 * shiftCount B p := by
    rw [shiftTripleCount_eq_sum_shiftCount, sum_adjoin_opposite hneg hzero hp,
      shiftCount_neg, ← shiftTripleCount_eq_sum_shiftCount]
    omega
  have hscoreT : shiftTripleCount T B = _ := hpairs
  have hscoreU : shiftTripleCount U B = _ := add_pair_score hnegT hzeroT hzT
  have hscoreV : shiftTripleCount V B = _ := add_pair_score hnegU hzeroU hlastU
  have hle : shiftTripleCount A B ≤ shiftTripleCount V B + shiftCount B eighth := by omega
  refine (Nat.add_le_add_right hle _).trans ?_
  let r : ZMod 27 := B.card
  let e := fun a : Ambient n => B.card - shiftCount B a
  have he (a : Ambient n) : shiftCount B a + e a = B.card :=
    Nat.add_sub_of_le (shiftCount_le_card B a)
  change _ + sixteenDeficit r ≤ _
  by_cases hlarge : min (cyclicDistance r) 9 ≤ e eighth
  · have h15 := fifteen_upper V B hVcard hn hB
    change _ + fifteenDeficit r ≤ _ at h15
    have hdiff := (by decide +kernel : ∀ r : ZMod 27,
      sixteenDeficit r = fifteenDeficit r + min (cyclicDistance r) 9) r
    have := he eighth
    omega
  have heighth_lt : e eighth < cyclicDistance r :=
    (Nat.lt_of_not_ge hlarge).trans_le (min_le_left _ _)
  have earlier_lt (a : Ambient n) (ha : shiftCount B eighth ≤ shiftCount B a) :
      e a < cyclicDistance r :=
    (Nat.sub_le_sub_left ha _).trans_lt heighth_lt
  have eighth_le_S (a : Ambient n) (ha : a ∈ S) : shiftCount B eighth ≤ shiftCount B a :=
    hInsideV a (hUV (hTU (hST ha)))
  have eighth_le_T (a : Ambient n) (ha : a ∈ T) : shiftCount B eighth ≤ shiftCount B a :=
    hInsideV a (hUV (hTU ha))
  have eighth_le_y : shiftCount B eighth ≤ shiftCount B y := (heighthlast.trans hlastz).trans hzy
  have rank_four_distance (a b c d : Ambient n) (hLI : LinearIndependent F ![a, b, c, d])
      (ha : shiftCount B eighth ≤ shiftCount B a) (hb : shiftCount B eighth ≤ shiftCount B b)
      (hc : shiftCount B eighth ≤ shiftCount B c) (hd : shiftCount B eighth ≤ shiftCount B d) :
      5 ≤ cyclicDistance r := by
    by_contra! hr
    have hr' : cyclicDistance r ≤ 4 := by omega
    have h := deficit_le_of_small_distance B a b c d eighth hLI ha hb hc hd hr'
    exact (not_le_of_gt heighth_lt) h
  have cube_case (a b c : Ambient n) (habc : LinearIndependent F ![a, b, c])
      (hspan : ∀ p ∈ T, p ∈ Submodule.span F (Set.range ![a, b, c]))
      (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) :
      shiftTripleCount V B + shiftCount B eighth + sixteenDeficit r ≤ 16 * B.card := by
    let P := Submodule.span F (Set.range ![a, b, c])
    by_cases hzspan : z ∈ P
    · have hspanU : ∀ p ∈ U, p ∈ P := adjoin_subset_submodule P hspan hzspan
      by_cases hlspan : last ∈ P
      · have hspanV : ∀ p ∈ V, p ∈ P := adjoin_subset_submodule P hspanU hlspan
        by_cases hespan : eighth ∈ P
        · have hcard : (insert eighth V).card = 16 := by
            rw [card_insert_of_notMem heighthV, hVcard]
          have h := cube_span_upper (insert eighth V) B hcard a b c habc
            (fun p hp => (mem_insert.mp hp).elim (fun heq => heq.symm ▸ hespan) (hspanV p))
            sixteenDeficit (by decide) sixteen_subadditive sixteen_cube_upper
          rw [shiftTripleCount_eq_sum_shiftCount, sum_insert heighthV,
            ← shiftTripleCount_eq_sum_shiftCount] at h
          exact (by simpa only [Nat.add_comm (shiftCount B eighth)] using h)
        · simpa only [one_mul] using
            sixteen_transverse_upper V B 15 1 hVcard a b c eighth habc hspanV hespan
              fifteenDeficit sixteenDeficit (by decide) sixteen_subadditive fifteen_cube_upper
              (fun _ => True) (fun _ _ => trivial) trivial (fun a b c _ => eighth_slice a b c)
      · have hr := rank_four_distance a b c last (extend_independent habc hlspan)
          (eighth_le_T a ha) (eighth_le_T b hb) (eighth_le_T c hc) heighthlast
        have h := sixteen_transverse_upper U B 13 3 hUcard a b c last habc hspanU hlspan
          thirteenProfile seventhProfile (by decide) seventh_subadditive
          (fun D C hD => by simpa using cube_upper 13 (Or.inl rfl) D C hD)
          (fun _ => True) (fun _ _ => trivial) trivial (fun a b c _ => seventh_slice a b c)
        change _ + seventhProfile r ≤ 16 * B.card at h
        have hEq := (by decide +kernel : ∀ r : ZMod 27, 5 ≤ cyclicDistance r →
          seventhProfile r = sixteenDeficit r) r hr
        rw [hEq] at h
        omega
    · have hr := rank_four_distance a b c z (extend_independent habc hzspan)
        (eighth_le_T a ha) (eighth_le_T b hb) (eighth_le_T c hc) (heighthlast.trans hlastz)
      have hCaps (k : ℕ) (hk : cyclicDistance r = k) :
          11 * B.card - shiftTripleCount T B ≤ 10 * (k - 1) := by
        have h := horizontal_deficit_le T B hzeroT (k - 1) (fun a ha => by
          have := earlier_lt a (eighth_le_T a ha)
          change e a ≤ k - 1
          omega)
        simpa [hTcard] using h
      have hcase : shiftTripleCount T B + 5 * shiftCount B z + sixteenDeficit r ≤ 16 * B.card := by
        by_cases hr5 : cyclicDistance r = 5
        · have h := sixteen_transverse_upper T B 11 5 hTcard a b c z habc hspan hzspan
            elevenDeficit sixthCap40Profile (by decide) sixth_cap40_subadditive eleven_cube_upper
            (· ≤ 40) (fun hle hcap => hle.trans hcap) (hCaps 5 hr5) sixth_slice_cap40
          change _ + sixthCap40Profile r ≤ 16 * B.card at h
          have hEq := (by decide +kernel : ∀ r : ZMod 27, cyclicDistance r = 5 →
            sixthCap40Profile r = sixteenDeficit r) r hr5
          simpa only [hEq] using h
        · by_cases hr6 : cyclicDistance r = 6
          · have h := sixteen_transverse_upper T B 11 5 hTcard a b c z habc hspan hzspan
              elevenDeficit sixthCap50Profile (by decide) sixth_cap50_subadditive eleven_cube_upper
              (· ≤ 50) (fun hle hcap => hle.trans hcap) (hCaps 6 hr6) sixth_slice_cap50
            change _ + sixthCap50Profile r ≤ 16 * B.card at h
            have hEq := (by decide +kernel : ∀ r : ZMod 27, cyclicDistance r = 6 →
              sixthCap50Profile r = sixteenDeficit r) r hr6
            simpa only [hEq] using h
          · have h := sixteen_transverse_upper T B 11 5 hTcard a b c z habc hspan hzspan
              elevenDeficit sixthProfile (by decide) sixth_subadditive eleven_cube_upper
              (fun _ => True) (fun _ _ => trivial) trivial (fun a b c _ => sixth_slice a b c)
            change _ + sixthProfile r ≤ 16 * B.card at h
            have hEq := (by decide +kernel : ∀ r : ZMod 27, 7 ≤ cyclicDistance r →
              sixthProfile r = sixteenDeficit r) r (by omega)
            simpa only [hEq] using h
      omega
  rcases hrank with hLI | ⟨a, b, c, habc, haS, hbS, hcS, hspan⟩ | ⟨a, b, c, habc, hspan⟩
  · have hu := eighth_le_S u (hmembers 0)
    have hv := eighth_le_S v (hmembers 1)
    have hw := eighth_le_S w (hmembers 2)
    have hx := eighth_le_S x (hmembers 3)
    have hr := rank_four_distance u v w x hLI hu hv hw hx
    have hfour := early_rank_basis_bound B u v w x hLI
      (earlier_lt u hu) (earlier_lt v hv) (earlier_lt w hw) (earlier_lt x hx)
    change earlyRankProfile r ≤ e u + e v + e w + e x at hfour
    have hround := (by decide +kernel : ∀ r : ZMod 27, 5 ≤ cyclicDistance r →
      sixteenDeficit r ≤ 2 * earlyRankProfile r + 7 * ((earlyRankProfile r + 3) / 4)) r hr
    have hceil : (earlyRankProfile r + 3) / 4 ≤ e y := by
      have hu' : e u ≤ e y := Nat.sub_le_sub_left (hInside u (hmembers 0)) _
      have hv' : e v ≤ e y := Nat.sub_le_sub_left (hInside v (hmembers 1)) _
      have hw' : e w ≤ e y := Nat.sub_le_sub_left (hInside w (hmembers 2)) _
      have hx' : e x ≤ e y := Nat.sub_le_sub_left (hInside x (hmembers 3)) _
      omega
    have := he u
    have := he v
    have := he w
    have := he x
    have := he y
    have := he z
    have := he last
    have := he eighth
    omega
  · by_cases hyspan : y ∈ Submodule.span F (Set.range ![a, b, c])
    · exact cube_case a b c habc (adjoin_subset_submodule _ hspan hyspan)
        (hST haS) (hST hbS) (hST hcS)
    · have hr := rank_four_distance a b c y (extend_independent habc hyspan)
        (eighth_le_S a haS) (eighth_le_S b hbS) (eighth_le_S c hcS) eighth_le_y
      have hround := (by decide +kernel : ∀ r : ZMod 27, 5 ≤ cyclicDistance r →
        sixteenDeficit r ≤ 2 * earlyRankProfile r + 3 * ((earlyRankProfile r + 3) / 4) +
          2 * ((earlyRankProfile r + 1) / 2)) r hr
      have h := weighted_fifth_rank_deficit_of_basis_bound S B hS hnegS hzeroS a b c y
        habc haS hbS hcS hspan hyspan hInside (earlyRankProfile r) 7 (sixteenDeficit r)
        (fun i j k hi hj hk hLI => early_rank_basis_bound B i j k y hLI
          (earlier_lt i (eighth_le_S i hi)) (earlier_lt j (eighth_le_S j hj))
          (earlier_lt k (eighth_le_S k hk)) (earlier_lt y eighth_le_y))
        (by decide) hround
      change _ + sixteenDeficit r ≤ 16 * B.card at h
      omega
  · obtain ⟨a', b', c', habc', ha', hb', hc', hspan'⟩ := exists_cube_basis_in T hTcard a b c habc hspan
    exact cube_case a' b' c' habc' hspan' ha' hb' hc'

private def cubeSixteenShifts : Finset Cube := cubeInitialSegment 16

private theorem sixteen_residue_attainment (r : ZMod 27) :
    (cubeInitialSegment r.val).card = r.val ∧
      shiftTripleCount cubeSixteenShifts (cubeInitialSegment r.val) + sixteenDeficit r =
        16 * r.val := by
  revert r
  decide +kernel

/-- The exact sixteen-shift value is attained by lifting the canonical cube segments. -/
private theorem sixteen_attainment {n t : ℕ} (hn : 4 ≤ n) (ht : t < 3 ^ n) :
    ∃ A B : Finset (Ambient n), A.card = 16 ∧ B.card = t ∧
      shiftTripleCount A B = 16 * t - sixteenDeficit (t : ZMod 27) := by
  have hR := sixteen_residue_attainment (t : ZMod 27)
  rw [ZMod.val_natCast] at hR
  obtain ⟨A, B, hA, hB, hscore⟩ :=
    exists_lifted_cube_attainment (by omega) ht cubeSixteenShifts _ hR.1
  have hcard : cubeSixteenShifts.card = 16 := by decide +kernel
  rw [hcard] at hA hscore
  exact ⟨A, B, hA, hB, by omega⟩

/-- Exact ordered additive-triple maximum for sixteen shifts at every residue modulo 27. -/
theorem result_sixteen
    {n t : ℕ} (hn : 4 ≤ n) (ht : t < 3 ^ n) :
    IsGreatest
      {k : ℕ | ∃ A B : Finset (Fin n → ZMod 3), A.card = 16 ∧ B.card = t ∧
        ((A ×ˢ B ×ˢ B).filter fun p => p.1 + p.2.1 = p.2.2).card = k}
      (16 * (t - t % 27) + (t % 27) ^ 2 -
        11 * max (t % 27 - 9) (2 * (t % 27) - 27)) := by
  have hdef := (by decide +kernel : ∀ r : ZMod 27,
    r.val ^ 2 + sixteenDeficit r = 16 * r.val + 11 * omittedMin r.val) (t : ZMod 27)
  rw [ZMod.val_natCast, omittedMin] at hdef
  have hmod := Nat.mod_le t 27
  have hformula : 16 * t - sixteenDeficit (t : ZMod 27) =
      16 * (t - t % 27) + (t % 27) ^ 2 -
        11 * max (t % 27 - 9) (2 * (t % 27) - 27) := by omega
  rw [← hformula]
  constructor
  · obtain ⟨A, B, hA, hB, hscore⟩ := sixteen_attainment hn ht
    exact ⟨A, B, hA, hB, hscore⟩
  · rintro k ⟨A, B, hA, hB, rfl⟩
    change shiftTripleCount A B ≤ _
    have h := sixteen_upper A B hA hn (hB ▸ ht)
    rw [hB] at h
    exact Nat.le_sub_of_add_le h

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum
