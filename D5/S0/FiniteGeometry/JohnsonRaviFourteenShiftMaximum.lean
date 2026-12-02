/- GID: D5/S0/FiniteGeometry/JohnsonRaviFourteenShiftMaximum
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviFourteenShiftMaximum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp ternary additive-triple maximum for fourteen shifts at every residue. -/

import D5.S0.FiniteGeometry.JohnsonRaviThirteenShiftMaximum

/-! # The ternary additive-triple maximum for fourteen shifts

The upper bound combines greedy overlap selection with deficit bounds in
three- and four-dimensional affine fibers. The attaining cube construction
covers every residue modulo 27.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum

open scoped BigOperators
open Finset Module

def cyclicDistance (r : ZMod 27) : ℕ := min r.val (27 - r.val)

def thirteenProfile (r : ZMod 27) : ℕ :=
  13 * r.val + 14 * omittedMin r.val - r.val ^ 2

def fourteenDeficit (r : ZMod 27) : ℕ :=
  14 * r.val + 13 * omittedMin r.val - r.val ^ 2

private def reducedFourteenDeficit (r : ZMod 27) : ℕ :=
  if cyclicDistance r = 2 then 23 else if cyclicDistance r = 3 then 30 else fourteenDeficit r

private def strengthenedFourDirectionDeficit (r : ZMod 27) : ℕ :=
  if cyclicDistance r = 4 then 13 else fourDirectionDeficit r

private theorem fourteen_subadditive (a b : ZMod 27) :
    fourteenDeficit (a + b) ≤ fourteenDeficit a + fourteenDeficit b := by
  revert a b
  decide +kernel

private theorem reduced_fourteen_subadditive (a b : ZMod 27) :
    reducedFourteenDeficit (a + b) ≤ reducedFourteenDeficit a + reducedFourteenDeficit b := by
  revert a b
  decide +kernel

theorem score_formula (s t : ℕ) (hs : s = 13 ∨ s = 14) :
    s * t - (if s = 13 then thirteenProfile (t : ZMod 27) else fourteenDeficit (t : ZMod 27)) =
      s * (t - t % 27) + (t % 27) ^ 2 -
        (27 - s) * max (t % 27 - 9) (2 * (t % 27) - 27) := by
  have h := (by decide +kernel : ∀ r : ZMod 27,
    (r.val ^ 2 + thirteenProfile r = 13 * r.val + 14 * omittedMin r.val) ∧
    (r.val ^ 2 + fourteenDeficit r = 14 * r.val + 13 * omittedMin r.val)) (t : ZMod 27)
  rw [ZMod.val_natCast, omittedMin] at h
  have := Nat.mod_le t 27
  rcases hs with rfl | rfl
  · change 13 * t - thirteenProfile (t : ZMod 27) = _
    change _ = 13 * (t - t % 27) + (t % 27) ^ 2 -
      14 * max (t % 27 - 9) (2 * (t % 27) - 27)
    omega
  · change 14 * t - fourteenDeficit (t : ZMod 27) = _
    change _ = 14 * (t - t % 27) + (t % 27) ^ 2 -
      13 * max (t % 27 - 9) (2 * (t % 27) - 27)
    omega

theorem cube_upper (s : ℕ) (hs : s = 13 ∨ s = 14)
    (D C : Finset Cube) (hD : D.card = s) :
    shiftTripleCount D C +
      (if s = 13 then thirteenProfile (C.card : ZMod 27) else fourteenDeficit (C.card : ZMod 27))
      ≤ s * C.card := by
  have hC : C.card < 28 := (C.card_le_univ.trans_eq card_cube).trans_lt (by decide)
  have hOcc := (by decide +kernel : ∀ m : Fin 28,
    (m.val ^ 2 + thirteenProfile (m.val : ZMod 27) = 13 * m.val + 14 * omittedMin m.val) ∧
    (m.val ^ 2 + fourteenDeficit (m.val : ZMod 27) = 14 * m.val + 13 * omittedMin m.val))
      ⟨C.card, hC⟩
  have h := cube_omitted_upper D C
  rw [hD] at h
  dsimp only at hOcc
  rcases hs with rfl | rfl
  · change _ + thirteenProfile (C.card : ZMod 27) ≤ _
    change _ + 14 * omittedMin C.card ≤ _ at h
    omega
  · change _ + fourteenDeficit (C.card : ZMod 27) ≤ _
    change _ + 13 * omittedMin C.card ≤ _ at h
    omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
-- Kernel reduction checks 28^3 occupancy triples in batches indexed by the first occupancy.
private theorem sixth_slice_occupancy (a b c : Fin 28) :
    reducedFourteenDeficit ((a.val + b.val + c.val : ℕ) : ZMod 27) ≤
      elevenDeficit (a.val : ZMod 27) + elevenDeficit (b.val : ZMod 27) +
        elevenDeficit (c.val : ZMod 27) + 3 * spread a.val b.val c.val := by
  fin_cases a <;> (revert b c; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
-- Kernel reduction checks 28^3 occupancy triples in batches indexed by the first occupancy.
private theorem seventh_slice_occupancy (a b c : Fin 28) :
    fourteenDeficit ((a.val + b.val + c.val : ℕ) : ZMod 27) ≤
      thirteenProfile (a.val : ZMod 27) + thirteenProfile (b.val : ZMod 27) +
        thirteenProfile (c.val : ZMod 27) + 1 * spread a.val b.val c.val := by
  fin_cases a <;> (revert b c; decide +kernel)

private theorem sixth_transverse_upper {n : ℕ} (T B : Finset (Ambient n)) (hT : T.card = 11)
    (u v w z : Ambient n) (huvw : LinearIndependent F ![u, v, w])
    (hspan : ∀ a ∈ T, a ∈ Submodule.span F (Set.range ![u, v, w]))
    (hz : z ∉ Submodule.span F (Set.range ![u, v, w])) :
    shiftTripleCount T B + 3 * shiftCount B z +
      reducedFourteenDeficit (B.card : ZMod 27) ≤ 14 * B.card := by
  classical
  obtain ⟨W, e, D, hmap, _, _, _, hz'⟩ :=
    exists_transverse_cube_coordinates T u v w z huvw hspan hz
  let : Fintype W := Fintype.ofFinite W
  have hD : D.card = 11 := by
    simpa only [cubeHorizontal, Finset.card_map, hT] using congrArg Finset.card hmap
  exact transverse_score_upper e T B z D hmap hz' 11 3 reducedFourteenDeficit (by decide)
    reduced_fourteen_subadditive
    (fun C => transverse_fiber_upper D C 11 3
      (fun m => elevenDeficit (m : ZMod 27)) reducedFourteenDeficit
      (fun C' => eleven_cube_upper D C' hD) sixth_slice_occupancy)

private theorem seventh_transverse_upper {n : ℕ} (U B : Finset (Ambient n)) (hU : U.card = 13)
    (u v w z : Ambient n) (huvw : LinearIndependent F ![u, v, w])
    (hspan : ∀ a ∈ U, a ∈ Submodule.span F (Set.range ![u, v, w]))
    (hz : z ∉ Submodule.span F (Set.range ![u, v, w])) :
    shiftTripleCount U B + shiftCount B z + fourteenDeficit (B.card : ZMod 27) ≤
      14 * B.card := by
  classical
  obtain ⟨W, e, D, hmap, _, _, _, hz'⟩ :=
    exists_transverse_cube_coordinates U u v w z huvw hspan hz
  let : Fintype W := Fintype.ofFinite W
  have hD : D.card = 13 := by
    simpa only [cubeHorizontal, Finset.card_map, hU] using congrArg Finset.card hmap
  simpa only [one_mul] using
    transverse_score_upper e U B z D hmap hz' 13 1 fourteenDeficit (by decide)
      fourteen_subadditive
      (fun C => transverse_fiber_upper D C 13 1
        (fun m => thirteenProfile (m : ZMod 27)) fourteenDeficit
        (fun C' => cube_upper 13 (Or.inl rfl) D C' hD) seventh_slice_occupancy)

/-- Four points have zero overlap in at least one of the four coordinate directions. -/
private theorem four_direction_shiftCount_eq_zero_of_card_four
    (C : Finset (Cube × F)) (hC : C.card = 4) :
    shiftCount C (cubeFirst, 0) = 0 ∨ shiftCount C (cubeSecond, 0) = 0 ∨
      shiftCount C (cubeThird, 0) = 0 ∨ shiftCount C (0, 1) = 0 := by
  classical
  let shifts : Fin 4 → Cube × F := ![(cubeFirst, 0), (cubeSecond, 0), (cubeThird, 0), (0, 1)]
  have hIndependent : LinearIndependent F shifts := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h₀ := congrArg (fun p : Cube × F => p.1.1.1) hg
    have h₁ := congrArg (fun p : Cube × F => p.1.1.2) hg
    have h₂ := congrArg (fun p : Cube × F => p.1.2) hg
    have h₃ := congrArg (fun p : Cube × F => p.2) hg
    simp [shifts, cubeFirst, cubeSecond, cubeThird, firstShift, secondShift, Fin.sum_univ_succ]
      at h₀ h₁ h₂ h₃
    fin_cases i <;> assumption
  by_contra h
  have hpos (i : Fin 4) : 0 < shiftCount C (shifts i) := by
    apply Nat.pos_of_ne_zero
    intro hi
    apply h
    fin_cases i <;> simp [shifts] at hi <;> tauto
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (show 0 < C.card by rw [hC]; decide)
  -- All edge displacements lie in the span of the three differences from p.
  let D := (C.erase p).image (fun x => x - p)
  let P := Submodule.span F (D : Set (Cube × F))
  have hD : D.card ≤ 3 := Finset.card_image_le.trans (by rw [Finset.card_erase_of_mem hp, hC])
  have hmem (x : Cube × F) (hx : x ∈ C) : x - p ∈ P := by
    by_cases hxp : x = p
    · simp [hxp]
    · exact Submodule.subset_span (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hxp, hx⟩))
  have hspan : Set.range shifts ⊆ P := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (hpos i)
    obtain ⟨hx, hax⟩ := Finset.mem_filter.mp hx
    have hdiff := P.sub_mem (hmem _ hax) (hmem _ hx)
    rwa [show (shifts i + x - p) - (x - p) = shifts i by abel] at hdiff
  have hbound := linearIndependent_le_span' shifts hIndependent (D : Set (Cube × F)) hspan
  rw [Cardinal.mk_fintype] at hbound
  change (Fintype.card (Fin 4) : Cardinal) ≤ (Fintype.card ↥D : Cardinal) at hbound
  have hbound' : 4 ≤ D.card := by
    simpa only [Nat.cast_le, Fintype.card_fin, Fintype.card_coe] using hbound
  omega

-- Translation sends overlap to intersection with a translate. Complementing
-- turns this intersection into the complement of the union.
private theorem complement_shiftCount (C : Finset (Cube × F)) (a : Cube × F) :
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
set_option maxHeartbeats 10000000 in
-- Kernel reduction checks 28^3 occupancy triples in batches indexed by the first occupancy.
private theorem strengthened_four_slice_occupancy (a b c : Fin 28) :
    a.val + b.val + c.val ≠ 4 → a.val + b.val + c.val ≠ 77 →
    strengthenedFourDirectionDeficit ((a.val + b.val + c.val : ℕ) : ZMod 27) ≤
      independentTripleDeficit (a.val : ZMod 27) / 2 +
        independentTripleDeficit (b.val : ZMod 27) / 2 +
        independentTripleDeficit (c.val : ZMod 27) / 2 + spread a.val b.val c.val := by
  fin_cases a <;> (revert b c; decide +kernel)

private theorem strengthened_four_fiber_upper
    (C : Finset (Cube × F))
    (hFirst : C.card - shiftCount C (cubeFirst, 0) ≤ 3)
    (hSecond : C.card - shiftCount C (cubeSecond, 0) ≤ 3)
    (hThird : C.card - shiftCount C (cubeThird, 0) ≤ 3)
    (hFourth : C.card - shiftCount C (0, 1) ≤ 3) :
    shiftCount C (cubeFirst, 0) + shiftCount C (cubeSecond, 0) +
      shiftCount C (cubeThird, 0) + shiftCount C (0, 1) +
      strengthenedFourDirectionDeficit (C.card : ZMod 27) ≤ 4 * C.card := by
  by_cases h4 : C.card = 4
  · rcases four_direction_shiftCount_eq_zero_of_card_four C h4 with h | h | h | h <;> omega
  by_cases h77 : C.card = 77
  · have hcard : Cᶜ.card = 4 := by
      rw [Finset.card_compl, show Fintype.card (Cube × F) = 81 by decide, h77]
    rcases four_direction_shiftCount_eq_zero_of_card_four Cᶜ hcard with h | h | h | h
    · have := complement_shiftCount C (cubeFirst, 0)
      omega
    · have := complement_shiftCount C (cubeSecond, 0)
      omega
    · have := complement_shiftCount C (cubeThird, 0)
      omega
    · have := complement_shiftCount C (0, 1)
      omega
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
  have h0 := independent_triple_cube (slice C 0)
  have h1 := independent_triple_cube (slice C 1)
  have h2 := independent_triple_cube (slice C 2)
  have hshift := fourth_le_pairwise_min C
  change shiftCount C (0, 1) ≤ min a b + min b c + min c a at hshift
  have hspread : min a b + min b c + min c a + spread a b c = a + b + c := by
    unfold spread
    omega
  have hocc := strengthened_four_slice_occupancy ⟨a, hslice 0⟩ ⟨b, hslice 1⟩ ⟨c, hslice 2⟩
    (hcard ▸ h4) (hcard ▸ h77)
  rw [hcard, hhorizontal cubeFirst, hhorizontal cubeSecond, hhorizontal cubeThird]
  dsimp only [a, b, c] at hocc hspread hshift ⊢
  omega

private theorem strengthened_four_direction_upper
    {n : ℕ} (B : Finset (Ambient n)) (u v w x : Ambient n)
    (hLI : LinearIndependent F ![u, v, w, x])
    (hu : B.card - shiftCount B u ≤ 3) (hv : B.card - shiftCount B v ≤ 3)
    (hw : B.card - shiftCount B w ≤ 3) (hx : B.card - shiftCount B x ≤ 3) :
    shiftCount B u + shiftCount B v + shiftCount B w + shiftCount B x +
      strengthenedFourDirectionDeficit (B.card : ZMod 27) ≤ 4 * B.card := by
  classical
  obtain ⟨W, e, eu, ev, ew, ex⟩ := exists_four_coordinates u v w x hLI
  let : Fintype W := Fintype.ofFinite W
  let f := e.toAddEquiv
  have hlocal (a : Ambient n) (p : Cube × F) (ha : f a = (p, 0))
      (hd : B.card - shiftCount B a ≤ 3) (c : W) :
      (productFiber f B c).card - shiftCount (productFiber f B c) p ≤ 3 := by
    rw [card_eq_sum_productFibers f B, shiftCount_eq_sum_productFibers f B a p ha,
      ← Finset.sum_tsub_distrib _ (fun i _ => shiftCount_le_card (productFiber f B i) p)] at hd
    exact (Finset.single_le_sum (fun i _ => Nat.zero_le
      ((productFiber f B i).card - shiftCount (productFiber f B i) p)) (mem_univ c)).trans hd
  rw [card_eq_sum_productFibers f B,
    shiftCount_eq_sum_productFibers f B u _ eu, shiftCount_eq_sum_productFibers f B v _ ev,
    shiftCount_eq_sum_productFibers f B w _ ew, shiftCount_eq_sum_productFibers f B x _ ex]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  have hsub (a b : ZMod 27) : strengthenedFourDirectionDeficit (a + b) ≤
      strengthenedFourDirectionDeficit a + strengthenedFourDirectionDeficit b := by
    revert a b
    decide +kernel
  have hdef : strengthenedFourDirectionDeficit (↑(∑ c : W, (productFiber f B c).card) : ZMod 27) ≤
      ∑ c : W, strengthenedFourDirectionDeficit ((productFiber f B c).card : ZMod 27) := by
    rw [Nat.cast_sum]
    exact Finset.le_sum_of_subadditive _ (by decide) hsub univ _
  refine (Nat.add_le_add_left hdef _).trans ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun c _ => strengthened_four_fiber_upper _
    (hlocal u _ eu hu c) (hlocal v _ ev hv c) (hlocal w _ ew hw c) (hlocal x _ ex hx c)

theorem deficit_le_of_small_distance
    {n : ℕ} (B : Finset (Ambient n)) (u v w x last : Ambient n)
    (hLI : LinearIndependent F ![u, v, w, x])
    (hu : shiftCount B last ≤ shiftCount B u) (hv : shiftCount B last ≤ shiftCount B v)
    (hw : shiftCount B last ≤ shiftCount B w) (hx : shiftCount B last ≤ shiftCount B x)
    (hr : cyclicDistance (B.card : ZMod 27) ≤ 4) :
    cyclicDistance (B.card : ZMod 27) ≤ B.card - shiftCount B last := by
  let r : ZMod 27 := B.card
  let d := B.card - shiftCount B last
  change cyclicDistance r ≤ d
  change cyclicDistance r ≤ 4 at hr
  have hlast := Nat.add_sub_of_le (shiftCount_le_card B last)
  change _ + d = _ at hlast
  have hFour := four_direction_upper B u v w x hLI
  change _ + fourDirectionDeficit r ≤ _ at hFour
  have hrange := (by decide +kernel : ∀ r : ZMod 27, cyclicDistance r ≤ 3 →
    4 * cyclicDistance r ≤ fourDirectionDeficit r + 3) r
  by_cases hsmall : cyclicDistance r ≤ 3
  · have := hrange hsmall
    omega
  by_contra! hd
  have hStrong := strengthened_four_direction_upper B u v w x hLI
    (by omega) (by omega) (by omega) (by omega)
  change _ + strengthenedFourDirectionDeficit r ≤ _ at hStrong
  rw [strengthenedFourDirectionDeficit, ite_eq_left (show cyclicDistance r = 4 by omega)] at hStrong
  omega

theorem extend_independent {n : ℕ} {a b c x : Ambient n}
    (h : LinearIndependent F ![a, b, c])
    (hx : x ∉ Submodule.span F (Set.range ![a, b, c])) :
    LinearIndependent F ![a, b, c, x] := by
  convert h.finSnoc hx using 1
  funext i
  fin_cases i <;> rfl

/-- If the fifth direction is the first to leave a cube, recover the score
order of the four earlier pairs within that cube and charge the fifth direction
with the specified weight. -/
theorem weighted_fifth_rank_deficit_of_basis_bound {n : ℕ} (S B : Finset (Ambient n)) (hS : S.card = 9)
    (hneg : ∀ a ∈ S, -a ∈ S) (hzero : 0 ∈ S)
    (u v w y : Ambient n) (huvw : LinearIndependent F ![u, v, w])
    (hu : u ∈ S) (hv : v ∈ S) (hw : w ∈ S)
    (hspan : ∀ a ∈ S, a ∈ Submodule.span F (Set.range ![u, v, w]))
    (hy : y ∉ Submodule.span F (Set.range ![u, v, w]))
    (hInside : ∀ a ∈ S, shiftCount B y ≤ shiftCount B a)
    (Q weight D : ℕ)
    (hFour : ∀ a b c : Ambient n, a ∈ S → b ∈ S → c ∈ S →
      LinearIndependent F ![a, b, c, y] →
      Q ≤ (B.card - shiftCount B a) + (B.card - shiftCount B b) +
        (B.card - shiftCount B c) + (B.card - shiftCount B y))
    (hweight : 4 ≤ weight)
    (hD : D ≤ 2 * Q + (weight - 4) * ((Q + 3) / 4) + 2 * ((Q + 1) / 2)) :
    shiftTripleCount S B + weight * shiftCount B y + D ≤ (9 + weight) * B.card := by
  classical
  let S0 : Finset (Ambient n) := {0}
  have hS0 : S0.card = 1 := rfl
  have h0 : 0 ∈ S0 := by simp [S0]
  have hn0 : ∀ a ∈ S0, -a ∈ S0 := by simp [S0]
  have h0S : S0 ⊆ S := by simpa [S0]
  obtain ⟨a, haS, ha, hamax⟩ := choose_shift S B S0 (by omega)
  let S1 := adjoinOpposite S0 a
  have hS1 : S1.card = 3 := by rw [card_adjoin_opposite hn0 h0 ha, hS0]
  have h01 : S0 ⊆ S1 := subset_adjoin _ _
  have hn1 : ∀ a ∈ S1, -a ∈ S1 := adjoin_neg_closed hn0
  obtain ⟨b, hbS, hb, hbmax⟩ := choose_shift S B S1 (by omega)
  let S2 := adjoinOpposite S1 b
  have hS2 : S2.card = 5 := by rw [card_adjoin_opposite hn1 (h01 h0) hb, hS1]
  have h12 : S1 ⊆ S2 := subset_adjoin _ _
  have hn2 : ∀ a ∈ S2, -a ∈ S2 := adjoin_neg_closed hn1
  obtain ⟨c, hcS, hc, hcmax⟩ := choose_shift S B S2 (by omega)
  let S3 := adjoinOpposite S2 c
  have hS3 : S3.card = 7 := by rw [card_adjoin_opposite hn2 (h12 (h01 h0)) hc, hS2]
  have h23 : S2 ⊆ S3 := subset_adjoin _ _
  have hn3 : ∀ a ∈ S3, -a ∈ S3 := adjoin_neg_closed hn2
  obtain ⟨d, hdS, hd, _⟩ := choose_shift S B S3 (by omega)
  let S4 := adjoinOpposite S3 d
  have hS4 : S4.card = 9 := by rw [card_adjoin_opposite hn3 (h23 (h12 (h01 h0))) hd, hS3]
  have adjoin_le {U : Finset (Ambient n)} {x : Ambient n} (hU : U ⊆ S) (hx : x ∈ S) :
      adjoinOpposite U x ⊆ S := by
    intro p hp
    simp only [adjoinOpposite, Finset.mem_insert] at hp
    rcases hp with rfl | rfl | hp
    · exact hx
    · exact hneg _ hx
    · exact hU hp
  have h4S : S4 = S := Finset.eq_of_subset_of_card_le
    (adjoin_le (adjoin_le (adjoin_le (adjoin_le h0S haS) hbS) hcS) hdS) (by omega)
  have hab : LinearIndependent F ![a, b] := by
    apply linearIndependent_of_ne_zero_of_ne_of_ne_neg
    · exact fun h => ha (h ▸ h0)
    · exact fun h => hb (h ▸ h01 h0)
    · exact fun h => hb (h ▸ (by simp [S1, adjoinOpposite] : a ∈ S1))
    · exact fun h => hb (h ▸ (by simp [S1, adjoinOpposite] : -a ∈ S1))
  let P := Submodule.span F (Set.range ![a, b])
  have habP : a ∈ P ∧ b ∈ P := ⟨Submodule.subset_span ⟨0, rfl⟩, Submodule.subset_span ⟨1, rfl⟩⟩
  have hextend : c ∉ P ∨ d ∉ P := by
    by_contra! h
    have hs : ∀ p ∈ S, p ∈ P := by
      rw [← h4S]
      exact adjoin_subset_submodule P
        (adjoin_subset_submodule P
          (adjoin_subset_submodule P
            (adjoin_subset_submodule P (by simp [S0]) habP.1) habP.2) h.1) h.2
    have hle : Submodule.span F (Set.range ![u, v, w]) ≤ P := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact hs u hu
      · exact hs v hv
      · exact hs w hw
    have hrank := Submodule.finrank_mono hle
    rw [finrank_span_eq_card huvw, show Module.finrank F P = 2 by
      simpa [P] using finrank_span_eq_card hab] at hrank
    norm_num at hrank
  let e := fun x : Ambient n => B.card - shiftCount B x
  let f := e y
  have he (p : Ambient n) : shiftCount B p + e p = B.card :=
    Nat.add_sub_of_le (shiftCount_le_card B p)
  have hac : e a ≤ e c := Nat.sub_le_sub_left
    (hamax c hcS (fun h => hc (h12 (h01 h)))) _
  have hbc : e b ≤ e c := Nat.sub_le_sub_left (hbmax c hcS (fun h => hc (h12 h))) _
  have hcd : e c ≤ e d := Nat.sub_le_sub_left (hcmax d hdS (fun h => hd (h23 h))) _
  have hdf : e d ≤ f := Nat.sub_le_sub_left (hInside d hdS) _
  have hQ : Q ≤ e a + e b + e d + f := by
    have four (p : Ambient n) (hp : p ∈ S) (hpP : p ∉ P) :
        Q ≤ e a + e b + e p + f := by
      have hy' : y ∉ Submodule.span F (Set.range ![a, b, p]) := by
        intro h
        apply hy
        refine (Submodule.span_le.mpr ?_) h
        rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact hspan a haS
        · exact hspan b hbS
        · exact hspan p hp
      exact hFour a b p haS hbS hp (extend_independent (independent_three hab hpP) hy')
    rcases hextend with hcP | hdP
    · exact (four c hcS hcP).trans (by omega)
    · exact four d hdS hdP
  have htotal : shiftTripleCount S B + 2 * (e a + e b + e c + e d) = 9 * B.card := by
    rw [← h4S, shiftTripleCount_eq_sum_shiftCount,
      show S4 = adjoinOpposite S3 d from rfl, sum_adjoin_opposite hn3 (h23 (h12 (h01 h0))) hd,
      show S3 = adjoinOpposite S2 c from rfl, sum_adjoin_opposite hn2 (h12 (h01 h0)) hc,
      show S2 = adjoinOpposite S1 b from rfl, sum_adjoin_opposite hn1 (h01 h0) hb,
      show S1 = adjoinOpposite S0 a from rfl, sum_adjoin_opposite hn0 h0 ha]
    simp only [S0, Finset.sum_singleton, shiftCount_zero, shiftCount_neg]
    have := he a
    have := he b
    have := he c
    have := he d
    omega
  have hceilFour : (Q + 3) / 4 ≤ f := by omega
  have hceilTwo : (Q + 1) / 2 ≤ e c + f := by omega
  have hweighted := Nat.mul_le_mul_left (weight - 4) hceilFour
  have hdeficit : D ≤ 2 * (e a + e b + e c + e d) + (4 * f + (weight - 4) * f) := by
    omega
  rw [← Nat.add_mul, Nat.add_sub_of_le hweight] at hdeficit
  have hyScore : weight * (shiftCount B y + f) = weight * B.card :=
    congrArg (weight * ·) (he y)
  rw [Nat.mul_add] at hyScore
  rw [Nat.add_mul]
  omega

/-- If the fifth direction is the first to leave a cube, recover the score
order of the four earlier pairs within that cube and charge the fifth direction
with the specified weight. -/
theorem weighted_fifth_rank_deficit {n : ℕ} (S B : Finset (Ambient n)) (hS : S.card = 9)
    (hneg : ∀ a ∈ S, -a ∈ S) (hzero : 0 ∈ S)
    (u v w y : Ambient n) (huvw : LinearIndependent F ![u, v, w])
    (hu : u ∈ S) (hv : v ∈ S) (hw : w ∈ S)
    (hspan : ∀ a ∈ S, a ∈ Submodule.span F (Set.range ![u, v, w]))
    (hy : y ∉ Submodule.span F (Set.range ![u, v, w]))
    (hInside : ∀ a ∈ S, shiftCount B y ≤ shiftCount B a)
    (weight D : ℕ) (hweight : 4 ≤ weight)
    (hD : D ≤ 2 * fourDirectionDeficit (B.card : ZMod 27) +
      (weight - 4) * ((fourDirectionDeficit (B.card : ZMod 27) + 3) / 4) +
      2 * ((fourDirectionDeficit (B.card : ZMod 27) + 1) / 2)) :
    shiftTripleCount S B + weight * shiftCount B y + D ≤ (9 + weight) * B.card := by
  refine weighted_fifth_rank_deficit_of_basis_bound S B hS hneg hzero u v w y huvw hu hv hw
    hspan hy hInside (fourDirectionDeficit (B.card : ZMod 27)) weight D ?_ hweight hD
  intro a b c _ _ _ hLI
  have h := four_direction_upper B a b c y hLI
  have := shiftCount_le_card B a
  have := shiftCount_le_card B b
  have := shiftCount_le_card B c
  have := shiftCount_le_card B y
  omega

private theorem fifth_rank_deficit {n : ℕ} (S B : Finset (Ambient n)) (hS : S.card = 9)
    (hneg : ∀ a ∈ S, -a ∈ S) (hzero : 0 ∈ S)
    (u v w y : Ambient n) (huvw : LinearIndependent F ![u, v, w])
    (hu : u ∈ S) (hv : v ∈ S) (hw : w ∈ S)
    (hspan : ∀ a ∈ S, a ∈ Submodule.span F (Set.range ![u, v, w]))
    (hy : y ∉ Submodule.span F (Set.range ![u, v, w]))
    (hInside : ∀ a ∈ S, shiftCount B y ≤ shiftCount B a)
    (hr : 5 ≤ cyclicDistance (B.card : ZMod 27)) :
    shiftTripleCount S B + 5 * shiftCount B y + fourteenDeficit (B.card : ZMod 27)
      ≤ 14 * B.card := by
  apply weighted_fifth_rank_deficit S B hS hneg hzero u v w y huvw hu hv hw hspan hy hInside
    5 (fourteenDeficit (B.card : ZMod 27)) (by decide)
  simpa only [show (5 : ℕ) - 4 = 1 by decide, one_mul] using
    (by decide +kernel : ∀ r : ZMod 27, 5 ≤ cyclicDistance r →
    fourteenDeficit r ≤ 2 * fourDirectionDeficit r + (fourDirectionDeficit r + 3) / 4 +
      2 * ((fourDirectionDeficit r + 1) / 2)) _ hr

/-- Eleven shifts contained in a cube admit a basis selected from the shifts. -/
theorem exists_cube_basis_in {n : ℕ} (T : Finset (Ambient n)) (hTcard : T.card = 11)
    (a b c : Ambient n) (habc : LinearIndependent F ![a, b, c])
    (hspan : ∀ p ∈ T, p ∈ Submodule.span F (Set.range ![a, b, c])) :
    ∃ u v w : Ambient n, LinearIndependent F ![u, v, w] ∧ u ∈ T ∧ v ∈ T ∧ w ∈ T ∧
      ∀ p ∈ T, p ∈ Submodule.span F (Set.range ![u, v, w]) := by
  let P := Submodule.span F (↑T : Set (Ambient n))
  have hspanT : P ≤ Submodule.span F (Set.range ![a, b, c]) := Submodule.span_le.mpr hspan
  have hrankT : Module.finrank F P = 3 := by
    have hle := Submodule.finrank_mono hspanT
    rw [finrank_span_eq_card habc] at hle
    have hle' : Module.finrank F P ≤ 3 := hle
    let : Fintype P := Fintype.ofFinite P
    let embed : (↑T : Set (Ambient n)) → P :=
      fun p => ⟨p, Submodule.subset_span p.property⟩
    have hembed : Function.Injective embed :=
      fun _ _ h => Subtype.ext (congrArg (fun p : P => (p : Ambient n)) h)
    have hcard := Fintype.card_le_of_injective embed hembed
    change Fintype.card (↑T : Type) ≤ Fintype.card P at hcard
    rw [Fintype.card_coe, hTcard] at hcard
    have hPcard := Fintype.card_congr (Module.finBasis F P).equivFun.toEquiv
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card] at hPcard
    by_contra! h
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 3)
      (show Module.finrank F P ≤ 2 by omega)
    omega
  have hbasis := Submodule.exists_fun_fin_finrank_span_eq F (↑T : Set (Ambient n))
  change ∃ f : Fin (Module.finrank F P) → Ambient n,
    (∀ i, f i ∈ T) ∧ Submodule.span F (Set.range f) = P ∧ LinearIndependent F f at hbasis
  rw [hrankT] at hbasis
  obtain ⟨f, hf, hspanf, hLI⟩ := hbasis
  have hfEq : ![f 0, f 1, f 2] = f := by
    funext i
    fin_cases i <;> rfl
  refine ⟨f 0, f 1, f 2, hfEq.symm ▸ hLI, hf 0, hf 1, hf 2, ?_⟩
  intro p hp
  rw [hfEq, hspanf]
  exact Submodule.subset_span hp

private theorem fourteen_upper
    {n : ℕ} (A B : Finset (Ambient n)) (hA : A.card = 14) (hn : 4 ≤ n)
    (hB : B.card < 3 ^ n) :
    shiftTripleCount A B + fourteenDeficit (B.card : ZMod 27) ≤ 14 * B.card := by
  classical
  obtain ⟨u, v, w, x, y, S, hS, hT, hmembers, hnegS, hzeroS, hquad, hpairs,
    hInside, hymax, hrank⟩ := exists_five_greedy_pairs A B (by omega)
  let T := adjoinOpposite S y
  have hTcard : T.card = 11 := hT
  have hST : S ⊆ T := subset_adjoin _ _
  have hnegT : ∀ a ∈ T, -a ∈ T := adjoin_neg_closed hnegS
  have hzeroT : 0 ∈ T := hST hzeroS
  obtain ⟨z, hzA, hzT, hzmax⟩ := choose_shift A B T (by omega)
  let U := adjoinOpposite T z
  have hTU : T ⊆ U := subset_adjoin _ _
  have hUcard : U.card = 13 := by
    rw [show U = adjoinOpposite T z from rfl, card_adjoin_opposite hnegT hzeroT hzT, hTcard]
  obtain ⟨last, hlastA, hlastU, hlastmax⟩ := choose_shift A B U (by omega)
  have hzy : shiftCount B z ≤ shiftCount B y := hymax z hzA fun h => hzT (hST h)
  have hlastz : shiftCount B last ≤ shiftCount B z := hzmax last hlastA fun h => hlastU (hTU h)
  have hInsideT (a : Ambient n) (ha : a ∈ T) : shiftCount B z ≤ shiftCount B a := by
    simp only [T, adjoinOpposite, Finset.mem_insert] at ha
    rcases ha with rfl | rfl | ha
    · exact hzy
    · simpa only [shiftCount_neg] using hzy
    · exact hzy.trans (hInside a ha)
  have hInsideU (a : Ambient n) (ha : a ∈ U) : shiftCount B last ≤ shiftCount B a := by
    simp only [U, adjoinOpposite, Finset.mem_insert] at ha
    rcases ha with rfl | rfl | ha
    · exact hlastz
    · simpa only [shiftCount_neg] using hlastz
    · exact hlastz.trans (hInsideT a ha)
  have hcompare := shiftTripleCount_le_of_threshold A U B _ hlastmax hInsideU
  rw [hA, hUcard] at hcompare
  have hle : shiftTripleCount A B ≤ shiftTripleCount U B + shiftCount B last := by omega
  refine (Nat.add_le_add_right hle _).trans ?_
  let r : ZMod 27 := B.card
  change shiftTripleCount U B + shiftCount B last + fourteenDeficit r ≤ _
  change shiftTripleCount T B = _ at hpairs
  have hscoreU : shiftTripleCount U B = shiftTripleCount T B + 2 * shiftCount B z := by
    rw [show U = adjoinOpposite T z from rfl, shiftTripleCount_eq_sum_shiftCount,
      sum_adjoin_opposite hnegT hzeroT hzT,
      shiftCount_neg, ← shiftTripleCount_eq_sum_shiftCount]
    omega
  have last_le_S (a : Ambient n) (ha : a ∈ S) : shiftCount B last ≤ shiftCount B a :=
    hInsideU a (hTU (hST ha))
  have last_le_T (a : Ambient n) (ha : a ∈ T) : shiftCount B last ≤ shiftCount B a :=
    hInsideU a (hTU ha)
  have small_case (a b c d : Ambient n) (hLI : LinearIndependent F ![a, b, c, d])
      (ha : shiftCount B last ≤ shiftCount B a) (hb : shiftCount B last ≤ shiftCount B b)
      (hc : shiftCount B last ≤ shiftCount B c) (hd : shiftCount B last ≤ shiftCount B d)
      (hr : cyclicDistance r ≤ 4) :
      shiftTripleCount U B + shiftCount B last + fourteenDeficit r ≤ 14 * B.card := by
    have hlast := deficit_le_of_small_distance B a b c d last hLI ha hb hc hd hr
    change cyclicDistance r ≤ B.card - shiftCount B last at hlast
    have hlastScore := Nat.add_sub_of_le (shiftCount_le_card B last)
    have hmax := (result_thirteen hn hB).2
      (show shiftTripleCount U B ∈ _ from ⟨U, B, hUcard, rfl, rfl⟩)
    rw [← score_formula 13 B.card (Or.inl rfl)] at hmax
    change shiftTripleCount U B ≤ 13 * B.card - thirteenProfile r at hmax
    have hdiff := (by decide +kernel : ∀ r : ZMod 27, cyclicDistance r ≤ 4 →
      fourteenDeficit r = thirteenProfile r + cyclicDistance r) r hr
    have hbound := (by decide +kernel : ∀ r : ZMod 27, thirteenProfile r ≤ 13 * r.val) r
    have hval : r.val ≤ B.card := by
      rw [show r.val = B.card % 27 from ZMod.val_natCast _ _]
      exact Nat.mod_le _ _
    omega
  have cube_case (a b c : Ambient n) (habc : LinearIndependent F ![a, b, c])
      (hspan : ∀ p ∈ T, p ∈ Submodule.span F (Set.range ![a, b, c]))
      (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) :
      shiftTripleCount U B + shiftCount B last + fourteenDeficit r ≤ 14 * B.card := by
    let P := Submodule.span F (Set.range ![a, b, c])
    by_cases hzspan : z ∈ P
    · have hspanU : ∀ p ∈ U, p ∈ P := adjoin_subset_submodule P hspan hzspan
      by_cases hlspan : last ∈ P
      · have hV : (insert last U).card = 14 := by rw [card_insert_of_notMem hlastU, hUcard]
        have h := cube_span_upper _ B hV a b c habc (fun p hp => by
          rcases mem_insert.mp hp with rfl | hp
          · exact hlspan
          · exact hspanU p hp) fourteenDeficit (by decide) fourteen_subadditive
          (fun D C hD => cube_upper 14 (Or.inr rfl) D C hD)
        rwa [shiftTripleCount_eq_sum_shiftCount, sum_insert hlastU,
          ← shiftTripleCount_eq_sum_shiftCount, add_comm (shiftCount B last)] at h
      · by_cases hr : cyclicDistance r ≤ 4
        · have hv : shiftCount B last ≤ shiftCount B last := le_rfl
          exact small_case a b c last (extend_independent habc hlspan)
            (last_le_T a ha) (last_le_T b hb) (last_le_T c hc) hv hr
        · exact seventh_transverse_upper U B hUcard a b c last habc hspanU hlspan
    · by_cases hr : cyclicDistance r ≤ 4
      · exact small_case a b c z (extend_independent habc hzspan)
          (last_le_T a ha) (last_le_T b hb) (last_le_T c hc) hlastz hr
      · have h := sixth_transverse_upper T B hTcard a b c z habc hspan hzspan
        change _ + reducedFourteenDeficit r ≤ _ at h
        have hEq : reducedFourteenDeficit r = fourteenDeficit r := by
          unfold reducedFourteenDeficit
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        omega
  rcases hrank with hLI | ⟨a, b, c, habc, haS, hbS, hcS, hspan⟩ | ⟨a, b, c, habc, hspan⟩
  · by_cases hr : cyclicDistance r ≤ 4
    · exact small_case u v w x hLI (last_le_S u (hmembers 0)) (last_le_S v (hmembers 1))
        (last_le_S w (hmembers 2)) (last_le_S x (hmembers 3)) hr
    · let e := fun a : Ambient n => B.card - shiftCount B a
      have he (a : Ambient n) : shiftCount B a + e a = B.card :=
        Nat.add_sub_of_le (shiftCount_le_card B a)
      have hu : e u ≤ e y := Nat.sub_le_sub_left (hInside u (hmembers 0)) _
      have hv : e v ≤ e y := Nat.sub_le_sub_left (hInside v (hmembers 1)) _
      have hw : e w ≤ e y := Nat.sub_le_sub_left (hInside w (hmembers 2)) _
      have hx : e x ≤ e y := Nat.sub_le_sub_left (hInside x (hmembers 3)) _
      have hyz : e y ≤ e z := Nat.sub_le_sub_left hzy _
      have hzl : e z ≤ e last := Nat.sub_le_sub_left hlastz _
      have hfour := four_direction_upper B u v w x hLI
      change _ + fourDirectionDeficit r ≤ _ at hfour
      have hround := (by decide +kernel : ∀ r : ZMod 27, 5 ≤ cyclicDistance r →
        fourteenDeficit r ≤ 2 * fourDirectionDeficit r + 5 * ((fourDirectionDeficit r + 3) / 4))
        r (by omega)
      have := he u
      have := he v
      have := he w
      have := he x
      have := he y
      have := he z
      have := he last
      omega
  · by_cases hyspan : y ∈ Submodule.span F (Set.range ![a, b, c])
    · exact cube_case a b c habc (adjoin_subset_submodule _ hspan hyspan)
        (hST haS) (hST hbS) (hST hcS)
    · by_cases hr : cyclicDistance r ≤ 4
      · exact small_case a b c y (extend_independent habc hyspan)
          (last_le_S a haS) (last_le_S b hbS) (last_le_S c hcS) (hlastz.trans hzy) hr
      · have h := fifth_rank_deficit S B hS hnegS hzeroS a b c y habc haS hbS hcS hspan hyspan
          hInside (show 5 ≤ cyclicDistance r by omega)
        change _ + fourteenDeficit r ≤ _ at h
        omega
  · obtain ⟨u, v, w, huv, hu, hv, hw, hspan'⟩ :=
      exists_cube_basis_in T hTcard a b c habc hspan
    exact cube_case u v w huv hspan' hu hv hw

private def cubeFourteenShifts : Finset Cube :=
  insert (cubeSecond + cubeThird)
    (insertOppositePair cubeElevenShifts (cubeFirst + cubeThird))

private theorem fourteen_residue_attainment (r : ZMod 27) :
    (cubeInitialSegment r.val).card = r.val ∧
      shiftTripleCount cubeFourteenShifts (cubeInitialSegment r.val) + fourteenDeficit r =
        14 * r.val := by
  revert r
  decide +kernel

/-- Exact ordered additive-triple maximum for fourteen shifts at every residue modulo 27. -/
theorem result_fourteen
    {n t : ℕ} (hn : 4 ≤ n) (ht : t < 3 ^ n) :
    IsGreatest
      {k : ℕ | ∃ A B : Finset (Fin n → ZMod 3), A.card = 14 ∧ B.card = t ∧
        ((A ×ˢ B ×ˢ B).filter fun p => p.1 + p.2.1 = p.2.2).card = k}
      (14 * (t - t % 27) + (t % 27) ^ 2 -
        13 * max (t % 27 - 9) (2 * (t % 27) - 27)) := by
  change IsGreatest _ (14 * (t - t % 27) + (t % 27) ^ 2 -
    (27 - 14) * max (t % 27 - 9) (2 * (t % 27) - 27))
  rw [← score_formula 14 t (Or.inr rfl)]
  change IsGreatest _ (14 * t - fourteenDeficit (t : ZMod 27))
  constructor
  · have hR := fourteen_residue_attainment (t : ZMod 27)
    rw [ZMod.val_natCast] at hR
    obtain ⟨A, B, hA, hB, hscore⟩ :=
      exists_lifted_cube_attainment (by omega) ht cubeFourteenShifts _ hR.1
    have hcard : cubeFourteenShifts.card = 14 := by decide
    rw [hcard] at hA hscore
    refine ⟨A, B, hA, hB, ?_⟩
    change shiftTripleCount A B = _
    have := Nat.mod_le t 27
    omega
  · rintro k ⟨A, B, hA, hB, rfl⟩
    change shiftTripleCount A B ≤ _
    have h := fourteen_upper A B hA hn (hB ▸ ht)
    rw [hB] at h
    exact Nat.le_sub_of_add_le h

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum
