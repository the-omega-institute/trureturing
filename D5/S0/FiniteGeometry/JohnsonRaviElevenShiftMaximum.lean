/- GID: D5/S0/FiniteGeometry/JohnsonRaviElevenShiftMaximum
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviElevenShiftMaximum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp ternary additive-triple maximum for eleven shifts at every residue. -/

import D5.S0.FiniteGeometry.JohnsonRaviTenShiftMaximum

/-! # The ternary additive-triple maximum for eleven shifts

Five greedy opposite pairs reduce the upper bound to cubes, to three cube
slices with one transverse direction, or to four independent directions and
a rounding inequality. Full cube fibers and one initial segment attain it.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum

open scoped BigOperators
open Finset Module

private def omittedMin (m : ℕ) : ℕ := max (m - 9) (2 * m - 27)

private def elevenDeficit (r : ZMod 27) : ℕ :=
  11 * r.val + 16 * omittedMin r.val - r.val ^ 2

private def fourDirectionDeficit (r : ZMod 27) : ℕ :=
  independentTripleDeficit r / 2 + min r.val (27 - r.val)

private theorem eleven_deficit_subadditive (a b : ZMod 27) :
    elevenDeficit (a + b) ≤ elevenDeficit a + elevenDeficit b := by
  revert a b
  decide +kernel

private theorem four_direction_deficit_subadditive (a b : ZMod 27) :
    fourDirectionDeficit (a + b) ≤ fourDirectionDeficit a + fourDirectionDeficit b := by
  revert a b
  decide +kernel

private theorem eleven_deficit_sum_le {ι : Type*} (I : Finset ι) (m : ι → ℕ) :
    elevenDeficit (↑(∑ i ∈ I, m i) : ZMod 27) ≤
      ∑ i ∈ I, elevenDeficit (m i : ZMod 27) := by
  rw [Nat.cast_sum]
  exact Finset.le_sum_of_subadditive _ (by decide) eleven_deficit_subadditive I _

private theorem score_eleven_eq_formula (t : ℕ) :
    11 * t - elevenDeficit (t : ZMod 27) =
      11 * (t - t % 27) + (t % 27) ^ 2 -
        16 * max (t % 27 - 9) (2 * (t % 27) - 27) := by
  have h := (by decide +kernel : ∀ r : ZMod 27,
    r.val ^ 2 + elevenDeficit r = 11 * r.val + 16 * omittedMin r.val) (t : ZMod 27)
  rw [ZMod.val_natCast, omittedMin] at h
  have := Nat.mod_le t 27
  omega

private theorem four_direction_rounding (r : ZMod 27) (E d : ℕ)
    (hE : fourDirectionDeficit r ≤ E) (hd : E ≤ 4 * d) :
    elevenDeficit r ≤ 2 * (E + d) := by
  have h := (by decide +kernel : ∀ r : ZMod 27,
    elevenDeficit r ≤ 2 * (fourDirectionDeficit r + (fourDirectionDeficit r + 3) / 4)) r
  omega

private def spread (a b c : ℕ) : ℕ := max a (max b c) - min a (min b c)

private theorem sum_min_add_spread (a b c : ℕ) :
    min a b + min b c + min c a + spread a b c = a + b + c := by
  unfold spread
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
/-- The nine horizontal shifts and the transverse pair supply the residue deficit. -/
private theorem eleven_slice_occupancy (a b c : Fin 28) :
    elevenDeficit ((a.val + b.val + c.val : ℕ) : ZMod 27) ≤
      deficitNine (a.val : ZMod 9) + deficitNine (b.val : ZMod 9) +
        deficitNine (c.val : ZMod 9) + 2 * spread a.val b.val c.val := by
  fin_cases a <;> (revert b c; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
/-- Add the fourth directional deficit to the three cube deficits. -/
private theorem four_direction_slice_occupancy (a b c : Fin 28) :
    fourDirectionDeficit ((a.val + b.val + c.val : ℕ) : ZMod 27) ≤
      independentTripleDeficit (a.val : ZMod 27) / 2 +
        independentTripleDeficit (b.val : ZMod 27) / 2 +
        independentTripleDeficit (c.val : ZMod 27) / 2 + spread a.val b.val c.val := by
  fin_cases a <;> (revert b c; decide +kernel)

private theorem card_cube : Fintype.card Cube = 27 := by decide

private theorem card_eq_sum_cube_slices (C : Finset (Cube × F)) :
    C.card = (slice C 0).card + (slice C 1).card + (slice C 2).card := by
  rw [card_eq_sum_productFibers (AddEquiv.refl (Cube × F)), ternary_sum]
  rfl

private theorem horizontal_count_eq_sum_slices (C : Finset (Cube × F)) (a : Cube) :
    shiftCount C (a, 0) =
      shiftCount (slice C 0) a + shiftCount (slice C 1) a + shiftCount (slice C 2) a := by
  rw [shiftCount_eq_sum_productFibers (AddEquiv.refl (Cube × F)) C (a, 0) a rfl, ternary_sum]
  rfl

private theorem slice_card_lt (C : Finset (Cube × F)) (z : F) : (slice C z).card < 28 :=
  ((slice C z).card_le_univ.trans_eq card_cube).trans_lt (by decide)

private theorem four_direction_fiber_upper (C : Finset (Cube × F)) :
    shiftCount C (cubeFirst, 0) + shiftCount C (cubeSecond, 0) +
      shiftCount C (cubeThird, 0) + shiftCount C (0, 1) +
      fourDirectionDeficit (C.card : ZMod 27) ≤ 4 * C.card := by
  have h0 := independent_triple_cube (slice C 0)
  have h1 := independent_triple_cube (slice C 1)
  have h2 := independent_triple_cube (slice C 2)
  have h4 := fourth_le_pairwise_min C
  have hspread := sum_min_add_spread (slice C 0).card (slice C 1).card (slice C 2).card
  have hocc := four_direction_slice_occupancy
    ⟨(slice C 0).card, slice_card_lt C 0⟩
    ⟨(slice C 1).card, slice_card_lt C 1⟩
    ⟨(slice C 2).card, slice_card_lt C 2⟩
  rw [card_eq_sum_cube_slices, horizontal_count_eq_sum_slices C cubeFirst,
    horizontal_count_eq_sum_slices C cubeSecond, horizontal_count_eq_sum_slices C cubeThird]
  dsimp only at hocc
  omega

private theorem four_direction_upper {n : ℕ} (B : Finset (Ambient n))
    (u v w x : Ambient n) (h : LinearIndependent F ![u, v, w, x]) :
    shiftCount B u + shiftCount B v + shiftCount B w + shiftCount B x +
      fourDirectionDeficit (B.card : ZMod 27) ≤ 4 * B.card := by
  classical
  obtain ⟨W, e, hu, hv, hw, hx⟩ := exists_four_coordinates u v w x h
  let : Fintype W := Fintype.ofFinite W
  let f := e.toAddEquiv
  rw [card_eq_sum_productFibers f B,
    shiftCount_eq_sum_productFibers f B u _ hu,
    shiftCount_eq_sum_productFibers f B v _ hv,
    shiftCount_eq_sum_productFibers f B w _ hw,
    shiftCount_eq_sum_productFibers f B x _ hx]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  have hdef : fourDirectionDeficit (↑(∑ c : W, (productFiber f B c).card) : ZMod 27) ≤
      ∑ c : W, fourDirectionDeficit ((productFiber f B c).card : ZMod 27) := by
    rw [Nat.cast_sum]
    exact Finset.le_sum_of_subadditive _ (by decide) four_direction_deficit_subadditive univ _
  refine (Nat.add_le_add_left hdef _).trans ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun c _ => four_direction_fiber_upper _

/-- Three translates have identical pairwise overlaps. Their union is contained in the cube. -/
private theorem omittedMin_le_shiftCount (C : Finset Cube) (a : Cube) :
    omittedMin C.card ≤ shiftCount C a := by
  let U (b : Cube) := C.map (Equiv.addLeft b).toEmbedding
  have hu (b : Cube) : (U b).card = C.card := Finset.card_map _
  have hadd : a + a = -a := by
    have hthree : (3 : ℕ) • a = 0 := by
      rw [← Nat.cast_smul_eq_nsmul F, show ((3 : ℕ) : F) = 0 by decide, zero_smul]
    rw [three_nsmul] at hthree
    exact eq_neg_of_add_eq_zero_left (by simpa only [add_assoc] using hthree)
  have hpair (b c : Cube) : (U b ∩ U c).card = shiftCount C (b - c) := by
    unfold shiftCount
    calc
      _ = ((C.filter fun p => b - c + p ∈ C).map (Equiv.addLeft b).toEmbedding).card := by
        congr 1
        ext p
        simp only [Finset.mem_inter, U, Finset.mem_map_equiv, Equiv.addLeft_symm_apply,
          Finset.mem_filter]
        rw [show b - c + (-b + p) = -c + p by abel]
      _ = _ := Finset.card_map _
  have h01 : (U 0 ∩ U a).card = shiftCount C a := by
    rw [hpair, zero_sub, shiftCount_neg]
  have h02 : (U 0 ∩ U (-a)).card = shiftCount C a := by rw [hpair, zero_sub, neg_neg]
  have h12 : (U a ∩ U (-a)).card = shiftCount C a := by
    rw [hpair, sub_neg_eq_add, hadd, shiftCount_neg]
  have hunion := Finset.card_union_add_card_inter (U 0) (U a)
  have hpairCap := ((U 0 ∪ U a).card_le_univ).trans_eq card_cube
  have hunion3 := Finset.card_union_add_card_inter (U 0 ∪ U a) (U (-a))
  rw [Finset.union_inter_distrib_right] at hunion3
  have hinter3 := Finset.card_union_add_card_inter (U 0 ∩ U (-a)) (U a ∩ U (-a))
  have htripleCap := ((U 0 ∪ U a ∪ U (-a)).card_le_univ).trans_eq card_cube
  simp only [hu, h01, h02, h12] at hunion hunion3 hinter3
  unfold omittedMin
  omega

private theorem eleven_cube_upper (S C : Finset Cube) (hS : S.card = 11) :
    shiftTripleCount S C + elevenDeficit (C.card : ZMod 27) ≤ 11 * C.card := by
  have hC : C.card < 28 := (C.card_le_univ.trans_eq card_cube).trans_lt (by decide)
  have hOcc := (by decide +kernel : ∀ m : Fin 28,
    m.val ^ 2 + elevenDeficit (m.val : ZMod 27) = 11 * m.val + 16 * omittedMin m.val)
      ⟨C.card, hC⟩
  have hsize : (univ \ S).card = 16 := by
    rw [Finset.card_sdiff_of_subset (subset_univ _), Finset.card_univ, card_cube, hS]
  have hOmitted : 16 * omittedMin C.card ≤ ∑ a ∈ univ \ S, shiftCount C a := by
    calc
      _ = ∑ _ ∈ univ \ S, omittedMin C.card := by
        rw [Finset.sum_const_nat (fun _ _ => rfl), hsize]
      _ ≤ _ := Finset.sum_le_sum fun a _ => omittedMin_le_shiftCount C a
  have hsum := Finset.sum_sdiff (f := shiftCount C) (subset_univ S)
  rw [← shiftTripleCount_eq_sum_shiftCount S C, ← shiftTripleCount_eq_sum_shiftCount univ C,
    shiftTripleCount_univ] at hsum
  dsimp only at hOcc
  omega

/-- A shift set with vanishing complementary coordinate is lifted from the first factor. -/
private theorem exists_shift_image {M P W : Type*}
    [AddCommGroup M] [AddCommGroup P] [AddCommGroup W]
    [DecidableEq M] [DecidableEq P]
    (e : M ≃+ P × W) (A : Finset M) (hA : ∀ a ∈ A, (e a).2 = 0) :
    ∃ D : Finset P, D.map (liftProductShift e) = A := by
  refine ⟨A.image (fun a => (e a).1), ?_⟩
  have hback (a : M) (ha : a ∈ A) : liftProductShift e (e a).1 = a :=
    e.symm_apply_eq.mpr (Prod.ext rfl (hA a ha).symm)
  ext a
  rw [Finset.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hp
    rwa [hback b hb]
  · intro ha
    exact ⟨(e a).1, Finset.mem_image_of_mem _ ha, hback a ha⟩

private theorem eleven_upper_of_fibers {M P W : Type*}
    [AddCommGroup M] [AddCommGroup P] [AddCommGroup W]
    [DecidableEq M] [DecidableEq P] [Fintype P] [Fintype W]
    (e : M ≃+ P × W) (D : Finset P) (B : Finset M)
    (hlocal : ∀ C : Finset P,
      shiftTripleCount D C + elevenDeficit (C.card : ZMod 27) ≤ 11 * C.card) :
    shiftTripleCount (D.map (liftProductShift e)) B + elevenDeficit (B.card : ZMod 27) ≤
      11 * B.card := by
  rw [shiftTripleCount_liftProductShift, card_eq_sum_productFibers e B, Finset.mul_sum]
  refine (Nat.add_le_add_left (eleven_deficit_sum_le univ _) _).trans ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun c _ => hlocal _

private theorem eleven_span_upper {n : ℕ} (A B : Finset (Ambient n)) (hA : A.card = 11)
    (u v w : Ambient n) (huvw : LinearIndependent F ![u, v, w])
    (hspan : ∀ a ∈ A, a ∈ Submodule.span F (Set.range ![u, v, w])) :
    shiftTripleCount A B + elevenDeficit (B.card : ZMod 27) ≤ 11 * B.card := by
  classical
  obtain ⟨W, e, hu, hv, hw⟩ := exists_cube_eight_coordinates u v w huvw
  let : Fintype W := Fintype.ofFinite W
  obtain ⟨D, hD⟩ := exists_shift_image e.toAddEquiv A fun a ha =>
    span_snd_zero e ![u, v, w] (by intro i; fin_cases i <;> simp [hu, hv, hw]) (hspan a ha)
  have hcard : D.card = 11 := by rw [← Finset.card_map (liftProductShift e.toAddEquiv), hD, hA]
  rw [← hD]
  exact eleven_upper_of_fibers e.toAddEquiv D B fun C => eleven_cube_upper D C hcard

private theorem nine_cube_upper (S C : Finset Cube) (hS : S.card = 9) :
    shiftTripleCount S C + deficitNine (C.card : ZMod 9) ≤ 9 * C.card := by
  have hC := C.card_le_univ.trans_eq card_cube
  rcases Nat.lt_or_eq_of_le hC with hlt | heq
  · let e := cubeCoordinates.symm.toAddEquiv
    have hMap : shiftTripleCount (S.map e.toEmbedding) (C.map e.toEmbedding) =
        shiftTripleCount S C := by
      simp only [shiftTripleCount_eq_sum_shiftCount, Finset.sum_map]
      exact Finset.sum_congr rfl fun a _ => shiftCount_map e C a
    have h := nine_orderedTriples_add_deficit_le (n := 3) (t := C.card) (by decide) hlt
      (S.map e.toEmbedding) (C.map e.toEmbedding) (by simpa using hS) (Finset.card_map _)
    rwa [hMap] at h
  · have hfull := Finset.eq_univ_of_card C (heq.trans card_cube.symm)
    rw [hfull, Finset.card_univ, card_cube, shiftTripleCount_eq_sum_shiftCount]
    have hz : deficitNine (27 : ZMod 9) = 0 := by decide
    simp [shiftCount, ZMod.card, hS, hz]

private abbrev cubeHorizontal (D : Finset Cube) : Finset (Cube × F) :=
  D.map (liftProductShift (AddEquiv.refl (Cube × F)))

private def transverseShifts (D : Finset Cube) : Finset (Cube × F) :=
  insertOppositePair (cubeHorizontal D) (0, 1)

private theorem eleven_transverse_fiber_upper (D : Finset Cube) (C : Finset (Cube × F))
    (hD : D.card = 9) :
    shiftTripleCount (transverseShifts D) C + elevenDeficit (C.card : ZMod 27) ≤ 11 * C.card := by
  have hpos : ((0, 1) : Cube × F) ∉ cubeHorizontal D := by
    rintro hp
    obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hp
    exact (by decide : (0 : F) ≠ 1) (congrArg Prod.snd ha)
  have hneg : -((0, 1) : Cube × F) ∉ cubeHorizontal D := by
    rintro hp
    obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hp
    exact (by decide : (0 : F) ≠ -1) (congrArg Prod.snd ha)
  have hne : ((0, 1) : Cube × F) ≠ -(0, 1) := by decide
  have hsum :
      shiftTripleCount (transverseShifts D) C =
        2 * shiftCount C (0, 1) + shiftTripleCount D (slice C 0) +
          shiftTripleCount D (slice C 1) + shiftTripleCount D (slice C 2) := by
    rw [transverseShifts, shiftTripleCount_eq_sum_shiftCount,
      sum_insertOppositePair hpos hneg hne, shiftCount_neg, ← shiftTripleCount_eq_sum_shiftCount,
      cubeHorizontal, shiftTripleCount_liftProductShift, ternary_sum]
    change shiftCount C (0, 1) + shiftCount C (0, 1) +
      (shiftTripleCount D (slice C 0) + shiftTripleCount D (slice C 1) +
        shiftTripleCount D (slice C 2)) = _
    omega
  have h0 := nine_cube_upper D (slice C 0) hD
  have h1 := nine_cube_upper D (slice C 1) hD
  have h2 := nine_cube_upper D (slice C 2) hD
  have h4 := fourth_le_pairwise_min C
  have hspread := sum_min_add_spread (slice C 0).card (slice C 1).card (slice C 2).card
  have hocc := eleven_slice_occupancy
    ⟨(slice C 0).card, slice_card_lt C 0⟩
    ⟨(slice C 1).card, slice_card_lt C 1⟩
    ⟨(slice C 2).card, slice_card_lt C 2⟩
  rw [hsum, card_eq_sum_cube_slices]
  dsimp only at hocc
  omega

private theorem eleven_transverse_upper {n : ℕ} (S B : Finset (Ambient n)) (hS : S.card = 9)
    (u v w y : Ambient n) (huvw : LinearIndependent F ![u, v, w])
    (hspan : ∀ a ∈ S, a ∈ Submodule.span F (Set.range ![u, v, w]))
    (hy : y ∉ Submodule.span F (Set.range ![u, v, w])) :
    shiftTripleCount (adjoinOpposite S y) B + elevenDeficit (B.card : ZMod 27) ≤ 11 * B.card := by
  classical
  have hLI : LinearIndependent F ![u, v, w, y] := by
    convert huvw.finSnoc hy using 1
    funext i
    fin_cases i <;> rfl
  obtain ⟨W, e, hu, hv, hw, hy'⟩ := exists_four_coordinates u v w y hLI
  let : Fintype W := Fintype.ofFinite W
  let g := e.trans (LinearEquiv.prodAssoc F Cube F W)
  have hsnd : ∀ i : Fin 3, (g (![u, v, w] i)).2 = 0 := by
    intro i
    fin_cases i <;> simp [g, hu, hv, hw]
  obtain ⟨D, hD⟩ := exists_shift_image g.toAddEquiv S fun a ha =>
    span_snd_zero g ![u, v, w] hsnd (hspan a ha)
  have hcard : D.card = 9 := by rw [← Finset.card_map (liftProductShift g.toAddEquiv), hD, hS]
  have hmap : (cubeHorizontal D).map (liftProductShift e.toAddEquiv) = S := by
    rw [← hD, cubeHorizontal, Finset.map_map]
    congr 1
  have hyLift : liftProductShift e.toAddEquiv (0, 1) = y :=
    e.toAddEquiv.symm_apply_eq.mpr hy'.symm
  have hnegLift : liftProductShift e.toAddEquiv (-(0, 1)) = -y := by
    change e.symm (-(0, 1), 0) = -y
    rw [← neg_zero (G := W)]
    exact (map_neg e.symm _).trans (congrArg Neg.neg hyLift)
  have hmap' : (transverseShifts D).map (liftProductShift e.toAddEquiv) =
      adjoinOpposite S y := by
    simp only [transverseShifts, adjoinOpposite, insertOppositePair, Finset.map_insert,
      hyLift, hnegLift, hmap]
  rw [← hmap']
  exact eleven_upper_of_fibers e.toAddEquiv _ B fun C => eleven_transverse_fiber_upper D C hcard

private theorem pair_span_le_triple_span {n : ℕ} (u v w : Ambient n) :
    Submodule.span F (Set.range ![u, v]) ≤ Submodule.span F (Set.range ![u, v, w]) := by
  apply Submodule.span_mono
  rintro a ⟨i, rfl⟩
  fin_cases i
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩

/-- Greedy opposite pairs dominate any eleven shifts. Their span determines the deficit bound. -/
private theorem eleven_orderedTriples_add_deficit_le {n : ℕ} (A B : Finset (Ambient n))
    (hA : A.card = 11) :
    shiftTripleCount A B + elevenDeficit (B.card : ZMod 27) ≤ 11 * B.card := by
  classical
  let S0 : Finset (Ambient n) := {0}
  have hS0 : S0.card = 1 := by simp [S0]
  have hz0 : 0 ∈ S0 := by simp [S0]
  have hn0 : ∀ a ∈ S0, -a ∈ S0 := by simp [S0]
  obtain ⟨u, huA, hu, umax⟩ := choose_shift A B S0 (by omega)
  let S1 := adjoinOpposite S0 u
  have h01 : S0 ⊆ S1 := subset_adjoin _ _
  have hS1 : S1.card = 3 := by rw [card_adjoin_opposite hn0 hz0 hu, hS0]
  have hz1 : 0 ∈ S1 := h01 hz0
  have hn1 : ∀ a ∈ S1, -a ∈ S1 := adjoin_neg_closed hn0
  obtain ⟨v, hvA, hv, vmax⟩ := choose_shift A B S1 (by omega)
  let S2 := adjoinOpposite S1 v
  have h12 : S1 ⊆ S2 := subset_adjoin _ _
  have hS2 : S2.card = 5 := by rw [card_adjoin_opposite hn1 hz1 hv, hS1]
  have hz2 : 0 ∈ S2 := h12 hz1
  have hn2 : ∀ a ∈ S2, -a ∈ S2 := adjoin_neg_closed hn1
  obtain ⟨w, hwA, hw, wmax⟩ := choose_shift A B S2 (by omega)
  let S3 := adjoinOpposite S2 w
  have h23 : S2 ⊆ S3 := subset_adjoin _ _
  have hS3 : S3.card = 7 := by rw [card_adjoin_opposite hn2 hz2 hw, hS2]
  have hz3 : 0 ∈ S3 := h23 hz2
  have hn3 : ∀ a ∈ S3, -a ∈ S3 := adjoin_neg_closed hn2
  obtain ⟨x, hxA, hx, xmax⟩ := choose_shift A B S3 (by omega)
  let S4 := adjoinOpposite S3 x
  have h34 : S3 ⊆ S4 := subset_adjoin _ _
  have hS4 : S4.card = 9 := by rw [card_adjoin_opposite hn3 hz3 hx, hS3]
  have hz4 : 0 ∈ S4 := h34 hz3
  have hn4 : ∀ a ∈ S4, -a ∈ S4 := adjoin_neg_closed hn3
  obtain ⟨y, hyA, hy, ymax⟩ := choose_shift A B S4 (by omega)
  let S5 := adjoinOpposite S4 y
  have hS5 : S5.card = 11 := by rw [card_adjoin_opposite hn4 hz4 hy, hS4]
  have huv : LinearIndependent F ![u, v] := by
    apply linearIndependent_of_ne_zero_of_ne_of_ne_neg
    · exact fun h => hu (h ▸ hz0)
    · exact fun h => hv (h ▸ hz1)
    · exact fun h => hv (h ▸ (by simp [S1, adjoinOpposite] : u ∈ S1))
    · exact fun h => hv (h ▸ (by simp [S1, adjoinOpposite] : -u ∈ S1))
  have hy3 : y ∉ S3 := fun h => hy (h34 h)
  have hy2 : y ∉ S2 := fun h => hy3 (h23 h)
  have hy1 : y ∉ S1 := fun h => hy2 (h12 h)
  have hy0 : y ∉ S0 := fun h => hy1 (h01 h)
  have huScore := umax y hyA hy0
  have hvScore := vmax y hyA hy1
  have hwScore := wmax y hyA hy2
  have hxScore := xmax y hyA hy3
  have hsums (score : Ambient n → ℕ) :
      (∑ a ∈ S4, score a) =
        score x + score (-x) +
          (score w + score (-w) + (score v + score (-v) + (score u + score (-u) + score 0))) := by
    rw [show S4 = adjoinOpposite S3 x from rfl, sum_adjoin_opposite hn3 hz3 hx,
      show S3 = adjoinOpposite S2 w from rfl, sum_adjoin_opposite hn2 hz2 hw,
      show S2 = adjoinOpposite S1 v from rfl, sum_adjoin_opposite hn1 hz1 hv,
      show S1 = adjoinOpposite S0 u from rfl, sum_adjoin_opposite hn0 hz0 hu]
    simp [S0]
  have hselected : shiftTripleCount S5 B =
      B.card + 2 * (shiftCount B u + shiftCount B v + shiftCount B w +
        shiftCount B x + shiftCount B y) := by
    rw [shiftTripleCount_eq_sum_shiftCount, show S5 = adjoinOpposite S4 y from rfl,
      sum_adjoin_opposite hn4 hz4 hy, hsums]
    simp only [shiftCount_neg, shiftCount_zero]
    omega
  have hcompare : shiftTripleCount A B ≤ shiftTripleCount S5 B := by
    have h := sum_scores_le_of_threshold A S4 (shiftCount B) (shiftCount B y) ymax
    rw [hA, hsums] at h
    simp only [shiftCount_neg, shiftCount_zero] at h
    rw [shiftTripleCount_eq_sum_shiftCount A, hselected]
    have hyCard := shiftCount_le_card B y
    omega
  refine (Nat.add_le_add_right hcompare _).trans ?_
  have hspan4 (P : Submodule F (Ambient n)) (huP : u ∈ P) (hvP : v ∈ P)
      (hwP : w ∈ P) (hxP : x ∈ P) : ∀ a ∈ S4, a ∈ P :=
    adjoin_subset_submodule P
      (adjoin_subset_submodule P
        (adjoin_subset_submodule P
          (adjoin_subset_submodule P (by simp [S0]) huP) hvP) hwP) hxP
  have rank_three (a b c : Ambient n) (h : LinearIndependent F ![a, b, c])
      (hspan : ∀ z ∈ S4, z ∈ Submodule.span F (Set.range ![a, b, c])) :
      shiftTripleCount S5 B + elevenDeficit (B.card : ZMod 27) ≤ 11 * B.card := by
    by_cases hyspan : y ∈ Submodule.span F (Set.range ![a, b, c])
    · exact eleven_span_upper S5 B hS5 a b c h
        (adjoin_subset_submodule _ hspan hyspan)
    · exact eleven_transverse_upper S4 B hS4 a b c y h hspan hyspan
  let P := Submodule.span F (Set.range ![u, v])
  have huP : u ∈ P := Submodule.subset_span ⟨0, rfl⟩
  have hvP : v ∈ P := Submodule.subset_span ⟨1, rfl⟩
  by_cases hwP : w ∈ P
  · by_cases hxP : x ∈ P
    · -- Four pairs fill the plane. The fifth direction extends its basis.
      have hyP : y ∉ P := by
        intro hyP
        have := plane_card_bound huv S5
          (adjoin_subset_submodule P (hspan4 P huP hvP hwP hxP) hyP)
        omega
      have hle := pair_span_le_triple_span u v y
      exact eleven_span_upper S5 B hS5 u v y (independent_three huv hyP)
        (adjoin_subset_submodule _
          (hspan4 _ (hle huP) (hle hvP) (hle hwP) (hle hxP))
          (Submodule.subset_span ⟨2, rfl⟩))
    · -- The fourth direction extends the first two.
      have hle := pair_span_le_triple_span u v x
      exact rank_three u v x (independent_three huv hxP)
        (hspan4 _ (hle huP) (hle hvP) (hle hwP) (Submodule.subset_span ⟨2, rfl⟩))
  · have huvw := independent_three huv hwP
    by_cases hxP : x ∈ Submodule.span F (Set.range ![u, v, w])
    · have hle := pair_span_le_triple_span u v w
      exact rank_three u v w huvw
        (hspan4 _ (hle huP) (hle hvP) (Submodule.subset_span ⟨2, rfl⟩) hxP)
    · -- Four independent directions bound the average deficit of the selected pairs.
      have hLI : LinearIndependent F ![u, v, w, x] := by
        convert huvw.finSnoc hxP using 1
        funext i
        fin_cases i <;> rfl
      let d := fun a : Ambient n => B.card - shiftCount B a
      have hd (a : Ambient n) : shiftCount B a + d a = B.card :=
        Nat.add_sub_of_le (shiftCount_le_card B a)
      have hdu := hd u
      have hdv := hd v
      have hdw := hd w
      have hdx := hd x
      have hdy := hd y
      have hfour := four_direction_upper B u v w x hLI
      have hE : fourDirectionDeficit (B.card : ZMod 27) ≤ d u + d v + d w + d x := by omega
      have hAvg : d u + d v + d w + d x ≤ 4 * d y := by omega
      have hround := four_direction_rounding _ _ _ hE hAvg
      rw [hselected]
      omega

private def cubeElevenShifts : Finset Cube :=
  insertOppositePair cubeHorizontalShifts cubeThird

private theorem cube_eleven_shifts_card : cubeElevenShifts.card = 11 := by decide

private theorem eleven_residue_attainment (r : ZMod 27) :
    (cubeInitialSegment r.val).card = r.val ∧
      shiftTripleCount cubeElevenShifts (cubeInitialSegment r.val) + elevenDeficit r =
        11 * r.val := by
  revert r
  decide +kernel

/-- Exact ordered additive-triple maximum for eleven shifts at every residue modulo twenty-seven. -/
theorem result_eleven {n t : ℕ} (hn : 4 ≤ n) (ht : t < 3 ^ n) :
    IsGreatest
      {k : ℕ | ∃ A B : Finset (Fin n → ZMod 3), A.card = 11 ∧ B.card = t ∧
        ((A ×ˢ B ×ˢ B).filter fun p => p.1 + p.2.1 = p.2.2).card = k}
      (11 * (t - t % 27) + (t % 27) ^ 2 -
        16 * max (t % 27 - 9) (2 * (t % 27) - 27)) := by
  rw [← score_eleven_eq_formula]
  constructor
  · have hR := eleven_residue_attainment (t : ZMod 27)
    rw [ZMod.val_natCast] at hR
    obtain ⟨A, B, hA, hB, hscore⟩ :=
      exists_lifted_cube_attainment (by omega) ht cubeElevenShifts _ hR.1
    rw [cube_eleven_shifts_card] at hA hscore
    refine ⟨A, B, hA, hB, ?_⟩
    change shiftTripleCount A B = _
    omega
  · rintro k ⟨A, B, hA, hB, rfl⟩
    change shiftTripleCount A B ≤ _
    have h := eleven_orderedTriples_add_deficit_le A B hA
    rw [hB] at h
    exact Nat.le_sub_of_add_le h

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum
