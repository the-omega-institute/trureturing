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

/-- The lower bound on one overlap in a ternary space of cardinality `q`. -/
def omittedOverlapMin (q m : ℕ) : ℕ := max (m - q / 3) (2 * m - q)

def omittedMin (m : ℕ) : ℕ := max (m - 9) (2 * m - 27)

def elevenDeficit (r : ZMod 27) : ℕ :=
  11 * r.val + 16 * omittedMin r.val - r.val ^ 2

def fourDirectionDeficit (r : ZMod 27) : ℕ :=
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

def spread (a b c : ℕ) : ℕ := max a (max b c) - min a (min b c)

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

theorem card_cube : Fintype.card Cube = 27 := by decide

theorem card_eq_sum_cube_slices (C : Finset (Cube × F)) :
    C.card = (slice C 0).card + (slice C 1).card + (slice C 2).card := by
  rw [card_eq_sum_productFibers (AddEquiv.refl (Cube × F)), ternary_sum]
  rfl

theorem horizontal_count_eq_sum_slices (C : Finset (Cube × F)) (a : Cube) :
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

theorem four_direction_upper {n : ℕ} (B : Finset (Ambient n))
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

/-- Three translates have identical pairwise overlaps. Their union is contained in the space. -/
theorem omittedOverlapMin_le_shiftCount {G : Type*} [AddCommGroup G] [Module F G]
    [Fintype G] [DecidableEq G] (C : Finset G) (a : G) :
    omittedOverlapMin (Fintype.card G) C.card ≤ shiftCount C a := by
  let U (b : G) := C.map (Equiv.addLeft b).toEmbedding
  have hu (b : G) : (U b).card = C.card := Finset.card_map _
  have hadd : a + a = -a := by
    have hthree : (3 : ℕ) • a = 0 := by
      rw [← Nat.cast_smul_eq_nsmul F, show ((3 : ℕ) : F) = 0 by decide, zero_smul]
    rw [three_nsmul] at hthree
    exact eq_neg_of_add_eq_zero_left (by simpa only [add_assoc] using hthree)
  have hpair (b c : G) : (U b ∩ U c).card = shiftCount C (b - c) := by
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
  have hpairCap := (U 0 ∪ U a).card_le_univ
  have hunion3 := Finset.card_union_add_card_inter (U 0 ∪ U a) (U (-a))
  rw [Finset.union_inter_distrib_right] at hunion3
  have hinter3 := Finset.card_union_add_card_inter (U 0 ∩ U (-a)) (U a ∩ U (-a))
  have htripleCap := (U 0 ∪ U a ∪ U (-a)).card_le_univ
  simp only [hu, h01, h02, h12] at hunion hunion3 hinter3
  unfold omittedOverlapMin
  omega

/-- Every omitted shift removes at least the common overlap lower bound. -/
theorem shiftTripleCount_add_omittedOverlapMin_le {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] [Module F G] (S C : Finset G) :
    shiftTripleCount S C + (Fintype.card G - S.card) *
      omittedOverlapMin (Fintype.card G) C.card ≤ C.card ^ 2 := by
  let lower := omittedOverlapMin (Fintype.card G) C.card
  change shiftTripleCount S C + (Fintype.card G - S.card) * lower ≤ C.card ^ 2
  have hsize := Finset.card_sdiff_of_subset (subset_univ S)
  rw [Finset.card_univ] at hsize
  have hOmitted : (Fintype.card G - S.card) * lower ≤
      ∑ a ∈ univ \ S, shiftCount C a := by
    calc
      _ = ∑ _ ∈ univ \ S, lower := by
        rw [Finset.sum_const_nat (fun _ _ => rfl), hsize]
      _ ≤ _ := Finset.sum_le_sum fun a _ => omittedOverlapMin_le_shiftCount C a
  have hsum := Finset.sum_sdiff (f := shiftCount C) (subset_univ S)
  rw [← shiftTripleCount_eq_sum_shiftCount S C, ← shiftTripleCount_eq_sum_shiftCount univ C,
    shiftTripleCount_univ] at hsum
  omega

/-- The omitted-shift bound specialized to cube fibers. -/
theorem cube_omitted_upper (S C : Finset Cube) :
    shiftTripleCount S C + (27 - S.card) * omittedMin C.card ≤ C.card ^ 2 := by
  simpa only [card_cube, omittedMin, omittedOverlapMin] using
    shiftTripleCount_add_omittedOverlapMin_le S C

theorem eleven_cube_upper (S C : Finset Cube) (hS : S.card = 11) :
    shiftTripleCount S C + elevenDeficit (C.card : ZMod 27) ≤ 11 * C.card := by
  have hC : C.card < 28 := (C.card_le_univ.trans_eq card_cube).trans_lt (by decide)
  have hOcc := (by decide +kernel : ∀ m : Fin 28,
    m.val ^ 2 + elevenDeficit (m.val : ZMod 27) = 11 * m.val + 16 * omittedMin m.val)
      ⟨C.card, hC⟩
  have h := cube_omitted_upper S C
  rw [hS] at h
  norm_num only at h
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

/-- A subadditive residue deficit passes from individual fibers to their union. -/
private theorem score_add_deficit_le_of_fibers {M P W : Type*}
    [AddCommGroup M] [AddCommGroup P] [AddCommGroup W]
    [DecidableEq M] [DecidableEq P] [Fintype P] [Fintype W]
    (e : M ≃+ P × W) (D : Finset P) (B : Finset M) (s : ℕ)
    (deficit : ZMod 27 → ℕ)
    (hsum : ∀ (m : W → ℕ), deficit (↑(∑ c : W, m c) : ZMod 27) ≤
      ∑ c : W, deficit (m c : ZMod 27))
    (hlocal : ∀ C : Finset P,
      shiftTripleCount D C + deficit (C.card : ZMod 27) ≤ s * C.card) :
    shiftTripleCount (D.map (liftProductShift e)) B + deficit (B.card : ZMod 27) ≤
      s * B.card := by
  rw [shiftTripleCount_liftProductShift, card_eq_sum_productFibers e B, Finset.mul_sum]
  refine (Nat.add_le_add_left (hsum _) _).trans ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun c _ => hlocal _

private theorem eleven_upper_of_fibers {M P W : Type*}
    [AddCommGroup M] [AddCommGroup P] [AddCommGroup W]
    [DecidableEq M] [DecidableEq P] [Fintype P] [Fintype W]
    (e : M ≃+ P × W) (D : Finset P) (B : Finset M)
    (hlocal : ∀ C : Finset P,
      shiftTripleCount D C + elevenDeficit (C.card : ZMod 27) ≤ 11 * C.card) :
    shiftTripleCount (D.map (liftProductShift e)) B + elevenDeficit (B.card : ZMod 27) ≤
      11 * B.card :=
  score_add_deficit_le_of_fibers e D B 11 elevenDeficit (eleven_deficit_sum_le univ) hlocal

/-- A shift set in the span of three independent directions has cube coordinates. -/
theorem cube_span_upper {n s : ℕ} (A B : Finset (Ambient n)) (hA : A.card = s)
    (u v w : Ambient n) (huvw : LinearIndependent F ![u, v, w])
    (hspan : ∀ a ∈ A, a ∈ Submodule.span F (Set.range ![u, v, w]))
    (deficit : ZMod 27 → ℕ) (hzero : deficit 0 = 0)
    (hsub : ∀ a b, deficit (a + b) ≤ deficit a + deficit b)
    (hlocal : ∀ D C : Finset Cube, D.card = s →
      shiftTripleCount D C + deficit (C.card : ZMod 27) ≤ s * C.card) :
    shiftTripleCount A B + deficit (B.card : ZMod 27) ≤ s * B.card := by
  classical
  obtain ⟨W, e, hu, hv, hw⟩ := exists_cube_eight_coordinates u v w huvw
  let : Fintype W := Fintype.ofFinite W
  obtain ⟨D, hD⟩ := exists_shift_image e.toAddEquiv A fun a ha =>
    span_snd_zero e ![u, v, w] (by intro i; fin_cases i <;> simp [hu, hv, hw]) (hspan a ha)
  have hcard : D.card = s := by rw [← Finset.card_map (liftProductShift e.toAddEquiv), hD, hA]
  rw [← hD]
  apply score_add_deficit_le_of_fibers e.toAddEquiv D B s deficit
  · intro m
    rw [Nat.cast_sum]
    exact Finset.le_sum_of_subadditive _ hzero.le hsub univ _
  · exact fun C => hlocal D C hcard

private theorem eleven_span_upper {n : ℕ} (A B : Finset (Ambient n)) (hA : A.card = 11)
    (u v w : Ambient n) (huvw : LinearIndependent F ![u, v, w])
    (hspan : ∀ a ∈ A, a ∈ Submodule.span F (Set.range ![u, v, w])) :
    shiftTripleCount A B + elevenDeficit (B.card : ZMod 27) ≤ 11 * B.card :=
  cube_span_upper A B hA u v w huvw hspan elevenDeficit (by decide)
    eleven_deficit_subadditive eleven_cube_upper

theorem nine_cube_upper (S C : Finset Cube) (hS : S.card = 9) :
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

abbrev cubeHorizontal (D : Finset Cube) : Finset (Cube × F) :=
  D.map (liftProductShift (AddEquiv.refl (Cube × F)))

private def transverseShifts (D : Finset Cube) : Finset (Cube × F) :=
  insertOppositePair (cubeHorizontal D) (0, 1)

/-- A transverse shift loses at least the spread of the three occupancies.
Combine this loss with any bound on the horizontal scores. -/
theorem transverse_fiber_upper_of_cap (D : Finset Cube) (C : Finset (Cube × F))
    (s weight : ℕ) (localDeficit : ℕ → ℕ) (totalDeficit : ZMod 27 → ℕ)
    (hlocal : ∀ T : Finset Cube, shiftTripleCount D T + localDeficit T.card ≤ s * T.card)
    (cap : ℕ → Prop) (hcap_mono : ∀ {a b : ℕ}, a ≤ b → cap b → cap a)
    (hcap : cap (s * C.card - shiftTripleCount (cubeHorizontal D) C))
    (hocc : ∀ a b c : Fin 28,
      cap (localDeficit a.val + localDeficit b.val + localDeficit c.val) →
      totalDeficit ((a.val + b.val + c.val : ℕ) : ZMod 27) ≤
      localDeficit a.val + localDeficit b.val + localDeficit c.val + weight * spread a.val b.val c.val) :
    shiftTripleCount (cubeHorizontal D) C + weight * shiftCount C (0, 1) +
      totalDeficit (C.card : ZMod 27) ≤ (s + weight) * C.card := by
  have h0 := hlocal (slice C 0)
  have h1 := hlocal (slice C 1)
  have h2 := hlocal (slice C 2)
  have hshift := fourth_le_pairwise_min C
  have hspread := sum_min_add_spread (slice C 0).card (slice C 1).card (slice C 2).card
  have hweighted := Nat.mul_le_mul_left weight (show shiftCount C (0, 1) +
    spread (slice C 0).card (slice C 1).card (slice C 2).card ≤
      (slice C 0).card + (slice C 1).card + (slice C 2).card by omega)
  have hL : localDeficit (slice C 0).card + localDeficit (slice C 1).card +
      localDeficit (slice C 2).card ≤ s * C.card -
        shiftTripleCount (cubeHorizontal D) C := by
    rw [cubeHorizontal, shiftTripleCount_liftProductShift, ternary_sum, card_eq_sum_cube_slices]
    change _ ≤ s * _ - (shiftTripleCount D (slice C 0) + shiftTripleCount D (slice C 1) +
      shiftTripleCount D (slice C 2))
    simp only [Nat.mul_add]
    omega
  have h := hocc ⟨(slice C 0).card, slice_card_lt C 0⟩
    ⟨(slice C 1).card, slice_card_lt C 1⟩ ⟨(slice C 2).card, slice_card_lt C 2⟩
    (hcap_mono hL hcap)
  rw [cubeHorizontal, shiftTripleCount_liftProductShift, ternary_sum, card_eq_sum_cube_slices]
  change (shiftTripleCount D (slice C 0) + shiftTripleCount D (slice C 1) +
    shiftTripleCount D (slice C 2)) + _ + _ ≤ _
  dsimp only at h
  simp only [Nat.mul_add, Nat.add_mul] at hweighted ⊢
  omega
/-- Combine horizontal cube bounds and the transverse spread. -/
theorem transverse_fiber_upper (D : Finset Cube) (C : Finset (Cube × F))
    (s weight : ℕ) (localDeficit : ℕ → ℕ) (totalDeficit : ZMod 27 → ℕ)
    (hlocal : ∀ T : Finset Cube, shiftTripleCount D T + localDeficit T.card ≤ s * T.card)
    (hocc : ∀ a b c : Fin 28, totalDeficit ((a.val + b.val + c.val : ℕ) : ZMod 27) ≤
      localDeficit a.val + localDeficit b.val + localDeficit c.val + weight * spread a.val b.val c.val) :
    shiftTripleCount (cubeHorizontal D) C + weight * shiftCount C (0, 1) +
      totalDeficit (C.card : ZMod 27) ≤ (s + weight) * C.card :=
  transverse_fiber_upper_of_cap D C s weight localDeficit totalDeficit hlocal
    (fun _ => True) (fun _ _ => trivial) trivial (fun a b c _ => hocc a b c)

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
        shiftTripleCount (cubeHorizontal D) C + 2 * shiftCount C (0, 1) := by
    rw [transverseShifts, shiftTripleCount_eq_sum_shiftCount,
      sum_insertOppositePair hpos hneg hne, shiftCount_neg, ← shiftTripleCount_eq_sum_shiftCount]
    omega
  rw [hsum]
  exact transverse_fiber_upper D C 9 2 (fun m => deficitNine (m : ZMod 9)) elevenDeficit
    (fun T => nine_cube_upper D T hD) eleven_slice_occupancy

/-- Put the cube slices and the transverse representative in one product fiber. -/
theorem exists_transverse_cube_coordinates {n : ℕ} (S : Finset (Ambient n))
    (u v w y : Ambient n) (huvw : LinearIndependent F ![u, v, w])
    (hspan : ∀ a ∈ S, a ∈ Submodule.span F (Set.range ![u, v, w]))
    (hy : y ∉ Submodule.span F (Set.range ![u, v, w])) :
    ∃ (W : Submodule F (Ambient n)) (e : Ambient n ≃ₗ[F] (Cube × F) × W) (D : Finset Cube),
      (cubeHorizontal D).map (liftProductShift e.toAddEquiv) = S ∧
      e u = ((cubeFirst, 0), 0) ∧ e v = ((cubeSecond, 0), 0) ∧
      e w = ((cubeThird, 0), 0) ∧ e y = ((0, 1), 0) := by
  classical
  have hLI : LinearIndependent F ![u, v, w, y] := by
    convert huvw.finSnoc hy using 1
    funext i
    fin_cases i <;> rfl
  obtain ⟨W, e, hu, hv, hw, hy'⟩ := exists_four_coordinates u v w y hLI
  let g := e.trans (LinearEquiv.prodAssoc F Cube F W)
  have hsnd : ∀ i : Fin 3, (g (![u, v, w] i)).2 = 0 := by
    intro i
    fin_cases i <;> simp [g, hu, hv, hw]
  obtain ⟨D, hD⟩ := exists_shift_image g.toAddEquiv S fun a ha =>
    span_snd_zero g ![u, v, w] hsnd (hspan a ha)
  have hmap : (cubeHorizontal D).map (liftProductShift e.toAddEquiv) = S := by
    rw [← hD, cubeHorizontal, Finset.map_map]
    congr 1
  exact ⟨W, e, D, hmap, hu, hv, hw, hy'⟩

private theorem eleven_transverse_upper {n : ℕ} (S B : Finset (Ambient n)) (hS : S.card = 9)
    (u v w y : Ambient n) (huvw : LinearIndependent F ![u, v, w])
    (hspan : ∀ a ∈ S, a ∈ Submodule.span F (Set.range ![u, v, w]))
    (hy : y ∉ Submodule.span F (Set.range ![u, v, w])) :
    shiftTripleCount (adjoinOpposite S y) B + elevenDeficit (B.card : ZMod 27) ≤ 11 * B.card := by
  classical
  obtain ⟨W, e, D, hmap, _, _, _, hy'⟩ :=
    exists_transverse_cube_coordinates S u v w y huvw hspan hy
  let : Fintype W := Fintype.ofFinite W
  have hcard : D.card = 9 := by
    simpa only [cubeHorizontal, Finset.card_map, hS] using congrArg Finset.card hmap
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

/-- Compare two shift sets by a score threshold below every score in the second set. -/
theorem shiftTripleCount_le_of_threshold {n : ℕ} (A S B : Finset (Ambient n)) (k : ℕ)
    (hOutside : ∀ a ∈ A, a ∉ S → shiftCount B a ≤ k)
    (hInside : ∀ a ∈ S, k ≤ shiftCount B a) :
    shiftTripleCount A B + S.card * k ≤ shiftTripleCount S B + A.card * k := by
  rw [shiftTripleCount_eq_sum_shiftCount, shiftTripleCount_eq_sum_shiftCount]
  have h := sum_scores_le_of_threshold A S (shiftCount B) k hOutside
  have hs : (∑ a ∈ S, (shiftCount B a - k)) + S.card * k = ∑ a ∈ S, shiftCount B a := by
    rw [← Finset.sum_const_nat (f := fun _ => k) (fun _ _ => rfl), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a ha => Nat.sub_add_cancel (hInside a ha)
  omega

/-- The first five greedy opposite pairs, their scores, and the possible spans
of the first four or first five directions. -/
theorem exists_five_greedy_pairs {n : ℕ} (A B : Finset (Ambient n)) (hA : 10 < A.card) :
    ∃ (u v w x y : Ambient n) (S : Finset (Ambient n)),
      S.card = 9 ∧ (adjoinOpposite S y).card = 11 ∧
      (∀ i : Fin 4, (![u, v, w, x] i) ∈ S) ∧
      (∀ a ∈ S, -a ∈ S) ∧ 0 ∈ S ∧
      shiftTripleCount S B = B.card + 2 * (shiftCount B u + shiftCount B v +
        shiftCount B w + shiftCount B x) ∧
      shiftTripleCount (adjoinOpposite S y) B = shiftTripleCount S B + 2 * shiftCount B y ∧
      (∀ a ∈ S, shiftCount B y ≤ shiftCount B a) ∧
      (∀ a ∈ A, a ∉ S → shiftCount B a ≤ shiftCount B y) ∧
      (LinearIndependent F ![u, v, w, x] ∨
        (∃ a b c : Ambient n, LinearIndependent F ![a, b, c] ∧ a ∈ S ∧ b ∈ S ∧ c ∈ S ∧
          ∀ z ∈ S, z ∈ Submodule.span F (Set.range ![a, b, c])) ∨
        (∃ a b c : Ambient n, LinearIndependent F ![a, b, c] ∧
          ∀ z ∈ adjoinOpposite S y, z ∈ Submodule.span F (Set.range ![a, b, c]))) := by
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
  have hS5 : (adjoinOpposite S4 y).card = 11 := by rw [card_adjoin_opposite hn4 hz4 hy, hS4]
  have huv : LinearIndependent F ![u, v] := by
    apply linearIndependent_of_ne_zero_of_ne_of_ne_neg
    · exact fun h => hu (h ▸ hz0)
    · exact fun h => hv (h ▸ hz1)
    · exact fun h => hv (h ▸ (by simp [S1, adjoinOpposite] : u ∈ S1))
    · exact fun h => hv (h ▸ (by simp [S1, adjoinOpposite] : -u ∈ S1))
  have hsums (score : Ambient n → ℕ) :
      (∑ a ∈ S4, score a) =
        score x + score (-x) +
          (score w + score (-w) + (score v + score (-v) + (score u + score (-u) + score 0))) := by
    rw [show S4 = adjoinOpposite S3 x from rfl, sum_adjoin_opposite hn3 hz3 hx,
      show S3 = adjoinOpposite S2 w from rfl, sum_adjoin_opposite hn2 hz2 hw,
      show S2 = adjoinOpposite S1 v from rfl, sum_adjoin_opposite hn1 hz1 hv,
      show S1 = adjoinOpposite S0 u from rfl, sum_adjoin_opposite hn0 hz0 hu]
    simp [S0]
  have hu4 : u ∈ S4 := h34 (h23 (h12 (by simp [S1, adjoinOpposite])))
  have hv4 : v ∈ S4 := h34 (h23 (by simp [S2, adjoinOpposite]))
  have hw4 : w ∈ S4 := h34 (by simp [S3, adjoinOpposite])
  have hx4 : x ∈ S4 := by simp [S4, adjoinOpposite]
  have hmembers : ∀ i : Fin 4, (![u, v, w, x] i) ∈ S4 := by
    intro i
    fin_cases i <;> assumption
  have hquad : shiftTripleCount S4 B = B.card + 2 * (shiftCount B u + shiftCount B v +
      shiftCount B w + shiftCount B x) := by
    rw [shiftTripleCount_eq_sum_shiftCount, hsums]
    simp only [shiftCount_neg, shiftCount_zero]
    omega
  have hpairs : shiftTripleCount (adjoinOpposite S4 y) B =
      shiftTripleCount S4 B + 2 * shiftCount B y := by
    rw [shiftTripleCount_eq_sum_shiftCount, sum_adjoin_opposite hn4 hz4 hy,
      ← shiftTripleCount_eq_sum_shiftCount, shiftCount_neg]
    omega
  have hInside : ∀ a ∈ S4, shiftCount B y ≤ shiftCount B a := by
    have hy3 : y ∉ S3 := fun h => hy (h34 h)
    have hy2 : y ∉ S2 := fun h => hy3 (h23 h)
    have hy1 : y ∉ S1 := fun h => hy2 (h12 h)
    have hy0 : y ∉ S0 := fun h => hy1 (h01 h)
    intro a ha
    simp only [S4, S3, S2, S1, S0, adjoinOpposite, mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact xmax y hyA hy3
    · simpa only [shiftCount_neg] using xmax y hyA hy3
    · exact wmax y hyA hy2
    · simpa only [shiftCount_neg] using wmax y hyA hy2
    · exact vmax y hyA hy1
    · simpa only [shiftCount_neg] using vmax y hyA hy1
    · exact umax y hyA hy0
    · simpa only [shiftCount_neg] using umax y hyA hy0
    · simpa only [shiftCount_zero] using shiftCount_le_card B y
  refine ⟨u, v, w, x, y, S4, hS4, hS5, hmembers, hn4, hz4, hquad, hpairs, hInside, ymax, ?_⟩
  have hspan4 (P : Submodule F (Ambient n)) (huP : u ∈ P) (hvP : v ∈ P)
      (hwP : w ∈ P) (hxP : x ∈ P) : ∀ a ∈ S4, a ∈ P :=
    adjoin_subset_submodule P
      (adjoin_subset_submodule P
        (adjoin_subset_submodule P
          (adjoin_subset_submodule P (by simp [S0]) huP) hvP) hwP) hxP
  let P := Submodule.span F (Set.range ![u, v])
  have huP : u ∈ P := Submodule.subset_span ⟨0, rfl⟩
  have hvP : v ∈ P := Submodule.subset_span ⟨1, rfl⟩
  by_cases hwP : w ∈ P
  · by_cases hxP : x ∈ P
    · -- Four pairs fill the plane. The fifth direction extends its basis.
      have hyP : y ∉ P := by
        intro hyP
        have := plane_card_bound huv (adjoinOpposite S4 y)
          (adjoin_subset_submodule P (hspan4 P huP hvP hwP hxP) hyP)
        omega
      have hle := pair_span_le_triple_span u v y
      exact Or.inr (Or.inr ⟨u, v, y, independent_three huv hyP, adjoin_subset_submodule _
          (hspan4 _ (hle huP) (hle hvP) (hle hwP) (hle hxP))
          (Submodule.subset_span ⟨2, rfl⟩)⟩)
    · -- The fourth direction extends the first two.
      have hle := pair_span_le_triple_span u v x
      exact Or.inr (Or.inl ⟨u, v, x, independent_three huv hxP, hu4, hv4, hx4,
        hspan4 _ (hle huP) (hle hvP) (hle hwP) (Submodule.subset_span ⟨2, rfl⟩)⟩)
  · have huvw := independent_three huv hwP
    by_cases hxP : x ∈ Submodule.span F (Set.range ![u, v, w])
    · have hle := pair_span_le_triple_span u v w
      exact Or.inr (Or.inl ⟨u, v, w, huvw, hu4, hv4, hw4,
        hspan4 _ (hle huP) (hle hvP) (Submodule.subset_span ⟨2, rfl⟩) hxP⟩)
    · -- Four independent directions bound the average deficit of the selected pairs.
      have hLI : LinearIndependent F ![u, v, w, x] := by
        convert huvw.finSnoc hxP using 1
        funext i
        fin_cases i <;> rfl
      exact Or.inl hLI

/-- Greedy opposite pairs dominate any eleven shifts. Their span determines the deficit bound. -/
theorem eleven_orderedTriples_add_deficit_le {n : ℕ} (A B : Finset (Ambient n))
    (hA : A.card = 11) :
    shiftTripleCount A B + elevenDeficit (B.card : ZMod 27) ≤ 11 * B.card := by
  obtain ⟨u, v, w, x, y, S, hS, hT, hmembers, _, _, hquad, hpairs, hInside, hymax, hrank⟩ :=
    exists_five_greedy_pairs A B (by omega)
  have hcompare := shiftTripleCount_le_of_threshold A S B _ hymax hInside
  rw [hA, hS] at hcompare
  have hle : shiftTripleCount A B ≤ shiftTripleCount (adjoinOpposite S y) B := by
    omega
  refine (Nat.add_le_add_right hle _).trans ?_
  rcases hrank with hLI | ⟨a, b, c, habc, _, _, _, hspan⟩ | ⟨a, b, c, habc, hspan⟩
  · let d := fun a : Ambient n => B.card - shiftCount B a
    have hd (a : Ambient n) : shiftCount B a + d a = B.card :=
      Nat.add_sub_of_le (shiftCount_le_card B a)
    have hdu := hd u
    have hdv := hd v
    have hdw := hd w
    have hdx := hd x
    have hdy := hd y
    have hfour := four_direction_upper B u v w x hLI
    have hE : fourDirectionDeficit (B.card : ZMod 27) ≤ d u + d v + d w + d x := by omega
    have hu := hInside u (hmembers 0)
    have hv := hInside v (hmembers 1)
    have hw := hInside w (hmembers 2)
    have hx := hInside x (hmembers 3)
    have hAvg : d u + d v + d w + d x ≤ 4 * d y := by omega
    have hround := four_direction_rounding _ _ _ hE hAvg
    rw [hpairs, hquad]
    omega
  · by_cases hyspan : y ∈ Submodule.span F (Set.range ![a, b, c])
    · exact eleven_span_upper _ B hT a b c habc (adjoin_subset_submodule _ hspan hyspan)
    · exact eleven_transverse_upper S B hS a b c y habc hspan hyspan
  · exact eleven_span_upper _ B hT a b c habc hspan

def cubeElevenShifts : Finset Cube :=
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
