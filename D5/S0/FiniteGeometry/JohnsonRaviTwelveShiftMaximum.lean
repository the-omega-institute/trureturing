/- GID: D5/S0/FiniteGeometry/JohnsonRaviTwelveShiftMaximum
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviTwelveShiftMaximum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp ternary additive-triple maximum for twelve shifts at every residue. -/

import D5.S0.FiniteGeometry.JohnsonRaviElevenShiftMaximum

/-! # The ternary additive-triple maximum for twelve shifts

The upper bound uses five greedy opposite pairs and one further shift. The
occupancies of affine cube slices control a transverse shift. Full cube
fibers and one initial segment attain the bound.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum

open scoped BigOperators
open Finset Module

private def twelveDeficit (r : ZMod 27) : ℕ :=
  12 * r.val + 15 * omittedMin r.val - r.val ^ 2

private def exceptionalResidue (r : ZMod 27) : Prop :=
  r = 2 ∨ r = 3 ∨ r = 24 ∨ r = 25

private instance (r : ZMod 27) : Decidable (exceptionalResidue r) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

/-- The deficit supplied by nine horizontal shifts and three copies of the transverse score. -/
private def transverseDeficit (r : ZMod 27) : ℕ :=
  if r = 2 ∨ r = 25 then 19 else if r = 3 ∨ r = 24 then 24 else twelveDeficit r

private def horizontalDeficitNine (m : ℕ) : ℕ :=
  max (deficitNine (m : ZMod 9)) (independentTripleDeficit (m : ZMod 27))

private theorem twelve_deficit_of_not_exceptional {r : ZMod 27} (hr : ¬ exceptionalResidue r) :
    transverseDeficit r = twelveDeficit r := by
  unfold exceptionalResidue at hr
  simp only [not_or] at hr
  simp [transverseDeficit, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2]

private theorem score_twelve_eq_formula (t : ℕ) :
    12 * t - twelveDeficit (t : ZMod 27) =
      12 * (t - t % 27) + (t % 27) ^ 2 -
        15 * max (t % 27 - 9) (2 * (t % 27) - 27) := by
  have h := (by decide +kernel : ∀ r : ZMod 27,
    r.val ^ 2 + twelveDeficit r = 12 * r.val + 15 * omittedMin r.val) (t : ZMod 27)
  rw [ZMod.val_natCast, omittedMin] at h
  have := Nat.mod_le t 27
  omega

/-- A basis and its negatives give a second lower bound on the deficit of nine shifts. -/
private theorem cube_nine_with_basis_upper (D C : Finset Cube) (hD : D.card = 9)
    (hfirst : cubeFirst ∈ D) (hsecond : cubeSecond ∈ D) (hthird : cubeThird ∈ D)
    (hneg : ∀ a ∈ D, -a ∈ D) (hzero : 0 ∈ D) :
    shiftTripleCount D C + horizontalDeficitNine C.card ≤ 9 * C.card := by
  have hnine := nine_cube_upper D C hD
  let basisShifts : Finset Cube := {0, cubeFirst, -cubeFirst, cubeSecond, -cubeSecond,
    cubeThird, -cubeThird}
  have hsubset : basisShifts ⊆ D := by
    simp only [basisShifts, Finset.insert_subset_iff, Finset.singleton_subset_iff, hzero, hfirst,
      hsecond, hthird, hneg _ hfirst, hneg _ hsecond, hneg _ hthird, and_self]
  have hcard : basisShifts.card = 7 := by decide
  have hs : shiftTripleCount basisShifts C =
      C.card + 2 * (shiftCount C cubeFirst + shiftCount C cubeSecond + shiftCount C cubeThird) := by
    rw [shiftTripleCount_eq_sum_shiftCount]
    simp (disch := decide) only [basisShifts, Finset.sum_insert, Finset.sum_singleton,
      shiftCount_zero, shiftCount_neg]
    omega
  have hextra : (D \ basisShifts).card = 2 := by
    rw [Finset.card_sdiff_of_subset hsubset, hD, hcard]
  have hrest : (∑ a ∈ D \ basisShifts, shiftCount C a) ≤ 2 * C.card := by
    calc
      _ ≤ ∑ _ ∈ D \ basisShifts, C.card := Finset.sum_le_sum fun a _ => shiftCount_le_card C a
      _ = _ := by rw [Finset.sum_const_nat (fun _ _ => rfl), hextra]
  have hsum : (∑ a ∈ D \ basisShifts, shiftCount C a) + shiftTripleCount basisShifts C =
      shiftTripleCount D C := by
    simpa only [shiftTripleCount_eq_sum_shiftCount] using Finset.sum_sdiff (f := shiftCount C) hsubset
  rw [hs] at hsum
  have htriple := independent_triple_cube C
  unfold horizontalDeficitNine
  omega

private theorem twelve_cube_upper (S C : Finset Cube) (hS : S.card = 12) :
    shiftTripleCount S C + twelveDeficit (C.card : ZMod 27) ≤ 12 * C.card := by
  have hC := (C.card_le_univ.trans_eq card_cube).trans_lt (show 27 < 28 by decide)
  have hOcc := (by decide +kernel : ∀ m : Fin 28,
    m.val ^ 2 + twelveDeficit (m.val : ZMod 27) = 12 * m.val + 15 * omittedMin m.val)
      ⟨C.card, hC⟩
  have h := cube_omitted_upper S C
  rw [hS] at h
  norm_num only at h
  dsimp only at hOcc
  omega

/-- Lift a weighted sum of horizontal and transverse scores through the outer fibers. -/
theorem transverse_score_upper_of_fibers {n : ℕ} {W : Type*}
    [AddCommGroup W] [Module F W] [Fintype W]
    (e : Ambient n ≃ₗ[F] (Cube × F) × W) (S B : Finset (Ambient n))
    (y : Ambient n) (D : Finset Cube)
    (hmap : (cubeHorizontal D).map (liftProductShift e.toAddEquiv) = S)
    (hy : e y = ((0, 1), 0)) (s weight : ℕ)
    (deficit : ZMod 27 → ℕ) (hzero : deficit 0 = 0)
    (hsub : ∀ a b, deficit (a + b) ≤ deficit a + deficit b)
    (hlocal : ∀ i : W,
      let C := productFiber e.toAddEquiv B i
      shiftTripleCount (cubeHorizontal D) C + weight * shiftCount C (0, 1) +
        deficit (C.card : ZMod 27) ≤ (s + weight) * C.card) :
    shiftTripleCount S B + weight * shiftCount B y +
      deficit (B.card : ZMod 27) ≤ (s + weight) * B.card := by
  let f := e.toAddEquiv
  rw [← hmap, shiftTripleCount_liftProductShift, shiftCount_eq_sum_productFibers f B y _ hy,
    card_eq_sum_productFibers f B, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hsum : deficit (↑(∑ c : W, (productFiber f B c).card) : ZMod 27) ≤
      ∑ c : W, deficit ((productFiber f B c).card : ZMod 27) := by
    rw [Nat.cast_sum]
    exact Finset.le_sum_of_subadditive _ hzero.le hsub univ _
  refine (Nat.add_le_add_left hsum _).trans ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun c _ => hlocal c

/-- Lift a bound that holds for every local set. -/
theorem transverse_score_upper {n : ℕ} {W : Type*}
    [AddCommGroup W] [Module F W] [Fintype W]
    (e : Ambient n ≃ₗ[F] (Cube × F) × W) (S B : Finset (Ambient n))
    (y : Ambient n) (D : Finset Cube)
    (hmap : (cubeHorizontal D).map (liftProductShift e.toAddEquiv) = S)
    (hy : e y = ((0, 1), 0)) (s weight : ℕ)
    (deficit : ZMod 27 → ℕ) (hzero : deficit 0 = 0)
    (hsub : ∀ a b, deficit (a + b) ≤ deficit a + deficit b)
    (hlocal : ∀ C : Finset (Cube × F),
      shiftTripleCount (cubeHorizontal D) C + weight * shiftCount C (0, 1) +
        deficit (C.card : ZMod 27) ≤ (s + weight) * C.card) :
    shiftTripleCount S B + weight * shiftCount B y +
      deficit (B.card : ZMod 27) ≤ (s + weight) * B.card :=
  transverse_score_upper_of_fibers e S B y D hmap hy s weight deficit hzero hsub
    (fun _ => hlocal _)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem nine_transverse_upper {n : ℕ} (S B : Finset (Ambient n)) (hS : S.card = 9)
    (u v w y : Ambient n) (huvw : LinearIndependent F ![u, v, w])
    (hspan : ∀ a ∈ S, a ∈ Submodule.span F (Set.range ![u, v, w]))
    (hy : y ∉ Submodule.span F (Set.range ![u, v, w]))
    (huS : u ∈ S) (hvS : v ∈ S) (hwS : w ∈ S)
    (hneg : ∀ a ∈ S, -a ∈ S) (hzero : 0 ∈ S) :
    shiftTripleCount S B + 3 * shiftCount B y +
      transverseDeficit (B.card : ZMod 27) ≤ 12 * B.card := by
  classical
  obtain ⟨W, e, D, hmap, hu, hv, hw, hy'⟩ :=
    exists_transverse_cube_coordinates S u v w y huvw hspan hy
  let : Fintype W := Fintype.ofFinite W
  have hcard : D.card = 9 := by
    simpa only [cubeHorizontal, Finset.card_map, hS] using congrArg Finset.card hmap
  have hmem (p : Cube) : p ∈ D ↔ e.symm ((p, 0), 0) ∈ S := by
    rw [← hmap, cubeHorizontal, Finset.map_map]
    exact (Finset.mem_map' _).symm
  have hfirst : cubeFirst ∈ D := (hmem cubeFirst).2 (by simpa only [← hu, e.symm_apply_apply])
  have hsecond : cubeSecond ∈ D := (hmem cubeSecond).2 (by simpa only [← hv, e.symm_apply_apply])
  have hthird : cubeThird ∈ D := (hmem cubeThird).2 (by simpa only [← hw, e.symm_apply_apply])
  have hnegD (p : Cube) (hp : p ∈ D) : -p ∈ D := by
    apply (hmem (-p)).2
    simpa only [← map_neg, Prod.neg_mk, neg_zero] using hneg _ ((hmem p).1 hp)
  have hzeroD : 0 ∈ D := (hmem 0).2 (by simpa only [← Prod.zero_eq_mk, map_zero])
  have hsub : ∀ a b : ZMod 27,
      transverseDeficit (a + b) ≤ transverseDeficit a + transverseDeficit b := by
    decide +kernel
  have hoccupancy (a b c : Fin 28) :
      transverseDeficit ((a.val + b.val + c.val : ℕ) : ZMod 27) ≤
        horizontalDeficitNine a.val + horizontalDeficitNine b.val + horizontalDeficitNine c.val +
          3 * spread a.val b.val c.val := by
    fin_cases a <;> (revert b c; decide +kernel)
  exact transverse_score_upper e S B y D hmap hy' 9 3 transverseDeficit (by decide)
    hsub fun C => transverse_fiber_upper D C 9 3 _ _
      (fun T => cube_nine_with_basis_upper D T hcard hfirst hsecond hthird hnegD hzeroD)
      hoccupancy

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem eleven_transverse_upper_twelve {n : ℕ} (S B : Finset (Ambient n))
    (hS : S.card = 11) (u v w y : Ambient n) (huvw : LinearIndependent F ![u, v, w])
    (hspan : ∀ a ∈ S, a ∈ Submodule.span F (Set.range ![u, v, w]))
    (hy : y ∉ Submodule.span F (Set.range ![u, v, w]))
    (hsub : ∀ a b, twelveDeficit (a + b) ≤ twelveDeficit a + twelveDeficit b) :
    shiftTripleCount S B + shiftCount B y +
      twelveDeficit (B.card : ZMod 27) ≤ 12 * B.card := by
  classical
  obtain ⟨W, e, D, hmap, _, _, _, hy'⟩ :=
    exists_transverse_cube_coordinates S u v w y huvw hspan hy
  let : Fintype W := Fintype.ofFinite W
  have hcard : D.card = 11 := by
    simpa only [cubeHorizontal, Finset.card_map, hS] using congrArg Finset.card hmap
  have hoccupancy (a b c : Fin 28) :
      twelveDeficit ((a.val + b.val + c.val : ℕ) : ZMod 27) ≤
        elevenDeficit (a.val : ZMod 27) + elevenDeficit (b.val : ZMod 27) +
          elevenDeficit (c.val : ZMod 27) + spread a.val b.val c.val := by
    fin_cases a <;> (revert b c; decide +kernel)
  simpa only [one_mul] using transverse_score_upper e S B y D hmap hy' 11 1
    twelveDeficit (by decide) hsub (fun C => transverse_fiber_upper D C 11 1
      (fun m => elevenDeficit (m : ZMod 27)) twelveDeficit
      (fun T => eleven_cube_upper D T hcard) (by simpa only [one_mul] using hoccupancy))

private theorem twelve_upper {n : ℕ} (A B : Finset (Ambient n)) (hA : A.card = 12) :
    shiftTripleCount A B + twelveDeficit (B.card : ZMod 27) ≤ 12 * B.card := by
  classical
  obtain ⟨u, v, w, x, y, S, hS, hT, hmembers, hnegS, hzeroS, hquad, hpairs,
    hInside, hymax, hrank⟩ := exists_five_greedy_pairs A B (by omega)
  let T := adjoinOpposite S y
  have hST : S ⊆ T := subset_adjoin S y
  have hTcard : T.card = 11 := hT
  obtain ⟨z, hzA, hzT, hzmax⟩ := choose_shift A B T (by rw [hTcard, hA]; decide)
  have hzy : shiftCount B z ≤ shiftCount B y := hymax z hzA fun h => hzT (hST h)
  have hInsideT (a : Ambient n) (ha : a ∈ T) : shiftCount B z ≤ shiftCount B a := by
    simp only [T, adjoinOpposite, Finset.mem_insert] at ha
    rcases ha with rfl | rfl | ha
    · exact hzy
    · simpa only [shiftCount_neg] using hzy
    · exact hzy.trans (hInside a ha)
  have hcompare := shiftTripleCount_le_of_threshold A T B _ hzmax hInsideT
  rw [hA, hTcard] at hcompare
  have hle : shiftTripleCount A B ≤ shiftTripleCount T B + shiftCount B z := by omega
  refine (Nat.add_le_add_right hle _).trans ?_
  let r : ZMod 27 := B.card
  let d := fun a : Ambient n => B.card - shiftCount B a
  have hd (a : Ambient n) : shiftCount B a + d a = B.card :=
    Nat.add_sub_of_le (shiftCount_le_card B a)
  have hdz := hd z
  change shiftTripleCount T B + shiftCount B z + twelveDeficit r ≤ _
  have hchosen : shiftTripleCount T B = B.card + 2 * (shiftCount B u + shiftCount B v +
      shiftCount B w + shiftCount B x + shiftCount B y) := by
    rw [show T = adjoinOpposite S y from rfl, hpairs, hquad]
    omega
  by_cases hr : exceptionalResidue r
  · have heleven := eleven_orderedTriples_add_deficit_le T B hT
    change shiftTripleCount T B + elevenDeficit r ≤ _ at heleven
    have hzu : shiftCount B z ≤ shiftCount B u := hInsideT _ (hST (hmembers 0))
    have hzv : shiftCount B z ≤ shiftCount B v := hInsideT _ (hST (hmembers 1))
    have hzw : shiftCount B z ≤ shiftCount B w := hInsideT _ (hST (hmembers 2))
    have hzx : shiftCount B z ≤ shiftCount B x := hInsideT _ (hST (hmembers 3))
    have hround := (by decide +kernel : ∀ s : ZMod 27, exceptionalResidue s →
      twelveDeficit s ≤ elevenDeficit s + (elevenDeficit s + 9) / 10) r hr
    omega
  have hsub : ∀ a b : ZMod 27,
      twelveDeficit (a + b) ≤ twelveDeficit a + twelveDeficit b := by
    decide +kernel
  have cube_case (a b c : Ambient n) (habc : LinearIndependent F ![a, b, c])
      (hspan : ∀ p ∈ T, p ∈ Submodule.span F (Set.range ![a, b, c])) :
      shiftTripleCount T B + shiftCount B z + twelveDeficit r ≤ 12 * B.card := by
    by_cases hzspan : z ∈ Submodule.span F (Set.range ![a, b, c])
    · let U := insert z T
      have hU : U.card = 12 := by
        change (insert z T).card = 12
        rw [Finset.card_insert_of_notMem hzT, hTcard]
      have hspanU : ∀ p ∈ U, p ∈ Submodule.span F (Set.range ![a, b, c]) := by
        intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hp
        · exact hzspan
        · exact hspan _ hp
      have h := cube_span_upper U B hU a b c habc hspanU twelveDeficit (by decide)
        hsub twelve_cube_upper
      unfold U at h
      rw [shiftTripleCount_eq_sum_shiftCount, Finset.sum_insert hzT,
        ← shiftTripleCount_eq_sum_shiftCount, Nat.add_comm (shiftCount B z)] at h
      exact h
    · exact eleven_transverse_upper_twelve T B hT a b c z habc hspan hzspan hsub
  rcases hrank with hLI | ⟨a, b, c, habc, haS, hbS, hcS, hspan⟩ | ⟨a, b, c, habc, hspan⟩
  · have hdu := hd u
    have hdv := hd v
    have hdw := hd w
    have hdx := hd x
    have hdy := hd y
    have hu := hInside u (hmembers 0)
    have hv := hInside v (hmembers 1)
    have hw := hInside w (hmembers 2)
    have hx := hInside x (hmembers 3)
    have hfour := four_direction_upper B u v w x hLI
    change _ + fourDirectionDeficit r ≤ _ at hfour
    have hE : fourDirectionDeficit r ≤ d u + d v + d w + d x := by omega
    have hAvg : d u + d v + d w + d x ≤ 4 * d y := by omega
    have hround := (by decide +kernel : ∀ s : ZMod 27, twelveDeficit s ≤
      2 * fourDirectionDeficit s + 3 * ((fourDirectionDeficit s + 3) / 4)) r
    omega
  · by_cases hyspan : y ∈ Submodule.span F (Set.range ![a, b, c])
    · exact cube_case a b c habc (adjoin_subset_submodule _ hspan hyspan)
    · have h := nine_transverse_upper S B hS a b c y habc hspan hyspan haS hbS hcS hnegS hzeroS
      change _ + transverseDeficit r ≤ _ at h
      rw [twelve_deficit_of_not_exceptional hr] at h
      change shiftTripleCount T B = _ at hpairs
      omega
  · exact cube_case a b c habc hspan

private def cubeTwelveShifts : Finset Cube :=
  insert (cubeFirst + cubeThird) cubeElevenShifts

/-- Exact ordered additive-triple maximum for twelve shifts at every residue modulo twenty-seven. -/
theorem result_twelve {n t : ℕ} (hn : 4 ≤ n) (ht : t < 3 ^ n) :
    IsGreatest
      {k : ℕ | ∃ A B : Finset (Fin n → ZMod 3), A.card = 12 ∧ B.card = t ∧
        ((A ×ˢ B ×ˢ B).filter fun p => p.1 + p.2.1 = p.2.2).card = k}
      (12 * (t - t % 27) + (t % 27) ^ 2 -
        15 * max (t % 27 - 9) (2 * (t % 27) - 27)) := by
  rw [← score_twelve_eq_formula]
  constructor
  · have hR := (by decide +kernel : ∀ r : ZMod 27,
      (cubeInitialSegment r.val).card = r.val ∧
        shiftTripleCount cubeTwelveShifts (cubeInitialSegment r.val) + twelveDeficit r =
          12 * r.val) (t : ZMod 27)
    rw [ZMod.val_natCast] at hR
    obtain ⟨A, B, hA, hB, hscore⟩ :=
      exists_lifted_cube_attainment (by omega) ht cubeTwelveShifts _ hR.1
    have hcard : cubeTwelveShifts.card = 12 := by decide
    rw [hcard] at hA hscore
    refine ⟨A, B, hA, hB, ?_⟩
    change shiftTripleCount A B = _
    omega
  · rintro k ⟨A, B, hA, hB, rfl⟩
    change shiftTripleCount A B ≤ _
    have h := twelve_upper A B hA
    rw [hB] at h
    exact Nat.le_sub_of_add_le h

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum
