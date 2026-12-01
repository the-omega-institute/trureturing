/- GID: D5/S0/FiniteGeometry/JohnsonRaviSixShiftMaximum
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviSixShiftMaximum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp ternary additive-triple maximum for six shifts. -/

import D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum

/-! # The mixed ternary additive-triple maximum for six shifts

The plane bound counts omitted shifts. A third independent direction requires
a cube bound, which uses the five-shift plane estimate on each slice. Full plane
cosets and a partial coset with consecutive occupied rows attain the bound.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum

open scoped BigOperators
open Finset Module

/-- The sharp six-shift deficit, indexed by occupancy modulo nine. -/
private def deficitSix (r : ZMod 9) : ℕ :=
  (![0, 5, 8, 9, 11, 11, 9, 8, 5] : Fin 9 → ℕ) ⟨r.val, ZMod.val_lt r⟩
private theorem deficitSix_zero : deficitSix 0 = 0 := by decide
private theorem deficitSix_subadditive (a b : ZMod 9) :
    deficitSix (a + b) ≤ deficitSix a + deficitSix b :=
  (by decide +kernel : ∀ x y : ZMod 9, deficitSix (x + y) ≤ deficitSix x + deficitSix y) a b
private theorem residue_six_identity (r : ZMod 9) :
    6 * r.val + 3 * max (r.val - 3) (2 * r.val - 9) = r.val ^ 2 + deficitSix r :=
  (by decide +kernel : ∀ x : ZMod 9,
    6 * x.val + 3 * max (x.val - 3) (2 * x.val - 9) = x.val ^ 2 + deficitSix x) r

private theorem deficitSix_sum_le {ι : Type*}
    (I : Finset ι) (m : ι → ℕ) :
    deficitSix (↑(∑ i ∈ I, m i) : ZMod 9) ≤ ∑ i ∈ I, deficitSix (m i : ZMod 9) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [deficitSix_zero]
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Nat.cast_add]
    exact (deficitSix_subadditive _ _).trans (Nat.add_le_add_left ih _)

private theorem score_six_eq_formula (t : ℕ) :
    6 * t - deficitSix (t : ZMod 9) =
      6 * (t - t % 9) + (t % 9) ^ 2 - 3 * max 0 (max (t % 9 - 3) (2 * (t % 9) - 9)) := by
  have h := residue_six_identity (t : ZMod 9)
  rw [ZMod.val_natCast] at h
  have ht : 6 * t = 6 * (t - t % 9) + 6 * (t % 9) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.mod_le t 9)]
  rw [zero_max]
  omega

/-- An ordered pair in `C` determines a unique shift by subtraction. -/
private theorem shiftTripleCount_univ {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    (C : Finset G) : shiftTripleCount univ C = C.card ^ 2 := by
  rw [shiftTripleCount, pow_two, ← Finset.card_product]
  refine Finset.card_nbij' Prod.snd (fun p => (p.2 - p.1, p)) ?_ ?_ ?_ ?_
  · intro p hp
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      true_and, sub_add_cancel] at hp ⊢
    exact ⟨hp, trivial⟩
  · intro p hp
    obtain ⟨_, he⟩ := Finset.mem_filter.mp hp
    exact Prod.ext (eq_sub_of_add_eq he).symm rfl
  · intro p _
    rfl

/-- Extend a nonzero direction to a coordinate system with that direction first. -/
private def fromFirstAxis (a p : Plane) : Plane :=
  if a.1 = 0 then (p.2, a.2 * p.1) else (a.1 * p.1, a.2 * p.1 + p.2)

private noncomputable def directionCoordinates (a : Plane) (ha : a ≠ 0) : Plane ≃+ Plane where
  toEquiv := Equiv.ofBijective (fromFirstAxis a) (Finite.injective_iff_bijective.mp (by
    have h : ∀ a : Plane, a ≠ 0 → ∀ p q : Plane,
        fromFirstAxis a p = fromFirstAxis a q → p = q := by decide
    exact h a ha))
  map_add' := by
    intro p q
    by_cases hx : a.1 = 0
    · simp [fromFirstAxis, hx, mul_add]
    · simp [fromFirstAxis, hx, mul_add, add_add_add_comm]

private theorem directionCoordinates_firstShift (a : Plane) (ha : a ≠ 0) :
    directionCoordinates a ha (axisShift false) = a := by
  change fromFirstAxis a (1, 0) = a
  by_cases h : a.1 = 0
  · exact Prod.ext (by simp [fromFirstAxis, h]) (by simp [fromFirstAxis, h])
  · exact Prod.ext (by simp [fromFirstAxis, h]) (by simp [fromFirstAxis, h])

private theorem shiftCount_map {G H : Type*} [Add G] [Add H] [DecidableEq G] [DecidableEq H]
    (e : G ≃+ H) (C : Finset G) (a : G) :
    shiftCount (C.map e.toEquiv.toEmbedding) (e a) = shiftCount C a := by
  rw [shiftCount, Finset.filter_map, Finset.card_map, shiftCount]
  congr 1
  ext b
  simp

private theorem shiftCount_eq_sum_directionLines (C : Finset Plane) (a : Plane) (ha : a ≠ 0) :
    let D := C.map (directionCoordinates a ha).symm.toEquiv.toEmbedding
    shiftCount C a = ∑ y : ZMod 3, (line D false y).card.choose 2 := by
  dsimp only
  have h := shiftCount_map (directionCoordinates a ha).symm C a
  have haxis : (directionCoordinates a ha).symm a = axisShift false := by
    exact (congrArg (directionCoordinates a ha).symm
      (directionCoordinates_firstShift a ha)).symm.trans (AddEquiv.symm_apply_apply _ _)
  rw [haxis, axis_shiftCount] at h
  exact h.symm

/-- The least possible score of a nonzero shift at occupancy `m`. -/
def sixShiftOmittedMin (m : ℕ) : ℕ := max (m - 3) (2 * m - 9)

private theorem sixShiftOmittedMin_le (C : Finset Plane) (a : Plane) (ha : a ≠ 0) :
    sixShiftOmittedMin C.card ≤ shiftCount C a := by
  let D := C.map (directionCoordinates a ha).symm.toEquiv.toEmbedding
  have hcard : D.card = C.card := Finset.card_map _
  have hoccupancy := card_eq_sum_lines D false
  rw [ternary_sum, hcard] at hoccupancy
  have hscore := shiftCount_eq_sum_directionLines C a ha
  change shiftCount C a = ∑ y : ZMod 3, (line D false y).card.choose 2 at hscore
  rw [ternary_sum] at hscore
  have hline (y : ZMod 3) :
      let k := (line D false y).card
      (k : ℤ) - 1 ≤ (k.choose 2 : ℤ) ∧ 2 * (k : ℤ) - 3 ≤ (k.choose 2 : ℤ) := by
    dsimp only
    have hk := line_card_le D false y
    interval_cases (line D false y).card <;> decide
  have h0 := hline 0
  have h1 := hline 1
  have h2 := hline 2
  dsimp only at h0 h1 h2
  apply max_le
  · omega
  · omega

theorem shiftTripleCount_add_omitted (A C : Finset Plane) :
    shiftTripleCount A C + (∑ a ∈ univ \ A, shiftCount C a) = C.card ^ 2 := by
  rw [shiftTripleCount_eq_sum_shiftCount, add_comm, Finset.sum_sdiff (subset_univ _),
    ← shiftTripleCount_eq_sum_shiftCount, shiftTripleCount_univ]

theorem shiftTripleCount_plane_add_omittedMin_le (A C : Finset Plane) (hzero : 0 ∈ A) :
    shiftTripleCount A C + (9 - A.card) * sixShiftOmittedMin C.card ≤ C.card ^ 2 := by
  have hcard : (univ \ A).card = 9 - A.card := by
    rw [Finset.card_sdiff_of_subset (subset_univ _), ← Fintype.card, card_plane]
  have hsum : (∑ _a ∈ univ \ A, sixShiftOmittedMin C.card) ≤
      ∑ a ∈ univ \ A, shiftCount C a := by
    apply Finset.sum_le_sum
    intro a ha
    exact sixShiftOmittedMin_le C a (fun h => (Finset.mem_sdiff.mp ha).2 (h.symm ▸ hzero))
  rw [Finset.sum_const, hcard, nsmul_eq_mul] at hsum
  exact (Nat.add_le_add_left hsum _).trans_eq (shiftTripleCount_add_omitted A C)

private theorem sixShift_plane_upper (A C : Finset Plane) (hA : A.card = 6) (hzero : 0 ∈ A) :
    shiftTripleCount A C + 3 * sixShiftOmittedMin C.card ≤ C.card ^ 2 := by
  simpa [hA] using shiftTripleCount_plane_add_omittedMin_le A C hzero

/-- Fill the first `q` horizontal rows and put `L` in the next row. -/
def rowStack (q : ℕ) (L : Finset (ZMod 3)) : Finset Plane :=
  univ.filter fun p => p.2.val < q ∨ p.2.val = q ∧ p.1 ∈ L

private theorem rowStack_line (q : ℕ) (L : Finset (ZMod 3)) (y : ZMod 3) :
    line (rowStack q L) false y = if y.val < q then univ else if y.val = q then L else ∅ := by
  ext x
  by_cases hlt : y.val < q <;> by_cases heq : y.val = q <;>
    simp [mem_line, rowStack, axisPoint, hlt, heq]

theorem card_rowStack (q : ℕ) (L : Finset (ZMod 3)) (hq : q ≤ 2) :
    (rowStack q L).card = 3 * q + L.card := by
  rw [card_eq_sum_lines _ false, ternary_sum]
  simp only [rowStack_line, show (0 : ZMod 3).val = 0 by decide,
    show (1 : ZMod 3).val = 1 by decide, show (2 : ZMod 3).val = 2 by decide]
  interval_cases q <;> simp [ZMod.card]

private theorem shiftCount_advanceRow (C : Finset Plane) (a : ZMod 3) :
    shiftCount C (a, 1) =
      ∑ y : ZMod 3, ((line C false y).filter fun x => a + x ∈ line C false (1 + y)).card := by
  rw [shiftCount, card_eq_sum_lines _ false]
  apply Finset.sum_congr rfl
  intro y _
  congr 1
  ext x
  simp [mem_line, axisPoint]

private theorem card_translate_into (a : ZMod 3) (L : Finset (ZMod 3)) :
    ((univ : Finset (ZMod 3)).filter fun x => a + x ∈ L).card = L.card := by
  refine Finset.card_nbij' (fun x => a + x) (fun x => -a + x) ?_ ?_ ?_ ?_
  · intro x hx
    simpa using hx
  · intro x hx
    simpa using hx
  · intro x _
    simp
  · intro x _
    simp

/-- A row-advancing shift uses each unordered row pair once. A full/full pair
contributes three and a full/partial pair contributes `L.card`. -/
private theorem shiftCount_rowStack_advance (q : ℕ) (L : Finset (ZMod 3))
    (hq : q ≤ 2) (a : ZMod 3) :
    shiftCount (rowStack q L) (a, 1) = 3 * q.choose 2 + q * L.card := by
  rw [shiftCount_advanceRow, ternary_sum]
  simp only [show (1 : ZMod 3) + 0 = 1 by decide, show (1 : ZMod 3) + 1 = 2 by decide,
    show (1 : ZMod 3) + 2 = 0 by decide, rowStack_line,
    show (0 : ZMod 3).val = 0 by decide, show (1 : ZMod 3).val = 1 by decide,
    show (2 : ZMod 3).val = 2 by decide]
  interval_cases q <;> simp [card_translate_into, ZMod.card, two_mul, Nat.add_assoc]

private def sixShifts : Finset Plane := univ.filter fun a => a.2 ≠ 1

private theorem card_sixShifts : sixShifts.card = 6 := by decide

private theorem sixShifts_omitted (a : Plane) : a ∈ univ \ sixShifts ↔ a.2 = 1 := by
  simp [sixShifts]

theorem shiftCount_rowStack_eq_omittedMin (q : ℕ) (L : Finset (ZMod 3))
    (hq : q ≤ 2) (a : ZMod 3) :
    shiftCount (rowStack q L) (a, 1) = sixShiftOmittedMin (3 * q + L.card) := by
  have hL : L.card ≤ 3 := by simpa [ZMod.card] using L.card_le_univ
  have hmin : 3 * q.choose 2 + q * L.card = sixShiftOmittedMin (3 * q + L.card) := by
    have h (ell : ℕ) (hell : ell ≤ 3) :
        3 * q.choose 2 + q * ell = sixShiftOmittedMin (3 * q + ell) := by
      interval_cases q <;> interval_cases ell <;> decide
    exact h L.card hL
  exact (shiftCount_rowStack_advance q L hq a).trans hmin

private theorem sixShift_rowStack_attains (q : ℕ) (L : Finset (ZMod 3)) (hq : q ≤ 2) :
    shiftTripleCount sixShifts (rowStack q L) + 3 * sixShiftOmittedMin (3 * q + L.card) =
      (3 * q + L.card) ^ 2 := by
  have hcard : (univ \ sixShifts).card = 3 := by
    rw [Finset.card_sdiff_of_subset (subset_univ _), card_sixShifts, ← Fintype.card, card_plane]
  have hsum :
      (∑ a ∈ univ \ sixShifts, shiftCount (rowStack q L) a) =
        3 * sixShiftOmittedMin (3 * q + L.card) := by
    calc
      _ = ∑ _a ∈ univ \ sixShifts, sixShiftOmittedMin (3 * q + L.card) := by
        apply Finset.sum_congr rfl
        rintro ⟨a, y⟩ ha
        have hy : y = 1 := (sixShifts_omitted _).mp ha
        subst y
        exact shiftCount_rowStack_eq_omittedMin q L hq a
      _ = _ := by rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_id]
  have h := shiftTripleCount_add_omitted sixShifts (rowStack q L)
  rwa [hsum, card_rowStack q L hq] at h

-- For full occupancy the same identity uses residue zero.
private theorem six_occupancy_identity (m : Fin 10) :
    6 * m.val + 3 * sixShiftOmittedMin m.val = m.val ^ 2 + deficitSix (m.val : ZMod 9) :=
  (by decide +kernel : ∀ k : Fin 10,
    6 * k.val + 3 * sixShiftOmittedMin k.val = k.val ^ 2 + deficitSix (k.val : ZMod 9)) m

private theorem planeScoreSix_upper (C : Finset Plane) (w : Plane)
    (hw : w ∉ ({0, firstShift, -firstShift, secondShift, -secondShift} : Finset Plane)) :
    planeScore 5 C + shiftCount C w + deficitSix (C.card : ZMod 9) ≤ 6 * C.card := by
  have hw' : w ∉ planeShifts 5 := by simpa [planeShifts] using hw
  let A := insert w (planeShifts 5)
  have hA : A.card = 6 := by
    rw [Finset.card_insert_of_notMem hw', card_planeShifts (Or.inr rfl)]
  have hz : 0 ∈ A := by
    apply Finset.mem_insert_of_mem
    decide
  have hupper := sixShift_plane_upper A C hA hz
  have hsum : shiftTripleCount A C = planeScore 5 C + shiftCount C w := by
    rw [shiftTripleCount_eq_sum_shiftCount, Finset.sum_insert hw',
      ← shiftTripleCount_eq_sum_shiftCount, shiftTripleCount_planeShifts (Or.inr rfl), add_comm]
  rw [hsum] at hupper
  have hm : C.card < 10 := (C.card_le_univ.trans_eq card_plane).trans_lt (by decide)
  have hid := six_occupancy_identity ⟨C.card, hm⟩
  change 6 * C.card + 3 * sixShiftOmittedMin C.card =
    C.card ^ 2 + deficitSix (C.card : ZMod 9) at hid
  omega

/-- Choose the best shift in each of three successive pairs of opposite shifts. -/
theorem select_three_directions {n : ℕ} (A B : Finset (Ambient n)) (hA : 5 < A.card) :
    ∃ u v w : Ambient n,
      LinearIndependent F ![u, v] ∧
      w ∉ ({0, u, -u, v, -v} : Finset (Ambient n)) ∧
      (∑ a ∈ A, shiftCount B a) ≤
        B.card + 2 * shiftCount B u + 2 * shiftCount B v + (A.card - 5) * shiftCount B w := by
  classical
  let score := shiftCount B
  have hnonzero : (A.erase 0).Nonempty := by
    rw [Finset.erase_eq]
    apply Finset.sdiff_nonempty_of_card_lt_card
    simp
    omega
  obtain ⟨u, hu, hu_max, v, hv, hv_max⟩ := select_two_directions A B hnonzero (by omega)
  obtain ⟨hu0, _⟩ := Finset.mem_erase.mp hu
  let E : Finset (Ambient n) := {0, u, -u}
  obtain ⟨hvA, hvE⟩ := Finset.mem_sdiff.mp hv
  have hv0 : v ≠ 0 := fun h => hvE (by simp [h])
  have hvu : v ≠ u := fun h => hvE (by simp [h])
  have hvneg : v ≠ -u := fun h => hvE (by simp [h])
  let D : Finset (Ambient n) := {0, u, -u, v, -v}
  have hD : D.card ≤ 5 := by
    unfold D
    apply (Finset.card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (Finset.card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply Finset.card_le_three
  have hrestD : (A \ D).Nonempty :=
    Finset.sdiff_nonempty_of_card_lt_card (hD.trans_lt (by omega))
  obtain ⟨w, hw, hw_max⟩ := (A \ D).exists_max_image score hrestD
  obtain ⟨hwA, hwD⟩ := Finset.mem_sdiff.mp hw
  have hw0 : w ≠ 0 := fun h => hwD (by simp [D, h])
  have hwE : w ∉ E := by
    intro h
    apply hwD
    simp only [E, D, Finset.mem_insert, Finset.mem_singleton] at h ⊢
    exact h.elim Or.inl (fun h => h.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inl))
  have hw_le_u : score w ≤ score u := hu_max w (Finset.mem_erase.mpr ⟨hw0, hwA⟩)
  have hw_le_v : score w ≤ score v := hv_max w (Finset.mem_sdiff.mpr ⟨hwA, hwE⟩)
  have hw_le_zero : score w ≤ B.card := by simpa using shiftCount_le_zero B w
  have hu_v : u ≠ v := Ne.symm hvu
  have hu_neg_v : u ≠ -v := by
    intro h
    exact hvneg (by simpa using (congrArg Neg.neg h).symm)
  have hnu_v : -u ≠ v := Ne.symm hvneg
  have hnu_nv : -u ≠ -v := by simpa using hu_v
  have h0 : (0 : Ambient n) ∉ ({u, -u, v, -v} : Finset (Ambient n)) := by
    simp [hu0, hv0, Ne.symm hu0, Ne.symm hv0]
  have h1 : u ∉ ({-u, v, -v} : Finset (Ambient n)) := by
    simp [nonzero_ne_neg hu0, hu_v, hu_neg_v]
  have h2 : -u ∉ ({v, -v} : Finset (Ambient n)) := by simp [hnu_v, hnu_nv]
  have h3 : v ∉ ({-v} : Finset (Ambient n)) := by simp [nonzero_ne_neg hv0]
  refine ⟨u, v, w, linearIndependent_of_ne_zero_of_ne_of_ne_neg hu0 hv0 hvu hvneg, hwD, ?_⟩
  have hbound := sum_scores_le_of_threshold A D score (score w) fun a ha haD =>
    hw_max a (Finset.mem_sdiff.mpr ⟨ha, haD⟩)
  unfold D at hbound
  rw [Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_insert h2,
    Finset.sum_insert h3, Finset.sum_singleton] at hbound
  dsimp [score] at hbound
  rw [shiftCount_zero, shiftCount_neg, shiftCount_neg] at hbound
  dsimp only [score] at hw_le_u hw_le_v hw_le_zero
  have hcard : A.card = (A.card - 5) + 5 := by omega
  rw [hcard, Nat.add_mul] at hbound
  omega

private theorem select_pair_pair_shift {n : ℕ} (A B : Finset (Ambient n)) (hA : A.card = 6) :
    ∃ u v w : Ambient n,
      LinearIndependent F ![u, v] ∧
      w ∉ ({0, u, -u, v, -v} : Finset (Ambient n)) ∧
      (∑ a ∈ A, shiftCount B a) ≤
        B.card + 2 * shiftCount B u + 2 * shiftCount B v + shiftCount B w := by
  simpa [hA] using select_three_directions A B (by omega)

abbrev Cube := Plane × F
def cubeFirst : Cube := (firstShift, 0)
def cubeSecond : Cube := (secondShift, 0)
def cubeThird : Cube := (0, 1)

private def cubeScore (C : Finset Cube) : ℕ :=
  C.card + 2 * shiftCount C cubeFirst + 2 * shiftCount C cubeSecond + shiftCount C cubeThird

noncomputable def cubeSlice (C : Finset Cube) (z : F) : Finset Plane :=
  planeFiber (AddEquiv.refl Cube) C z

/-- The third shift cycles the three horizontal slices. -/
private theorem axis_three_eq_sum_slices (C : Finset Cube) :
    shiftCount C cubeThird = ∑ z : F, ((cubeSlice C z) ∩ (cubeSlice C (1 + z))).card := by
  unfold shiftCount
  rw [card_eq_sum_fibers (AddEquiv.refl Cube)]
  apply Finset.sum_congr rfl
  intro z _
  congr 1
  ext p
  simp only [cubeSlice, mem_planeFiber, AddEquiv.refl_symm, AddEquiv.refl_apply, Finset.mem_inter]
  rw [Finset.mem_filter]
  change ((p, z) ∈ C ∧ (0 + p, 1 + z) ∈ C) ↔ _
  rw [zero_add]

/-- Numeric slack from the three five-shift deficits and the cross-slice bound. -/
private theorem cube_occupancy_bound (a b c : Fin 10) :
    (min a.val b.val + min b.val c.val + min c.val a.val) +
      deficitSix ((a.val + b.val + c.val : ℕ) : ZMod 9) ≤
        (a.val + b.val + c.val) + deficit 5 (a.val : ZMod 9) +
          deficit 5 (b.val : ZMod 9) + deficit 5 (c.val : ZMod 9) :=
  (by decide +kernel : ∀ a b c : Fin 10,
    (min a.val b.val + min b.val c.val + min c.val a.val) +
      deficitSix ((a.val + b.val + c.val : ℕ) : ZMod 9) ≤
        (a.val + b.val + c.val) + deficit 5 (a.val : ZMod 9) +
          deficit 5 (b.val : ZMod 9) + deficit 5 (c.val : ZMod 9)) a b c

theorem cube_card_eq_slices (C : Finset Cube) :
    C.card = (cubeSlice C 0).card + (cubeSlice C 1).card + (cubeSlice C 2).card := by
  rw [card_eq_sum_fibers (AddEquiv.refl Cube), ternary_sum]
  rfl

theorem cube_horizontal_score (C : Finset Cube) :
    C.card + 2 * shiftCount C cubeFirst + 2 * shiftCount C cubeSecond =
      planeScore 5 (cubeSlice C 0) + planeScore 5 (cubeSlice C 1) +
        planeScore 5 (cubeSlice C 2) := by
  have h := weighted_shiftCount_eq_sum_planeFibers
    (AddEquiv.refl Cube) C cubeFirst cubeSecond 5 rfl rfl
  rw [shiftCount_zero, ternary_sum] at h
  exact h

theorem cubeThird_le_pairwise_min (C : Finset Cube) :
    shiftCount C cubeThird ≤
      min (cubeSlice C 0).card (cubeSlice C 1).card +
        min (cubeSlice C 1).card (cubeSlice C 2).card +
        min (cubeSlice C 2).card (cubeSlice C 0).card := by
  let S := cubeSlice C
  rw [axis_three_eq_sum_slices, ternary_sum]
  change ((S 0) ∩ (S (1 + 0))).card + ((S 1) ∩ (S (1 + 1))).card +
    ((S 2) ∩ (S (1 + 2))).card ≤ _
  rw [show (1 + 0 : F) = 1 by decide, show (1 + 1 : F) = 2 by decide,
    show (1 + 2 : F) = 0 by decide]
  have inter_le (X Y : Finset Plane) : (X ∩ Y).card ≤ min X.card Y.card :=
    le_min (card_le_card inter_subset_left) (card_le_card inter_subset_right)
  exact Nat.add_le_add (Nat.add_le_add (inter_le _ _) (inter_le _ _)) (inter_le _ _)

private theorem cubeScore_upper (C : Finset Cube) :
    cubeScore C + deficitSix (C.card : ZMod 9) ≤ 6 * C.card := by
  let S := cubeSlice C
  have hcard := cube_card_eq_slices C
  have hplanes := cube_horizontal_score C
  have hthird := cubeThird_le_pairwise_min C
  have hS (z : F) : (S z).card < 10 :=
    ((S z).card_le_univ.trans_eq card_plane).trans_lt (by decide)
  have hocc := cube_occupancy_bound
    ⟨(S 0).card, hS 0⟩ ⟨(S 1).card, hS 1⟩ ⟨(S 2).card, hS 2⟩
  dsimp only at hocc
  have h0 := planeScore_add_deficit_le (Or.inr rfl) (S 0)
  have h1 := planeScore_add_deficit_le (Or.inr rfl) (S 1)
  have h2 := planeScore_add_deficit_le (Or.inr rfl) (S 2)
  rw [cubeScore, hplanes, hcard]
  dsimp only [S] at hocc h0 h1 h2
  omega

private def cubeCoordinates : (Fin 3 → F) ≃ₗ[F] Cube where
  toFun a := ((a 0, a 1), a 2)
  invFun p := ![p.1.1, p.1.2, p.2]
  left_inv a := by
    funext j
    fin_cases j <;> rfl
  right_inv p := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem exists_cube_complement {n : ℕ} (u v w : Ambient n)
    (h : LinearIndependent F ![u, v, w]) :
    ∃ (W : Submodule F (Ambient n)) (e : Ambient n ≃ₗ[F] Cube × W),
      e u = (cubeFirst, 0) ∧ e v = (cubeSecond, 0) ∧ e w = (cubeThird, 0) := by
  let P := Submodule.span F (Set.range ![u, v, w])
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl P
  let b : Basis (Fin 3) F P := Basis.span h
  let f := b.equivFun.trans cubeCoordinates
  let e := (Submodule.prodEquivOfIsCompl P W hW).symm.trans
    (f.prodCongr (LinearEquiv.refl F W))
  have hcoords (a : Fin 3 → F) : cubeCoordinates a = ((a 0, a 1), a 2) := rfl
  have basis_image (i : Fin 3) :
      e (b i : Ambient n) = (((if i = 0 then 1 else 0, if i = 1 then 1 else 0),
        if i = 2 then 1 else 0), 0) := by
    have hproj : (Submodule.prodEquivOfIsCompl P W hW).symm (b i : Ambient n) = (b i, 0) :=
      Submodule.prodEquivOfIsCompl_symm_apply_left P W hW (b i)
    simp only [e, LinearEquiv.trans_apply, hproj, LinearEquiv.prodCongr_apply,
      LinearEquiv.refl_apply, f, hcoords, Basis.equivFun_self]
  have hb (i : Fin 3) : (b i : Ambient n) = ![u, v, w] i := Basis.coe_span_apply h i
  refine ⟨W, e, ?_, ?_, ?_⟩
  · simpa [hb, cubeFirst, firstShift] using basis_image 0
  · simpa [hb, cubeSecond, secondShift] using basis_image 1
  · change e w = (((0, 0), 1), 0)
    simpa [hb] using basis_image 2

/-- Lift a three-direction score bound over product fibers with a summable deficit. -/
theorem lift_three_direction_deficit {M P C : Type*}
    [AddCommGroup M] [AddCommGroup P] [AddCommGroup C]
    [DecidableEq M] [DecidableEq P] [Finite P] [Finite C]
    (e : M ≃+ P × C) (B : Finset M) (u v w : M) (U V W : P)
    (hu : e u = (U, 0)) (hv : e v = (V, 0)) (hw : e w = (W, 0))
    (s k : ℕ) (δ : ℕ → ℕ)
    (hδ : ∀ (I : Finset C) (m : C → ℕ),
      δ (∑ i ∈ I, m i) ≤ ∑ i ∈ I, δ (m i))
    (hlocal : ∀ D : Finset P,
      D.card + 2 * shiftCount D U + 2 * shiftCount D V + k * shiftCount D W +
        δ D.card ≤ s * D.card) :
    B.card + 2 * shiftCount B u + 2 * shiftCount B v + k * shiftCount B w +
      δ B.card ≤ s * B.card := by
  let := Fintype.ofFinite P
  let := Fintype.ofFinite C
  rw [card_eq_sum_productFibers e B, shiftCount_eq_sum_productFibers e B u U hu,
    shiftCount_eq_sum_productFibers e B v V hv, shiftCount_eq_sum_productFibers e B w W hw]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  have hdeficit := hδ univ (fun c => (productFiber e B c).card)
  refine (Nat.add_le_add_left hdeficit _).trans ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun c _ => hlocal _

private theorem lift_weighted_coset_upper {M P C : Type*}
    [AddCommGroup M] [AddCommGroup P] [AddCommGroup C]
    [DecidableEq M] [DecidableEq P] [Finite P] [Finite C]
    (e : M ≃+ P × C) (B : Finset M) (u v w : M) (U V W : P)
    (hu : e u = (U, 0)) (hv : e v = (V, 0)) (hw : e w = (W, 0))
    (s k : ℕ) (δ : ZMod 9 → ℕ)
    (hδ : ∀ (I : Finset C) (m : C → ℕ),
      δ (↑(∑ i ∈ I, m i) : ZMod 9) ≤ ∑ i ∈ I, δ (m i : ZMod 9))
    (hlocal : ∀ D : Finset P,
      D.card + 2 * shiftCount D U + 2 * shiftCount D V + k * shiftCount D W +
        δ (D.card : ZMod 9) ≤ s * D.card) :
    B.card + 2 * shiftCount B u + 2 * shiftCount B v + k * shiftCount B w +
      δ (B.card : ZMod 9) ≤ s * B.card := by
  exact lift_three_direction_deficit e B u v w U V W hu hv hw s k
    (fun m => δ (m : ZMod 9)) hδ hlocal

private theorem lift_coset_upper {M P C : Type*}
    [AddCommGroup M] [AddCommGroup P] [AddCommGroup C]
    [DecidableEq M] [DecidableEq P] [Finite P] [Finite C]
    (e : M ≃+ P × C) (B : Finset M) (u v w : M) (U V W : P)
    (hu : e u = (U, 0)) (hv : e v = (V, 0)) (hw : e w = (W, 0))
    (hlocal : ∀ D : Finset P,
      D.card + 2 * shiftCount D U + 2 * shiftCount D V + shiftCount D W +
        deficitSix (D.card : ZMod 9) ≤ 6 * D.card) :
    B.card + 2 * shiftCount B u + 2 * shiftCount B v + shiftCount B w +
      deficitSix (B.card : ZMod 9) ≤ 6 * B.card := by
  simpa only [one_mul] using
    lift_weighted_coset_upper e B u v w U V W hu hv hw 6 1 deficitSix deficitSix_sum_le
      (by simpa only [one_mul] using hlocal)

private theorem with_shift_coordinates {n : ℕ} {Q : Prop}
    (u v w : Ambient n) (huv : LinearIndependent F ![u, v])
    (hw : w ∉ ({0, u, -u, v, -v} : Finset (Ambient n)))
    (hplane : ∀ (e : Ambient n ≃ₗ[F] Plane × Ambient (n - 2)) (d : Plane),
      e u = (firstShift, 0) → e v = (secondShift, 0) → e w = (d, 0) →
      d ∉ ({0, firstShift, -firstShift, secondShift, -secondShift} : Finset Plane) → Q)
    (hcube : ∀ (W : Submodule F (Ambient n)) (e : Ambient n ≃ₗ[F] Cube × W),
      e u = (cubeFirst, 0) → e v = (cubeSecond, 0) → e w = (cubeThird, 0) → Q) : Q := by
  classical
  by_cases h : w ∈ Submodule.span F (Set.range ![u, v])
  · obtain ⟨e, hu, hv⟩ := exists_plane_coordinates u v huv
    let f : Ambient n →ₗ[F] Ambient (n - 2) :=
      (LinearMap.snd F Plane (Ambient (n - 2))).comp e.toLinearMap
    have hspan : Submodule.span F (Set.range ![u, v]) ≤ f.ker := by
      rw [Submodule.span_le]
      rintro x ⟨i, rfl⟩
      fin_cases i <;> simp [f, hu, hv]
    have hzero : (e w).2 = 0 := LinearMap.mem_ker.mp (hspan h)
    let d := (e w).1
    have hd : e w = (d, 0) := Prod.ext rfl hzero
    have hnondir :
        d ∉ ({0, firstShift, -firstShift, secondShift, -secondShift} : Finset Plane) := by
      intro hd'
      apply hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd' ⊢
      have hz : e (0 : Ambient n) = (0, 0) := e.map_zero
      have hnu : e (-u) = (-firstShift, 0) := by simp [hu, firstShift]
      have hnv : e (-v) = (-secondShift, 0) := by simp [hv, secondShift]
      have recover (a : Ambient n) (p : Plane) (ha : e a = (p, 0)) (hp : d = p) :
          w = a := by
        apply e.injective
        rw [ha, hd, hp]
      rcases hd' with h0 | h1 | h2 | h3 | h4
      · exact Or.inl (recover 0 0 hz h0)
      · exact Or.inr (Or.inl (recover u firstShift hu h1))
      · exact Or.inr (Or.inr (Or.inl (recover (-u) (-firstShift) hnu h2)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (recover v secondShift hv h3))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (recover (-v) (-secondShift) hnv h4))))
    exact hplane e d hu hv hd hnondir
  · have hLI : LinearIndependent F ![u, v, w] := by
      convert huv.finSnoc h using 1
      funext i
      fin_cases i <;> rfl
    obtain ⟨W, e, hu, hv, hw⟩ := exists_cube_complement u v w hLI
    exact hcube W e hu hv hw

theorem weighted_shift_upper_of_local {n : ℕ} (B : Finset (Ambient n))
    (u v w : Ambient n) (huv : LinearIndependent F ![u, v])
    (hw : w ∉ ({0, u, -u, v, -v} : Finset (Ambient n)))
    (s k : ℕ) (δ : ZMod 9 → ℕ)
    (hδ : ∀ {ι : Type} (I : Finset ι) (m : ι → ℕ),
      δ (↑(∑ i ∈ I, m i) : ZMod 9) ≤ ∑ i ∈ I, δ (m i : ZMod 9))
    (hplane : ∀ (D : Finset Plane) (d : Plane),
      d ∉ ({0, firstShift, -firstShift, secondShift, -secondShift} : Finset Plane) →
      D.card + 2 * shiftCount D firstShift + 2 * shiftCount D secondShift +
        k * shiftCount D d + δ (D.card : ZMod 9) ≤ s * D.card)
    (hcube : ∀ D : Finset Cube,
      D.card + 2 * shiftCount D cubeFirst + 2 * shiftCount D cubeSecond +
        k * shiftCount D cubeThird + δ (D.card : ZMod 9) ≤ s * D.card) :
    B.card + 2 * shiftCount B u + 2 * shiftCount B v + k * shiftCount B w +
      δ (B.card : ZMod 9) ≤ s * B.card := by
  classical
  refine with_shift_coordinates u v w huv hw ?_ ?_
  · intro e d hu hv hd hnondir
    exact lift_weighted_coset_upper e.toAddEquiv B u v w firstShift secondShift d hu hv hd
      s k δ hδ (fun D => hplane D d hnondir)
  · intro W e hu hv hw
    exact lift_weighted_coset_upper e.toAddEquiv B u v w cubeFirst cubeSecond cubeThird
      hu hv hw s k δ hδ hcube

private theorem six_orderedTriples_add_deficit_le {n : ℕ}
    (A B : Finset (Ambient n)) (hA : A.card = 6) :
    shiftTripleCount A B + deficitSix (B.card : ZMod 9) ≤ 6 * B.card := by
  classical
  obtain ⟨u, v, w, huv, hw, hselect⟩ := select_pair_pair_shift A B hA
  rw [shiftTripleCount_eq_sum_shiftCount]
  refine (Nat.add_le_add_right hselect _).trans ?_
  refine with_shift_coordinates u v w huv hw ?_ ?_
  · intro e d hu hv hd hnondir
    exact lift_coset_upper e.toAddEquiv B u v w firstShift secondShift d hu hv hd
      (fun D => planeScoreSix_upper D d hnondir)
  · intro W e hu hv hw
    exact lift_coset_upper e.toAddEquiv B u v w cubeFirst cubeSecond cubeThird
      hu hv hw cubeScore_upper

theorem exists_lifted_plane_attainment {n t : ℕ}
    (hn : 2 ≤ n) (ht : t < 3 ^ n) (D R : Finset Plane)
    (δ : ZMod 9 → ℕ) (hRcard : R.card = t % 9)
    (hR : shiftTripleCount D R + δ ((t % 9 : ℕ) : ZMod 9) = D.card * (t % 9)) :
    ∃ A B : Finset (Ambient n), A.card = D.card ∧ B.card = t ∧
      shiftTripleCount A B + δ (t : ZMod 9) = D.card * t := by
  classical
  let i : Fin 2 ↪ Fin n := Fin.castLEEmb hn
  let u : Ambient n := Pi.single (i 0) 1
  let v : Ambient n := Pi.single (i 1) 1
  have huv : LinearIndependent F ![u, v] := by
    convert (Pi.linearIndependent_single_one (Fin n) F).comp i i.injective using 1
    funext j
    fin_cases j <;> rfl
  obtain ⟨coordinates, _, _⟩ := exists_plane_coordinates u v huv
  let e := coordinates.toAddEquiv
  have hcap : 3 ^ n = 9 * Fintype.card (Ambient (n - 2)) := by
    simpa [Fintype.card_fun, Fintype.card_prod, ZMod.card] using Fintype.card_congr e.toEquiv
  have hq : t / 9 < Fintype.card (Ambient (n - 2)) := by omega
  obtain ⟨T, _, hT⟩ := Finset.exists_subset_card_eq
    (s := (univ : Finset (Ambient (n - 2)))) (n := t / 9) (by simpa using hq.le)
  have hlt : T.card < (univ : Finset (Ambient (n - 2))).card := by simpa [hT] using hq
  obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  let S : Ambient (n - 2) → Finset Plane := fun c =>
    if c ∈ T then univ else if c = z then R else ∅
  let B := assemblePlanes e S
  refine ⟨D.map (liftPlane e), B, ?_, ?_, ?_⟩
  · rw [Finset.card_map]
  · rw [card_eq_sum_fibers e B]
    simp only [B, planeFiber_assemblePlanes, S]
    rw [sum_full_residue T z hz R Finset.card Finset.card_empty, hT, hRcard]
    have hplane : (univ : Finset Plane).card = 9 := by decide
    rw [hplane]
    change t / 9 * 9 + t % 9 = t
    omega
  · rw [shiftTripleCount_liftPlane]
    simp only [B, planeFiber_assemblePlanes, S]
    have hempty : shiftTripleCount D ∅ = 0 := by simp [shiftTripleCount]
    have hfull : shiftTripleCount D univ = D.card * 9 := by
      rw [shiftTripleCount_eq_sum_shiftCount]
      simp [shiftCount, ZMod.card]
    rw [sum_full_residue T z hz R (shiftTripleCount D) hempty, hfull, hT]
    rw [ZMod.natCast_mod] at hR
    have ht' : (t / 9) * 9 + t % 9 = t := by omega
    calc
      _ = D.card * ((t / 9) * 9) + (shiftTripleCount D R + δ (t : ZMod 9)) := by ac_rfl
      _ = D.card * t := by rw [hR, ← Nat.mul_add, ht']

private theorem exists_six_orderedTriples_add_deficit_eq {n t : ℕ}
    (hn : 2 ≤ n) (ht : t < 3 ^ n) :
    ∃ A B : Finset (Ambient n), A.card = 6 ∧ B.card = t ∧
      shiftTripleCount A B + deficitSix (t : ZMod 9) = 6 * t := by
  classical
  let r := t % 9
  let q := r / 3
  let ell := r % 3
  have hqle : q ≤ 2 := by dsimp [q, r]; omega
  obtain ⟨L, _, hL⟩ := Finset.exists_subset_card_eq
    (s := (univ : Finset F)) (n := ell) (by simp [ZMod.card, ell]; omega)
  let R := rowStack q L
  have hpart : 3 * q + ell = r := by dsimp [q, ell]; omega
  have hRcard : R.card = r := by rw [card_rowStack q L hqle, hL, hpart]
  have hR : shiftTripleCount sixShifts R + deficitSix (r : ZMod 9) = 6 * r := by
    have h := sixShift_rowStack_attains q L hqle
    rw [hL, hpart] at h
    change shiftTripleCount sixShifts R + 3 * sixShiftOmittedMin r = r ^ 2 at h
    have hid := six_occupancy_identity ⟨r, by dsimp [r]; omega⟩
    change 6 * r + 3 * sixShiftOmittedMin r = r ^ 2 + deficitSix (r : ZMod 9) at hid
    rw [← h] at hid
    omega
  simpa only [card_sixShifts] using
    exists_lifted_plane_attainment hn ht sixShifts R deficitSix hRcard
      (by simpa only [card_sixShifts] using hR)

/-- The exact six-shift ordered-triple maximum in Johnson–Ravi Problem 7.1. -/
theorem result_six {n t : ℕ} (hn : 2 ≤ n) (ht : t < 3 ^ n) :
    IsGreatest
      {k : ℕ | ∃ A B : Finset (Fin n → ZMod 3), A.card = 6 ∧ B.card = t ∧
        ((A ×ˢ B ×ˢ B).filter fun p => p.1 + p.2.1 = p.2.2).card = k}
      (6 * (t - t % 9) + (t % 9) ^ 2 -
        3 * max 0 (max (t % 9 - 3) (2 * (t % 9) - 9))) := by
  rw [← score_six_eq_formula t]
  constructor
  · obtain ⟨A, B, hA, hB, h⟩ := exists_six_orderedTriples_add_deficit_eq hn ht
    exact ⟨A, B, hA, hB, Nat.eq_sub_of_add_eq h⟩
  · rintro k ⟨A, B, hA, hB, rfl⟩
    change shiftTripleCount A B ≤ _
    have h := six_orderedTriples_add_deficit_le A B hA
    rw [hB] at h
    exact Nat.le_sub_of_add_le h

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum
