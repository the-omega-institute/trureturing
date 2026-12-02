/- GID: D5/S0/FiniteGeometry/JohnsonRaviTenShiftMaximum
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviTenShiftMaximum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp ternary additive-triple maximum for ten shifts at every residue. -/

import D5.S0.FiniteGeometry.JohnsonRaviNineShiftMaximum

/-! # The ternary additive-triple maximum for ten shifts

The nine-shift bound and the independent-direction cube deficit force the
four greedy opposite pairs into a plane whenever the proposed bound fails.
All nine horizontal shifts and one transverse shift obey the bound on every
cube coset. Full cube cosets and a partial cube coset attain it.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum

open scoped BigOperators
open Finset Module

/-- Twice the deficit in the sum of the three directional scores. Each
direction occurs with multiplicity two in the symmetric shift set. -/
private def independentTripleDeficit (r : ZMod 27) : ℕ :=
  2 * ([0, 3, 5, 6, 8, 9, 9, 10, 10, 9, 11, 12, 12, 13, 13, 12, 12, 11, 9,
    10, 10, 9, 9, 8, 6, 5, 3] : List ℕ)[r.val]!

private theorem triple_deficit_subadditive (a b : ZMod 27) :
    independentTripleDeficit (a + b) ≤
      independentTripleDeficit a + independentTripleDeficit b := by
  revert a b
  decide +kernel

private theorem triple_deficit_sum_le {ι : Type*} (I : Finset ι) (m : ι → ℕ) :
    independentTripleDeficit (↑(∑ i ∈ I, m i) : ZMod 27) ≤
      ∑ i ∈ I, independentTripleDeficit (m i : ZMod 27) := by
  rw [Nat.cast_sum]
  exact Finset.le_sum_of_subadditive _ (by decide) triple_deficit_subadditive I _

/-- For each combination of slice sizes, combine the plane deficits with
the bound from the three intersections of consecutive slices. -/
private theorem independent_triple_occupancy (a b c : Fin 10) :
    2 * (min a.val b.val + min b.val c.val + min c.val a.val) +
      independentTripleDeficit ((a.val + b.val + c.val : ℕ) : ZMod 27) ≤
      2 * (a.val + b.val + c.val) + deficit 5 (a.val : ZMod 9) +
        deficit 5 (b.val : ZMod 9) + deficit 5 (c.val : ZMod 9) := by
  revert a b c
  decide +kernel

private theorem independent_triple_cube (C : Finset Cube) :
    C.card + 2 * shiftCount C cubeFirst + 2 * shiftCount C cubeSecond +
      2 * shiftCount C cubeThird + independentTripleDeficit (C.card : ZMod 27) ≤
      7 * C.card := by
  let S := cubeSlice C
  have hcard := cube_card_eq_slices C
  have hplanes := cube_horizontal_score C
  have hthird := cubeThird_le_pairwise_min C
  have hS (z : F) : (S z).card < 10 :=
    ((S z).card_le_univ.trans_eq card_plane).trans_lt (by decide)
  have hocc := independent_triple_occupancy
    ⟨(S 0).card, hS 0⟩ ⟨(S 1).card, hS 1⟩ ⟨(S 2).card, hS 2⟩
  have h0 := planeScore_add_deficit_le (Or.inr rfl) (S 0)
  have h1 := planeScore_add_deficit_le (Or.inr rfl) (S 1)
  have h2 := planeScore_add_deficit_le (Or.inr rfl) (S 2)
  rw [hplanes, hcard]
  dsimp [S] at hocc h0 h1 h2
  omega

/-- The three independent directions obey the cube deficit profile in every ambient space. -/
private theorem independent_triple_deficit_le {n : ℕ} (B : Finset (Ambient n))
    (u v w : Ambient n) (h : LinearIndependent F ![u, v, w]) :
    independentTripleDeficit (B.card : ZMod 27) ≤
      2 * ((B.card - shiftCount B u) + (B.card - shiftCount B v) +
        (B.card - shiftCount B w)) := by
  classical
  obtain ⟨W, e, hu, hv, hw⟩ := exists_cube_eight_coordinates u v w h
  have hsum :
      B.card + 2 * shiftCount B u + 2 * shiftCount B v +
        2 * shiftCount B w + independentTripleDeficit (B.card : ZMod 27) ≤ 7 * B.card := by
    exact lift_three_direction_deficit e.toAddEquiv B u v w cubeFirst cubeSecond cubeThird
      hu hv hw 7 2 (fun m => independentTripleDeficit (m : ZMod 27))
      triple_deficit_sum_le independent_triple_cube
  have hu' := shiftCount_le_zero B u
  have hv' := shiftCount_le_zero B v
  have hw' := shiftCount_le_zero B w
  simp only [shiftCount_zero] at hu' hv' hw'
  omega

private def tenDeficit (r : ZMod 27) : ℕ :=
  10 * r.val + 17 * max 0 (max (r.val - 9) (2 * r.val - 27)) - r.val ^ 2

private theorem ten_deficit_subadditive (a b : ZMod 27) :
    tenDeficit (a + b) ≤ tenDeficit a + tenDeficit b := by
  revert a b
  decide +kernel

private theorem ten_deficit_sum_le {ι : Type*} (I : Finset ι) (m : ι → ℕ) :
    tenDeficit (↑(∑ i ∈ I, m i) : ZMod 27) ≤
      ∑ i ∈ I, tenDeficit (m i : ZMod 27) := by
  rw [Nat.cast_sum]
  exact Finset.le_sum_of_subadditive _ (by decide) ten_deficit_subadditive I _

private theorem score_ten_eq_formula (t : ℕ) :
    10 * t - tenDeficit (t : ZMod 27) =
      10 * (t - t % 27) + (t % 27) ^ 2 -
        17 * max 0 (max (t % 27 - 9) (2 * (t % 27) - 27)) := by
  have h := (by decide +kernel : ∀ r : ZMod 27,
    r.val ^ 2 + tenDeficit r =
      10 * r.val + 17 * max 0 (max (r.val - 9) (2 * r.val - 27))) (t : ZMod 27)
  rw [ZMod.val_natCast] at h
  have := Nat.mod_le t 27
  omega

/-- The nine-shift deficit and the greedy order exclude a third independent
direction among the first four pairs if the ten-shift deficit is too small. -/
private theorem greedy_triple_lt_profile (r : ZMod 27) (E e f : ℕ)
    (hnine : (r.val % 9) * (9 - r.val % 9) ≤ 2 * E)
    (hsmall : 2 * E + f < tenDeficit r)
    (hE : E ≤ 4 * f) (hEf : E ≤ 3 * e + f) (he : e ≤ E) :
    2 * (E - e) < independentTripleDeficit r := by
  -- The two alternatives compare the ten-shift deficit with the
  -- independent-triple profile and with the nine-shift deficit, respectively.
  have hres := (by decide +kernel : ∀ r : ZMod 27,
    2 * tenDeficit r ≤ 3 * independentTripleDeficit r ∨
      8 * (tenDeficit r - 1) < 9 * ((r.val % 9) * (9 - r.val % 9))) r
  rcases hres with hprofile | hnine' <;> omega

private def cubeHorizontalShifts : Finset Cube :=
  (univ : Finset Plane).map (liftProductShift (AddEquiv.refl Cube))

private def cubeTenShifts : Finset Cube :=
  insert cubeThird cubeHorizontalShifts

private theorem cube_ten_shifts_card : cubeTenShifts.card = 10 := by decide

private theorem ten_cube_occupancy (a b c : Fin 10) :
    a.val ^ 2 + b.val ^ 2 + c.val ^ 2 +
      (min a.val b.val + min b.val c.val + min c.val a.val) +
      tenDeficit ((a.val + b.val + c.val : ℕ) : ZMod 27) ≤
        10 * (a.val + b.val + c.val) := by
  revert a b c
  decide +kernel

private theorem ten_cube_upper (C : Finset Cube) :
    shiftTripleCount cubeTenShifts C + tenDeficit (C.card : ZMod 27) ≤ 10 * C.card := by
  let S := cubeSlice C
  have hcard := cube_card_eq_slices C
  have hthird := cubeThird_le_pairwise_min C
  have hS (z : F) : (S z).card < 10 :=
    ((S z).card_le_univ.trans_eq card_plane).trans_lt (by decide)
  have hocc := ten_cube_occupancy
    ⟨(S 0).card, hS 0⟩ ⟨(S 1).card, hS 1⟩ ⟨(S 2).card, hS 2⟩
  have hhorizontal :
      shiftTripleCount cubeHorizontalShifts C =
        (S 0).card ^ 2 + (S 1).card ^ 2 + (S 2).card ^ 2 := by
    rw [cubeHorizontalShifts, shiftTripleCount_liftProductShift, ternary_sum]
    have h (z : F) : shiftTripleCount univ (S z) = (S z).card ^ 2 := by
      simpa using shiftTripleCount_add_omitted univ (S z)
    change shiftTripleCount univ (S 0) + shiftTripleCount univ (S 1) +
      shiftTripleCount univ (S 2) = _
    rw [h, h, h]
  rw [cubeTenShifts, shiftTripleCount_eq_sum_shiftCount,
    Finset.sum_insert (by decide : cubeThird ∉ cubeHorizontalShifts),
    ← shiftTripleCount_eq_sum_shiftCount, hhorizontal, hcard]
  dsimp only [S] at hocc ⊢
  omega

/-- Fill the horizontal slices in order, then the two plane coordinates. -/
private def cubeInitialSegment (r : ℕ) : Finset Cube :=
  univ.filter fun p => 9 * p.2.val + 3 * p.1.1.val + p.1.2.val < r

private theorem cube_residue_attainment (r : ZMod 27) :
    (cubeInitialSegment r.val).card = r.val ∧
      shiftTripleCount cubeTenShifts (cubeInitialSegment r.val) + tenDeficit r =
        10 * r.val := by
  revert r
  decide +kernel

/-- Lift the initial-segment witness with full cube fibers. -/
private theorem exists_ten_orderedTriples_add_deficit_eq {n t : ℕ}
    (hn : 3 ≤ n) (ht : t < 3 ^ n) :
    ∃ A B : Finset (Ambient n), A.card = 10 ∧ B.card = t ∧
      shiftTripleCount A B + tenDeficit (t : ZMod 27) = 10 * t := by
  classical
  let i : Fin 3 ↪ Fin n := Fin.castLEEmb hn
  let u : Ambient n := Pi.single (i 0) 1
  let v : Ambient n := Pi.single (i 1) 1
  let w : Ambient n := Pi.single (i 2) 1
  have huv : LinearIndependent F ![u, v, w] := by
    convert (Pi.linearIndependent_single_one (Fin n) F).comp i i.injective using 1
    funext j
    fin_cases j <;> rfl
  obtain ⟨W, coordinates, _, _, _⟩ := exists_cube_eight_coordinates u v w huv
  let : Fintype W := Fintype.ofFinite W
  let e := coordinates.toAddEquiv
  have hcap : 3 ^ n = 27 * Fintype.card W := by
    simpa [Fintype.card_fun, Fintype.card_prod, ZMod.card] using Fintype.card_congr e.toEquiv
  have hq : t / 27 < Fintype.card W := by omega
  obtain ⟨T, _, hT⟩ := Finset.exists_subset_card_eq
    (s := (univ : Finset W)) (n := t / 27) (by simpa using hq.le)
  have hlt : T.card < (univ : Finset W).card := by simpa [hT] using hq
  obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  let R := cubeInitialSegment (t % 27)
  have hRcard : R.card = t % 27 := by
    simpa only [R, ZMod.val_natCast] using (cube_residue_attainment (t : ZMod 27)).1
  have hR : shiftTripleCount cubeTenShifts R + tenDeficit (t : ZMod 27) = 10 * (t % 27) := by
    simpa only [R, ZMod.val_natCast] using (cube_residue_attainment (t : ZMod 27)).2
  let S : W → Finset Cube := fun c => if c ∈ T then univ else if c = z then R else ∅
  let B := assembleProductFibers e S
  refine ⟨cubeTenShifts.map (liftProductShift e), B, ?_, ?_, ?_⟩
  · rw [Finset.card_map, cube_ten_shifts_card]
  · rw [card_eq_sum_productFibers e B]
    simp only [B, productFiber_assembleProductFibers, S]
    rw [sum_full_and_partial_fibers T z hz R Finset.card Finset.card_empty, hT, hRcard]
    have hcube : (univ : Finset Cube).card = 27 := by decide
    rw [hcube]
    omega
  · rw [shiftTripleCount_liftProductShift]
    simp only [B, productFiber_assembleProductFibers, S]
    have hempty : shiftTripleCount cubeTenShifts ∅ = 0 := by simp [shiftTripleCount]
    have hfull : shiftTripleCount cubeTenShifts univ = 10 * 27 := by
      rw [shiftTripleCount_eq_sum_shiftCount]
      simp [shiftCount, ZMod.card, cube_ten_shifts_card]
    rw [sum_full_and_partial_fibers T z hz R (shiftTripleCount cubeTenShifts) hempty, hfull, hT]
    omega

section OppositePairs

variable {n : ℕ}

private def adjoinOpposite (S : Finset (Ambient n)) (a : Ambient n) : Finset (Ambient n) :=
  insertOppositePair S a

private theorem subset_adjoin (S : Finset (Ambient n)) (a : Ambient n) :
    S ⊆ adjoinOpposite S a := by
  intro b hb
  exact mem_insert_of_mem (mem_insert_of_mem hb)

private theorem adjoin_neg_closed {S : Finset (Ambient n)} {a : Ambient n}
    (hS : ∀ b ∈ S, -b ∈ S) : ∀ b ∈ adjoinOpposite S a, -b ∈ adjoinOpposite S a :=
  fun _ hb => neg_mem_insertOppositePair hS hb

private theorem neg_notMem_of_notMem {S : Finset (Ambient n)} {a : Ambient n}
    (hS : ∀ b ∈ S, -b ∈ S) (ha : a ∉ S) : -a ∉ S :=
  fun hn => ha (by simpa using hS _ hn)

private theorem sum_adjoin_opposite {S : Finset (Ambient n)} {a : Ambient n}
    (hS : ∀ b ∈ S, -b ∈ S) (hzero : 0 ∈ S) (ha : a ∉ S) (score : Ambient n → ℕ) :
    (∑ b ∈ adjoinOpposite S a, score b) = score a + score (-a) + ∑ b ∈ S, score b :=
  sum_insertOppositePair ha (neg_notMem_of_notMem hS ha)
    (nonzero_ne_neg (fun eq : a = 0 => ha (eq ▸ hzero))) score

private theorem card_adjoin_opposite {S : Finset (Ambient n)} {a : Ambient n}
    (hS : ∀ b ∈ S, -b ∈ S) (hzero : 0 ∈ S) (ha : a ∉ S) :
    (adjoinOpposite S a).card = S.card + 2 := by
  simpa [Nat.add_comm] using sum_adjoin_opposite hS hzero ha (fun _ => 1)

private theorem adjoin_subset_submodule {S : Finset (Ambient n)} {a : Ambient n}
    (P : Submodule F (Ambient n)) (hS : ∀ b ∈ S, b ∈ P) (ha : a ∈ P) :
    ∀ b ∈ adjoinOpposite S a, b ∈ P := by
  intro b hb
  simp only [adjoinOpposite, mem_insert] at hb
  rcases hb with rfl | rfl | hb
  · exact ha
  · exact P.neg_mem ha
  · exact hS _ hb

private theorem choose_shift (A B S : Finset (Ambient n)) (h : S.card < A.card) :
    ∃ a ∈ A, a ∉ S ∧ ∀ b ∈ A, b ∉ S → shiftCount B b ≤ shiftCount B a := by
  obtain ⟨a, ha, hmax⟩ := (A \ S).exists_max_image (shiftCount B)
    (sdiff_nonempty_of_card_lt_card h)
  exact ⟨a, (mem_sdiff.mp ha).1, (mem_sdiff.mp ha).2,
    fun b hb hbS => hmax b (mem_sdiff.mpr ⟨hb, hbS⟩)⟩

end OppositePairs

private theorem plane_card_bound {n : ℕ} {u v : Ambient n}
    (huv : LinearIndependent F ![u, v]) (S : Finset (Ambient n))
    (hS : ∀ a ∈ S, a ∈ Submodule.span F (Set.range ![u, v])) : S.card ≤ 9 := by
  classical
  let P := Submodule.span F (Set.range ![u, v])
  let e : P ≃ₗ[F] Plane := (Basis.span huv).equiv (Basis.finTwoProd F) (Equiv.refl (Fin 2))
  let project : (↑S : Set (Ambient n)) → Plane := fun a => e ⟨a, hS a a.property⟩
  have hproject : Function.Injective project := fun a b h =>
    Subtype.ext (congrArg (fun p : P => (p : Ambient n)) (e.injective h))
  simpa [card_plane] using Fintype.card_le_of_injective project hproject

private theorem nine_shifts_deficit_le {n : ℕ} (hn : 2 ≤ n)
    (B S : Finset (Ambient n)) (hcard : S.card = 9) (ht : B.card < 3 ^ n) :
    shiftTripleCount S B + (B.card % 9) * (9 - B.card % 9) ≤ 9 * B.card := by
  have h := (result_nine hn ht).2
    (show shiftTripleCount S B ∈ _ from ⟨S, B, hcard, rfl, rfl⟩)
  have hres := (by decide +kernel : ∀ r : ZMod 9,
    r.val ^ 2 + r.val * (9 - r.val) = 9 * r.val) (B.card : ZMod 9)
  rw [ZMod.val_natCast] at hres
  have := Nat.mod_le B.card 9
  omega

/-- A strict exceedance forces the four greedy pairs into one plane,
where the cube occupancy bound rules it out. -/
private theorem ten_orderedTriples_add_deficit_le {n : ℕ} (hn : 2 ≤ n)
    (A B : Finset (Ambient n)) (hA : A.card = 10) (ht : B.card < 3 ^ n) :
    shiftTripleCount A B + tenDeficit (B.card : ZMod 27) ≤ 10 * B.card := by
  classical
  let S0 : Finset (Ambient n) := {0}
  have hS0 : S0.card = 1 := by simp [S0]
  have hz0 : 0 ∈ S0 := by simp [S0]
  have hn0 : ∀ a ∈ S0, -a ∈ S0 := by simp [S0]
  have hnonzero : (A.erase 0).Nonempty := by
    rw [Finset.erase_eq]
    exact sdiff_nonempty_of_card_lt_card (by simp [hA])
  obtain ⟨u, hu_mem, umax, v, hv_mem, vmax⟩ :=
    select_two_directions A B hnonzero (by omega)
  have hu : u ∉ S0 := by simpa [S0] using (mem_erase.mp hu_mem).1
  let S1 := adjoinOpposite S0 u
  have h01 : S0 ⊆ S1 := subset_adjoin _ _
  have hS1 : S1.card = 3 := by rw [card_adjoin_opposite hn0 hz0 hu, hS0]
  have hz1 : 0 ∈ S1 := h01 hz0
  have hn1 : ∀ a ∈ S1, -a ∈ S1 := adjoin_neg_closed hn0
  have hS1_eq : S1 = ({0, u, -u} : Finset (Ambient n)) := by
    ext a
    simp only [S1, S0, adjoinOpposite, insertOppositePair, mem_insert, mem_singleton]
    tauto
  have hv : v ∉ S1 := hS1_eq.symm ▸ (mem_sdiff.mp hv_mem).2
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
  obtain ⟨y, hyA, hy, ymax⟩ := choose_shift A B S4 (by omega)
  have huv : LinearIndependent F ![u, v] := by
    apply linearIndependent_of_ne_zero_of_ne_of_ne_neg
    · exact fun h => hu (h ▸ hz0)
    · exact fun h => hv (h ▸ hz1)
    · exact fun h => hv (h ▸ (by simp [S1, adjoinOpposite] : u ∈ S1))
    · exact fun h => hv (h ▸ (by simp [S1, adjoinOpposite] : -u ∈ S1))
  have huv_score := umax v (mem_erase.mpr ⟨fun h => hv (h ▸ hz1), (mem_sdiff.mp hv_mem).1⟩)
  have hvw_score := vmax w (mem_sdiff.mpr ⟨hwA, hS1_eq ▸ fun h => hw (h12 h)⟩)
  have hwx_score := wmax x hxA (fun h => hx (h23 h))
  have hxy_score := xmax y hyA (fun h => hy (h34 h))
  have hsums (score : Ambient n → ℕ) :
      (∑ a ∈ S4, score a) =
        score x + score (-x) +
          (score w + score (-w) + (score v + score (-v) + (score u + score (-u) + score 0))) := by
    rw [show S4 = adjoinOpposite S3 x from rfl, sum_adjoin_opposite hn3 hz3 hx,
      show S3 = adjoinOpposite S2 w from rfl, sum_adjoin_opposite hn2 hz2 hw,
      show S2 = adjoinOpposite S1 v from rfl, sum_adjoin_opposite hn1 hz1 hv,
      show S1 = adjoinOpposite S0 u from rfl, sum_adjoin_opposite hn0 hz0 hu]
    simp [S0]
  have hscorecard (a : Ambient n) : shiftCount B a ≤ B.card := by
    simpa only [shiftCount_zero] using shiftCount_le_zero B a
  have hnine := nine_shifts_deficit_le hn B S4 hS4 ht
  rw [shiftTripleCount_eq_sum_shiftCount, hsums] at hnine
  simp only [shiftCount_neg, shiftCount_zero] at hnine
  have hthreshold := sum_scores_le_of_threshold A S4 (shiftCount B) (shiftCount B y) ymax
  rw [hA, hsums] at hthreshold
  simp only [shiftCount_neg, shiftCount_zero] at hthreshold
  have hselected_score : shiftTripleCount (insert y S4) B =
      B.card + 2 * shiftCount B u + 2 * shiftCount B v + 2 * shiftCount B w +
        2 * shiftCount B x + shiftCount B y := by
    rw [shiftTripleCount_eq_sum_shiftCount, Finset.sum_insert hy, hsums]
    simp only [shiftCount_neg, shiftCount_zero]
    omega
  have hten : shiftTripleCount A B ≤ shiftTripleCount (insert y S4) B := by
    rw [shiftTripleCount_eq_sum_shiftCount A, hselected_score]
    have hycard := hscorecard y
    omega
  let d := fun a : Ambient n => B.card - shiftCount B a
  have hd (a : Ambient n) : shiftCount B a + d a = B.card :=
    Nat.add_sub_of_le (hscorecard a)
  by_contra hbad
  let E := d u + d v + d w + d x
  have hd_u := hd u
  have hd_v := hd v
  have hd_w := hd w
  have hd_x := hd x
  have hd_y := hd y
  have hordered : d u ≤ d v ∧ d v ≤ d w ∧ d w ≤ d x ∧ d x ≤ d y := by
    dsimp only [d]
    omega
  have hfour : (B.card % 9) * (9 - B.card % 9) ≤ 2 * E := by
    dsimp only [E]
    omega
  have htotal : 2 * E + d y < tenDeficit (B.card : ZMod 27) := by
    rw [hselected_score] at hten
    dsimp only [E]
    omega
  have hEf : E ≤ 4 * d y := by dsimp only [E]; omega
  have hEw : E ≤ 3 * d w + d y := by dsimp only [E]; omega
  have hwE : d w ≤ E := by dsimp only [E]; omega
  have hr := Nat.mod_mod_of_dvd B.card (show 9 ∣ 27 by decide)
  have hsmall := greedy_triple_lt_profile (B.card : ZMod 27) E (d w) (d y)
    (by simpa only [ZMod.val_natCast, hr] using hfour) htotal hEf hEw hwE
  have hplane (a : Ambient n) (ha : d u + d v + d a ≤ E - d w) :
      a ∈ Submodule.span F (Set.range ![u, v]) := by
    by_contra ha'
    have hli : LinearIndependent F ![u, v, a] := by
      simpa using huv.finSnoc ha'
    have hbound := independent_triple_deficit_le B u v a hli
    change independentTripleDeficit (B.card : ZMod 27) ≤ 2 * (d u + d v + d a) at hbound
    omega
  let P := Submodule.span F (Set.range ![u, v])
  have huP : u ∈ P := Submodule.subset_span ⟨0, rfl⟩
  have hvP : v ∈ P := Submodule.subset_span ⟨1, rfl⟩
  have h0P : ∀ a ∈ S0, a ∈ P := by simp [S0]
  have h1P : ∀ a ∈ S1, a ∈ P := adjoin_subset_submodule P h0P huP
  have h2P : ∀ a ∈ S2, a ∈ P := adjoin_subset_submodule P h1P hvP
  have h3P : ∀ a ∈ S3, a ∈ P := adjoin_subset_submodule P h2P
    (hplane w (by dsimp only [E]; omega))
  have h4P : ∀ a ∈ S4, a ∈ P := adjoin_subset_submodule P h3P
    (hplane x (by dsimp only [E]; omega))
  have hyP : y ∉ P := by
    intro h
    have h5P : ∀ a ∈ insert y S4, a ∈ P := by
      intro a ha
      rcases mem_insert.mp ha with rfl | ha
      · exact h
      · exact h4P a ha
    have hcard := plane_card_bound huv (insert y S4) h5P
    rw [card_insert_of_notMem hy, hS4] at hcard
    omega
  have hliy : LinearIndependent F ![u, v, y] := by simpa using huv.finSnoc hyP
  obtain ⟨W, e, heu, hev, hey⟩ := exists_cube_eight_coordinates u v y hliy
  let : Fintype W := Fintype.ofFinite W
  have hhorizontal : S4 = cubeHorizontalShifts.map (liftProductShift e.toAddEquiv) := by
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      have hap := h4P a ha
      have hpair : Set.range ![u, v] = ({u, v} : Set (Ambient n)) :=
        Matrix.range_cons_cons_empty u v (fun i : Fin 0 => Fin.elim0 i)
      change a ∈ Submodule.span F (Set.range ![u, v]) at hap
      rw [hpair, Submodule.mem_span_pair] at hap
      obtain ⟨α, β, rfl⟩ := hap
      refine Finset.mem_map.mpr ⟨((α • firstShift + β • secondShift), 0), ?_, ?_⟩
      · exact Finset.mem_map.mpr ⟨α • firstShift + β • secondShift, mem_univ _, rfl⟩
      · apply e.injective
        change e (e.symm (((α • firstShift + β • secondShift), 0), 0)) = _
        simp [map_add, map_smul, heu, hev, cubeFirst, cubeSecond, Prod.smul_mk]
    · rw [Finset.card_map, hS4]
      decide
  have hselected : insert y S4 = cubeTenShifts.map (liftProductShift e.toAddEquiv) := by
    rw [cubeTenShifts, Finset.map_insert, ← hhorizontal]
    have hy_eq : liftProductShift e.toAddEquiv cubeThird = y := e.symm_apply_eq.mpr hey.symm
    rw [hy_eq]
  have hupper : shiftTripleCount (insert y S4) B + tenDeficit (B.card : ZMod 27) ≤
      10 * B.card := by
    rw [hselected, shiftTripleCount_liftProductShift, card_eq_sum_productFibers e.toAddEquiv B]
    calc
      _ ≤ ∑ c : W, (shiftTripleCount cubeTenShifts (productFiber e.toAddEquiv B c) +
          tenDeficit ((productFiber e.toAddEquiv B c).card : ZMod 27)) := by
        rw [Finset.sum_add_distrib]
        exact Nat.add_le_add_left (ten_deficit_sum_le univ _) _
      _ ≤ ∑ c : W, 10 * (productFiber e.toAddEquiv B c).card :=
        Finset.sum_le_sum fun c _ => ten_cube_upper _
      _ = _ := by rw [Finset.mul_sum]
  exact hbad ((Nat.add_le_add_right hten _).trans hupper)

/-- Exact maximum for ten shifts at every residue modulo twenty-seven. -/
theorem result_ten_all {n t : ℕ} (hn : 4 ≤ n) (ht : t < 3 ^ n) :
    IsGreatest
      {k : ℕ | ∃ A B : Finset (Fin n → ZMod 3), A.card = 10 ∧ B.card = t ∧
        ((A ×ˢ B ×ˢ B).filter fun p => p.1 + p.2.1 = p.2.2).card = k}
      (10 * (t - t % 27) + (t % 27) ^ 2 -
        17 * max 0 (max (t % 27 - 9) (2 * (t % 27) - 27))) := by
  rw [← score_ten_eq_formula]
  constructor
  · obtain ⟨A, B, hA, hB, hscore⟩ := exists_ten_orderedTriples_add_deficit_eq (by omega) ht
    exact ⟨A, B, hA, hB, Nat.eq_sub_of_add_eq hscore⟩
  · rintro k ⟨A, B, hA, hB, rfl⟩
    change shiftTripleCount A B ≤ _
    have h := ten_orderedTriples_add_deficit_le (by omega) A B hA (hB ▸ ht)
    rw [hB] at h
    exact Nat.le_sub_of_add_le h

/-- Exact maximum for ten shifts at residues four and twenty-three modulo twenty-seven. -/
theorem result_ten {n t : ℕ} (hn : 4 ≤ n) (_ht0 : 0 < t) (ht : t < 3 ^ n)
    (hr : t % 27 = 4 ∨ t % 27 = 23) :
    IsGreatest
      {k : ℕ | ∃ A B : Finset (Fin n → ZMod 3), A.card = 10 ∧ B.card = t ∧
        ((A ×ˢ B ×ˢ B).filter fun p => p.1 + p.2.1 = p.2.2).card = k}
      (10 * t - 24) := by
  have h := result_ten_all hn ht
  rw [← score_ten_eq_formula] at h
  have hdeficit : tenDeficit (t : ZMod 27) = 24 := by
    rw [← ZMod.natCast_mod t 27]
    rcases hr with hr | hr <;> rw [hr] <;> decide
  simpa only [hdeficit] using h

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum
