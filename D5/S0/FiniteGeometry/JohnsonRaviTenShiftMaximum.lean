/- GID: D5/S0/FiniteGeometry/JohnsonRaviTenShiftMaximum
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviTenShiftMaximum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp ternary additive-triple maximum for ten shifts at residues 4 and 23. -/

import D5.S0.FiniteGeometry.JohnsonRaviNineShiftMaximum

/-! # The ternary additive-triple maximum for ten shifts at two residues

At residues four and twenty-three modulo twenty-seven, the nine-shift bound
and the independent-direction cube deficit give the upper bound. Full cube
cosets and a partial cube coset attain it.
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

/-- The three independent directions lose at least eight matches in total
at either of the specified residues. -/
private theorem independent_triple_deficit_ge_eight {n : ℕ} (B : Finset (Ambient n))
    (u v w : Ambient n) (h : LinearIndependent F ![u, v, w])
    (hr : B.card % 27 = 4 ∨ B.card % 27 = 23) :
    8 ≤ (B.card - shiftCount B u) + (B.card - shiftCount B v) +
      (B.card - shiftCount B w) := by
  classical
  obtain ⟨W, e, hu, hv, hw⟩ := exists_cube_eight_coordinates u v w h
  have hprofile : independentTripleDeficit (B.card : ZMod 27) = 16 := by
    rw [← ZMod.natCast_mod B.card 27]
    rcases hr with hr | hr <;> rw [hr] <;> decide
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

private def cubeTenShifts : Finset Cube :=
  insert cubeThird ((univ : Finset Plane).map
    (⟨fun p => (p, 0), fun _ _ h => congrArg Prod.fst h⟩ : Plane ↪ Cube))

private def cubeFourPoints : Finset Cube :=
  {(0, 0), (firstShift, 0), (secondShift, 0), (firstShift + secondShift, 0)}

private theorem cube_ten_shifts_card : cubeTenShifts.card = 10 := by decide

private theorem cube_residue_attainment (r : ℕ) (hr : r = 4 ∨ r = 23) :
    ∃ R : Finset Cube, R.card = r ∧
      shiftTripleCount cubeTenShifts R + 24 = 10 * r := by
  rcases hr with rfl | rfl
  · refine ⟨cubeFourPoints, by decide, ?_⟩
    rw [shiftTripleCount_eq_sum_shiftCount]
    decide +kernel
  · refine ⟨univ \ cubeFourPoints, by decide, ?_⟩
    rw [shiftTripleCount_eq_sum_shiftCount]
    decide +kernel

section ProductAttainment

variable {M P C : Type*} [AddCommGroup M] [AddCommGroup P] [AddCommGroup C]
  [Fintype M] [Fintype P] [Fintype C]

private noncomputable def assembleProduct (e : M ≃+ P × C) (S : C → Finset P) :
    Finset M := by
  classical
  exact assembleProductFibers e S

omit [Fintype C] in
private theorem productFiber_assembleProduct (e : M ≃+ P × C)
    (S : C → Finset P) (c : C) :
    productFiber e (assembleProduct e S) c = S c := by
  classical
  exact productFiber_assembleProductFibers e S c

omit [AddCommGroup P] [AddCommGroup C] in
private theorem sum_full_and_partial [DecidableEq C] (T : Finset C) (z : C) (hz : z ∉ T)
    (R : Finset P) (w : Finset P → ℕ) (hw : w ∅ = 0) :
    (∑ c : C, w (if c ∈ T then univ else if c = z then R else ∅)) =
      T.card * w univ + w R :=
  sum_full_and_partial_fibers T z hz R w hw

private def liftProduct (e : M ≃+ P × C) : P ↪ M :=
  liftProductShift e

omit [Fintype M] in
private theorem shiftTripleCount_liftProduct [DecidableEq M] [DecidableEq P]
    (e : M ≃+ P × C) (D : Finset P) (B : Finset M) :
    shiftTripleCount (D.map (liftProduct e)) B =
      ∑ c : C, shiftTripleCount D (productFiber e B c) :=
  shiftTripleCount_liftProductShift e D B

end ProductAttainment

/-- Lift the four-point witness or its cube complement with full cube fibers. -/
private theorem exists_ten_orderedTriples_add_deficit_eq {n t : ℕ}
    (hn : 3 ≤ n) (ht : t < 3 ^ n) (hr : t % 27 = 4 ∨ t % 27 = 23) :
    ∃ A B : Finset (Ambient n), A.card = 10 ∧ B.card = t ∧
      shiftTripleCount A B + 24 = 10 * t := by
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
  obtain ⟨R, hRcard, hR⟩ := cube_residue_attainment (t % 27) hr
  let S : W → Finset Cube := fun c => if c ∈ T then univ else if c = z then R else ∅
  let B := assembleProduct e S
  refine ⟨cubeTenShifts.map (liftProduct e), B, ?_, ?_, ?_⟩
  · rw [Finset.card_map, cube_ten_shifts_card]
  · rw [card_eq_sum_productFibers e B]
    simp only [B, productFiber_assembleProduct, S]
    rw [sum_full_and_partial T z hz R Finset.card Finset.card_empty, hT, hRcard]
    have hcube : (univ : Finset Cube).card = 27 := by decide
    rw [hcube]
    omega
  · rw [shiftTripleCount_liftProduct]
    simp only [B, productFiber_assembleProduct, S]
    have hempty : shiftTripleCount cubeTenShifts ∅ = 0 := by simp [shiftTripleCount]
    have hfull : shiftTripleCount cubeTenShifts univ = 10 * 27 := by
      rw [shiftTripleCount_eq_sum_shiftCount]
      simp [shiftCount, ZMod.card, cube_ten_shifts_card]
    rw [sum_full_and_partial T z hz R (shiftTripleCount cubeTenShifts) hempty, hfull, hT]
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

private theorem extend_independent_pair {n : ℕ} {u v a : Ambient n}
    (huv : LinearIndependent F ![u, v])
    (ha : a ∉ Submodule.span F (Set.range ![u, v])) :
    LinearIndependent F ![u, v, a] := by
  simpa using huv.finSnoc ha

private theorem nine_shifts_deficit_ge_twenty {n : ℕ} (hn : 2 ≤ n)
    (B S : Finset (Ambient n)) (hcard : S.card = 9) (ht : B.card < 3 ^ n)
    (hr : B.card % 27 = 4 ∨ B.card % 27 = 23) :
    shiftTripleCount S B + 20 ≤ 9 * B.card := by
  have hmod := Nat.mod_mod_of_dvd B.card (show 9 ∣ 27 by decide)
  have hr' : B.card % 9 = 4 ∨ B.card % 9 = 5 := by
    rcases hr with hr | hr
    · left
      rw [← hmod, hr]
    · right
      rw [← hmod, hr]
  have h := (result_nine hn ht).2
    (show shiftTripleCount S B ∈ _ from ⟨S, B, hcard, rfl, rfl⟩)
  rcases hr' with hr' | hr' <;> rw [hr'] at h <;>
    have := Nat.mod_le B.card 9 <;> omega

/-- The four greedy pairs form a nine-shift set. If the tenth shift leaves
a deficit of at most twenty-three, all ten shifts belong to one plane. -/
private theorem ten_orderedTriples_add_deficit_le {n : ℕ} (hn : 2 ≤ n)
    (A B : Finset (Ambient n)) (hA : A.card = 10) (ht : B.card < 3 ^ n)
    (hr : B.card % 27 = 4 ∨ B.card % 27 = 23) :
    shiftTripleCount A B + 24 ≤ 10 * B.card := by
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
  have hnine := nine_shifts_deficit_ge_twenty hn B S4 hS4 ht hr
  rw [shiftTripleCount_eq_sum_shiftCount, hsums] at hnine
  simp only [shiftCount_neg, shiftCount_zero] at hnine
  have hthreshold := sum_scores_le_of_threshold A S4 (shiftCount B) (shiftCount B y) ymax
  rw [hA, hsums] at hthreshold
  simp only [shiftCount_neg, shiftCount_zero] at hthreshold
  have hten : shiftTripleCount A B ≤
      B.card + 2 * shiftCount B u + 2 * shiftCount B v + 2 * shiftCount B w +
        2 * shiftCount B x + shiftCount B y := by
    rw [shiftTripleCount_eq_sum_shiftCount]
    have hycard := hscorecard y
    omega
  let d := fun a : Ambient n => B.card - shiftCount B a
  have hd (a : Ambient n) : shiftCount B a + d a = B.card :=
    Nat.add_sub_of_le (hscorecard a)
  by_contra hbad
  have hfour : 10 ≤ d u + d v + d w + d x := by
    have hu' := hd u
    have hv' := hd v
    have hw' := hd w
    have hx' := hd x
    omega
  have htotal : 2 * (d u + d v + d w + d x) + d y ≤ 23 := by
    have hu' := hd u
    have hv' := hd v
    have hw' := hd w
    have hx' := hd x
    have hy' := hd y
    omega
  have hordered : d u ≤ d v ∧ d v ≤ d w ∧ d w ≤ d x ∧ d x ≤ d y := by
    dsimp only [d]
    omega
  have hrounded : d u + d v = 4 ∧ d w = 3 ∧ d x = 3 ∧ d y = 3 := by
    omega
  obtain ⟨huv_deficit, hw_deficit, hx_deficit, hy_deficit⟩ := hrounded
  let P := Submodule.span F (Set.range ![u, v])
  have hplane (a : Ambient n) (ha : d a = 3) : a ∈ P := by
    by_contra ha'
    have hli := extend_independent_pair huv ha'
    have hbound := independent_triple_deficit_ge_eight B u v a hli hr
    change 8 ≤ d u + d v + d a at hbound
    omega
  have huP : u ∈ P := Submodule.subset_span ⟨0, rfl⟩
  have hvP : v ∈ P := Submodule.subset_span ⟨1, rfl⟩
  have h0P : ∀ a ∈ S0, a ∈ P := by simp [S0]
  have h1P : ∀ a ∈ S1, a ∈ P := adjoin_subset_submodule P h0P huP
  have h2P : ∀ a ∈ S2, a ∈ P := adjoin_subset_submodule P h1P hvP
  have h3P : ∀ a ∈ S3, a ∈ P := adjoin_subset_submodule P h2P (hplane w hw_deficit)
  have h4P : ∀ a ∈ S4, a ∈ P := adjoin_subset_submodule P h3P (hplane x hx_deficit)
  have h5P : ∀ a ∈ insert y S4, a ∈ P := by
    intro a ha
    rcases mem_insert.mp ha with h | ha
    · exact h.symm ▸ hplane y hy_deficit
    · exact h4P a ha
  have hcard := plane_card_bound huv (insert y S4) h5P
  rw [card_insert_of_notMem hy, hS4] at hcard
  omega

/-- Exact maximum for ten shifts at residues four and twenty-three modulo twenty-seven. -/
theorem result_ten {n t : ℕ} (hn : 4 ≤ n) (_ht0 : 0 < t) (ht : t < 3 ^ n)
    (hr : t % 27 = 4 ∨ t % 27 = 23) :
    IsGreatest
      {k : ℕ | ∃ A B : Finset (Fin n → ZMod 3), A.card = 10 ∧ B.card = t ∧
        ((A ×ˢ B ×ˢ B).filter fun p => p.1 + p.2.1 = p.2.2).card = k}
      (10 * t - 24) := by
  constructor
  · obtain ⟨A, B, hA, hB, hscore⟩ := exists_ten_orderedTriples_add_deficit_eq (by omega) ht hr
    exact ⟨A, B, hA, hB, Nat.eq_sub_of_add_eq hscore⟩
  · rintro k ⟨A, B, hA, hB, rfl⟩
    change shiftTripleCount A B ≤ _
    have h := ten_orderedTriples_add_deficit_le (by omega) A B hA (hB ▸ ht) (hB ▸ hr)
    rw [hB] at h
    exact Nat.le_sub_of_add_le h

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum
