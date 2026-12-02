/- GID: D5/S0/FiniteGeometry/JohnsonRaviFifteenShiftMaximum
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviFifteenShiftMaximum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp ternary additive-triple maximum for fifteen shifts at every residue. -/

import D5.S0.FiniteGeometry.JohnsonRaviFourteenShiftMaximum

/-! # The ternary additive-triple maximum for fifteen shifts

Greedy overlap selection reduces the upper bound to seven opposite pairs.
The first four independent directions determine the bound used on their span.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum

open scoped BigOperators
open Finset

private def fifteenDeficit (r : ZMod 27) : ℕ :=
  15 * r.val + 12 * omittedMin r.val - r.val ^ 2

private def reducedFifteenDeficit (r : ZMod 27) : ℕ :=
  if cyclicDistance r = 2 then 24 else if cyclicDistance r = 3 then 30
  else if cyclicDistance r = 4 then 42 else fifteenDeficit r

private theorem fifteen_subadditive (a b : ZMod 27) :
    fifteenDeficit (a + b) ≤ fifteenDeficit a + fifteenDeficit b := by
  revert a b
  decide +kernel

private theorem reduced_fifteen_subadditive (a b : ZMod 27) :
    reducedFifteenDeficit (a + b) ≤ reducedFifteenDeficit a + reducedFifteenDeficit b := by
  revert a b
  decide +kernel

private theorem fifteen_cube_upper (D C : Finset Cube) (hD : D.card = 15) :
    shiftTripleCount D C + fifteenDeficit (C.card : ZMod 27) ≤ 15 * C.card := by
  have hC : C.card < 28 := (C.card_le_univ.trans_eq card_cube).trans_lt (by decide)
  have hOcc := (by decide +kernel : ∀ m : Fin 28,
    m.val ^ 2 + fifteenDeficit (m.val : ZMod 27) = 15 * m.val + 12 * omittedMin m.val)
      ⟨C.card, hC⟩
  have h := cube_omitted_upper D C
  rw [hD] at h
  change _ + 12 * omittedMin C.card ≤ _ at h
  dsimp only at hOcc
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
-- Kernel reduction checks the occupancy triples in batches indexed by the first occupancy.
private theorem fifteen_sixth_slice (a b c : Fin 28) :
    reducedFifteenDeficit ((a.val + b.val + c.val : ℕ) : ZMod 27) ≤
      elevenDeficit (a.val : ZMod 27) + elevenDeficit (b.val : ZMod 27) +
        elevenDeficit (c.val : ZMod 27) + 4 * spread a.val b.val c.val := by
  fin_cases a <;> (revert b c; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
-- Kernel reduction checks the occupancy triples in batches indexed by the first occupancy.
private theorem fifteen_seventh_slice (a b c : Fin 28) :
    fifteenDeficit ((a.val + b.val + c.val : ℕ) : ZMod 27) ≤
      thirteenProfile (a.val : ZMod 27) + thirteenProfile (b.val : ZMod 27) +
        thirteenProfile (c.val : ZMod 27) + 2 * spread a.val b.val c.val := by
  fin_cases a <;> (revert b c; decide +kernel)

private theorem fifteen_transverse_upper {n : ℕ} (S B : Finset (Ambient n))
    (s weight : ℕ) (hS : S.card = s)
    (a b c z : Ambient n) (habc : LinearIndependent F ![a, b, c])
    (hspan : ∀ p ∈ S, p ∈ Submodule.span F (Set.range ![a, b, c]))
    (hz : z ∉ Submodule.span F (Set.range ![a, b, c]))
    (localDeficit : ℕ → ℕ) (deficit : ZMod 27 → ℕ) (hzero : deficit 0 = 0)
    (hsub : ∀ x y, deficit (x + y) ≤ deficit x + deficit y)
    (hlocal : ∀ D C : Finset Cube, D.card = s →
      shiftTripleCount D C + localDeficit C.card ≤ s * C.card)
    (hocc : ∀ a b c : Fin 28, deficit ((a.val + b.val + c.val : ℕ) : ZMod 27) ≤
      localDeficit a.val + localDeficit b.val + localDeficit c.val +
        weight * spread a.val b.val c.val) :
    shiftTripleCount S B + weight * shiftCount B z + deficit (B.card : ZMod 27) ≤
      (s + weight) * B.card := by
  obtain ⟨W, e, D, hmap, _, _, _, hz'⟩ :=
    exists_transverse_cube_coordinates S a b c z habc hspan hz
  let : Fintype W := Fintype.ofFinite W
  have hD : D.card = s := by
    simpa only [cubeHorizontal, Finset.card_map, hS] using congrArg Finset.card hmap
  exact transverse_score_upper e S B z D hmap hz' s weight deficit hzero hsub
    (fun C => transverse_fiber_upper D C s weight localDeficit deficit
      (fun C' => hlocal D C' hD) hocc)

private theorem fifteen_upper {n : ℕ} (A B : Finset (Ambient n)) (hA : A.card = 15)
    (hn : 4 ≤ n) (hB : B.card < 3 ^ n) :
    shiftTripleCount A B + fifteenDeficit (B.card : ZMod 27) ≤ 15 * B.card := by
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
  have hnegU : ∀ a ∈ U, -a ∈ U := adjoin_neg_closed hnegT
  have hzeroU : 0 ∈ U := hTU hzeroT
  obtain ⟨last, hlastA, hlastU, hlastmax⟩ := choose_shift A B U (by omega)
  let V := adjoinOpposite U last
  have hVcard : V.card = 15 := by
    rw [show V = adjoinOpposite U last from rfl, card_adjoin_opposite hnegU hzeroU hlastU, hUcard]
  have hzy : shiftCount B z ≤ shiftCount B y := hymax z hzA fun h => hzT (hST h)
  have hlastz : shiftCount B last ≤ shiftCount B z := hzmax last hlastA fun h => hlastU (hTU h)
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
  have hcompare := shiftTripleCount_le_of_threshold A U B _ hlastmax hInsideU
  rw [hA, hUcard] at hcompare
  have add_pair_score {P : Finset (Ambient n)} {p : Ambient n}
      (hneg : ∀ a ∈ P, -a ∈ P) (hzero : 0 ∈ P) (hp : p ∉ P) :
      shiftTripleCount (adjoinOpposite P p) B = shiftTripleCount P B + 2 * shiftCount B p := by
    rw [shiftTripleCount_eq_sum_shiftCount, sum_adjoin_opposite hneg hzero hp,
      shiftCount_neg, ← shiftTripleCount_eq_sum_shiftCount]
    omega
  have hscoreT : shiftTripleCount T B = _ := hpairs
  have hscoreU : shiftTripleCount U B = _ := add_pair_score hnegT hzeroT hzT
  have hscoreV : shiftTripleCount V B = _ := add_pair_score hnegU hzeroU hlastU
  have hle : shiftTripleCount A B ≤ shiftTripleCount V B := by omega
  refine (Nat.add_le_add_right hle _).trans ?_
  let r : ZMod 27 := B.card
  change _ + fifteenDeficit r ≤ _
  have last_le_S (a : Ambient n) (ha : a ∈ S) : shiftCount B last ≤ shiftCount B a :=
    hInsideU a (hTU (hST ha))
  have last_le_T (a : Ambient n) (ha : a ∈ T) : shiftCount B last ≤ shiftCount B a :=
    hInsideU a (hTU ha)
  have small_case (a b c d : Ambient n) (hLI : LinearIndependent F ![a, b, c, d])
      (ha : shiftCount B last ≤ shiftCount B a) (hb : shiftCount B last ≤ shiftCount B b)
      (hc : shiftCount B last ≤ shiftCount B c) (hd : shiftCount B last ≤ shiftCount B d)
      (hr : cyclicDistance r ≤ 4) :
      shiftTripleCount V B + fifteenDeficit r ≤ 15 * B.card := by
    have hlast := deficit_le_of_small_distance B a b c d last hLI ha hb hc hd hr
    change cyclicDistance r ≤ B.card - shiftCount B last at hlast
    have hlastScore := Nat.add_sub_of_le (shiftCount_le_card B last)
    have hcard : (insert last U).card = 14 := by rw [card_insert_of_notMem hlastU, hUcard]
    have hmax := (result_fourteen hn hB).2
      (show shiftTripleCount (insert last U) B ∈ _ from ⟨insert last U, B, hcard, rfl, rfl⟩)
    rw [← score_formula 14 B.card (Or.inr rfl)] at hmax
    change shiftTripleCount (insert last U) B ≤ 14 * B.card - fourteenDeficit r at hmax
    rw [shiftTripleCount_eq_sum_shiftCount, sum_insert hlastU,
      ← shiftTripleCount_eq_sum_shiftCount] at hmax
    have hdiff := (by decide +kernel : ∀ r : ZMod 27, cyclicDistance r ≤ 4 →
      fifteenDeficit r = fourteenDeficit r + cyclicDistance r) r hr
    have hbound := (by decide +kernel : ∀ r : ZMod 27, fourteenDeficit r ≤ 14 * r.val) r
    have hval : r.val ≤ B.card := by
      rw [show r.val = B.card % 27 from ZMod.val_natCast _ _]
      exact Nat.mod_le _ _
    omega
  have cube_case (a b c : Ambient n) (habc : LinearIndependent F ![a, b, c])
      (hspan : ∀ p ∈ T, p ∈ Submodule.span F (Set.range ![a, b, c]))
      (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) :
      shiftTripleCount V B + fifteenDeficit r ≤ 15 * B.card := by
    let P := Submodule.span F (Set.range ![a, b, c])
    by_cases hzspan : z ∈ P
    · have hspanU : ∀ p ∈ U, p ∈ P := adjoin_subset_submodule P hspan hzspan
      by_cases hlspan : last ∈ P
      · exact cube_span_upper V B hVcard a b c habc
          (adjoin_subset_submodule P hspanU hlspan)
          fifteenDeficit (by decide) fifteen_subadditive (fun D C hD => fifteen_cube_upper D C hD)
      · rw [hscoreV]
        exact fifteen_transverse_upper U B 13 2 hUcard a b c last habc hspanU hlspan
          (fun m => thirteenProfile (m : ZMod 27)) fifteenDeficit (by decide) fifteen_subadditive
          (fun D C hD => by simpa using cube_upper 13 (Or.inl rfl) D C hD) fifteen_seventh_slice
    · by_cases hr : cyclicDistance r ≤ 4
      · exact small_case a b c z (extend_independent habc hzspan)
          (last_le_T a ha) (last_le_T b hb) (last_le_T c hc) hlastz hr
      · have h := fifteen_transverse_upper T B 11 4 hTcard a b c z habc hspan hzspan
          (fun m => elevenDeficit (m : ZMod 27)) reducedFifteenDeficit (by decide)
          reduced_fifteen_subadditive (fun D C hD => eleven_cube_upper D C hD) fifteen_sixth_slice
        change _ + reducedFifteenDeficit r ≤ 15 * B.card at h
        have hEq : reducedFifteenDeficit r = fifteenDeficit r := by
          unfold reducedFifteenDeficit
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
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
        fifteenDeficit r ≤ 2 * (fourDirectionDeficit r + 3 * ((fourDirectionDeficit r + 3) / 4)))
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
      · have hround := (by decide +kernel : ∀ r : ZMod 27, 5 ≤ cyclicDistance r →
          fifteenDeficit r ≤ 2 * fourDirectionDeficit r + 2 * ((fourDirectionDeficit r + 3) / 4) +
            2 * ((fourDirectionDeficit r + 1) / 2)) r (by omega)
        have h := weighted_fifth_rank_deficit S B hS hnegS hzeroS a b c y habc haS hbS hcS
          hspan hyspan hInside 6 (fifteenDeficit r) (by decide) hround
        change _ + fifteenDeficit r ≤ 15 * B.card at h
        omega
  · obtain ⟨u, v, w, huv, hu, hv, hw, hspan'⟩ := exists_cube_basis_in T hTcard a b c habc hspan
    exact cube_case u v w huv hspan' hu hv hw

private def cubeFifteenShifts : Finset Cube :=
  insertOppositePair (insertOppositePair cubeElevenShifts (cubeFirst + cubeThird))
    (cubeSecond + cubeThird)

private theorem fifteen_residue_attainment (r : ZMod 27) :
    (cubeInitialSegment r.val).card = r.val ∧
      shiftTripleCount cubeFifteenShifts (cubeInitialSegment r.val) + fifteenDeficit r =
        15 * r.val := by
  revert r
  decide +kernel

/-- Exact ordered additive-triple maximum for fifteen shifts at every residue modulo 27. -/
theorem result_fifteen
    {n t : ℕ} (hn : 4 ≤ n) (ht : t < 3 ^ n) :
    IsGreatest
      {k : ℕ | ∃ A B : Finset (Fin n → ZMod 3), A.card = 15 ∧ B.card = t ∧
        ((A ×ˢ B ×ˢ B).filter fun p => p.1 + p.2.1 = p.2.2).card = k}
      (15 * (t - t % 27) + (t % 27) ^ 2 -
        12 * max (t % 27 - 9) (2 * (t % 27) - 27)) := by
  have hdef := (by decide +kernel : ∀ r : ZMod 27,
    r.val ^ 2 + fifteenDeficit r = 15 * r.val + 12 * omittedMin r.val) (t : ZMod 27)
  rw [ZMod.val_natCast, omittedMin] at hdef
  have hmod := Nat.mod_le t 27
  have hformula : 15 * t - fifteenDeficit (t : ZMod 27) =
      15 * (t - t % 27) + (t % 27) ^ 2 -
        12 * max (t % 27 - 9) (2 * (t % 27) - 27) := by omega
  rw [← hformula]
  constructor
  · have hR := fifteen_residue_attainment (t : ZMod 27)
    rw [ZMod.val_natCast] at hR
    obtain ⟨A, B, hA, hB, hscore⟩ :=
      exists_lifted_cube_attainment (by omega) ht cubeFifteenShifts _ hR.1
    have hcard : cubeFifteenShifts.card = 15 := by decide
    rw [hcard] at hA hscore
    refine ⟨A, B, hA, hB, ?_⟩
    change shiftTripleCount A B = _
    omega
  · rintro k ⟨A, B, hA, hB, rfl⟩
    change shiftTripleCount A B ≤ _
    have h := fifteen_upper A B hA hn (hB ▸ ht)
    rw [hB] at h
    exact Nat.le_sub_of_add_le h

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum
