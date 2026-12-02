/- GID: D5/S0/FiniteGeometry/JohnsonRaviThirteenShiftMaximum
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviThirteenShiftMaximum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp ternary additive-triple maximum for thirteen shifts at every residue. -/

import D5.S0.FiniteGeometry.JohnsonRaviElevenShiftMaximum

/-! # The ternary additive-triple maximum for thirteen shifts

Six opposite pairs bound the score of any thirteen shifts. Four independent
directions bound their directional deficits, and cube fibers handle the cases
where the first five directions have rank three. Full cube fibers and a single
initial segment attain the bound.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum

open scoped BigOperators
open Finset Module

private def thirteenDeficit (r : ZMod 27) : ℕ :=
  13 * r.val + 14 * omittedMin r.val - r.val ^ 2

private theorem thirteen_cube_upper (D C : Finset Cube) (hD : D.card = 13) :
    shiftTripleCount D C + thirteenDeficit (C.card : ZMod 27) ≤ 13 * C.card := by
  have hC : C.card < 28 := (C.card_le_univ.trans_eq card_cube).trans_lt (by decide)
  have hOcc := (by decide +kernel : ∀ m : Fin 28,
    m.val ^ 2 + thirteenDeficit (m.val : ZMod 27) = 13 * m.val + 14 * omittedMin m.val)
      ⟨C.card, hC⟩
  have h := cube_omitted_upper D C
  rw [hD] at h
  norm_num only at h
  dsimp only at hOcc
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem thirteen_transverse_upper {n : ℕ} (T B : Finset (Ambient n))
    (hT : T.card = 11) (u v w z : Ambient n) (huvw : LinearIndependent F ![u, v, w])
    (hspan : ∀ a ∈ T, a ∈ Submodule.span F (Set.range ![u, v, w]))
    (hz : z ∉ Submodule.span F (Set.range ![u, v, w]))
    (hsub : ∀ a b, thirteenDeficit (a + b) ≤ thirteenDeficit a + thirteenDeficit b) :
    shiftTripleCount T B + 2 * shiftCount B z +
      thirteenDeficit (B.card : ZMod 27) ≤ 13 * B.card := by
  classical
  obtain ⟨W, e, D, hmap, _, _, _, hz'⟩ :=
    exists_transverse_cube_coordinates T u v w z huvw hspan hz
  let : Fintype W := Fintype.ofFinite W
  let f := e.toAddEquiv
  have hcard : D.card = 11 := by
    simpa only [cubeHorizontal, Finset.card_map, hT] using congrArg Finset.card hmap
  have hocc (a b c : Fin 28) :
      thirteenDeficit ((a.val + b.val + c.val : ℕ) : ZMod 27) ≤
        elevenDeficit (a.val : ZMod 27) + elevenDeficit (b.val : ZMod 27) +
          elevenDeficit (c.val : ZMod 27) + 2 * spread a.val b.val c.val := by
    fin_cases a <;> (revert b c; decide +kernel)
  rw [← hmap, shiftTripleCount_liftProductShift, shiftCount_eq_sum_productFibers f B z _ hz',
    card_eq_sum_productFibers f B, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hsum : thirteenDeficit (↑(∑ c : W, (productFiber f B c).card) : ZMod 27) ≤
      ∑ c : W, thirteenDeficit ((productFiber f B c).card : ZMod 27) := by
    rw [Nat.cast_sum]
    exact Finset.le_sum_of_subadditive _ (by decide) hsub univ _
  refine (Nat.add_le_add_left hsum _).trans ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun c _ => transverse_fiber_upper D (productFiber f B c) 11 2
    (fun m => elevenDeficit (m : ZMod 27)) thirteenDeficit
    (fun C => eleven_cube_upper D C hcard) hocc

/-- A nine-shift cube and two further pairs, with the fifth direction transverse. -/
private theorem thirteen_transverse_fifth_upper {n : ℕ}
    (S B : Finset (Ambient n)) (hS : S.card = 9) (hB : B.card < 3 ^ n) (hn : 2 ≤ n)
    (hneg : ∀ a ∈ S, -a ∈ S) (hzero : 0 ∈ S)
    (u v w y z : Ambient n) (huvw : LinearIndependent F ![u, v, w])
    (hu : u ∈ S) (hv : v ∈ S) (hw : w ∈ S)
    (hspan : ∀ a ∈ S, a ∈ Submodule.span F (Set.range ![u, v, w]))
    (hy : y ∉ Submodule.span F (Set.range ![u, v, w]))
    (hInside : ∀ a ∈ S, shiftCount B y ≤ shiftCount B a)
    (hzy : shiftCount B z ≤ shiftCount B y) :
    shiftTripleCount S B + 2 * shiftCount B y + 2 * shiftCount B z +
      thirteenDeficit (B.card : ZMod 27) ≤ 13 * B.card := by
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
  let E := e a + e b + e c + e d
  let f := e y
  let r : ZMod 27 := B.card
  let Q := fourDirectionDeficit r
  have he (p : Ambient n) : shiftCount B p + e p = B.card :=
    Nat.add_sub_of_le (shiftCount_le_card B p)
  have hQ : Q ≤ e a + e b + e d + f := by
    have four (p : Ambient n) (hp : p ∈ S) (hpP : p ∉ P) :
        Q ≤ e a + e b + e p + f := by
      have hind := independent_three hab hpP
      have hy' : y ∉ Submodule.span F (Set.range ![a, b, p]) := by
        intro h
        apply hy
        refine (Submodule.span_le.mpr ?_) h
        rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact hspan a haS
        · exact hspan b hbS
        · exact hspan p hp
      have hind' : LinearIndependent F ![a, b, p, y] := by
        convert hind.finSnoc hy' using 1
        funext i
        fin_cases i <;> rfl
      have h := four_direction_upper B a b p y hind'
      change _ + Q ≤ _ at h
      have := he a
      have := he b
      have := he p
      have := he y
      dsimp only [f]
      omega
    rcases hextend with hcP | hdP
    · have hcd : e c ≤ e d := Nat.sub_le_sub_left (hcmax d hdS (fun h => hd (h23 h))) _
      exact (four c hcS hcP).trans (by omega)
    · exact four d hdS hdP
  have haf : e a ≤ f := Nat.sub_le_sub_left (hInside a haS) _
  have hbf : e b ≤ f := Nat.sub_le_sub_left (hInside b hbS) _
  have hdf : e d ≤ f := Nat.sub_le_sub_left (hInside d hdS) _
  have hfz : f ≤ e z := Nat.sub_le_sub_left hzy _
  have hca : e a ≤ e c := by
    change B.card - shiftCount B a ≤ B.card - shiftCount B c
    apply Nat.sub_le_sub_left
    exact hamax c hcS
      (fun h => hc (h12 (h01 h)))
  have hcb : e b ≤ e c := by
    change B.card - shiftCount B b ≤ B.card - shiftCount B c
    apply Nat.sub_le_sub_left
    exact hbmax c hcS
      (fun h => hc (h12 h))
  have htotal : shiftTripleCount S B + 2 * E = 9 * B.card := by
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
    dsimp only [E]
    omega
  have hnine := nine_orderedTriples_add_deficit_le hn hB S B hS rfl
  have hmod : (r.val : ZMod 9) = (B.card : ZMod 9) := by
    apply ZMod.val_injective 9
    simp only [r, ZMod.val_natCast]
    exact Nat.mod_mod_of_dvd _ (by decide)
  have hD : thirteenDeficit r ≤ 2 * E + 4 * f := by
    by_cases hf : thirteenDeficit r ≤ 4 * f
    · omega
    have hbound := (by decide +kernel : ∀ s : ZMod 27, thirteenDeficit s ≤ 56) r
    have hsmall : f < 14 := by omega
    have hfinite := (by decide +kernel : ∀ (s : ZMod 27) (k : Fin 14),
      fourDirectionDeficit s ≤ 4 * k.val → 4 * k.val < thirteenDeficit s →
      thirteenDeficit s ≤ max (deficitNine (s.val : ZMod 9) + 4 * k.val)
        (2 * fourDirectionDeficit s + 2 * k.val +
          2 * ((fourDirectionDeficit s + 1) / 2 - k.val))) r ⟨f, hsmall⟩
    have hfourf : Q ≤ 4 * f := by omega
    have hfstrict : 4 * f < thirteenDeficit r := by omega
    have h := hfinite hfourf hfstrict
    change thirteenDeficit r ≤ max (deficitNine (r.val : ZMod 9) + 4 * f)
      (2 * Q + 2 * f + 2 * ((Q + 1) / 2 - f)) at h
    rw [hmod] at h
    have hceil : (Q + 1) / 2 ≤ e c + f := by omega
    dsimp only [E] at htotal ⊢
    omega
  have hyScore := he y
  have hzScore := he z
  change _ + f = _ at hyScore
  change _ + thirteenDeficit r ≤ _
  omega

private theorem thirteen_upper {n : ℕ} (A B : Finset (Ambient n)) (hA : A.card = 13)
    (hB : B.card < 3 ^ n) (hn : 2 ≤ n) :
    shiftTripleCount A B + thirteenDeficit (B.card : ZMod 27) ≤ 13 * B.card := by
  classical
  obtain ⟨u, v, w, x, y, S, hS, hT, hmembers, hnegS, hzeroS, hquad, hpairs,
    hInside, hymax, hrank⟩ := exists_five_greedy_pairs A B (by omega)
  let T := adjoinOpposite S y
  have hST : S ⊆ T := subset_adjoin _ _
  have hTcard : T.card = 11 := hT
  obtain ⟨z, hzA, hzT, hzmax⟩ := choose_shift A B T (by omega)
  have hzy : shiftCount B z ≤ shiftCount B y := hymax z hzA fun h => hzT (hST h)
  have hInsideT (a : Ambient n) (ha : a ∈ T) : shiftCount B z ≤ shiftCount B a := by
    simp only [T, adjoinOpposite, Finset.mem_insert] at ha
    rcases ha with rfl | rfl | ha
    · exact hzy
    · simpa only [shiftCount_neg] using hzy
    · exact hzy.trans (hInside a ha)
  have hcompare := shiftTripleCount_le_of_threshold A T B _ hzmax hInsideT
  rw [hA, hTcard] at hcompare
  have hle : shiftTripleCount A B ≤ shiftTripleCount T B + 2 * shiftCount B z := by omega
  refine (Nat.add_le_add_right hle _).trans ?_
  let r : ZMod 27 := B.card
  change shiftTripleCount T B + 2 * shiftCount B z + thirteenDeficit r ≤ _
  have hsub : ∀ a b : ZMod 27,
      thirteenDeficit (a + b) ≤ thirteenDeficit a + thirteenDeficit b := by
    decide +kernel
  have cube_case (a b c : Ambient n) (habc : LinearIndependent F ![a, b, c])
      (hspan : ∀ p ∈ T, p ∈ Submodule.span F (Set.range ![a, b, c])) :
      shiftTripleCount T B + 2 * shiftCount B z + thirteenDeficit r ≤ 13 * B.card := by
    by_cases hzspan : z ∈ Submodule.span F (Set.range ![a, b, c])
    · have hnegT : ∀ p ∈ T, -p ∈ T := adjoin_neg_closed hnegS
      have hzeroT : 0 ∈ T := hST hzeroS
      have hU : (adjoinOpposite T z).card = 13 := by
        rw [card_adjoin_opposite hnegT hzeroT hzT, hTcard]
      have h := cube_span_upper _ B hU a b c habc
        (adjoin_subset_submodule _ hspan hzspan) thirteenDeficit (by decide)
        hsub thirteen_cube_upper
      rw [shiftTripleCount_eq_sum_shiftCount, sum_adjoin_opposite hnegT hzeroT hzT,
        shiftCount_neg, ← shiftTripleCount_eq_sum_shiftCount] at h
      change _ + thirteenDeficit r ≤ _ at h
      omega
    · exact thirteen_transverse_upper T B hT a b c z habc hspan hzspan hsub
  change shiftTripleCount T B = _ at hpairs
  rcases hrank with hLI | ⟨a, b, c, habc, haS, hbS, hcS, hspan⟩ | ⟨a, b, c, habc, hspan⟩
  · let e := fun a : Ambient n => B.card - shiftCount B a
    have he (a : Ambient n) : shiftCount B a + e a = B.card :=
      Nat.add_sub_of_le (shiftCount_le_card B a)
    have hu : e u ≤ e y := Nat.sub_le_sub_left (hInside u (hmembers 0)) _
    have hv : e v ≤ e y := Nat.sub_le_sub_left (hInside v (hmembers 1)) _
    have hw : e w ≤ e y := Nat.sub_le_sub_left (hInside w (hmembers 2)) _
    have hx : e x ≤ e y := Nat.sub_le_sub_left (hInside x (hmembers 3)) _
    have hyz : e y ≤ e z := Nat.sub_le_sub_left hzy _
    have hfour := four_direction_upper B u v w x hLI
    change _ + fourDirectionDeficit r ≤ _ at hfour
    have hround := (by decide +kernel : ∀ s : ZMod 27, thirteenDeficit s ≤
      2 * fourDirectionDeficit s + 4 * ((fourDirectionDeficit s + 3) / 4)) r
    have := he u
    have := he v
    have := he w
    have := he x
    have := he y
    have := he z
    omega
  · by_cases hyspan : y ∈ Submodule.span F (Set.range ![a, b, c])
    · exact cube_case a b c habc (adjoin_subset_submodule _ hspan hyspan)
    · rw [hpairs]
      exact thirteen_transverse_fifth_upper S B hS hB hn hnegS hzeroS
        a b c y z habc haS hbS hcS hspan hyspan hInside hzy
  · exact cube_case a b c habc hspan

private def cubeThirteenShifts : Finset Cube :=
  insertOppositePair cubeElevenShifts (cubeFirst + cubeThird)

/-- Exact ordered additive-triple maximum for thirteen shifts at every residue modulo twenty-seven. -/
theorem result_thirteen {n t : ℕ} (hn : 4 ≤ n) (ht : t < 3 ^ n) :
    IsGreatest
      {k : ℕ | ∃ A B : Finset (Fin n → ZMod 3), A.card = 13 ∧ B.card = t ∧
        ((A ×ˢ B ×ˢ B).filter fun p => p.1 + p.2.1 = p.2.2).card = k}
      (13 * (t - t % 27) + (t % 27) ^ 2 -
        14 * max (t % 27 - 9) (2 * (t % 27) - 27)) := by
  have h := (by decide +kernel : ∀ r : ZMod 27,
    r.val ^ 2 + thirteenDeficit r = 13 * r.val + 14 * omittedMin r.val) (t : ZMod 27)
  rw [ZMod.val_natCast, omittedMin] at h
  have hformula : 13 * t - thirteenDeficit (t : ZMod 27) =
      13 * (t - t % 27) + (t % 27) ^ 2 -
        14 * max (t % 27 - 9) (2 * (t % 27) - 27) := by
    have := Nat.mod_le t 27
    omega
  rw [← hformula]
  constructor
  · have hR := (by decide +kernel : ∀ r : ZMod 27,
      (cubeInitialSegment r.val).card = r.val ∧
        shiftTripleCount cubeThirteenShifts (cubeInitialSegment r.val) + thirteenDeficit r =
          13 * r.val) (t : ZMod 27)
    rw [ZMod.val_natCast] at hR
    obtain ⟨A, B, hA, hB, hscore⟩ :=
      exists_lifted_cube_attainment (by omega) ht cubeThirteenShifts _ hR.1
    have hcard : cubeThirteenShifts.card = 13 := by decide
    rw [hcard] at hA hscore
    refine ⟨A, B, hA, hB, ?_⟩
    change shiftTripleCount A B = _
    omega
  · rintro k ⟨A, B, hA, hB, rfl⟩
    change shiftTripleCount A B ≤ _
    have h := thirteen_upper A B hA (hB ▸ ht) (by omega)
    rw [hB] at h
    exact Nat.le_sub_of_add_le h

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum
