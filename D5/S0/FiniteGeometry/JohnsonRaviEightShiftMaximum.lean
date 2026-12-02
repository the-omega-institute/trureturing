/- GID: D5/S0/FiniteGeometry/JohnsonRaviEightShiftMaximum
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviEightShiftMaximum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp ternary additive-triple maximum for eight shifts. -/

import D5.S0.FiniteGeometry.JohnsonRaviSevenShiftMaximum

/-! # The mixed ternary additive-triple maximum for eight shifts

Zero, three opposite pairs and one further shift bound the ordered count.
Plane, cube and rank-four coset estimates give a subadditive deficit.
Full plane cosets and a partial row stack attain the bound.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum

open scoped BigOperators
open Finset Module

/-- The sharp eight-shift deficit on occupancies modulo nine. -/
private def deficitEight (r : ZMod 9) : ℕ :=
  (![0, 7, 12, 15, 17, 17, 15, 12, 7] : Fin 9 → ℕ) ⟨r.val, ZMod.val_lt r⟩

private theorem deficitEight_subadditive (a b : ZMod 9) :
    deficitEight (a + b) ≤ deficitEight a + deficitEight b :=
  (by decide +kernel : ∀ x y : ZMod 9,
    deficitEight (x + y) ≤ deficitEight x + deficitEight y) a b

private theorem deficitEight_sum_le {ι : Type*} (I : Finset ι) (m : ι → ℕ) :
    deficitEight (↑(∑ i ∈ I, m i) : ZMod 9) ≤ ∑ i ∈ I, deficitEight (m i : ZMod 9) := by
  rw [Nat.cast_sum]
  exact Finset.le_sum_of_subadditive _ (by decide) deficitEight_subadditive I _

private theorem eight_occupancy_identity (m : ℕ) (hm : m ≤ 9) :
    8 * m + sixShiftOmittedMin m = m ^ 2 + deficitEight (m : ZMod 9) :=
  (by decide +kernel : ∀ k : Fin 10,
    8 * k.val + sixShiftOmittedMin k.val = k.val ^ 2 + deficitEight (k.val : ZMod 9))
      ⟨m, by omega⟩

private theorem score_eight_eq_formula (t : ℕ) :
    8 * t - deficitEight (t : ZMod 9) =
      8 * (t - t % 9) + (t % 9) ^ 2 - max 0 (max (t % 9 - 3) (2 * (t % 9) - 9)) := by
  have h := eight_occupancy_identity (t % 9) (by omega)
  rw [ZMod.natCast_mod, sixShiftOmittedMin] at h
  have ht : 8 * t = 8 * (t - t % 9) + 8 * (t % 9) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.mod_le t 9)]
  rw [zero_max]
  omega

section PairSets
variable {G : Type*} [AddGroup G] [DecidableEq G]

/-- Adjoin a direction and its negative. -/
abbrev insertOppositePair (S : Finset G) (u : G) : Finset G := insert u (insert (-u) S)

/-- Opposite-pair insertion preserves closure under negation. -/
theorem neg_mem_insertOppositePair {S : Finset G} {u a : G}
    (hS : ∀ b ∈ S, -b ∈ S) (ha : a ∈ insertOppositePair S u) :
    -a ∈ insertOppositePair S u := by
  simp only [insertOppositePair, Finset.mem_insert] at ha ⊢
  rcases ha with rfl | rfl | ha
  · exact Or.inr (Or.inl rfl)
  · simp
  · exact Or.inr (Or.inr (hS _ ha))

/-- Sum after adjoining two distinct directions absent from the original set. -/
theorem sum_insertOppositePair {S : Finset G} {u : G}
    (hu : u ∉ S) (hneg : -u ∉ S) (hne : u ≠ -u) (score : G → ℕ) :
    (∑ a ∈ insertOppositePair S u, score a) = score u + score (-u) + ∑ a ∈ S, score a := by
  rw [insertOppositePair, Finset.sum_insert (by simp [hne, hu]), Finset.sum_insert hneg,
    Nat.add_assoc]

private def addPair (S : Finset G) (u : G) : Finset G := insertOppositePair S u
private def onePair (u : G) : Finset G := addPair {0} u
private def twoPairs (u v : G) : Finset G := addPair (onePair u) v
private def threePairs (u v w : G) : Finset G := addPair (twoPairs u v) w

private theorem neg_mem_addPair {S : Finset G} {u a : G}
    (hS : ∀ b ∈ S, -b ∈ S) (ha : a ∈ addPair S u) : -a ∈ addPair S u :=
  neg_mem_insertOppositePair hS ha

private theorem neg_mem_onePair (u a : G) (ha : a ∈ onePair u) : -a ∈ onePair u :=
  neg_mem_addPair (by simp) ha

private theorem neg_mem_twoPairs (u v a : G) (ha : a ∈ twoPairs u v) : -a ∈ twoPairs u v :=
  neg_mem_addPair (neg_mem_onePair u) ha

private theorem card_addPair_le (S : Finset G) (u : G) : (addPair S u).card ≤ S.card + 2 := by
  unfold addPair
  calc
    _ ≤ (insert (-u) S).card + 1 := Finset.card_insert_le _ _
    _ ≤ _ := by have := Finset.card_insert_le (-u) S; omega

private theorem sum_addPair {S : Finset G} {u : G}
    (hS : ∀ b ∈ S, -b ∈ S) (hu : u ∉ S) (hne : u ≠ -u)
    (score : G → ℕ) :
    (∑ a ∈ addPair S u, score a) = score u + score (-u) + ∑ a ∈ S, score a :=
  sum_insertOppositePair hu (fun h => hu (by simpa using hS _ h)) hne score

private theorem card_addPair {S : Finset G} {u : G}
    (hS : ∀ b ∈ S, -b ∈ S) (hu : u ∉ S) (hne : u ≠ -u) :
    (addPair S u).card = S.card + 2 := by
  simpa [Nat.add_comm] using sum_addPair hS hu hne (fun _ => 1)

private theorem onePair_card_le (u : G) : (onePair u).card ≤ 3 :=
  (card_addPair_le _ _).trans (by simp)

private theorem twoPairs_card_le (u v : G) : (twoPairs u v).card ≤ 5 :=
  (card_addPair_le _ _).trans (by have := onePair_card_le u; omega)

private theorem threePairs_card_le (u v w : G) : (threePairs u v w).card ≤ 7 :=
  (card_addPair_le _ _).trans (by have := twoPairs_card_le u v; omega)

private theorem threePairs_contains_zero (u v w : G) : 0 ∈ threePairs u v w := by
  simp [threePairs, twoPairs, onePair, addPair]

end PairSets

/-- Charge zero and the first three opposite pairs at their own scores,
then use the fourth direction as the threshold for the remaining shifts. -/
private theorem select_four_directions_of_card_gt_seven {n : ℕ}
    (A B : Finset (Ambient n)) (hA : 7 < A.card) :
    ∃ u v w x : Ambient n,
      LinearIndependent F ![u, v] ∧ w ∉ twoPairs u v ∧ x ∉ threePairs u v w ∧
      (∑ a ∈ A, shiftCount B a) ≤
        B.card + 2 * shiftCount B u + 2 * shiftCount B v +
          2 * shiftCount B w + (A.card - 7) * shiftCount B x := by
  classical
  have hnonzero : (A.erase 0).Nonempty := by
    rw [Finset.erase_eq]
    apply Finset.sdiff_nonempty_of_card_lt_card
    simp
    omega
  obtain ⟨u, hu, hu_max, v, hv, hv_max⟩ := select_two_directions A B hnonzero (by omega)
  have hu0 := (Finset.mem_erase.mp hu).1
  have hvA := (Finset.mem_sdiff.mp hv).1
  have hvE : v ∉ onePair u := by simpa [onePair, addPair, or_comm, or_left_comm, or_assoc] using
    (Finset.mem_sdiff.mp hv).2
  have hv0 : v ≠ 0 := fun h => hvE (by simp [onePair, addPair, h])
  have hvu : v ≠ u := fun h => hvE (by simp [onePair, addPair, h])
  have hvneg : v ≠ -u := fun h => hvE (by simp [onePair, addPair, h])
  have hwrest : (A \ twoPairs u v).Nonempty :=
    Finset.sdiff_nonempty_of_card_lt_card ((twoPairs_card_le u v).trans_lt (by omega))
  obtain ⟨w, hw, hw_max⟩ := (A \ twoPairs u v).exists_max_image (shiftCount B) hwrest
  obtain ⟨hwA, hwD⟩ := Finset.mem_sdiff.mp hw
  have hw0 : w ≠ 0 := fun h => hwD (by simp [twoPairs, onePair, addPair, h])
  have hxrest : (A \ threePairs u v w).Nonempty :=
    Finset.sdiff_nonempty_of_card_lt_card ((threePairs_card_le u v w).trans_lt (by omega))
  obtain ⟨x, hx, hx_max⟩ := (A \ threePairs u v w).exists_max_image (shiftCount B) hxrest
  obtain ⟨hxA, hxD⟩ := Finset.mem_sdiff.mp hx
  have hx0 : x ≠ 0 := fun h => hxD (h ▸ threePairs_contains_zero u v w)
  have hxu := hu_max x (Finset.mem_erase.mpr ⟨hx0, hxA⟩)
  have hxv := hv_max x (Finset.mem_sdiff.mpr ⟨hxA, fun h => hxD (by
    simp only [threePairs, twoPairs, onePair, addPair, Finset.mem_insert,
      Finset.mem_singleton] at h ⊢
    tauto)⟩)
  have hxw := hw_max x (Finset.mem_sdiff.mpr ⟨hxA, fun h => hxD (by
    simp only [threePairs, addPair, Finset.mem_insert]
    exact Or.inr (Or.inr h))⟩)
  have hxcard : shiftCount B x ≤ B.card := by simpa using shiftCount_le_zero B x
  refine ⟨u, v, w, x, linearIndependent_of_ne_zero_of_ne_of_ne_neg hu0 hv0 hvu hvneg,
    hwD, hxD, ?_⟩
  let score := fun a => shiftCount B a - shiftCount B x
  have hbound := sum_scores_le_of_threshold A (threePairs u v w)
    (shiftCount B) (shiftCount B x) fun a ha haD =>
      hx_max a (Finset.mem_sdiff.mpr ⟨ha, haD⟩)
  change (∑ a ∈ A, shiftCount B a) ≤ A.card * shiftCount B x +
    ∑ a ∈ threePairs u v w, score a at hbound
  have hcharge : A.card * shiftCount B x =
      (A.card - 7) * shiftCount B x + 7 * shiftCount B x := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : 7 ≤ A.card)]
  have hzero : ∀ b ∈ ({0} : Finset (Ambient n)), -b ∈ ({0} : Finset (Ambient n)) := by simp
  rw [threePairs, sum_addPair (neg_mem_twoPairs u v) hwD (nonzero_ne_neg hw0),
    twoPairs, sum_addPair (neg_mem_onePair u) hvE (nonzero_ne_neg hv0),
    onePair, sum_addPair hzero (by simpa using hu0) (nonzero_ne_neg hu0),
    Finset.sum_singleton, hcharge] at hbound
  dsimp [score] at hbound
  rw [shiftCount_zero, shiftCount_neg, shiftCount_neg, shiftCount_neg] at hbound
  omega

private theorem select_four_directions {n : ℕ} (A B : Finset (Ambient n)) (hA : A.card = 8) :
    ∃ u v w x : Ambient n,
      LinearIndependent F ![u, v] ∧ w ∉ twoPairs u v ∧ x ∉ threePairs u v w ∧
      (∑ a ∈ A, shiftCount B a) ≤
        B.card + 2 * shiftCount B u + 2 * shiftCount B v +
          2 * shiftCount B w + shiftCount B x := by
  simpa only [hA, show 8 - 7 = 1 by decide, one_mul] using
    select_four_directions_of_card_gt_seven A B (by omega)

/-- Nine shifts are dominated by zero and four complete opposite pairs. -/
theorem select_nine_symmetric_shifts {n : ℕ} (A B : Finset (Ambient n)) (hA : A.card = 9) :
    ∃ (S : Finset (Ambient n)) (u v w x : Ambient n),
      S.card = 9 ∧ u ∈ S ∧ v ∈ S ∧ w ∈ S ∧ x ∈ S ∧
      shiftTripleCount A B ≤ shiftTripleCount S B ∧
      shiftTripleCount S B = B.card + 2 * shiftCount B u + 2 * shiftCount B v +
        2 * shiftCount B w + 2 * shiftCount B x := by
  classical
  obtain ⟨u, v, w, x, huv, hw, hx, hselect⟩ :=
    select_four_directions_of_card_gt_seven A B (by omega)
  have hu₀ : u ≠ 0 := by simpa using huv.ne_zero 0
  have hv₀ : v ≠ 0 := by simpa using huv.ne_zero 1
  have hw₀ : w ≠ 0 := fun h => hw (by simp [h, twoPairs, onePair, addPair])
  have hx₀ : x ≠ 0 := fun h => hx (h ▸ threePairs_contains_zero u v w)
  have hv : v ∉ onePair u := by
    have hind := (LinearIndependent.pair_iff' (K := F) hu₀).mp huv
    simp only [onePair, addPair, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨by simpa using (hind 1).symm, by simpa using (hind (-1)).symm, hv₀⟩
  have hzero : ∀ b ∈ ({0} : Finset (Ambient n)), -b ∈ ({0} : Finset (Ambient n)) := by simp
  have hu : u ∉ ({0} : Finset (Ambient n)) := by simpa using hu₀
  have hthree : ∀ b ∈ threePairs u v w, -b ∈ threePairs u v w :=
    fun _ hb => neg_mem_addPair (neg_mem_twoPairs u v) hb
  let S := addPair (threePairs u v w) x
  have hS : S.card = 9 := by
    dsimp only [S]
    rw [card_addPair hthree hx (nonzero_ne_neg hx₀), threePairs,
      card_addPair (neg_mem_twoPairs u v) hw (nonzero_ne_neg hw₀), twoPairs,
      card_addPair (neg_mem_onePair u) hv (nonzero_ne_neg hv₀), onePair,
      card_addPair hzero hu (nonzero_ne_neg hu₀), Finset.card_singleton]
  have hSscore : shiftTripleCount S B = B.card + 2 * shiftCount B u + 2 * shiftCount B v +
      2 * shiftCount B w + 2 * shiftCount B x := by
    dsimp only [S]
    rw [shiftTripleCount_eq_sum_shiftCount, sum_addPair hthree hx (nonzero_ne_neg hx₀),
      threePairs, sum_addPair (neg_mem_twoPairs u v) hw (nonzero_ne_neg hw₀), twoPairs,
      sum_addPair (neg_mem_onePair u) hv (nonzero_ne_neg hv₀), onePair,
      sum_addPair hzero hu (nonzero_ne_neg hu₀), Finset.sum_singleton]
    simp only [shiftCount_zero, shiftCount_neg]
    omega
  simp only [hA, show 9 - 7 = 2 by decide] at hselect
  have hcompare : shiftTripleCount A B ≤ shiftTripleCount S B := by
    rw [shiftTripleCount_eq_sum_shiftCount, hSscore]
    exact hselect
  refine ⟨S, u, v, w, x, hS, ?_, ?_, ?_, ?_, hcompare, hSscore⟩ <;>
    simp [S, threePairs, twoPairs, onePair, addPair]

/-- The six- and seven-shift horizontal deficits from the omitted-shift bound. -/
private def horizontalDeficit (s : ℕ) (r : ZMod 9) : ℕ :=
  s * r.val + (9 - s) * sixShiftOmittedMin r.val - r.val ^ 2

private theorem horizontal_occupancy_identity (s m : ℕ) (hs : s = 6 ∨ s = 7) (hm : m ≤ 9) :
    s * m + (9 - s) * sixShiftOmittedMin m = m ^ 2 + horizontalDeficit s (m : ZMod 9) := by
  rcases hs with rfl | rfl
  · exact (by decide +kernel : ∀ k : Fin 10, 6 * k.val + (9 - 6) * sixShiftOmittedMin k.val =
      k.val ^ 2 + horizontalDeficit 6 (k.val : ZMod 9)) ⟨m, by omega⟩
  · exact (by decide +kernel : ∀ k : Fin 10, 7 * k.val + (9 - 7) * sixShiftOmittedMin k.val =
      k.val ^ 2 + horizontalDeficit 7 (k.val : ZMod 9)) ⟨m, by omega⟩

private theorem plane_omitted_upper (A C : Finset Plane) (hzero : 0 ∈ A)
    (hA : A.card = 6 ∨ A.card = 7) :
    shiftTripleCount A C + horizontalDeficit A.card (C.card : ZMod 9) ≤ A.card * C.card := by
  have h := shiftTripleCount_plane_add_omittedMin_le A C hzero
  have hid := horizontal_occupancy_identity A.card C.card hA (C.card_le_univ.trans_eq card_plane)
  omega

private theorem plane_eight_upper (A C : Finset Plane) (hzero : 0 ∈ A) (hA : A.card = 8) :
    shiftTripleCount A C + deficitEight (C.card : ZMod 9) ≤ 8 * C.card := by
  have h := shiftTripleCount_plane_add_omittedMin_le A C hzero
  rw [hA] at h
  have hid := eight_occupancy_identity C.card (C.card_le_univ.trans_eq card_plane)
  omega

/-- The two distinguished plane axes are a five-element set of shifts. -/
private theorem twoPairs_plane_card : (twoPairs firstShift secondShift).card = 5 := by decide

private theorem twoPairs_plane_score (C : Finset Plane) :
    (∑ a ∈ twoPairs firstShift secondShift, shiftCount C a) = planeScore 5 C := by
  rw [twoPairs, sum_addPair (neg_mem_onePair firstShift) (by decide) (by decide),
    onePair, sum_addPair (by simp) (by decide) (by decide), Finset.sum_singleton]
  simp only [planeScore, shiftCount_zero, shiftCount_neg]
  omega

private theorem threePairs_plane_card (d : Plane) (hd : d ∉ twoPairs firstShift secondShift) :
    (threePairs firstShift secondShift d).card = 7 := by
  have hne := (by decide : ∀ a : Plane, a ∉ twoPairs firstShift secondShift → a ≠ -a) d hd
  rw [threePairs, card_addPair (neg_mem_twoPairs firstShift secondShift) hd hne,
    twoPairs_plane_card]

private theorem threePairs_plane_score (C : Finset Plane) (d : Plane)
    (hd : d ∉ twoPairs firstShift secondShift) :
    (∑ a ∈ threePairs firstShift secondShift d, shiftCount C a) =
      planeScore 5 C + 2 * shiftCount C d := by
  have hne := (by decide : ∀ a : Plane, a ∉ twoPairs firstShift secondShift → a ≠ -a) d hd
  rw [threePairs, sum_addPair (neg_mem_twoPairs firstShift secondShift) hd hne,
    twoPairs_plane_score, shiftCount_neg]
  omega

private theorem plane_horizontal_six (C : Finset Plane) (d : Plane)
    (hd : d ∉ twoPairs firstShift secondShift) :
    planeScore 5 C + shiftCount C d + horizontalDeficit 6 (C.card : ZMod 9) ≤ 6 * C.card := by
  let A := insert d (twoPairs firstShift secondShift)
  have hA : A.card = 6 := by rw [Finset.card_insert_of_notMem hd, twoPairs_plane_card]
  have hz : 0 ∈ A := by simp [A, twoPairs, onePair, addPair]
  have h := plane_omitted_upper A C hz (Or.inl hA)
  rw [hA, shiftTripleCount_eq_sum_shiftCount, Finset.sum_insert hd, twoPairs_plane_score] at h
  omega

private theorem plane_horizontal_seven (C : Finset Plane) (d : Plane)
    (hd : d ∉ twoPairs firstShift secondShift) :
    planeScore 5 C + 2 * shiftCount C d + horizontalDeficit 7 (C.card : ZMod 9) ≤ 7 * C.card := by
  have h := plane_omitted_upper (threePairs firstShift secondShift d) C
    (threePairs_contains_zero _ _ _) (Or.inr (threePairs_plane_card d hd))
  rw [threePairs_plane_card d hd, shiftTripleCount_eq_sum_shiftCount,
    threePairs_plane_score C d hd] at h
  exact h

private theorem planeScoreEight_upper (C : Finset Plane) (d f : Plane)
    (hd : d ∉ twoPairs firstShift secondShift)
    (hf : f ∉ threePairs firstShift secondShift d) :
    C.card + 2 * shiftCount C firstShift + 2 * shiftCount C secondShift +
      2 * shiftCount C d + shiftCount C f + deficitEight (C.card : ZMod 9) ≤ 8 * C.card := by
  let A := insert f (threePairs firstShift secondShift d)
  have hA : A.card = 8 := by rw [Finset.card_insert_of_notMem hf, threePairs_plane_card d hd]
  have hz : 0 ∈ A := Finset.mem_insert_of_mem (threePairs_contains_zero _ _ _)
  have h := plane_eight_upper A C hz hA
  rw [shiftTripleCount_eq_sum_shiftCount, Finset.sum_insert hf, threePairs_plane_score C d hd] at h
  simp only [planeScore] at h
  omega

/-- Seven horizontal shifts and a single crossing shift. -/
private theorem cube_seven_one_occupancy (a b c : Fin 10) :
    min a.val b.val + min b.val c.val + min c.val a.val +
      deficitEight ((a.val + b.val + c.val : ℕ) : ZMod 9) ≤
        a.val + b.val + c.val + horizontalDeficit 7 (a.val : ZMod 9) +
          horizontalDeficit 7 (b.val : ZMod 9) + horizontalDeficit 7 (c.val : ZMod 9) :=
  (by decide +kernel : ∀ a b c : Fin 10,
    min a.val b.val + min b.val c.val + min c.val a.val +
      deficitEight ((a.val + b.val + c.val : ℕ) : ZMod 9) ≤
        a.val + b.val + c.val + horizontalDeficit 7 (a.val : ZMod 9) +
          horizontalDeficit 7 (b.val : ZMod 9) + horizontalDeficit 7 (c.val : ZMod 9)) a b c

/-- Six horizontal shifts and an opposite pair of crossing shifts. -/
private theorem cube_six_two_occupancy (a b c : Fin 10) :
    2 * (min a.val b.val + min b.val c.val + min c.val a.val) +
      deficitEight ((a.val + b.val + c.val : ℕ) : ZMod 9) ≤
        2 * (a.val + b.val + c.val) + horizontalDeficit 6 (a.val : ZMod 9) +
          horizontalDeficit 6 (b.val : ZMod 9) + horizontalDeficit 6 (c.val : ZMod 9) :=
  (by decide +kernel : ∀ a b c : Fin 10,
    2 * (min a.val b.val + min b.val c.val + min c.val a.val) +
      deficitEight ((a.val + b.val + c.val : ℕ) : ZMod 9) ≤
        2 * (a.val + b.val + c.val) + horizontalDeficit 6 (a.val : ZMod 9) +
          horizontalDeficit 6 (b.val : ZMod 9) + horizontalDeficit 6 (c.val : ZMod 9)) a b c

private theorem cube_horizontal_shift (C : Finset Cube) (d : Plane) :
    shiftCount C (d, 0) =
      shiftCount (cubeSlice C 0) d + shiftCount (cubeSlice C 1) d +
        shiftCount (cubeSlice C 2) d := by
  rw [shiftCount_eq_sum_productFibers (AddEquiv.refl Cube) C (d, 0) d rfl, ternary_sum]
  rfl

private theorem cube_seven_one_upper (C : Finset Cube) (d : Plane)
    (hd : d ∉ twoPairs firstShift secondShift) :
    C.card + 2 * shiftCount C cubeFirst + 2 * shiftCount C cubeSecond +
      2 * shiftCount C (d, 0) + shiftCount C cubeThird + deficitEight (C.card : ZMod 9) ≤
        8 * C.card := by
  let S := cubeSlice C
  have hS (z : F) : (S z).card < 10 :=
    ((S z).card_le_univ.trans_eq card_plane).trans_lt (by decide)
  have hocc := cube_seven_one_occupancy
    ⟨(S 0).card, hS 0⟩ ⟨(S 1).card, hS 1⟩ ⟨(S 2).card, hS 2⟩
  have h0 := plane_horizontal_seven (S 0) d hd
  have h1 := plane_horizontal_seven (S 1) d hd
  have h2 := plane_horizontal_seven (S 2) d hd
  have hthird := cubeThird_le_pairwise_min C
  rw [cube_horizontal_score C, cube_horizontal_shift C d, cube_card_eq_slices C]
  dsimp only [S] at hocc h0 h1 h2
  omega

private theorem cube_six_two_upper (C : Finset Cube) (d : Plane)
    (hd : d ∉ twoPairs firstShift secondShift) :
    C.card + 2 * shiftCount C cubeFirst + 2 * shiftCount C cubeSecond +
      2 * shiftCount C cubeThird + shiftCount C (d, 0) + deficitEight (C.card : ZMod 9) ≤
        8 * C.card := by
  let S := cubeSlice C
  have hS (z : F) : (S z).card < 10 :=
    ((S z).card_le_univ.trans_eq card_plane).trans_lt (by decide)
  have hocc := cube_six_two_occupancy
    ⟨(S 0).card, hS 0⟩ ⟨(S 1).card, hS 1⟩ ⟨(S 2).card, hS 2⟩
  have h0 := plane_horizontal_six (S 0) d hd
  have h1 := plane_horizontal_six (S 1) d hd
  have h2 := plane_horizontal_six (S 2) d hd
  have hthird := cubeThird_le_pairwise_min C
  rw [cube_horizontal_score C, cube_horizontal_shift C d, cube_card_eq_slices C]
  dsimp only [S] at hocc h0 h1 h2
  omega

private def overlap (d : Plane) (A B : Finset Plane) : ℕ :=
  (A.map (Equiv.addLeft d).toEmbedding ∩ B).card

private theorem overlap_eq_card_filter (d : Plane) (A B : Finset Plane) :
    overlap d A B = (A.filter fun p => d + p ∈ B).card := by
  unfold overlap
  rw [← Finset.card_map (s := A.filter fun p => d + p ∈ B) (Equiv.addLeft d).toEmbedding]
  congr 1
  ext y
  simp only [Finset.mem_inter, Finset.mem_map, Finset.mem_filter]
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, hy⟩
    exact ⟨p, ⟨hp, hy⟩, rfl⟩
  · rintro ⟨p, ⟨hp, hy⟩, rfl⟩
    exact ⟨⟨p, hp, rfl⟩, hy⟩

private theorem cube_advance_eq_sum (C : Finset Cube) (d : Plane) :
    shiftCount C (d, 1) =
      ∑ z : F, overlap d (cubeSlice C z) (cubeSlice C (1 + z)) := by
  unfold shiftCount
  rw [card_eq_sum_fibers (AddEquiv.refl Cube)]
  apply Finset.sum_congr rfl
  intro z _
  rw [overlap_eq_card_filter]
  congr 1
  ext p
  simp only [cubeSlice, mem_planeFiber, AddEquiv.refl_symm, AddEquiv.refl_apply, Finset.mem_filter]
  rfl

private theorem cube_advance_eq_cycle (C : Finset Cube) (d : Plane) :
    shiftCount C (d, 1) =
      overlap d (cubeSlice C 0) (cubeSlice C 1) +
      overlap d (cubeSlice C 1) (cubeSlice C 2) +
      overlap d (cubeSlice C 2) (cubeSlice C 0) := by
  rw [cube_advance_eq_sum, ternary_sum,
    show (1 + 0 : F) = 1 by decide, show (1 + 1 : F) = 2 by decide,
    show (1 + 2 : F) = 0 by decide]

private theorem overlap_le (d : Plane) (A B : Finset Plane) :
    overlap d A B ≤ min A.card B.card := by
  unfold overlap
  refine le_min ?_ (Finset.card_le_card Finset.inter_subset_right)
  rw [← Finset.card_map (s := A) (Equiv.addLeft d).toEmbedding]
  exact Finset.card_le_card Finset.inter_subset_left

private theorem translate_eq_of_overlap_eq (d : Plane) (A B : Finset Plane)
    (hcard : A.card = B.card) (h : overlap d A B = A.card) :
    A.map (Equiv.addLeft d).toEmbedding = B := by
  unfold overlap at h
  have hleft : (A.map (Equiv.addLeft d).toEmbedding ∩ B) =
      A.map (Equiv.addLeft d).toEmbedding :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [Finset.card_map, h])
  have hright : (A.map (Equiv.addLeft d).toEmbedding ∩ B) = B :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [h, hcard])
  exact hleft.symm.trans hright

private theorem singleton_not_invariant (d : Plane) (hd : d ≠ 0) (S : Finset Plane)
    (hcard : S.card = 1) (hclosed : ∀ p ∈ S, d + p ∈ S) : False := by
  obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hcard
  have hp : d + p = p := by simpa using hclosed p (Finset.mem_singleton_self p)
  apply hd
  exact add_right_cancel (b := p) (hp.trans (zero_add p).symm)

/-- Full overlap for both translations would make a singleton or its complement invariant. -/
private theorem overlaps_not_both_full (d : Plane) (hd : d ≠ 0) (A B : Finset Plane)
    (hcard : A.card = B.card) (hsmall : A.card = 1 ∨ A.card = 8)
    (hzero : overlap 0 A B = A.card) (hshift : overlap d A B = A.card) : False := by
  have hAB : A = B := by
    have hmap := translate_eq_of_overlap_eq 0 A B hcard hzero
    have hzeroMap : A.map (Equiv.addLeft (0 : Plane)).toEmbedding = A := by
      ext p
      rw [Finset.mem_map]
      change (∃ q ∈ A, 0 + q = p) ↔ p ∈ A
      simp
    exact hzeroMap.symm.trans hmap
  have hmap : A.map (Equiv.addLeft d).toEmbedding = A :=
    (translate_eq_of_overlap_eq d A B hcard hshift).trans hAB.symm
  have hmem (p : Plane) : d + p ∈ A ↔ p ∈ A := by
    constructor
    · intro hp
      rw [← hmap] at hp
      obtain ⟨q, hq, hqp⟩ := Finset.mem_map.mp hp
      change d + q = d + p at hqp
      simpa only [add_left_cancel hqp] using hq
    · intro hp
      rw [← hmap]
      exact Finset.mem_map.mpr ⟨p, hp, rfl⟩
  rcases hsmall with hsmall | hsmall
  · exact singleton_not_invariant d hd A hsmall (fun p hp => (hmem p).mpr hp)
  · have hcompl : Aᶜ.card = 1 := by rw [Finset.card_compl, card_plane, hsmall]
    exact singleton_not_invariant d hd Aᶜ hcompl (fun p hp => by
      simpa only [Finset.mem_compl, hmem p] using hp)

/-- Equal occupancies of one or eight cost at least one cross-slice match. -/
private def pairUpper (a b : ℕ) : ℕ :=
  3 * min a b - if a = b ∧ (a = 1 ∨ a = 8) then 1 else 0

private theorem weighted_overlap_le (d : Plane) (hd : d ≠ 0) (A B : Finset Plane) :
    2 * overlap 0 A B + overlap d A B ≤ pairUpper A.card B.card := by
  have hzero := overlap_le 0 A B
  have hshift := overlap_le d A B
  unfold pairUpper
  split_ifs with h
  · obtain ⟨hcard, hsmall⟩ := h
    rw [← hcard, min_self] at hzero hshift ⊢
    by_contra! hlarge
    exact overlaps_not_both_full d hd A B hcard hsmall (by omega) (by omega)
  · omega

private theorem mixed_occupancy_bound (a b c : Fin 10) :
    pairUpper a.val b.val + pairUpper b.val c.val + pairUpper c.val a.val +
      deficitEight ((a.val + b.val + c.val : ℕ) : ZMod 9) ≤
        3 * (a.val + b.val + c.val) + deficit 5 (a.val : ZMod 9) +
          deficit 5 (b.val : ZMod 9) + deficit 5 (c.val : ZMod 9) := by
  revert a b c
  decide +kernel

/-- Two paired horizontal shifts, one paired vertical shift, and a distinct advancing shift. -/
private theorem mixed_upper (C : Finset Cube) (d : Plane) (hd : d ≠ 0) :
    C.card + 2 * shiftCount C cubeFirst + 2 * shiftCount C cubeSecond +
      2 * shiftCount C cubeThird + shiftCount C (d, 1) +
      deficitEight (C.card : ZMod 9) ≤ 8 * C.card := by
  let S := cubeSlice C
  have hS (z : F) : (S z).card < 10 :=
    ((S z).card_le_univ.trans_eq card_plane).trans_lt (by decide)
  have hocc := mixed_occupancy_bound
    ⟨(S 0).card, hS 0⟩ ⟨(S 1).card, hS 1⟩ ⟨(S 2).card, hS 2⟩
  have h0 := planeScore_add_deficit_le (Or.inr rfl) (S 0)
  have h1 := planeScore_add_deficit_le (Or.inr rfl) (S 1)
  have h2 := planeScore_add_deficit_le (Or.inr rfl) (S 2)
  have h01 := weighted_overlap_le d hd (S 0) (S 1)
  have h12 := weighted_overlap_le d hd (S 1) (S 2)
  have h20 := weighted_overlap_le d hd (S 2) (S 0)
  rw [cube_horizontal_score C, cube_card_eq_slices C]
  unfold cubeThird
  rw [cube_advance_eq_cycle C 0, cube_advance_eq_cycle C d]
  dsimp only [S] at hocc h0 h1 h2 h01 h12 h20
  omega


/-- Any additional direction in the cube is either horizontal or mixed. In the
mixed case reverse its sign when necessary so its third coordinate is one. -/
private theorem cubeScoreEight_upper (C : Finset Cube)
    (y : Cube) (hy : y ∉ threePairs cubeFirst cubeSecond cubeThird) :
    C.card + 2 * shiftCount C cubeFirst + 2 * shiftCount C cubeSecond +
      2 * shiftCount C cubeThird + shiftCount C y + deficitEight (C.card : ZMod 9) ≤
        8 * C.card := by
  obtain ⟨d, z⟩ := y
  by_cases hz : z = 0
  · subst z
    have hd : d ∉ twoPairs firstShift secondShift := by
      intro h
      apply hy
      simp only [threePairs, addPair, Finset.mem_insert]
      exact Or.inr (Or.inr (by simpa [twoPairs, onePair, addPair, cubeFirst, cubeSecond] using h))
    exact cube_six_two_upper C d hd
  · have hz' : z = 1 ∨ z = -1 := (by decide : ∀ a : F, a ≠ 0 → a = 1 ∨ a = -1) z hz
    have hd : d ≠ 0 := by
      intro hd
      subst d
      apply hy
      rcases hz' with rfl | rfl
      · simp [threePairs, addPair, cubeThird]
      · simp [threePairs, addPair, cubeThird]
    rcases hz' with rfl | rfl
    · exact mixed_upper C d hd
    · have h := mixed_upper C (-d) (neg_ne_zero.mpr hd)
      have he : ((-d, 1) : Cube) = -(d, (-1 : F)) := by simp
      rw [he, shiftCount_neg] at h
      exact h

private def cubeCoordinates : (Fin 3 → F) ≃ₗ[F] Cube where
  toFun a := ((a 0, a 1), a 2)
  invFun p := ![p.1.1, p.1.2, p.2]
  left_inv a := by
    funext j
    fin_cases j <;> rfl
  right_inv p := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem seven_residue_arithmetic (r : Fin 9) :
    r.val ^ 2 + horizontalDeficit 7 (r.val : ZMod 9) = 7 * r.val + 2 * sixShiftOmittedMin r.val ∧
      2 * sixShiftOmittedMin r.val ≤ r.val ^ 2 := by
  revert r
  decide +kernel

private theorem shiftCount_map {G H : Type*} [Add G] [Add H] [DecidableEq G] [DecidableEq H]
    (e : G ≃+ H) (C : Finset G) (v : G) :
    shiftCount (C.map e.toEquiv.toEmbedding) (e v) = shiftCount C v := by
  unfold shiftCount
  rw [Finset.filter_map, Finset.card_map]
  congr 1
  ext x
  simp [← map_add]

private theorem cubeScoreSeven_upper (C : Finset Cube) :
    C.card + 2 * shiftCount C cubeFirst + 2 * shiftCount C cubeSecond +
      2 * shiftCount C cubeThird + horizontalDeficit 7 (C.card : ZMod 9) ≤ 7 * C.card := by
  have hCube : Fintype.card Cube = 27 := by decide
  have hCard := C.card_le_univ.trans_eq hCube
  by_cases hFull : C.card = 27
  · have hC := (Finset.card_eq_iff_eq_univ C).mp (hFull.trans hCube.symm)
    subst C
    simp [shiftCount, hCube, show horizontalDeficit 7 27 = 0 by decide]
  let shifts : Finset Cube :=
    {0, cubeFirst, -cubeFirst, cubeSecond, -cubeSecond, cubeThird, -cubeThird}
  let e := cubeCoordinates.symm.toAddEquiv
  let A := shifts.map e.toEquiv.toEmbedding
  let B := C.map e.toEquiv.toEmbedding
  have hA : A.card = 7 := (Finset.card_map _).trans (by decide)
  have hB : B.card = C.card := Finset.card_map _
  have hScore : shiftTripleCount A B =
      C.card + 2 * shiftCount C cubeFirst + 2 * shiftCount C cubeSecond +
        2 * shiftCount C cubeThird := by
    rw [shiftTripleCount_eq_sum_shiftCount]
    unfold A
    rw [Finset.sum_map]
    change (∑ v ∈ shifts, shiftCount (C.map e.toEquiv.toEmbedding) (e v)) = _
    simp_rw [shiftCount_map]
    unfold shifts
    simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton,
      shiftCount_zero, shiftCount_neg]
    omega
  have hlt : C.card < 3 ^ 3 := by change C.card < 27; omega
  have h := (result_seven (by decide : 2 ≤ 3) hlt).2
    (show shiftTripleCount A B ∈ _ from ⟨A, B, hA, hB, rfl⟩)
  rw [hScore] at h
  let r := C.card % 9
  rw [zero_max] at h
  change _ ≤ 7 * (C.card - r) + r ^ 2 - 2 * sixShiftOmittedMin r at h
  obtain ⟨hr, hp⟩ := seven_residue_arithmetic ⟨r, Nat.mod_lt _ (by decide)⟩
  change r ^ 2 + horizontalDeficit 7 (↑(C.card % 9)) = 7 * r + 2 * sixShiftOmittedMin r at hr
  change 2 * sixShiftOmittedMin r ≤ r ^ 2 at hp
  rw [ZMod.natCast_mod] at hr
  have hm : 7 * (C.card - r) + 7 * r = 7 * C.card := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.mod_le _ _)]
  omega

/-- The shorter of the two directed distances between residues modulo nine. -/
private def residueDistance (a b : ZMod 9) : ℕ :=
  min (b - a).val (a - b).val

private theorem residueDistance_le (a b : ℕ) :
    residueDistance (a : ZMod 9) (b : ZMod 9) ≤ max a b - min a b := by
  unfold residueDistance
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab, min_eq_left hab, ← Nat.cast_sub hab, ZMod.val_natCast]
    exact (min_le_left _ _).trans (Nat.mod_le _ _)
  · rw [max_eq_left hba, min_eq_right hba, ← Nat.cast_sub hba, ZMod.val_natCast]
    exact (min_le_right _ _).trans (Nat.mod_le _ _)

/-- The extra deficit is bounded by the largest cyclic distance among the three residues. -/
private theorem residue_occupancy (a b c : ZMod 9) :
    deficitEight (a + b + c) ≤
      horizontalDeficit 7 a + horizontalDeficit 7 b + horizontalDeficit 7 c +
      max (residueDistance a b) (max (residueDistance b c) (residueDistance c a)) := by
  revert a b c
  decide +kernel

private theorem rank_four_occupancy_bound (a b c : ℕ) :
    min a b + min b c + min c a + deficitEight (↑(a + b + c) : ZMod 9) ≤
      a + b + c + horizontalDeficit 7 (a : ZMod 9) + horizontalDeficit 7 (b : ZMod 9) +
        horizontalDeficit 7 (c : ZMod 9) := by
  have hab := residueDistance_le a b
  have hbc := residueDistance_le b c
  have hca := residueDistance_le c a
  have h := residue_occupancy (a : ZMod 9) (b : ZMod 9) (c : ZMod 9)
  simp only [Nat.cast_add]
  -- The total occupancy minus the pairwise minima is the largest occupancy minus the smallest.
  omega

private noncomputable def slice (B : Finset (Cube × F)) (z : F) : Finset Cube :=
  productFiber (AddEquiv.refl (Cube × F)) B z

private theorem mem_slice (B : Finset (Cube × F)) (z : F) (p : Cube) :
    p ∈ slice B z ↔ (p, z) ∈ B := by
  classical
  unfold slice productFiber
  rw [@Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ p)

private theorem fourth_le_pairwise_min (B : Finset (Cube × F)) :
    shiftCount B (0, 1) ≤
      min (slice B 0).card (slice B 1).card +
        min (slice B 1).card (slice B 2).card +
        min (slice B 2).card (slice B 0).card := by
  classical
  have hFibers (z : F) :
      slice (B.filter fun p => (0, 1) + p ∈ B) z = slice B z ∩ slice B (1 + z) := by
    ext p
    simp only [Finset.mem_inter, mem_slice, Finset.mem_filter, Prod.mk_add_mk, zero_add]
  have hShift : shiftCount B (0, 1) = ∑ z : F, (slice B z ∩ slice B (1 + z)).card := by
    unfold shiftCount
    rw [card_eq_sum_productFibers (AddEquiv.refl (Cube × F))]
    change (∑ z : F, (slice (B.filter fun p => (0, 1) + p ∈ B) z).card) = _
    simp_rw [hFibers]
  rw [hShift, ternary_sum, show (1 + 0 : F) = 1 by decide,
    show (1 + 1 : F) = 2 by decide, show (1 + 2 : F) = 0 by decide]
  have inter_le (X Y : Finset Cube) : (X ∩ Y).card ≤ min X.card Y.card :=
    le_min (card_le_card inter_subset_left) (card_le_card inter_subset_right)
  exact Nat.add_le_add (Nat.add_le_add (inter_le _ _) (inter_le _ _)) (inter_le _ _)

/-- The eight-shift upper bound for four independent axes. -/
private theorem rank_four_upper (B : Finset (Cube × F)) :
    B.card + 2 * shiftCount B (cubeFirst, 0) + 2 * shiftCount B (cubeSecond, 0) +
      2 * shiftCount B (cubeThird, 0) + shiftCount B (0, 1) +
        deficitEight (B.card : ZMod 9) ≤ 8 * B.card := by
  have hCard : B.card = (slice B 0).card + (slice B 1).card + (slice B 2).card := by
    rw [card_eq_sum_productFibers (AddEquiv.refl (Cube × F)), ternary_sum]
    rfl
  have hAxis (v : Cube) : shiftCount B (v, 0) =
      shiftCount (slice B 0) v + shiftCount (slice B 1) v + shiftCount (slice B 2) v := by
    rw [shiftCount_eq_sum_productFibers (AddEquiv.refl (Cube × F)) B (v, 0) v rfl, ternary_sum]
    rfl
  have h0 := cubeScoreSeven_upper (slice B 0)
  have h1 := cubeScoreSeven_upper (slice B 1)
  have h2 := cubeScoreSeven_upper (slice B 2)
  have h4 := fourth_le_pairwise_min B
  have hOcc := rank_four_occupancy_bound (slice B 0).card (slice B 1).card (slice B 2).card
  rw [hCard, hAxis cubeFirst, hAxis cubeSecond, hAxis cubeThird]
  omega


/-- Any independent family splits off as coordinate space times a complement. -/
private theorem exists_coordinates {n k : ℕ} (a : Fin k → Ambient n)
    (ha : LinearIndependent F a) :
    ∃ (W : Submodule F (Ambient n)) (e : Ambient n ≃ₗ[F] (Fin k → F) × W),
      ∀ i : Fin k, e (a i) = (Pi.single i 1, 0) := by
  let P := Submodule.span F (Set.range a)
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl P
  let b : Basis (Fin k) F P := Basis.span ha
  let e := (Submodule.prodEquivOfIsCompl P W hW).symm.trans
    (b.equivFun.prodCongr (LinearEquiv.refl F W))
  refine ⟨W, e, fun i => ?_⟩
  have hb : (b i : Ambient n) = a i := Basis.coe_span_apply ha i
  rw [← hb]
  have hproj : (Submodule.prodEquivOfIsCompl P W hW).symm (b i : Ambient n) = (b i, 0) :=
    Submodule.prodEquivOfIsCompl_symm_apply_left P W hW (b i)
  have hcoord : b.equivFun (b i) = Pi.single i (1 : F) := by
    funext j
    simp [Pi.single_apply, eq_comm]
  simp [e, hproj, hcoord]

private def fourCoordinates : (Fin 4 → F) ≃ₗ[F] (Cube × F) where
  toFun a := (((a 0, a 1), a 2), a 3)
  invFun p := ![p.1.1.1, p.1.1.2, p.1.2, p.2]
  left_inv a := by
    funext j
    fin_cases j <;> rfl
  right_inv p := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem exists_cube_eight_coordinates {n : ℕ} (u v w : Ambient n)
    (h : LinearIndependent F ![u, v, w]) :
    ∃ (W : Submodule F (Ambient n)) (e : Ambient n ≃ₗ[F] Cube × W),
      e u = (cubeFirst, 0) ∧ e v = (cubeSecond, 0) ∧ e w = (cubeThird, 0) := by
  obtain ⟨W, e, he⟩ := exists_coordinates ![u, v, w] h
  let f := e.trans (cubeCoordinates.prodCongr (LinearEquiv.refl F W))
  refine ⟨W, f, ?_, ?_, ?_⟩
  · have h0 : e u = (Pi.single (0 : Fin 3) 1, 0) := he 0
    simp only [f, LinearEquiv.trans_apply, h0, LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply]
    congr 1
  · have h1 : e v = (Pi.single (1 : Fin 3) 1, 0) := he 1
    simp only [f, LinearEquiv.trans_apply, h1, LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply]
    congr 1
  · have h2 : e w = (Pi.single (2 : Fin 3) 1, 0) := he 2
    simp only [f, LinearEquiv.trans_apply, h2, LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply]
    congr 1

private theorem exists_four_coordinates {n : ℕ} (u v w x : Ambient n)
    (h : LinearIndependent F ![u, v, w, x]) :
    ∃ (W : Submodule F (Ambient n)) (e : Ambient n ≃ₗ[F] (Cube × F) × W),
      e u = ((cubeFirst, 0), 0) ∧ e v = ((cubeSecond, 0), 0) ∧
      e w = ((cubeThird, 0), 0) ∧ e x = ((0, 1), 0) := by
  obtain ⟨W, e, he⟩ := exists_coordinates ![u, v, w, x] h
  let f := e.trans (fourCoordinates.prodCongr (LinearEquiv.refl F W))
  refine ⟨W, f, ?_, ?_, ?_, ?_⟩
  · have h0 : e u = (Pi.single (0 : Fin 4) 1, 0) := he 0
    simp only [f, LinearEquiv.trans_apply, h0, LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply]
    congr 1
  · have h1 : e v = (Pi.single (1 : Fin 4) 1, 0) := he 1
    simp only [f, LinearEquiv.trans_apply, h1, LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply]
    congr 1
  · have h2 : e w = (Pi.single (2 : Fin 4) 1, 0) := he 2
    simp only [f, LinearEquiv.trans_apply, h2, LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply]
    congr 1
  · have h3 : e x = (Pi.single (3 : Fin 4) 1, 0) := he 3
    simp only [f, LinearEquiv.trans_apply, h3, LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply]
    congr 1

/-- Directions in a span have zero complementary coordinate. -/
private theorem span_snd_zero {n k : ℕ} {P Q : Type*}
    [AddCommGroup P] [Module F P] [AddCommGroup Q] [Module F Q]
    (e : Ambient n ≃ₗ[F] P × Q) (a : Fin k → Ambient n)
    (ha : ∀ i, (e (a i)).2 = 0) {x : Ambient n}
    (hx : x ∈ Submodule.span F (Set.range a)) :
    (e x).2 = 0 := by
  let f : Ambient n →ₗ[F] Q := (LinearMap.snd F P Q).comp e.toLinearMap
  have hspan : Submodule.span F (Set.range a) ≤ f.ker := by
    rw [Submodule.span_le]
    rintro y ⟨i, rfl⟩
    exact LinearMap.mem_ker.mpr (ha i)
  exact LinearMap.mem_ker.mp (hspan hx)

/-- Sum the local score bounds over the cosets of the span containing the shifts. -/
private theorem lift_eight_coset_upper {M P C : Type*}
    [AddCommGroup M] [AddCommGroup P] [AddCommGroup C]
    [DecidableEq M] [DecidableEq P] [Finite P] [Finite C]
    (e : M ≃+ P × C) (B : Finset M) (u v w x : M) (U V W X : P)
    (hu : e u = (U, 0)) (hv : e v = (V, 0)) (hw : e w = (W, 0)) (hx : e x = (X, 0))
    (hlocal : ∀ D : Finset P,
      D.card + 2 * shiftCount D U + 2 * shiftCount D V + 2 * shiftCount D W +
        shiftCount D X + deficitEight (D.card : ZMod 9) ≤ 8 * D.card) :
    B.card + 2 * shiftCount B u + 2 * shiftCount B v + 2 * shiftCount B w +
      shiftCount B x + deficitEight (B.card : ZMod 9) ≤ 8 * B.card := by
  let := Fintype.ofFinite P
  let := Fintype.ofFinite C
  rw [card_eq_sum_productFibers e B, shiftCount_eq_sum_productFibers e B u U hu,
    shiftCount_eq_sum_productFibers e B v V hv, shiftCount_eq_sum_productFibers e B w W hw,
    shiftCount_eq_sum_productFibers e B x X hx]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  have hdeficit := deficitEight_sum_le univ (fun c => (productFiber e B c).card)
  refine (Nat.add_le_add_left hdeficit _).trans ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun c _ => hlocal _

private theorem twoPairs_transport {G H : Type*} [AddGroup G] [AddGroup H]
    [DecidableEq G] [DecidableEq H] (e : G ≃+ H) {u v w : G}
    (h : w ∉ twoPairs u v) : e w ∉ twoPairs (e u) (e v) := by
  simpa only [twoPairs, onePair, addPair, Finset.mem_insert, Finset.mem_singleton,
    ← map_neg e, ← map_zero e, e.injective.eq_iff] using h

private theorem threePairs_transport {G H : Type*} [AddGroup G] [AddGroup H]
    [DecidableEq G] [DecidableEq H] (e : G ≃+ H) {u v w x : G}
    (h : x ∉ threePairs u v w) : e x ∉ threePairs (e u) (e v) (e w) := by
  simpa only [threePairs, twoPairs, onePair, addPair, Finset.mem_insert, Finset.mem_singleton,
    ← map_neg e, ← map_zero e, e.injective.eq_iff] using h

private theorem twoPairs_product_notMem {P Q : Type*} [AddGroup P] [AddGroup Q]
    [DecidableEq P] [DecidableEq Q] {u v w : P}
    (h : (w, (0 : Q)) ∉ twoPairs (u, (0 : Q)) (v, (0 : Q))) : w ∉ twoPairs u v := by
  simpa [twoPairs, onePair, addPair] using h

private theorem threePairs_product_notMem {P Q : Type*} [AddGroup P] [AddGroup Q]
    [DecidableEq P] [DecidableEq Q] {u v w x : P}
    (h : (x, (0 : Q)) ∉ threePairs (u, (0 : Q)) (v, (0 : Q)) (w, (0 : Q))) :
    x ∉ threePairs u v w := by
  simpa [threePairs, twoPairs, onePair, addPair] using h

private theorem pair_span_coordinates {n : ℕ} {P Q : Type*}
    [AddCommGroup P] [Module F P] [AddCommGroup Q] [Module F Q]
    (e : Ambient n ≃ₗ[F] P × Q) (u v x : Ambient n) (U V : P)
    (hu : e u = (U, 0)) (hv : e v = (V, 0))
    (hx : x ∈ Submodule.span F (Set.range ![u, v])) :
    (e x).2 = 0 :=
  span_snd_zero e ![u, v] (by intro i; fin_cases i <;> simp [hu, hv]) hx

/-- Extend an independent ordered pair by a direction outside its span. -/
private theorem independent_three {n : ℕ} {u v w : Ambient n}
    (huv : LinearIndependent F ![u, v])
    (hw : w ∉ Submodule.span F (Set.range ![u, v])) :
    LinearIndependent F ![u, v, w] := by
  simpa using huv.finSnoc hw

/-- Split the four directions by rank and apply the corresponding local bound. -/
private theorem weighted_eight_upper
    {n : ℕ} (B : Finset (Ambient n)) (u v w x : Ambient n)
    (huv : LinearIndependent F ![u, v]) (hw : w ∉ twoPairs u v)
    (hx : x ∉ threePairs u v w) :
    B.card + 2 * shiftCount B u + 2 * shiftCount B v + 2 * shiftCount B w +
      shiftCount B x + deficitEight (B.card : ZMod 9) ≤ 8 * B.card := by
  classical
  by_cases hwspan : w ∈ Submodule.span F (Set.range ![u, v])
  · by_cases hxspan : x ∈ Submodule.span F (Set.range ![u, v])
    · -- Rank two.
      obtain ⟨e, hu, hv⟩ := exists_plane_coordinates u v huv
      change e u = (firstShift, 0) at hu
      change e v = (secondShift, 0) at hv
      let d := (e w).1
      let f := (e x).1
      have hd : e w = (d, 0) :=
        Prod.ext rfl (pair_span_coordinates e u v w firstShift secondShift hu hv hwspan)
      have hf : e x = (f, 0) :=
        Prod.ext rfl (pair_span_coordinates e u v x firstShift secondShift hu hv hxspan)
      have hdt := twoPairs_transport e.toAddEquiv hw
      have hft := threePairs_transport e.toAddEquiv hx
      change e w ∉ twoPairs (e u) (e v) at hdt
      change e x ∉ threePairs (e u) (e v) (e w) at hft
      rw [hu, hv, hd] at hdt
      rw [hu, hv, hd, hf] at hft
      exact lift_eight_coset_upper e.toAddEquiv B u v w x firstShift secondShift d f
        hu hv hd hf (fun C => planeScoreEight_upper C d f
          (twoPairs_product_notMem hdt) (threePairs_product_notMem hft))
    · -- Rank three with three opposite pairs in a plane.
      obtain ⟨W, e, hu, hv, hx'⟩ := exists_cube_eight_coordinates u v x
        (independent_three huv hxspan)
      have hwz := pair_span_coordinates e u v w cubeFirst cubeSecond hu hv hwspan
      have hwz' : (e w).1.2 = 0 := by
        let f : Ambient n →ₗ[F] F :=
          (LinearMap.snd F Plane F).comp ((LinearMap.fst F Cube W).comp e.toLinearMap)
        have hspan : Submodule.span F (Set.range ![u, v]) ≤ f.ker := by
          rw [Submodule.span_le]
          rintro y ⟨i, rfl⟩
          fin_cases i <;> simp [f, hu, hv, cubeFirst, cubeSecond]
        exact LinearMap.mem_ker.mp (hspan hwspan)
      let d := (e w).1.1
      have hd : e w = ((d, 0), 0) := Prod.ext (Prod.ext rfl hwz') hwz
      have hdt := twoPairs_transport e.toAddEquiv hw
      change e w ∉ twoPairs (e u) (e v) at hdt
      rw [hu, hv, hd] at hdt
      have hdc := twoPairs_product_notMem hdt
      have hdp : d ∉ twoPairs firstShift secondShift :=
        twoPairs_product_notMem (by simpa only [cubeFirst, cubeSecond] using hdc)
      exact lift_eight_coset_upper e.toAddEquiv B u v w x cubeFirst cubeSecond (d, 0) cubeThird
        hu hv hd hx' (fun C => cube_seven_one_upper C d hdp)
  · have hLI := independent_three huv hwspan
    by_cases hxspan : x ∈ Submodule.span F (Set.range ![u, v, w])
    · -- Rank three with three independent opposite pairs.
      obtain ⟨W, e, hu, hv, hw'⟩ := exists_cube_eight_coordinates u v w hLI
      let d := (e x).1
      have hdx : e x = (d, 0) := Prod.ext rfl (span_snd_zero e ![u, v, w]
        (by intro i; fin_cases i <;> simp [hu, hv, hw']) hxspan)
      have hdt := threePairs_transport e.toAddEquiv hx
      change e x ∉ threePairs (e u) (e v) (e w) at hdt
      rw [hu, hv, hw', hdx] at hdt
      exact lift_eight_coset_upper e.toAddEquiv B u v w x cubeFirst cubeSecond cubeThird d
        hu hv hw' hdx (fun C => cubeScoreEight_upper C d (threePairs_product_notMem hdt))
    · -- Rank four.
      have hLI4 : LinearIndependent F ![u, v, w, x] := by
        convert hLI.finSnoc hxspan using 1
        funext i
        fin_cases i <;> rfl
      obtain ⟨W, e, hu, hv, hw', hx'⟩ := exists_four_coordinates u v w x hLI4
      exact lift_eight_coset_upper e.toAddEquiv B u v w x (cubeFirst, 0) (cubeSecond, 0)
        (cubeThird, 0) (0, 1) hu hv hw' hx' rank_four_upper

/-- Upper bound for the ordered triple count, summing the selected shift scores. -/
private theorem eight_orderedTriples_add_deficit_le
    {n : ℕ} (A B : Finset (Ambient n)) (hA : A.card = 8) :
    shiftTripleCount A B + deficitEight (B.card : ZMod 9) ≤ 8 * B.card := by
  obtain ⟨u, v, w, x, huv, hw, hx, hselect⟩ := select_four_directions A B hA
  rw [shiftTripleCount_eq_sum_shiftCount]
  exact (Nat.add_le_add_right hselect _).trans (weighted_eight_upper B u v w x huv hw hx)

private def eightShifts : Finset Plane := univ \ {secondShift}

private theorem card_eightShifts : eightShifts.card = 8 := by decide

private theorem eightShift_rowStack_attains (q : ℕ) (L : Finset F) (hq : q ≤ 2) :
    shiftTripleCount eightShifts (rowStack q L) +
      sixShiftOmittedMin (3 * q + L.card) = (3 * q + L.card) ^ 2 := by
  have hO : univ \ eightShifts = ({secondShift} : Finset Plane) := by
    ext a
    simp [eightShifts]
  have h := shiftTripleCount_add_omitted eightShifts (rowStack q L)
  rw [hO, Finset.sum_singleton, card_rowStack q L hq] at h
  rw [show secondShift = (0, 1) from rfl, shiftCount_rowStack_eq_omittedMin q L hq 0] at h
  exact h

/-- Attainment uses full plane cosets and one row stack. -/
private theorem exists_eight_orderedTriples_add_deficit_eq {n t : ℕ}
    (hn : 2 ≤ n) (ht : t < 3 ^ n) :
    ∃ A B : Finset (Ambient n), A.card = 8 ∧ B.card = t ∧
      shiftTripleCount A B + deficitEight (t : ZMod 9) = 8 * t := by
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
  have hR : shiftTripleCount eightShifts R + deficitEight (r : ZMod 9) = 8 * r := by
    have h := eightShift_rowStack_attains q L hqle
    rw [hL, hpart] at h
    change shiftTripleCount eightShifts R + sixShiftOmittedMin r = r ^ 2 at h
    have hid := eight_occupancy_identity r (by dsimp [r]; omega)
    rw [← h] at hid
    omega
  simpa only [card_eightShifts] using
    exists_lifted_plane_attainment hn ht eightShifts R deficitEight hRcard
      (by simpa only [card_eightShifts] using hR)

/-- The exact eight-shift ordered-triple maximum in Johnson–Ravi Problem 7.1. -/
theorem result_eight {n t : ℕ} (hn : 2 ≤ n) (ht : t < 3 ^ n) :
    IsGreatest
      {k : ℕ | ∃ A B : Finset (Fin n → ZMod 3), A.card = 8 ∧ B.card = t ∧
        ((A ×ˢ B ×ˢ B).filter fun p => p.1 + p.2.1 = p.2.2).card = k}
      (8 * (t - t % 9) + (t % 9) ^ 2 - max 0 (max (t % 9 - 3) (2 * (t % 9) - 9))) := by
  rw [← score_eight_eq_formula t]
  constructor
  · obtain ⟨A, B, hA, hB, h⟩ := exists_eight_orderedTriples_add_deficit_eq hn ht
    exact ⟨A, B, hA, hB, Nat.eq_sub_of_add_eq h⟩
  · rintro k ⟨A, B, hA, hB, rfl⟩
    change shiftTripleCount A B ≤ _
    have h := eight_orderedTriples_add_deficit_le A B hA
    rw [hB] at h
    exact Nat.le_sub_of_add_le h

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum
