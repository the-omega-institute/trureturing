/- GID: D5/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/PairInterpolation
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/PairInterpolation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/Maximum.result_twentythree; instance=D5/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/PairInterpolation.residue_attainment
   digest: Cube attainment, opposite-pair interpolation, and directional loss for twenty-two and twenty-three shifts. -/

import D5.S0.FiniteGeometry.JohnsonRaviTwentyOneShiftMaximum

/-! Cube attainment, opposite-pair interpolation, and directional loss for twenty-two and twenty-three shifts. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.TwentyTwoThree

open Finset
open scoped BigOperators

def deficit (s : ℕ) (r : ZMod 27) : ℕ :=
  s * r.val + (27 - s) * omittedMin r.val - r.val ^ 2

def proposed (s t : ℕ) : ℕ :=
  s * (t - t % 27) + (t % 27) ^ 2 - (27 - s) * omittedMin (t % 27)

def scores (n s t : ℕ) : Set ℕ :=
  {k | ∃ A B : Finset (Ambient n), A.card = s ∧ B.card = t ∧ shiftTripleCount A B = k}

theorem residue_comparison : ∀ r : ZMod 27,
    deficit 21 r = TwentyOne.twentyOneDeficit r ∧
    2 * deficit 22 r = deficit 21 r + deficit 23 r ∧
    deficit 23 r = deficit 21 r + 2 * (r.val - omittedMin r.val) ∧
    r.val - omittedMin r.val = min (cyclicDistance r) 9 ∧
    Even (deficit 23 r) ∧ deficit 23 (-r) = deficit 23 r := by
  decide +kernel

private theorem residue_balance (s : ℕ) (hs : s = 21 ∨ s = 22 ∨ s = 23) (r : ZMod 27) :
    r.val ^ 2 + deficit s r = s * r.val + (27 - s) * omittedMin r.val ∧
      (27 - s) * omittedMin r.val ≤ r.val ^ 2 := by
  rcases hs with rfl | rfl | rfl <;> decide +kernel +revert

theorem proposed_balance (s t : ℕ) (hs : s = 21 ∨ s = 22 ∨ s = 23) :
    proposed s t + deficit s (t : ZMod 27) = s * t := by
  have h := residue_balance s hs (t : ZMod 27)
  rw [ZMod.val_natCast] at h
  have hsplit : s * t = s * (t - t % 27) + s * (t % 27) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.mod_le _ _)]
  unfold proposed
  omega

theorem proposed_eq_published (s t : ℕ) :
    proposed s t = s * (t - t % 27) + (t % 27) ^ 2 -
      (27 - s) * max 0 (max (t % 27 - 9) (2 * (t % 27) - 27)) := by
  simp [proposed, omittedMin]

private theorem proposed_midpoint (t : ℕ) :
    2 * proposed 22 t = proposed 21 t + proposed 23 t := by
  have h21 := proposed_balance 21 t (by decide)
  have h22 := proposed_balance 22 t (by decide)
  have h23 := proposed_balance 23 t (by decide)
  have hres := (residue_comparison (t : ZMod 27)).2.1
  omega

private theorem residue_attainment : ∀ r : ZMod 27,
    (cubeInitialSegment r.val).card = r.val ∧
    (cubeInitialSegment 22).card = 22 ∧ (cubeInitialSegment 23).card = 23 ∧
    shiftTripleCount (cubeInitialSegment 22) (cubeInitialSegment r.val) +
      deficit 22 r = 22 * r.val ∧
    shiftTripleCount (cubeInitialSegment 23) (cubeInitialSegment r.val) +
      deficit 23 r = 23 * r.val := by
  decide +kernel

private theorem attainment {n s t : ℕ} (hn : 3 ≤ n) (ht : t < 3 ^ n)
    (hs : s = 22 ∨ s = 23) : proposed s t ∈ scores n s t := by
  have hR := residue_attainment (t : ZMod 27)
  rw [ZMod.val_natCast] at hR
  have hlocal : (cubeInitialSegment s).card = s ∧
      shiftTripleCount (cubeInitialSegment s) (cubeInitialSegment (t % 27)) +
        deficit s (t : ZMod 27) = s * (t % 27) := by
    rcases hs with rfl | rfl
    · exact ⟨hR.2.1, hR.2.2.2.1⟩
    · exact ⟨hR.2.2.1, hR.2.2.2.2⟩
  obtain ⟨A, B, hA, hB, hscore⟩ :=
    exists_lifted_cube_attainment hn ht (cubeInitialSegment s) _ hR.1
  rw [hlocal.1] at hA hscore
  have hproposed := proposed_balance s t (Or.inr hs)
  have hsplit : s * t = s * (t - t % 27) + s * (t % 27) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.mod_le _ _)]
  exact ⟨A, B, hA, hB, by omega⟩

/-- The same nested greedy sets maximize their respective scores, with ties allowed. -/
private theorem opposite_pair_interpolation {n : ℕ} (B : Finset (Ambient n)) (hroom : 23 ≤ 3 ^ n) :
    ∃ S T U : Finset (Ambient n), S.card = 21 ∧ T.card = 22 ∧ U.card = 23 ∧
      S ⊆ T ∧ T ⊆ U ∧
      2 * shiftTripleCount T B = shiftTripleCount S B + shiftTripleCount U B ∧
      (∀ A : Finset (Ambient n), A.card = 21 → shiftTripleCount A B ≤ shiftTripleCount S B) ∧
      (∀ A : Finset (Ambient n), A.card = 22 → shiftTripleCount A B ≤ shiftTripleCount T B) ∧
      (∀ A : Finset (Ambient n), A.card = 23 → shiftTripleCount A B ≤ shiftTripleCount U B) := by
  classical
  obtain ⟨P, _, _⟩ := Eighteen.greedy_prefix_with_rank B 10 (by omega)
  obtain ⟨z, Q, hz, hmax, hQ⟩ := P.step (by omega)
  let T := insert z P.shifts
  have hS : P.shifts.card = 21 := P.card_eq
  have hU : Q.shifts.card = 23 := Q.card_eq
  have hT : T.card = 22 := by rw [card_insert_of_notMem hz, hS]
  have hTscore : shiftTripleCount T B = shiftTripleCount P.shifts B + shiftCount B z := by
    rw [shiftTripleCount_eq_sum_shiftCount, sum_insert hz, shiftTripleCount_eq_sum_shiftCount]
    exact Nat.add_comm _ _
  have hUscore := adjoin_pair_score B P.neg_mem P.zero_mem hz
  rw [← hQ] at hUscore
  have hInside (p : Ambient n) (hp : p ∈ P.shifts) :
      shiftCount B z ≤ shiftCount B p := P.scores p hp z hz
  have hSub : T ⊆ Q.shifts := by
    rw [hQ]
    intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · exact mem_insert_self _ _
    · exact subset_adjoin _ _ hp
  have compare (R : Finset (Ambient n)) (hSR : P.shifts ⊆ R)
      (hR : ∀ p ∈ R, shiftCount B z ≤ shiftCount B p)
      (A : Finset (Ambient n)) (hA : A.card = R.card) :
      shiftTripleCount A B ≤ shiftTripleCount R B := by
    have h := shiftTripleCount_le_of_threshold A R B (shiftCount B z)
      (fun p _ hp => hmax p (fun hp' => hp (hSR hp'))) hR
    rw [hA] at h
    exact Nat.le_of_add_le_add_right h
  refine ⟨P.shifts, T, Q.shifts, hS, hT, hU, subset_insert _ _, hSub, by omega, ?_, ?_, ?_⟩
  · intro A hA
    exact compare _ (Subset.refl _) hInside A (hA.trans hS.symm)
  · intro A hA
    apply compare T (subset_insert _ _) _ A (hA.trans hT.symm)
    intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · exact le_rfl
    · exact hInside p hp
  · intro A hA
    apply compare Q.shifts ((subset_insert _ _).trans hSub) _ A (hA.trans hU.symm)
    intro p hp
    rw [hQ] at hp
    simp only [adjoinOpposite, mem_insert] at hp
    rcases hp with rfl | rfl | hp
    · exact le_rfl
    · rw [shiftCount_neg]
    · exact hInside p hp

private theorem upper_twentyone {n : ℕ} (A B : Finset (Ambient n)) (hn : 4 ≤ n)
    (ht : B.card < 3 ^ n) (hA : A.card = 21) :
    shiftTripleCount A B ≤ proposed 21 B.card := by
  have h := (result_twentyone hn ht).2 ⟨A, B, hA, rfl, rfl⟩
  change shiftTripleCount A B ≤ _ at h
  rw [proposed_eq_published]
  exact h

theorem result_twentytwo_of_twentythree_upper {n t : ℕ} (hn : 4 ≤ n) (ht : t < 3 ^ n)
    (h23 : ∀ A B : Finset (Ambient n), A.card = 23 → B.card = t →
      shiftTripleCount A B ≤ proposed 23 t) :
    IsGreatest (scores n 22 t) (proposed 22 t) := by
  refine ⟨attainment (by omega) ht (Or.inl rfl), ?_⟩
  rintro k ⟨A, B, hA, hB, rfl⟩
  have hroom : 23 ≤ 3 ^ n := (by decide : 23 ≤ 3 ^ 4).trans
    (Nat.pow_le_pow_right (by decide) hn)
  obtain ⟨S, T, U, hS, _, hU, _, _, hmid, _, hTmax, _⟩ :=
    opposite_pair_interpolation B hroom
  have hSbound := upper_twentyone S B hn (hB ▸ ht) hS
  rw [hB] at hSbound
  have hUbound := h23 U B hU hB
  have hTbound := hTmax A hA
  have hvalue := proposed_midpoint t
  omega

theorem result_twentythree_of_upper {n t : ℕ} (hn : 4 ≤ n) (ht : t < 3 ^ n)
    (h23 : ∀ A B : Finset (Ambient n), A.card = 23 → B.card = t →
      shiftTripleCount A B ≤ proposed 23 t) :
    IsGreatest (scores n 23 t) (proposed 23 t) := by
  refine ⟨attainment (by omega) ht (Or.inr rfl), ?_⟩
  rintro k ⟨A, B, hA, hB, rfl⟩
  exact h23 A B hA hB

/-- Delete any selected nonzero opposite pair and use the checked 21 endpoint. -/
theorem directional_cap {n : ℕ} {B : Finset (Ambient n)} (P : GreedyPrefix B 11)
    (hn : 4 ≤ n) (ht : B.card < 3 ^ n)
    (hbad : proposed 23 B.card < shiftTripleCount P.shifts B) :
    23 * B.card + 2 ≤ shiftTripleCount P.shifts B + deficit 23 (B.card : ZMod 27) ∧
    ∀ a ∈ P.shifts, B.card - shiftCount B a + 1 ≤
      (B.card : ZMod 27).val - omittedMin (B.card : ZMod 27).val := by
  classical
  have hP : P.shifts.card = 23 := P.card_eq
  let r : ZMod 27 := B.card
  have hbal23 := proposed_balance 23 B.card (by decide)
  have hbal21 := proposed_balance 21 B.card (by decide)
  have hpar := P.parity
  have ⟨_, _, hinc, _, heven, _⟩ := residue_comparison r
  change proposed 23 B.card + deficit 23 r = _ at hbal23
  change proposed 21 B.card + deficit 21 r = _ at hbal21
  have hmargin : 23 * B.card + 2 ≤ shiftTripleCount P.shifts B + deficit 23 r := by
    have heven' := Nat.even_iff.mp heven
    omega
  refine ⟨hmargin, ?_⟩
  intro a ha
  by_cases hzero : a = 0
  · subst a
    rw [shiftCount_zero, Nat.sub_self]
    have hle := score_le_mul_card P.shifts B
    rw [hP] at hle
    have hres : 2 ≤ deficit 23 r := by omega
    exact (by decide +kernel : ∀ u : ZMod 27, 2 ≤ deficit 23 u →
      1 ≤ u.val - omittedMin u.val) r hres
  let S := (P.shifts.erase a).erase (-a)
  have hneg := P.neg_mem a ha
  have hne := nonzero_ne_neg hzero
  have hp : -a ∈ P.shifts.erase a := mem_erase.mpr ⟨Ne.symm hne, hneg⟩
  have hS : S.card = 21 := by rw [card_erase_of_mem hp, card_erase_of_mem ha, hP]
  have h21 := upper_twentyone S B hn ht hS
  have hsum : shiftTripleCount S B + 2 * shiftCount B a = shiftTripleCount P.shifts B := by
    simp only [S, shiftTripleCount_eq_sum_shiftCount, two_mul]
    calc
      _ = ((∑ d ∈ (P.shifts.erase a).erase (-a), shiftCount B d) +
          shiftCount B (-a)) + shiftCount B a := by rw [shiftCount_neg, add_assoc]
      _ = _ := by rw [sum_erase_add _ _ hp, sum_erase_add _ _ ha]
  have hle := shiftCount_le_card B a
  change B.card - shiftCount B a + 1 ≤ r.val - omittedMin r.val
  omega

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.TwentyTwoThree
