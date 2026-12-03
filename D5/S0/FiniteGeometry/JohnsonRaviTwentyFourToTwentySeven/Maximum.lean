/- GID: D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/Maximum
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/Maximum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Johnson–Ravi Problem 7.1 for shift counts twenty-four through twenty-seven. -/

import D5.S0.FiniteGeometry.JohnsonRaviTwentyFourToTwentySeven.OddUpperBounds

/-! Johnson–Ravi Problem 7.1 for shift counts twenty-four through twenty-seven. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8192

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.TwentyFourToTwentySeven

open Finset Module
open scoped BigOperators symmDiff

private theorem midpoint_formula (s t : ℕ) (hs : s = 24 ∨ s = 26) :
    endpoint (s - 1) t + endpoint (s + 1) t = 2 * endpoint s t := by
  have hr := (by decide +kernel : ∀ r : ZMod 27, 4 * omittedMin r.val ≤ r.val ^ 2)
    (t : ZMod 27)
  rw [ZMod.val_natCast] at hr
  unfold endpoint residueValue
  rcases hs with rfl | rfl <;> norm_num only <;> omega

/-- A greedy even prefix has a score midway between those of its neighboring odd prefixes. -/
private theorem upper_even (s : ℕ) (hs : s = 24 ∨ s = 26)
    (hLower : Upper (s - 1)) (hUpper : Upper (s + 1)) : Upper s := by
  intro n A B hn hB hA
  let k := (s - 2) / 2
  have hk : 2 * k + 1 = s - 1 := by dsimp [k]; omega
  have hroom : 2 * k + 1 < 3 ^ n := by
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 3) hn
    omega
  obtain ⟨P, hprefix⟩ := Eighteen.greedy_prefix_with_rank B k hroom.le
  clear hprefix
  obtain ⟨z, Q, hz, hzmax, hQ⟩ := P.step hroom
  let T := insert z P.shifts
  have hPcard : P.shifts.card = s - 1 := P.card_eq.trans hk
  have hQcard : Q.shifts.card = s + 1 := by have := Q.card_eq; omega
  have hTcard : T.card = s := by rw [card_insert_of_notMem hz, hPcard]; omega
  have hcmp := shiftTripleCount_le_of_threshold A T B (shiftCount B z)
    (fun d _ hd => hzmax d (fun hd' => hd (mem_insert_of_mem hd'))) (by
      intro a ha
      rcases mem_insert.mp ha with rfl | ha
      · exact le_rfl
      · exact P.scores _ ha z hz)
  rw [hTcard, hA] at hcmp
  have hTscore : shiftTripleCount T B = shiftTripleCount P.shifts B + shiftCount B z := by
    rw [shiftTripleCount_eq_sum_shiftCount, sum_insert hz, ← shiftTripleCount_eq_sum_shiftCount]
    omega
  have hQscore : shiftTripleCount Q.shifts B =
      shiftTripleCount P.shifts B + 2 * shiftCount B z := by
    rw [hQ, adjoin_pair_score B P.neg_mem P.zero_mem hz]
  have hPbound := hLower P.shifts B hn hB hPcard
  have hQbound := hUpper Q.shifts B hn hB hQcard
  have hf := midpoint_formula s B.card hs
  omega

set_option maxHeartbeats 0 in
private theorem initial_cube_omitted (s : ℕ) (hs : 24 ≤ s ∧ s ≤ 27) (r : ZMod 27) :
    (cubeInitialSegment s).card = s ∧ (cubeInitialSegment r.val).card = r.val ∧
    (∑ a ∈ univ \ cubeInitialSegment s, shiftCount (cubeInitialSegment r.val) a) =
      (27 - s) * omittedMin r.val := by
  have h : s = 24 ∨ s = 25 ∨ s = 26 ∨ s = 27 := by omega
  rcases h with rfl | rfl | rfl | rfl <;> revert r <;> decide +kernel

private theorem initial_cube_attainment (s : ℕ) (hs : 24 ≤ s ∧ s ≤ 27) (r : ZMod 27) :
    (cubeInitialSegment s).card = s ∧ (cubeInitialSegment r.val).card = r.val ∧
    shiftTripleCount (cubeInitialSegment s) (cubeInitialSegment r.val) = residueValue s r.val := by
  obtain ⟨hs', hr, ho⟩ := initial_cube_omitted s hs r
  have h := sum_sdiff (f := shiftCount (cubeInitialSegment r.val))
    (subset_univ (cubeInitialSegment s))
  rw [← shiftTripleCount_eq_sum_shiftCount (cubeInitialSegment s),
    ← shiftTripleCount_eq_sum_shiftCount univ, shiftTripleCount_univ, hr, ho] at h
  exact ⟨hs', hr, by unfold residueValue; omega⟩

private theorem attainment (s : ℕ) (hs : 24 ≤ s ∧ s ≤ 27) {n t : ℕ}
    (hn : 3 ≤ n) (ht : t < 3 ^ n) :
    ∃ A B : Finset (Ambient n), A.card = s ∧ B.card = t ∧
      shiftTripleCount A B = endpoint s t := by
  have h := initial_cube_attainment s hs (t : ZMod 27)
  rw [ZMod.val_natCast] at h
  obtain ⟨A, B, hA, hB, hEq⟩ :=
    exists_lifted_cube_attainment hn ht (cubeInitialSegment s) _ h.2.1
  rw [h.1] at hA hEq
  rw [h.2.2] at hEq
  exact ⟨A, B, hA, hB, hEq⟩

/-- The odd bounds and neighboring interpolation give the four upper bounds. -/
private theorem upper (s : ℕ) (hlo : 24 ≤ s) (hhi : s ≤ 27) : Upper s := by
  have hs : s = 24 ∨ s = 25 ∨ s = 26 ∨ s = 27 := by omega
  rcases hs with rfl | rfl | rfl | rfl
  · exact @upper_even 24 (Or.inl rfl) upper23 upper25
  · exact @upper25
  · exact @upper_even 26 (Or.inr rfl) upper25 upper27
  · exact @upper27

/-- The same formula at every residue, including zero, in dimension at least four. -/
theorem result_24_to_27_all_residues
    {n s t : ℕ} (hn : 4 ≤ n) (hlo : 24 ≤ s) (hhi : s ≤ 27) (ht : t < 3 ^ n) :
    IsGreatest
      {k : ℕ | ∃ A B : Finset (Fin n → ZMod 3), A.card = s ∧ B.card = t ∧
        ((A ×ˢ B ×ˢ B).filter fun p => p.1 + p.2.1 = p.2.2).card = k}
      (s * (t - t % 27) + (t % 27) ^ 2 -
        (27 - s) * max 0 (max (t % 27 - 9) (2 * (t % 27) - 27))) := by
  rw [← endpoint_eq_published _ _ (by omega)]
  constructor
  · exact attainment s ⟨hlo, hhi⟩ (by omega) ht
  · rintro k ⟨A, B, hA, hB, rfl⟩
    change shiftTripleCount A B ≤ endpoint s t
    exact hB ▸ upper s hlo hhi A B hn (hB ▸ ht) hA


/-- From 24 through 27 shifts, 27 is the least power of 3
that is at least the number of shifts. -/
theorem least_power_of_three {s : ℕ} (hlo : 24 ≤ s) (hhi : s ≤ 27) :
    IsLeast {h : ℕ | ∃ k : ℕ, h = 3 ^ k ∧ s ≤ h} 27 := by
  refine ⟨⟨3, rfl, hhi⟩, ?_⟩
  rintro h ⟨k, rfl, hk⟩
  have h3 : 3 ≤ k := by
    by_contra! hc
    have h9 := Nat.pow_le_pow_right (by decide : 0 < 3) (show k ≤ 2 by omega)
    omega
  exact Nat.pow_le_pow_right (by decide : 0 < 3) h3

/-- Problem 7.1 as stated with N/3 and the Euclidean remainder r. -/
theorem problem_7_1_24_to_27
    {n s t m r : ℕ} (hlo : 24 ≤ s) (hhi : s ≤ 27)
    (hsmall : s < 3 ^ n / 3) (_ht0 : 0 < t) (ht : t < 3 ^ n)
    (hndvd : ¬ 27 ∣ t) (htr : t = m * 27 + r) (hr0 : 0 < r) (hr27 : r < 27) :
    IsGreatest
      {count : ℕ | ∃ A B : Finset (Fin n → ZMod 3), A.card = s ∧ B.card = t ∧
        ((A ×ˢ B ×ˢ B).filter fun p => p.1 + p.2.1 = p.2.2).card = count}
      (s * (t - r) + r ^ 2 - (27 - s) * max 0 (max (r - 9) (2 * r - 27))) := by
  have hn : 4 ≤ n := by
    by_contra! h
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 3) (show n ≤ 3 by omega)
    omega
  have hr : t % 27 = r := by omega
  simpa only [hr] using result_24_to_27_all_residues hn hlo hhi ht

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.TwentyFourToTwentySeven
