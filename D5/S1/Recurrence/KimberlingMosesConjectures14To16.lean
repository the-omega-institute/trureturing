/- GID: D5/S1/Recurrence/KimberlingMosesConjectures14To16
   generality: I
   mirror-B: D5/B/S1/Recurrence/KimberlingMosesConjectures14To16
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Seven-entry complementary blocks prove the three fixed-offset difference conjectures. -/

import Mathlib.Order.Monotone.Basic
import Lean.Elab.Tactic.Omega

/-! Kimberling–Moses, JIS 24 (2021), Article 21.3.3, §4, Conjectures 14–16. -/

namespace KimberlingMosesOffsets

/-- Zero-indexed increasing complementary enumerations of the positive integers. -/
structure Solution (c : ℕ) (A B : ℕ → ℕ) : Prop where
  a_mono : StrictMono A
  b_mono : StrictMono B
  a_pos : ∀ i, 0 < A i
  b_pos : ∀ j, 0 < B j
  disjoint : ∀ i j, A i ≠ B j
  covers : ∀ x, 0 < x → (∃ i, A i = x) ∨ (∃ j, B j = x)
  b_zero : B 0 = 1
  equation : ∀ n, A n = B (2 * n) + B (4 * n) + c

private def blockA (d : ℕ → ℕ) (q : ℕ) : ℕ := 7 * q + d q

private def blockB (d : ℕ → ℕ) (t : ℕ) : ℕ :=
  7 * (t / 6) + t % 6 + 1 + (if d (t / 6) ≤ t % 6 + 1 then 1 else 0)

private lemma block_b (d : ℕ → ℕ) (q r : ℕ) (hr : r < 6) :
    blockB d (6 * q + r) = 7 * q + r + 1 + (if d q ≤ r + 1 then 1 else 0) := by
  have hq : (6 * q + r) / 6 = q := by omega
  have hm : (6 * q + r) % 6 = r := by omega
  simp only [blockB, hq, hm]

private lemma a_bounds (d : ℕ → ℕ) (hd : ∀ q, 2 ≤ d q ∧ d q ≤ 7) (q : ℕ) :
    7 * q < blockA d q ∧ blockA d q ≤ 7 * (q + 1) := by
  have := hd q
  unfold blockA
  omega

private lemma b_bounds (d : ℕ → ℕ) (t : ℕ) :
    7 * (t / 6) < blockB d t ∧ blockB d t ≤ 7 * (t / 6 + 1) := by
  unfold blockB
  split <;> omega

private lemma a_mono (d : ℕ → ℕ) (hd : ∀ q, 2 ≤ d q ∧ d q ≤ 7) :
    StrictMono (blockA d) := by
  intro q r hqr
  have := (a_bounds d hd q).2
  have := (a_bounds d hd r).1
  omega

private lemma b_mono (d : ℕ → ℕ) : StrictMono (blockB d) := by
  intro t u htu
  have hq : t / 6 ≤ u / 6 := by omega
  rcases eq_or_lt_of_le hq with heq | hlt
  · have hr : t % 6 < u % 6 := by omega
    unfold blockB
    rw [heq]
    split <;> split <;> omega
  · have := (b_bounds d t).2
    have := (b_bounds d u).1
    omega

private lemma disjoint (d : ℕ → ℕ) (hd : ∀ q, 2 ≤ d q ∧ d q ≤ 7) (q t : ℕ) :
    blockA d q ≠ blockB d t := by
  intro heq
  have ha := a_bounds d hd q
  have hb := b_bounds d t
  have hq : t / 6 = q := by omega
  unfold blockA blockB at heq
  rw [hq] at heq
  split at heq <;> omega

private lemma covers (d : ℕ → ℕ) (hd : ∀ q, 2 ≤ d q ∧ d q ≤ 7)
    (x : ℕ) (hx : 0 < x) :
    (∃ q, blockA d q = x) ∨ (∃ t, blockB d t = x) := by
  let q := (x - 1) / 7
  let s := (x - 1) % 7 + 1
  have hs : 1 ≤ s ∧ s ≤ 7 := by dsimp [s]; omega
  have hx' : 7 * q + s = x := by dsimp [q, s]; omega
  have hq := hd q
  rcases lt_trichotomy s (d q) with hlt | heq | hgt
  · right
    refine ⟨6 * q + (s - 1), ?_⟩
    rw [block_b d q (s - 1) (by omega), ite_eq_right (by omega)]
    omega
  · exact Or.inl ⟨q, by simpa only [blockA, heq] using hx'⟩
  · right
    refine ⟨6 * q + (s - 2), ?_⟩
    rw [block_b d q (s - 2) (by omega), ite_eq_left (by omega)]
    omega

private def offset (c q : ℕ) : ℕ :=
  if c = 0 then (if q % 3 = 0 then 2 else 3)
  else if c = 5 then (if q % 3 = 0 then 7 else 6)
  else c + 2

private abbrev Listed (c : ℕ) : Prop := c = 0 ∨ c = 2 ∨ c = 3 ∨ c = 5

private lemma offset_bounds {c : ℕ} (hc : Listed c) (q : ℕ) :
    2 ≤ offset c q ∧ offset c q ≤ 7 := by
  rcases hc with rfl | rfl | rfl | rfl <;> simp [offset]
  all_goals split <;> omega

private lemma indicator_one {c : ℕ} (hc : Listed c) (q : ℕ) :
    (if offset c q ≤ 1 then 1 else 0 : ℕ) = 0 :=
  ite_eq_right (by have := offset_bounds hc q; omega)

private lemma indicator_three {c : ℕ} (hc : Listed c) (q : ℕ) :
    (if offset c q ≤ 3 then 1 else 0 : ℕ) = if c = 0 then 1 else 0 := by
  rcases hc with rfl | rfl | rfl | rfl <;> simp [offset]
  all_goals split <;> omega

private lemma indicator_five {c : ℕ} (hc : Listed c) (q : ℕ) :
    (if offset c q ≤ 5 then 1 else 0 : ℕ) = if c = 5 then 0 else 1 := by
  rcases hc with rfl | rfl | rfl | rfl <;> simp [offset]
  all_goals split <;> omega

private lemma block_equation {c : ℕ} (hc : Listed c) (n : ℕ) :
    blockA (offset c) n = blockB (offset c) (2 * n) + blockB (offset c) (4 * n) + c := by
  rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with h | h | h
  · have h2 : 2 * n = 6 * (n / 3) + 0 := by omega
    have h4 : 4 * n = 6 * (2 * (n / 3)) + 0 := by omega
    rw [h2, h4, block_b _ _ _ (by omega), block_b _ _ _ (by omega)]
    simp only [Nat.zero_add, indicator_one hc, Nat.add_zero, blockA]
    rcases hc with rfl | rfl | rfl | rfl <;> simp [offset, h] <;> omega
  · have h2 : 2 * n = 6 * (n / 3) + 2 := by omega
    have h4 : 4 * n = 6 * (2 * (n / 3)) + 4 := by omega
    rw [h2, h4, block_b _ _ _ (by omega), block_b _ _ _ (by omega)]
    change blockA (offset c) n =
      7 * (n / 3) + 2 + 1 + (if offset c (n / 3) ≤ 3 then 1 else 0) +
      (7 * (2 * (n / 3)) + 4 + 1 + (if offset c (2 * (n / 3)) ≤ 5 then 1 else 0)) + c
    rw [indicator_three hc, indicator_five hc]
    rcases hc with rfl | rfl | rfl | rfl <;> simp [blockA, offset, h] <;> omega
  · have h2 : 2 * n = 6 * (n / 3) + 4 := by omega
    have h4 : 4 * n = 6 * (2 * (n / 3) + 1) + 2 := by omega
    rw [h2, h4, block_b _ _ _ (by omega), block_b _ _ _ (by omega)]
    change blockA (offset c) n =
      7 * (n / 3) + 4 + 1 + (if offset c (n / 3) ≤ 5 then 1 else 0) +
      (7 * (2 * (n / 3) + 1) + 2 + 1 +
        (if offset c (2 * (n / 3) + 1) ≤ 3 then 1 else 0)) + c
    rw [indicator_five hc, indicator_three hc]
    rcases hc with rfl | rfl | rfl | rfl <;> simp [blockA, offset, h] <;> omega

private lemma blocks_solve {c : ℕ} (hc : Listed c) :
    Solution c (blockA (offset c)) (blockB (offset c)) := by
  refine ⟨a_mono _ (offset_bounds hc), b_mono _,
    fun i => (Nat.zero_le _).trans_lt (a_bounds _ (offset_bounds hc) i).1,
    fun j => (Nat.zero_le _).trans_lt (b_bounds _ j).1,
    disjoint _ (offset_bounds hc), covers _ (offset_bounds hc), ?_, block_equation hc⟩
  change 1 + (if offset c 0 ≤ 1 then 1 else 0) = 1
  rw [indicator_one hc]

-- Two increasing enumerations with the same values below a bound agree there.
private lemma matching_prefix {B B' : ℕ → ℕ} (hB : StrictMono B) (hB' : StrictMono B')
    {bound : ℕ}
    (hmem : ∀ x < bound, (∃ j, B j = x) ↔ (∃ j, B' j = x)) :
    ∀ j, B j < bound → B j = B' j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hsmall
    obtain ⟨i, hi⟩ := (hmem _ hsmall).mp ⟨j, rfl⟩
    rcases lt_trichotomy i j with hij | rfl | hji
    · have h := ih i hij ((hB hij).trans hsmall)
      have := hB hij
      omega
    · exact hi.symm
    · have hb' := hB' hji
      rw [hi] at hb'
      obtain ⟨l, hl⟩ := (hmem _ (hb'.trans hsmall)).mpr ⟨j, rfl⟩
      have hlj : l < j := by
        by_contra h
        have := hB.monotone (by omega : j ≤ l)
        omega
      have h := ih l hlj (by omega)
      have := hB' hlj
      omega

private lemma no_smaller_a {c : ℕ} {A B A' B' : ℕ → ℕ}
    (s : Solution c A B) (s' : Solution c A' B') {n : ℕ}
    (agree : ∀ i < n, A i = A' i) : ¬ A n < A' n := by
  intro hlt
  have hprefix : ∀ x < A n, (∃ j, B j = x) ↔ (∃ j, B' j = x) := by
    intro x hx
    constructor
    · rintro ⟨j, hj⟩
      rcases s'.covers x (hj ▸ s.b_pos j) with ⟨i, hi⟩ | hmem
      · have hin : i < n := by
          by_contra h
          have := s'.a_mono.monotone (by omega : n ≤ i)
          omega
        exact False.elim (s.disjoint i j (by rw [agree i hin, hi, hj]))
      · exact hmem
    · rintro ⟨j, hj⟩
      rcases s.covers x (hj ▸ s'.b_pos j) with ⟨i, hi⟩ | hmem
      · have hin : i < n := by
          by_contra h
          have := s.a_mono.monotone (by omega : n ≤ i)
          omega
        exact False.elim (s'.disjoint i j (by rw [← agree i hin, hi, hj]))
      · exact hmem
  have h1 : B (2 * n) < A n := by
    rw [s.equation]
    have := s.b_pos (4 * n)
    omega
  have h2 : B (4 * n) < A n := by
    rw [s.equation]
    have := s.b_pos (2 * n)
    omega
  have hEq1 := matching_prefix s.b_mono s'.b_mono hprefix _ h1
  have hEq2 := matching_prefix s.b_mono s'.b_mono hprefix _ h2
  rw [s.equation, s'.equation, hEq1, hEq2] at hlt
  exact (Nat.lt_irrefl _) hlt

private lemma unique_solution {c : ℕ} {A B A' B' : ℕ → ℕ}
    (s : Solution c A B) (s' : Solution c A' B') : A = A' ∧ B = B' := by
  have ha : ∀ n, A n = A' n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      exact le_antisymm
        (Nat.le_of_not_gt (no_smaller_a s' s fun i hi => (ih i hi).symm))
        (Nat.le_of_not_gt (no_smaller_a s s' ih))
  refine ⟨funext ha, funext fun j => ?_⟩
  have hp : ∀ x < B j + 1, (∃ i, B i = x) ↔ (∃ i, B' i = x) := by
    intro x _
    constructor
    · rintro ⟨i, hi⟩
      rcases s'.covers x (hi ▸ s.b_pos i) with ⟨l, hl⟩ | hm
      · exact False.elim (s.disjoint l i (by rw [ha, hl, hi]))
      · exact hm
    · rintro ⟨i, hi⟩
      rcases s.covers x (hi ▸ s'.b_pos i) with ⟨l, hl⟩ | hm
      · exact False.elim (s'.disjoint l i (by rw [← ha, hl, hi]))
      · exact hm
  exact matching_prefix s.b_mono s'.b_mono hp j (by omega)

/-- Conjecture 14, for the comparison offset 2. -/
theorem conjecture14 {a b aHat bHat : ℕ → ℕ}
    (base : Solution 0 a b) (shifted : Solution 2 aHat bHat) (n : ℕ) :
    (aHat n : ℤ) - (a n : ℤ) = if n % 3 = 0 then 2 else 1 := by
  rw [(unique_solution base (blocks_solve (Or.inl rfl))).1,
    (unique_solution shifted (blocks_solve (Or.inr (Or.inl rfl)))).1]
  by_cases hn : n % 3 = 0 <;> simp [blockA, offset, hn] <;> omega

/-- Conjecture 15, for the comparison offset 3. -/
theorem conjecture15 {a b aHat bHat : ℕ → ℕ}
    (base : Solution 0 a b) (shifted : Solution 3 aHat bHat) (n : ℕ) :
    (aHat n : ℤ) - (a n : ℤ) = if n % 3 = 0 then 3 else 2 := by
  rw [(unique_solution base (blocks_solve (Or.inl rfl))).1,
    (unique_solution shifted (blocks_solve (Or.inr (Or.inr (Or.inl rfl))))).1]
  by_cases hn : n % 3 = 0 <;> simp [blockA, offset, hn] <;> omega

/-- Conjecture 16, for the comparison offset 5. -/
theorem conjecture16 {a b aHat bHat : ℕ → ℕ}
    (base : Solution 0 a b) (shifted : Solution 5 aHat bHat) (n : ℕ) :
    (aHat n : ℤ) - (a n : ℤ) = if n % 3 = 0 then 5 else 3 := by
  rw [(unique_solution base (blocks_solve (Or.inl rfl))).1,
    (unique_solution shifted (blocks_solve (Or.inr (Or.inr (Or.inr rfl))))).1]
  by_cases hn : n % 3 = 0 <;> simp [blockA, offset, hn] <;> omega

end KimberlingMosesOffsets
