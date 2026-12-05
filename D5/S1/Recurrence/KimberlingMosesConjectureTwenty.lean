/- GID: D5/S1/Recurrence/KimberlingMosesConjectureTwenty
   generality: I
   mirror-B: D5/B/S1/Recurrence/KimberlingMosesConjectureTwenty
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S1/Recurrence/KimberlingMosesConjectureTwenty.claim; result=D5/S1/Recurrence/KimberlingMosesConjectureTwenty.result; claim=D5/S1/Recurrence/KimberlingMosesConjectureTwenty.claim
   digest: A unique complementary solution occurs below the printed offset bound. -/

/-
result
proof_shape: content
escape_witness: The unique infinite solution at u = v = k = 1 and c = -2.
admission_basis: open-problem-resolution (#39430)
Direct frozen dependencies: none.
-/

import Lean.Elab.Tactic.Omega

namespace KimberlingMosesConjectureTwenty

private abbrev Pair := (Nat → Nat) × (Nat → Nat)

/-- Naturals encode the values, with positivity, while the recurrence is in Int. -/
private structure Solution (u v : Int) (k : Nat) (c : Int) (p : Pair) : Prop where
  a_positive : ∀ n, 0 < p.1 n
  b_positive : ∀ n, 0 < p.2 n
  a_increasing : ∀ ⦃i j : Nat⦄, i < j → p.1 i < p.1 j
  b_increasing : ∀ ⦃i j : Nat⦄, i < j → p.2 i < p.2 j
  disjoint : ∀ i j, p.1 i ≠ p.2 j
  covers : ∀ x, 0 < x → (∃ i, p.1 i = x) ∨ (∃ j, p.2 j = x)
  first_b : p.2 0 = 1
  equation : ∀ n, (p.1 n : Int) = u * (p.2 n : Int) + v * (p.2 (n + k) : Int) + c

private def UniqueSolution (u v : Int) (k : Nat) (c : Int) : Prop :=
  ∃ p, Solution u v k c p ∧ ∀ q, Solution u v k c q → q = p

/-- Kimberling and Moses, Conjecture 20, with the positive offset index encoded in Nat. -/
def claim : Prop :=
  ∀ (u v c : Int) (k : Nat), 1 ≤ u → u ≤ v → 1 ≤ k →
    (UniqueSolution u v k c ↔ c ≥ 2 - u - v + (k : Int) - v * (k : Int))

private def witnessA (n : Nat) : Nat := 3 * n + 2

private def witnessB (n : Nat) : Nat := 3 * (n / 2) + 1 + 2 * (n % 2)

private theorem witness_solution : Solution 1 1 1 (-2) (witnessA, witnessB) := by
  constructor
  · intro n
    change 0 < witnessA n
    unfold witnessA
    omega
  · intro n
    change 0 < witnessB n
    unfold witnessB
    omega
  · intro i j h
    change witnessA i < witnessA j
    unfold witnessA
    omega
  · intro i j h
    change witnessB i < witnessB j
    unfold witnessB
    omega
  · intro i j
    change witnessA i ≠ witnessB j
    unfold witnessA witnessB
    omega
  · intro x hx
    change (∃ i, witnessA i = x) ∨ (∃ j, witnessB j = x)
    by_cases htwo : x % 3 = 2
    · left
      exact ⟨x / 3, by unfold witnessA; omega⟩
    · right
      by_cases hone : x % 3 = 1
      · exact ⟨2 * (x / 3), by unfold witnessB; omega⟩
      · exact ⟨2 * (x / 3) - 1, by unfold witnessB; omega⟩
  · rfl
  · intro n
    change (witnessA n : Int) = 1 * (witnessB n : Int) + 1 * (witnessB (n + 1) : Int) + (-2)
    unfold witnessA witnessB
    omega

private theorem recurrence {p : Pair} (h : Solution 1 1 1 (-2) p) (n : Nat) :
    (p.1 n : Int) = (p.2 n : Int) + (p.2 (n + 1) : Int) - 2 := by
  have eq := h.equation n
  omega

private theorem initial {p : Pair} (h : Solution 1 1 1 (-2) p) :
    p.1 0 = 2 ∧ p.2 1 = 3 := by
  have first := h.first_b
  have next := h.b_increasing (i := 0) (j := 1) (by decide)
  have eq := recurrence h 0
  change (p.1 0 : Int) = (p.2 0 : Int) + (p.2 1 : Int) - 2 at eq
  have avoid := h.disjoint 0 0
  have bLower : 3 ≤ p.2 1 := by omega
  by_cases seed : p.2 1 = 3
  · exact ⟨by omega, seed⟩
  exfalso
  have bLarge : 4 ≤ p.2 1 := by omega
  have aLarge : 3 ≤ p.1 0 := by omega
  rcases h.covers 2 (by decide) with ⟨i, hi⟩ | ⟨j, hj⟩
  · cases i with
    | zero => omega
    | succ i =>
      have inc := h.a_increasing (i := 0) (j := i + 1) (by omega)
      omega
  · cases j with
    | zero => omega
    | succ j =>
      by_cases hj' : j = 0
      · subst j
        change p.2 1 = 2 at hj
        omega
      · have inc := h.b_increasing (i := 1) (j := j + 1) (by omega)
        omega

private theorem later_a_above {p : Pair} (h : Solution 1 1 1 (-2) p)
    {n i : Nat} (hn : 1 ≤ n) (hi : n ≤ i) :
    p.2 (n + 1) < p.1 i := by
  have seed := (initial h).2
  have bn : 3 ≤ p.2 n := by
    by_cases hn' : n = 1
    · subst n
      exact Nat.le_of_eq seed.symm
    · have inc := h.b_increasing (by omega : 1 < n)
      omega
  have eq := recurrence h n
  have above : p.2 (n + 1) < p.1 n := by omega
  by_cases hi' : n = i
  · simpa only [hi'] using above
  · exact Nat.lt_trans above (h.a_increasing (by omega : n < i))

private theorem next_b_le {p q : Pair}
    (hp : Solution 1 1 1 (-2) p) (hq : Solution 1 1 1 (-2) q)
    {n : Nat} (hn : 1 ≤ n) (sameB : p.2 n = q.2 n)
    (sameA : ∀ i, i < n → p.1 i = q.1 i) :
    p.2 (n + 1) ≤ q.2 (n + 1) := by
  apply Nat.le_of_not_gt
  intro lt
  have incQ := hq.b_increasing (i := n) (j := n + 1) (by omega)
  obtain ⟨i, hi⟩ | ⟨j, hj⟩ :=
    hp.covers (q.2 (n + 1)) (hq.b_positive _)
  · by_cases inPrefix : i < n
    · exact hq.disjoint i (n + 1) ((sameA i inPrefix).symm.trans hi)
    · have above := later_a_above hp hn (by omega : n ≤ i)
      omega
  · by_cases hjLower : j < n
    · have inc := hp.b_increasing hjLower
      omega
    · by_cases hjEqual : j = n
      · subst j
        omega
      · by_cases hjNext : j = n + 1
        · subst j
          omega
        · have inc := hp.b_increasing (by omega : n + 1 < j)
          omega

private theorem solution_unique {p q : Pair}
    (hp : Solution 1 1 1 (-2) p) (hq : Solution 1 1 1 (-2) q) :
    p = q := by
  have agree (m : Nat) :
      (∀ i, i ≤ m → p.1 i = q.1 i) ∧
      (∀ j, j ≤ m + 1 → p.2 j = q.2 j) := by
    induction m with
    | zero =>
      constructor
      · intro i hi
        have : i = 0 := by omega
        subst i
        exact (initial hp).1.trans (initial hq).1.symm
      · intro j hj
        by_cases hz : j = 0
        · subst j
          exact hp.first_b.trans hq.first_b.symm
        · have : j = 1 := by omega
          subst j
          exact (initial hp).2.trans (initial hq).2.symm
    | succ m ih =>
      have prevB : p.2 (m + 1) = q.2 (m + 1) := ih.2 _ (by omega)
      have nextB : p.2 (m + 1 + 1) = q.2 (m + 1 + 1) :=
        Nat.le_antisymm
          (next_b_le hp hq (n := m + 1) (by omega) prevB
            (fun i hi => ih.1 i (by omega)))
          (next_b_le hq hp (n := m + 1) (by omega) prevB.symm
            (fun i hi => (ih.1 i (by omega)).symm))
      constructor
      · intro i hi
        by_cases old : i ≤ m
        · exact ih.1 i old
        · have : i = m + 1 := by omega
          subst i
          have ep := recurrence hp (m + 1)
          have eq := recurrence hq (m + 1)
          omega
      · intro j hj
        by_cases old : j ≤ m + 1
        · exact ih.2 j old
        · have : j = m + 1 + 1 := by omega
          subst j
          exact nextB
  exact Prod.ext (funext fun i => (agree i).1 i (by omega))
    (funext fun j => (agree j).2 j (by omega))

private theorem witness_unique : UniqueSolution 1 1 1 (-2) :=
  ⟨(witnessA, witnessB), witness_solution, fun _ h => solution_unique h witness_solution⟩

/-- The parameter choice (1, 1, 1, -2) refutes necessity of the printed bound. -/
theorem result : ¬ claim := by
  intro conjecture
  have impossible := (conjecture 1 1 (-2) 1 (by decide) (by decide) (by decide)).mp
    witness_unique
  omega

end KimberlingMosesConjectureTwenty
