/- GID: D5/S1/Words/Forbidden/NaimiAdjacentBorderRefutation
   generality: I
   mirror-B: D5/B/S1/Words/Forbidden/NaimiAdjacentBorderRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: [gid:D5/S1/Words/Forbidden/NaimiDirectedOverlap]
   utility: kind=certified-instance; basis=refutes=gid:D5/S1/Words/Forbidden/NaimiAdjacentBorderRefutation.claim; result=D5/S1/Words/Forbidden/NaimiAdjacentBorderRefutation.result; claim=D5/S1/Words/Forbidden/NaimiAdjacentBorderRefutation.claim
   digest: The cycle 01, 34, 12, 56 refutes both proposed hypotheses on the host 012. -/

import D5.S1.Words.Forbidden.NaimiDirectedOverlap

/-!
The labeled occurrences in the host `012` are `01` at start zero and `12` at
start one. Their successors `34` and `56` demand different letters at
coordinate one. The same cycle satisfies both hypotheses in §8.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S1.Words.Forbidden.NaimiAdjacentBorderRefutation

open D5.S1.Words.Forbidden.NaimiDirectedOverlap

variable {α : Type*} {m c : ℕ}

private def Similar (p q : Word α m) : Prop := ∀ k, Border p p k ↔ Border q q k

private def Compatible (p q : Word α m) : Prop :=
  Similar p q ∧ ∀ k, Border p q k ↔ Border q p k

private def AdjacentCompatible (p : Fin c → Word α m) : Prop :=
  ∀ i, Compatible (p i) (p (finRotate c i))

/-- Section 8's proposed weaker condition. Equality for each edge and its successor
is equivalent to equality between the incoming and outgoing edges at each label. -/
private def WeakCondition (p : Fin c → Word α m) : Prop :=
  (∀ i j, Similar (p i) (p j)) ∧
  ∀ i k, Border (p ((finRotate c).symm i)) (p i) k ↔
    Border (p i) (p (finRotate c i)) k

def AdjacentSuffices : Prop :=
  ∀ (α : Type) [Finite α] (c m : ℕ), 3 ≤ c → 0 < m →
    ∀ p : Fin c → Word α m,
      Function.Injective p → AdjacentCompatible p → CanReplace p (finRotate c)

def WeakSuffices : Prop :=
  ∀ (α : Type) [Finite α] (c m : ℕ), 3 ≤ c → 0 < m →
    ∀ p : Fin c → Word α m,
      Function.Injective p → WeakCondition p → CanReplace p (finRotate c)

def examplePatterns : Fin 4 → Word (Fin 7) 2 :=
  ![![0, 1], ![3, 4], ![1, 2], ![5, 6]]

def exampleWord : Word (Fin 7) 3 := ![0, 1, 2]

private theorem examplePatterns_injective : Function.Injective examplePatterns := by
  decide

private theorem border_two {p q : Word α 2} (k : ℕ) :
    Border p q k ↔ k = 0 ∨ (k = 1 ∧ p 1 = q 0) ∨ (k = 2 ∧ p = q) := by
  rcases k with _ | _ | _ | k
  · simp [Border]
  · simp [Border]
  · simp [Border, funext_iff]
  · have hk : ¬ k + 1 + 1 + 1 ≤ 2 := by omega
    simp [Border, hk]

private theorem example_adjacent_compatible : AdjacentCompatible examplePatterns := by
  have self : ∀ i : Fin 4, examplePatterns i 1 ≠ examplePatterns i 0 := by decide
  have forward : ∀ i : Fin 4, examplePatterns i 1 ≠ examplePatterns (finRotate 4 i) 0 := by decide
  have backward : ∀ i : Fin 4, examplePatterns (finRotate 4 i) 1 ≠ examplePatterns i 0 := by decide
  have distinct : ∀ i : Fin 4, i ≠ finRotate 4 i := by decide
  intro i
  constructor
  · intro k
    simp [border_two, self]
  · intro k
    rw [border_two, border_two]
    simp only [forward i, backward i, examplePatterns_injective.eq_iff, distinct i,
      Ne.symm (distinct i), and_false, or_false]

private theorem example_weak_condition : WeakCondition examplePatterns := by
  have self : ∀ i : Fin 4, examplePatterns i 1 ≠ examplePatterns i 0 := by decide
  have forward : ∀ i : Fin 4, examplePatterns i 1 ≠ examplePatterns (finRotate 4 i) 0 := by decide
  have distinct : ∀ i : Fin 4, i ≠ finRotate 4 i := by decide
  constructor
  · intro i j k
    simp [border_two, self]
  · intro i k
    have prev := forward ((finRotate 4).symm i)
    have pd := distinct ((finRotate 4).symm i)
    rw [Equiv.apply_symm_apply] at prev pd
    rw [border_two, border_two]
    simp only [prev, forward i, examplePatterns_injective.eq_iff, pd, distinct i,
      and_false, or_false]

private theorem example_exact_record :
    record examplePatterns exampleWord = {(0, 0), (1, 2)} := by decide

private theorem occurs_of_example_record (s : Start 2 3) (i : Fin 4)
    (h : (s, i) ∈ ({(0, 0), (1, 2)} : Finset (Constraint (Fin 4) 2 3))) :
    Occurs (examplePatterns i) exampleWord s := by
  rw [← example_exact_record] at h
  exact (Finset.mem_filter.mp h).2

private theorem example_no_shifted_word :
    ¬ ∃ w : Word (Fin 7) 3,
        ∀ s i, Occurs (examplePatterns i) exampleWord s ↔
          Occurs (examplePatterns (finRotate 4 i)) w s := by
  rintro ⟨w, hw⟩
  have h01 : Occurs (examplePatterns 0) exampleWord 0 :=
    occurs_of_example_record 0 0 (by decide)
  have h12 : Occurs (examplePatterns 2) exampleWord 1 :=
    occurs_of_example_record 1 2 (by decide)
  have h34 := (hw 0 0).mp h01 1
  have h56 := (hw 1 2).mp h12 0
  change w 1 = 4 at h34
  change w 1 = 5 at h56
  exact (by decide : (4 : Fin 7) ≠ 5) (h34.symm.trans h56)

private theorem example_no_bijection : ¬ CanReplace examplePatterns (finRotate 4) := by
  rintro ⟨Φ, hΦ⟩
  exact example_no_shifted_word ⟨Φ 3 exampleWord, hΦ 3 exampleWord⟩

private theorem adjacent_compatibility_refuted : ¬ AdjacentSuffices := by
  intro h
  exact example_no_bijection
    (h (Fin 7) 4 2 (by decide) (by decide) examplePatterns examplePatterns_injective
      example_adjacent_compatible)

private theorem weak_condition_refuted : ¬ WeakSuffices := by
  intro h
  exact example_no_bijection
    (h (Fin 7) 4 2 (by decide) (by decide) examplePatterns examplePatterns_injective
      example_weak_condition)

/-- At least one of the two proposed sufficient conditions works universally. -/
def claim : Prop := AdjacentSuffices ∨ WeakSuffices

/-- A single incompatible pair of output occurrences refutes each proposal. -/
theorem result : ¬ claim := by
  rintro (adjacent | weak)
  · exact adjacent_compatibility_refuted adjacent
  · exact weak_condition_refuted weak

end D5.S1.Words.Forbidden.NaimiAdjacentBorderRefutation
