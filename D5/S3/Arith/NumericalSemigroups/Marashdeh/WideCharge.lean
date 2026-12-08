/- GID: D5/S3/Arith/NumericalSemigroups/Marashdeh/WideCharge
   generality: G
   mirror-B: D5/B/S3/Arith/NumericalSemigroups/Marashdeh/WideCharge
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Wide offset pairs give an injective charge with bounded coordinates. -/
import Lean

namespace Marashdeh

/-- Offset data for the branch where the largest first-layer offset is more than
half of the last second-layer offset. Here the last offset is largest + width. -/
structure WideOffsets where
  first : Nat → Prop
  second : Nat → Prop
  largest : Nat
  width : Nat
  smallMax : Nat
  belowWidthMax : Nat
  largest_mem : first largest
  largest_second : second largest
  smallMax_mem : first smallMax
  smallMax_le : smallMax ≤ width
  belowWidthMax_mem : first belowWidthMax
  belowWidthMax_lt : 0 < width → belowWidthMax < width
  belowWidth_bound : ∀ {p}, first p → p < width → p ≤ belowWidthMax
  sums : ∀ {p q}, first p → first q → p + q ≤ largest + width → second (p + q)

namespace WideOffsets

variable (D : WideOffsets)

/-- The pair of offsets gives a pseudo-Frobenius gap followed by a second-layer
member strictly before the last member below the conductor. -/
def ValidPair (j s : Nat) : Prop :=
  ¬ D.second j ∧ D.second s ∧ j < s ∧ s < D.largest + D.width

/-- A decomposable shifted offset whose next shift is a first-layer gap. -/
def DecomposableShift (x y : Nat) : Prop :=
  x = D.smallMax + y ∧ 0 < y ∧ y < D.smallMax ∧ ¬ D.first y ∧
    ∃ p q, D.first p ∧ D.first q ∧ p ≤ D.width ∧ q ≤ D.width ∧ x = p + q

inductive Charge : Nat → Nat → Nat → Prop where
  | ordinary {x y h} (shift : D.DecomposableShift x y)
      (first_mem : D.first h) (missing : ¬ D.second (y + h))
      (beforeLast : D.smallMax + h < D.largest + D.width) :
      Charge x (y + h) (D.smallMax + h)
  | replacement {x y p q}
      (shift : D.DecomposableShift x y) (atWidth : D.smallMax = D.width)
      (missing : ¬ D.second (D.largest + y))
      (first_mem : D.first p) (other_mem : D.first q)
      (first_lt : p < D.width) (other_lt : q < D.width) (sum : x = p + q) :
      Charge x (D.largest + y) (D.largest + p)
  | belowSmallMax {x} (missing : ¬ D.second x)
      (belowLargest : x < D.largest) (strict : D.smallMax < D.width) :
      Charge x x (D.largest + D.smallMax)
  | atWidthLow {x} (missing : ¬ D.second x)
      (belowLargest : x < D.largest) (positive : 0 < D.width)
      (atWidth : D.smallMax = D.width)
      (low : x + D.width ≤ D.largest + D.belowWidthMax) :
      Charge x x (D.largest + D.belowWidthMax)
  | atWidthHigh {x} (missing : ¬ D.second x)
      (belowLargest : x < D.largest) (positive : 0 < D.width)
      (atWidth : D.smallMax = D.width)
      (high : D.largest + D.belowWidthMax < x + D.width) :
      Charge x x D.largest

private theorem charge_valid {x j s : Nat} (c : D.Charge x j s) : D.ValidPair j s := by
  cases c with
  | ordinary shift first_mem missing beforeLast =>
    exact ⟨missing, D.sums D.smallMax_mem first_mem (by omega), by
      have h := shift.2.2.1
      omega, beforeLast⟩
  | replacement shift atWidth missing first_mem other_mem first_lt other_lt sum =>
    have eq := shift.1
    exact ⟨missing, D.sums D.largest_mem first_mem (by omega), by omega, by omega⟩
  | belowSmallMax missing belowLargest strict =>
    exact ⟨missing, D.sums D.largest_mem D.smallMax_mem (by omega), by omega, by omega⟩
  | atWidthLow missing belowLargest positive _ _ =>
    have lt := D.belowWidthMax_lt positive
    exact ⟨missing, D.sums D.largest_mem D.belowWidthMax_mem (by omega),
      by omega, by omega⟩
  | atWidthHigh missing belowLargest positive _ _ =>
    exact ⟨missing, D.largest_second, belowLargest, by omega⟩


/-- A gap shift at the width can only come from summands below the width. -/
private theorem gap_lt_belowWidthMax {x y : Nat}
    (shift : D.DecomposableShift x y) (atWidth : D.smallMax = D.width)
    (positive : 0 < D.width) : y < D.belowWidthMax := by
  rcases shift with ⟨shift_eq, y_pos, _, missing, p, q, hp, hq, hple, hqle, sum⟩
  have p_lt : p < D.width := by
    by_cases h : p < D.width
    · exact h
    have : y = q := by omega
    exact (missing (this ▸ hq)).elim
  have q_lt : q < D.width := by
    by_cases h : q < D.width
    · exact h
    have : y = p := by omega
    exact (missing (this ▸ hp)).elim
  have pb := D.belowWidth_bound hp p_lt
  have qb := D.belowWidth_bound hq q_lt
  have ub := D.belowWidthMax_lt positive
  omega

private theorem ordinary_replacement_disjoint {x y h x' y' p q : Nat}
    (shift : D.DecomposableShift x y)
    (otherShift : D.DecomposableShift x' y') (atWidth : D.smallMax = D.width)
    (q_mem : D.first q) (sum : x' = p + q)
    (eqFirst : y + h = D.largest + y') (eqSecond : D.smallMax + h = D.largest + p) :
    False := by
  have otherShift_eq := otherShift.1
  have : y = q := by omega
  exact shift.2.2.2.1 (this ▸ q_mem)

private theorem ordinary_high_disjoint {x y h x' : Nat}
    (shift : D.DecomposableShift x y)
    (positive : 0 < D.width) (atWidth : D.smallMax = D.width)
    (high : D.largest + D.belowWidthMax < x' + D.width)
    (eqFirst : y + h = x') (eqSecond : D.smallMax + h = D.largest) :
    False := by
  have : y < D.belowWidthMax := D.gap_lt_belowWidthMax shift atWidth positive
  omega

/-- Two terminal offsets that receive the same second-layer pair are equal. -/
private theorem charge_left_unique {x x' j j' s s' : Nat}
    (c : D.Charge x j s) (c' : D.Charge x' j' s')
    (eqFirst : j = j') (eqSecond : s = s') : x = x' := by
  cases c <;> cases c' <;>
    try (first | omega | (have h := ‹D.DecomposableShift _ _›.2.1; omega))

  case ordinary.ordinary =>
    rename_i y h shift hm miss last y' h' shift' hm' miss' last'
    have eq := shift.1
    have eq' := shift'.1
    omega
  case ordinary.replacement =>
    exfalso
    exact D.ordinary_replacement_disjoint
      ‹D.DecomposableShift x _› ‹D.DecomposableShift x' _›
      (by assumption) (by assumption) (by assumption) eqFirst eqSecond
  case ordinary.atWidthHigh =>
    exfalso
    exact D.ordinary_high_disjoint ‹D.DecomposableShift x _›
      (by assumption) (by assumption) (by assumption) eqFirst eqSecond
  case replacement.ordinary =>
    rename_i y p q shift edge miss pm qm plt qlt sum y' h' shift' hm' miss' last'
    exact (D.ordinary_replacement_disjoint
      shift' shift edge qm sum eqFirst.symm eqSecond.symm).elim
  case replacement.replacement =>
    rename_i y p q shift edge miss pm qm plt qlt sum
      y' p' q' shift' edge' miss' pm' qm' plt' qlt' sum'
    have eq := shift.1
    have eq' := shift'.1
    omega
  case atWidthHigh.ordinary =>
    exfalso
    exact D.ordinary_high_disjoint ‹D.DecomposableShift x' _›
      (by assumption) (by assumption) (by assumption) eqFirst.symm eqSecond.symm

/-- Missing second-layer offsets at positive width and decomposable shifts
whose first-layer gap has a missing sum. -/
def NeedsPair (x : Nat) : Prop :=
  (¬ D.second x ∧ x < D.largest ∧ 0 < D.width) ∨
    ∃ y h, D.DecomposableShift x y ∧ D.first h ∧
      ¬ D.second (y + h) ∧ h ≤ D.largest

private theorem charge_exists {x : Nat} (cases : D.NeedsPair x) :
    ∃ j s, D.Charge x j s := by
  rcases cases with ⟨missing, belowLargest, positive⟩ |
    ⟨y, h, shift, first_mem, missing, h_le⟩
  · have u_le := D.smallMax_le
    by_cases strict : D.smallMax < D.width
    · exact ⟨_, _, .belowSmallMax missing belowLargest strict⟩
    have atWidth : D.smallMax = D.width := by omega
    by_cases low : x + D.width ≤ D.largest + D.belowWidthMax
    · exact ⟨_, _, .atWidthLow missing belowLargest positive atWidth low⟩
    exact ⟨_, _, .atWidthHigh missing belowLargest positive atWidth (by omega)⟩
  · have u_le := D.smallMax_le
    by_cases beforeLast : D.smallMax + h < D.largest + D.width
    · exact ⟨_, _, .ordinary shift first_mem missing beforeLast⟩
    have atWidth : D.smallMax = D.width := by omega
    have lastFirst : h = D.largest := by omega
    have ⟨shift_eq, _, _, gap, p, q, hp, hq, hp_le, hq_le, sum⟩ := shift
    have p_lt : p < D.width := by
      by_cases h : p < D.width
      · exact h
      have : y = q := by omega
      exact (gap (this ▸ hq)).elim
    have q_lt : q < D.width := by
      by_cases h : q < D.width
      · exact h
      have : y = p := by omega
      exact (gap (this ▸ hp)).elim
    subst h
    exact ⟨_, _, .replacement shift atWidth (by
      simpa [Nat.add_comm] using missing) hp hq p_lt q_lt sum⟩


/-- Select one pair per eligible offset. Every selected pair is valid and the
selected pairs determine their original offsets. -/
theorem exists_injective_pair_charge :
    ∃ assign : {x : Nat // D.NeedsPair x} → Nat × Nat,
      (∀ x, D.ValidPair (assign x).1 (assign x).2) ∧
      (∀ x x', assign x = assign x' → x = x') := by
  classical
  have available (x : {x : Nat // D.NeedsPair x}) :
      ∃ pair : Nat × Nat, D.Charge x.val pair.1 pair.2 := by
    obtain ⟨j, s, h⟩ := D.charge_exists x.property
    exact ⟨(j, s), h⟩
  let assign (x : {x : Nat // D.NeedsPair x}) := Classical.choose (available x)
  have specification (x : {x : Nat // D.NeedsPair x}) :
      D.Charge x.val (assign x).1 (assign x).2 := Classical.choose_spec (available x)
  refine ⟨assign, fun x => D.charge_valid (specification x), ?_⟩
  intro x x' eq
  exact Subtype.ext (D.charge_left_unique (specification x) (specification x')
    (congrArg Prod.fst eq) (congrArg Prod.snd eq))


end WideOffsets
end Marashdeh
