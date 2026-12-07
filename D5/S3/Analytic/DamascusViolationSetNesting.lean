/- GID: D5/S3/Analytic/DamascusViolationSetNesting
   generality: I
   mirror-B: D5/B/S3/Analytic/DamascusViolationSetNesting
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Analytic/DamascusViolationSetNesting.claim; result=D5/S3/Analytic/DamascusViolationSetNesting.result; claim=D5/S3/Analytic/DamascusViolationSetNesting.claim
   digest: A four-coordinate tuple refutes nesting of the Damascus violation sets. -/

/-
proof_shape: result is bind-only by exact rational normalization and specialization.
The private witness and its two membership lemmas supply the counterexample used by result.
escape_witness: none
admission_basis: open-problem-resolution (#41380; Refuted)
Direct frozen dependencies: DamascusViolationSetBoundedness.term, .H, and .I.
-/

import D5.S3.Analytic.DamascusViolationSetBoundedness

set_option autoImplicit false

namespace D5.S3.Analytic.DamascusViolationSetNesting

open D5.S3.Analytic.DamascusViolationSetBoundedness (H I term)

/-- The increasing-family assertion for arbitrary positive dimension in Section 5,
Question (iii) of *Variants of the Damascus inequality* (#41380). -/
def claim : Prop :=
  ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → I n m ⊆ I (n + 1) m

private noncomputable def witness : Fin 4 → ℝ := ![5 / 3, 5 / 3, 3 / 8, 24 / 25]

private theorem witness_mem_eight : witness ∈ I 8 4 := by
  change (witness ∈ H 4) ∧ 0 < ∑ i : Fin 4, term 8 (witness i)
  constructor
  · change (∀ i : Fin 4, 0 < witness i) ∧ (∏ i : Fin 4, witness i) = 1
    constructor
    · intro i
      fin_cases i <;>
        norm_num [witness, Matrix.cons_val_zero', Matrix.cons_val_two, Matrix.cons_val_three]
    · norm_num [Fin.prod_univ_four, witness, Matrix.cons_val_two, Matrix.cons_val_three]
  · norm_num [Fin.sum_univ_four, witness, term, Matrix.cons_val_two, Matrix.cons_val_three]

private theorem witness_not_mem_nine : witness ∉ I 9 4 := by
  intro h
  have hneg : (∑ i : Fin 4, term 9 (witness i)) < 0 := by
    norm_num [Fin.sum_univ_four, witness, term, Matrix.cons_val_two, Matrix.cons_val_three]
  exact lt_asymm hneg h.2

theorem result : ¬ claim := by
  intro h
  exact witness_not_mem_nine (h 4 8 (by norm_num) (by norm_num) witness_mem_eight)

end D5.S3.Analytic.DamascusViolationSetNesting
