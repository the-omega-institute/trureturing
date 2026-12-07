/- GID: D5/S0/Rewriting/TalmageListReversalRefutation
   generality: I
   mirror-B: D5/B/S0/Rewriting/TalmageListReversalRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: [mathlib/module/Mathlib.Logic.Relation, mathlib/module/Mathlib.Data.List.Nodup]
   utility: kind=certified-instance; basis=refutes=gid:D5/S0/Rewriting/TalmageListReversalRefutation.claim; result=D5/S0/Rewriting/TalmageListReversalRefutation.result; claim=D5/S0/Rewriting/TalmageListReversalRefutation.claim
   digest: Refutes maximum-entry monotonicity for Muniz's list reversal. -/

/- Formalization classification:
   proof_shape: result: content
   escape_witness: deadlock at cap 8 and contextual reachability at cap 9
   admission_basis: open-problem-resolution (issue #37366)
   Direct frozen dependencies: none (pinned Mathlib only)
-/

import Mathlib.Data.List.Nodup
import Mathlib.Logic.Relation

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.Rewriting.TalmageListReversalRefutation

/-- The entries are distinct and lie between one and the fixed cap. -/
def Valid (cap : Nat) (xs : List Nat) : Prop :=
  xs.Nodup ∧ ∀ x ∈ xs, 0 < x ∧ x ≤ cap

/-- A split or an adjacent combine with the same untouched prefix and suffix. -/
inductive Move (cap : Nat) : List Nat → List Nat → Prop where
  | split (pre suffix : List Nat) (a b : Nat)
      (source : Valid cap (pre ++ [a + b] ++ suffix))
      (target : Valid cap (pre ++ [a, b] ++ suffix)) :
      Move cap (pre ++ [a + b] ++ suffix) (pre ++ [a, b] ++ suffix)
  | combine (pre suffix : List Nat) (a b : Nat)
      (source : Valid cap (pre ++ [a, b] ++ suffix))
      (target : Valid cap (pre ++ [a + b] ++ suffix)) :
      Move cap (pre ++ [a, b] ++ suffix) (pre ++ [a + b] ++ suffix)

/-- Reversibility under a cap fixed for the entire path. -/
def Reversible (cap : Nat) (xs : List Nat) : Prop :=
  Valid cap xs ∧ Relation.ReflTransGen (Move cap) xs xs.reverse

/-- Talmage's conjecture in §4 of arXiv:2611.25115v1. The marked entry is the exact maximum. -/
def claim : Prop :=
  ∀ (n : Nat) (pre suffix : List Nat), 0 < n →
    Valid n (pre ++ [n] ++ suffix) →
    ¬ Reversible n (pre ++ [n] ++ suffix) →
    ¬ Reversible (n + 1) (pre ++ [n + 1] ++ suffix)

private theorem noSplitAtEight (p s : List Nat) (a b : Nat)
    (source : p ++ [a + b] ++ s = [1, 2, 8, 3])
    (target : Valid 8 (p ++ [a, b] ++ s)) : False := by
  have ha := (target.2 a (by simp)).1
  have hb := (target.2 b (by simp)).1
  have distinct := target.1
  rcases p with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, p⟩⟩⟩⟩
  · simp only [List.nil_append, List.cons_append, List.cons.injEq] at source
    omega
  · simp only [List.nil_append, List.cons_append, List.cons.injEq] at source
    obtain ⟨rfl, hsum, rfl⟩ := source
    simp only [List.nil_append, List.cons_append, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_or] at distinct
    omega
  · simp only [List.nil_append, List.cons_append, List.cons.injEq] at source
    obtain ⟨rfl, rfl, hsum, rfl⟩ := source
    simp only [List.nil_append, List.cons_append, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_or] at distinct
    omega
  · simp only [List.nil_append, List.cons_append, List.cons.injEq] at source
    obtain ⟨rfl, rfl, rfl, hsum, rfl⟩ := source
    simp only [List.nil_append, List.cons_append, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_or] at distinct
    omega
  · simp at source

private theorem noCombineAtEight (p s : List Nat) (a b : Nat)
    (source : p ++ [a, b] ++ s = [1, 2, 8, 3])
    (target : Valid 8 (p ++ [a + b] ++ s)) : False := by
  rcases p with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, p⟩⟩⟩⟩
  · simp only [List.nil_append, List.cons_append, List.cons.injEq] at source
    obtain ⟨rfl, rfl, rfl⟩ := source
    simp [Valid, List.nodup_cons] at target
  · simp only [List.nil_append, List.cons_append, List.cons.injEq] at source
    obtain ⟨rfl, rfl, rfl, rfl⟩ := source
    simp [Valid, List.nodup_cons] at target
  · simp only [List.nil_append, List.cons_append, List.cons.injEq] at source
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := source
    simp [Valid, List.nodup_cons] at target
  · simp at source
  · simp at source

private theorem noFirstMove (xs : List Nat) : ¬ Move 8 [1, 2, 8, 3] xs := by
  intro step
  generalize startEq : [1, 2, 8, 3] = start at step
  cases step with
  | split p s a b _ valid => exact noSplitAtEight p s a b startEq.symm valid
  | combine p s a b _ valid => exact noCombineAtEight p s a b startEq.symm valid

private theorem irreversibleAtEight : ¬ Reversible 8 [1, 2, 8, 3] := by
  intro reversal
  rcases reversal.2.cases_head with same | ⟨xs, step, _⟩
  · exact (by decide : [1, 2, 8, 3] ≠ ([1, 2, 8, 3] : List Nat).reverse) same
  · exact noFirstMove xs step

private theorem reversibleAtNine : Reversible 9 [1, 2, 9, 3] := by
  refine ⟨by simp [Valid, List.nodup_cons], ?_⟩
  have step1 : Move 9 [1, 2, 9, 3] [1, 2, 4, 5, 3] :=
    .split [1, 2] [3] 4 5 (by simp [Valid, List.nodup_cons])
      (by simp [Valid, List.nodup_cons])
  have step2 : Move 9 [1, 2, 4, 5, 3] [1, 6, 5, 3] :=
    .combine [1] [5, 3] 2 4 (by simp [Valid, List.nodup_cons])
      (by simp [Valid, List.nodup_cons])
  have step3 : Move 9 [1, 6, 5, 3] [7, 5, 3] :=
    .combine [] [5, 3] 1 6 (by simp [Valid, List.nodup_cons])
      (by simp [Valid, List.nodup_cons])
  have step4 : Move 9 [7, 5, 3] [7, 5, 2, 1] :=
    .split [7, 5] [] 2 1 (by simp [Valid, List.nodup_cons])
      (by simp [Valid, List.nodup_cons])
  have step5 : Move 9 [7, 5, 2, 1] [3, 4, 5, 2, 1] :=
    .split [] [5, 2, 1] 3 4 (by simp [Valid, List.nodup_cons])
      (by simp [Valid, List.nodup_cons])
  have step6 : Move 9 [3, 4, 5, 2, 1] [3, 9, 2, 1] :=
    .combine [3] [2, 1] 4 5 (by simp [Valid, List.nodup_cons])
      (by simp [Valid, List.nodup_cons])
  exact .head step1 (.head step2 (.head step3 (.head step4 (.head step5 (.single step6)))))

/-- Increasing the maximum from eight to nine can turn an irreversible list reversible. -/
theorem result : ¬ claim := by
  intro monotone
  exact monotone 8 [1, 2] [3] (by decide) (by simp [Valid, List.nodup_cons])
    irreversibleAtEight reversibleAtNine

end D5.S0.Rewriting.TalmageListReversalRefutation
