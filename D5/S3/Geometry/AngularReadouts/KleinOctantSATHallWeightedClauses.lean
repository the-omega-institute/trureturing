/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATHallWeightedClauses
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATHallWeightedClauses
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Rational weights on selected literal sites survive the alternating sum over clause checks. One Hall evaluation computes the weighted model sum for positive and negative monotone clauses. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATHallSignedClauses

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATHallWeightedClauses
set_option autoImplicit false

open Finset Equiv MvPolynomial KleinOctantSATHallImplications KleinOctantSATHallClauseChecks
open KleinOctantSATHallSignedClauses KleinOctantSATHallThreshold
open scoped Classical
variable {v p q : ℕ}

def weight (w : Fin v → ℚ) (i : Fin (v+(p+q))) : ℚ :=
  Sum.elim w (fun _ => 1) ((index v p q).symm i)

def weighted (P : Fin p → Finset (Fin v)) (N : Fin q → Finset (Fin v)) (w : Fin v → ℚ) (g : ℚ) :=
  matrix (arcs P N) (fun i => yes v p q i * weight w i) (no v p q) g

private theorem selected (w : Fin v → ℚ) (s : Sets v p q) :
    (∏ i ∈ bundle s,weight w i) = ∏ i ∈ s.1,w i := by
  simp [bundle,unpacked,finsetCongr_apply,prod_map,prod_disjSum,weight]

theorem weighted_value (P : Fin p → Finset (Fin v)) (N : Fin q → Finset (Fin v))
    (w : Fin v → ℚ) (g : ℚ) :
    aeval (weighted P N w g) (polynomial (bank (v+(p+q)+1) (v+(p+q)+1))) =
      1-g*∑ s ∈ univ.filter (Good P N),∏ i ∈ s,w i := by
  rw [weighted,evaluate,←(@bundle v p q).sum_comp]
  simp only [closed_iff,prod_mul_distrib,selected]
  have reorder (s : Sets v p q) :
      ((∏ i ∈ bundle s, yes v p q i) * (∏ i ∈ s.1,w i)) * (∏ i ∈ (bundle s)ᶜ,no v p q i) =
      (∏ i ∈ s.1,w i) * ((-1:ℚ)^s.2.1.card * (-1:ℚ)^s.2.2.card) := by
    rw [←sign s]
    ring
  simp_rw [reorder]
  rw [Fintype.sum_prod_type,sum_filter]
  congr 2
  apply sum_congr rfl
  intro s _
  rw [Fintype.sum_prod_type]
  have pull (h : Prop) [Decidable h] (x : ℚ) :
      (if h then (∏ i ∈ s,w i)*x else 0) = (∏ i ∈ s,w i)*(if h then x else 0) := by
    split <;> simp
  simp_rw [pull,←mul_sum]
  rw [cancellations]
  by_cases h : Good P N s
  · have h' : missedPos P s=∅ ∧ missedNeg N s=∅ := h
    rw [ite_eq_left h',ite_eq_left h,mul_one]
  · have h' : ¬(missedPos P s=∅ ∧ missedNeg N s=∅) := h
    rw [ite_eq_right h',ite_eq_right h,mul_zero]

theorem alphabet (P : Fin p → Finset (Fin v)) (N : Fin q → Finset (Fin v))
    (w : Fin v → ℚ) (hw : ∀ i,w i=1 ∨ w i= -1)
    (c : KleinOctantSATBalancedCellPacking.Cell (v+(p+q)+1)) :
    weighted P N w (-1) c=0 ∨ weighted P N w (-1) c=1 ∨ weighted P N w (-1) c=2 := by
  obtain ⟨i,j⟩ := c
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => norm_num [weighted,matrix,factor]
    | succ j =>
      obtain ⟨s,rfl⟩ := (index v p q).surjective j
      rcases s with a|b|c <;> norm_num [weighted,matrix,factor,no,negativeWeight]
  | succ i =>
    induction j using Fin.cases with
    | zero =>
      obtain ⟨s,rfl⟩ := (index v p q).surjective i
      rcases s with a|b|c
      · rcases hw a with h|h <;> norm_num [weighted,matrix,factor,yes,positiveWeight,weight,h]
      · norm_num [weighted,matrix,factor,yes,positiveWeight,weight]
      · norm_num [weighted,matrix,factor,yes,positiveWeight,weight]
    | succ j =>
      unfold weighted matrix factor
      simp only [Fin.cases_succ]
      split <;> norm_num


end D5.S3.Geometry.AngularReadouts.KleinOctantSATHallWeightedClauses
