/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATHallSignedClauses
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATHallSignedClauses
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Alternation over optional clause checks cancels each unsatisfying assignment exactly. A single integer Hall matrix with entries 0, 1 and 2 has value one plus the number of assignments meeting the given positive and negative clauses. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATHallClauseChecks

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATHallSignedClauses
set_option autoImplicit false

open Finset MvPolynomial KleinOctantSATHallImplications KleinOctantSATHallClauseChecks KleinOctantSATHallThreshold
variable {v p q : ℕ}

def Good (P : Fin p → Finset (Fin v)) (N : Fin q → Finset (Fin v)) (s : Finset (Fin v)) :=
  missedPos P s=∅ ∧ missedNeg N s=∅

private theorem alternate {α : Type*} [Fintype α] [DecidableEq α] (a : Finset α) :
    (∑ u : Finset α,if u⊆a then (-1:ℚ)^u.card else 0) = if a=∅ then 1 else 0 := by
  rw [←sum_filter,show univ.filter (fun u : Finset α => u⊆a)=a.powerset by ext; simp]
  exact_mod_cast sum_powerset_neg_one_pow_card (x:=a)

private theorem cancellations (a : Finset (Fin p)) (b : Finset (Fin q)) :
    (∑ u : Finset (Fin p),∑ z : Finset (Fin q),
      if u⊆a ∧ z⊆b then (-1:ℚ)^u.card*(-1:ℚ)^z.card else 0) =
      if a=∅ ∧ b=∅ then 1 else 0 := by
  have factor (u : Finset (Fin p)) (z : Finset (Fin q)) :
      (if u⊆a ∧ z⊆b then (-1:ℚ)^u.card*(-1:ℚ)^z.card else 0) =
      (if u⊆a then (-1:ℚ)^u.card else 0)*(if z⊆b then (-1:ℚ)^z.card else 0) := by
    by_cases hu : u⊆a <;> by_cases hz : z⊆b <;> simp [hu,hz]
  simp_rw [factor,←mul_sum,←sum_mul,alternate]
  split_ifs <;> simp_all

def query (P : Fin p → Finset (Fin v)) (N : Fin q → Finset (Fin v)) (g : ℚ) :=
  matrix (arcs P N) (yes v p q) (no v p q) g

open scoped Classical in
theorem value (P : Fin p → Finset (Fin v)) (N : Fin q → Finset (Fin v)) (g : ℚ) :
    aeval (query P N g) (polynomial (bank (v+(p+q)+1) (v+(p+q)+1))) =
      1-g*((univ.filter (Good P N)).card:ℚ) := by
  rw [query,evaluate,←(@bundle v p q).sum_comp]
  simp only [closed_iff,sign]
  rw [Fintype.sum_prod_type]
  have local_sum (s : Finset (Fin v)) :
      (∑ u : Finset (Fin p) × Finset (Fin q),if u.1⊆missedPos P s ∧ u.2⊆missedNeg N s then
          (-1:ℚ)^u.1.card*(-1:ℚ)^u.2.card else 0) = if Good P N s then 1 else 0 := by
    rw [Fintype.sum_prod_type]
    by_cases h : missedPos P s=∅ ∧ missedNeg N s=∅ <;>
      simpa [Good,h] using cancellations (missedPos P s) (missedNeg N s)
  simp_rw [local_sum]
  rw [sum_boole]

theorem alphabet (P : Fin p → Finset (Fin v)) (N : Fin q → Finset (Fin v))
    (c : KleinOctantSATBalancedCellPacking.Cell (v+(p+q)+1)) :
    query P N (-1) c = 0 ∨ query P N (-1) c = 1 ∨ query P N (-1) c = 2 := by
  obtain ⟨i,j⟩ := c
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => norm_num [query,matrix,KleinOctantSATHallImplications.factor]
    | succ j =>
      obtain ⟨s,rfl⟩ := (index v p q).surjective j
      rcases s with a|b|c <;> norm_num [query,matrix,KleinOctantSATHallImplications.factor,no,negativeWeight]
  | succ i =>
    induction j using Fin.cases with
    | zero =>
      obtain ⟨s,rfl⟩ := (index v p q).surjective i
      rcases s with a|b|c <;> norm_num [query,matrix,KleinOctantSATHallImplications.factor,yes,positiveWeight]
    | succ j =>
      unfold query matrix KleinOctantSATHallImplications.factor
      simp only [Fin.cases_succ]
      split <;> norm_num


end D5.S3.Geometry.AngularReadouts.KleinOctantSATHallSignedClauses
