/- GID: D5/S3/Geometry/ProbabilityTransport/ThreeLegPrimeCouplingRefutation
   generality: I
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/ThreeLegPrimeCouplingRefutation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Geometry/ProbabilityTransport/ThreeLegPrimeCouplingRefutation.claim; result=D5/S3/Geometry/ProbabilityTransport/ThreeLegPrimeCouplingRefutation.result; claim=D5/S3/Geometry/ProbabilityTransport/ThreeLegPrimeCouplingRefutation.claim
   digest: Three equal clock-rate marginals admit no common optimizer for two perturbed prime-window hinge costs. -/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Two incompatible prime-window costs for one common four-point clock-rate marginal. -/

set_option autoImplicit false
set_option linter.style.longLine false

public section

namespace D5.S3.Geometry.ProbabilityTransport.ThreeLegPrimeCouplingRefutation

noncomputable section

open scoped BigOperators

private abbrev State := Fin 4
private abbrev Table := State → State → State → ℝ

private def value : State → ℤ := ![-6, -1, 1, 6]

private def weightedSum (x y z : State) : ℤ :=
  2 * value x + 3 * value y + 4 * value z

private def firstHinge (x y z : State) : ℤ := max (weightedSum x y z + 8) 0
private def secondHinge (x y z : State) : ℤ := max (weightedSum x y z - 2) 0

private def potential₁ : State → ℤ := ![7, 5, 4, 0]
private def potential₂ : State → ℤ := ![9, 4, 3, 0]
private def potential₃ : State → ℤ := ![12, 9, 7, 0]

private def Feasible (p : Table) : Prop :=
  (∀ x y z, 0 ≤ p x y z) ∧
  (∀ x, (∑ y, ∑ z, p x y z) = 1 / 4) ∧
  (∀ y, (∑ x, ∑ z, p x y z) = 1 / 4) ∧
  (∀ z, (∑ x, ∑ y, p x y z) = 1 / 4)

private def reading (p f : Table) : ℝ :=
  ∑ x, ∑ y, ∑ z, p x y z * f x y z

private def Close (h : State → State → State → ℤ) (f : Table) : Prop :=
  ∀ x y z, (h x y z : ℝ) ≤ f x y z ∧ f x y z ≤ (h x y z : ℝ) + 1 / 100

/-- The two prescribed cost readings have a common minimizer for some pair of
pointwise perturbations in the specified intervals. -/
def claim : Prop :=
  ∃ f g, Close firstHinge f ∧ Close secondHinge g ∧
    ∃ p, Feasible p ∧
      (∀ q, Feasible q → reading p f ≤ reading q f) ∧
      (∀ q, Feasible q → reading p g ≤ reading q g)

private theorem pointwise_certificate (x y z : State) :
    24 + weightedSum x y z - potential₁ x - potential₂ y - potential₃ z ≤
      firstHinge x y z + secondHinge x y z := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;> decide

private def firstCompetitor : Table := fun x y z =>
  if y = (![0, 2, 3, 1] : State → State) x ∧
    z = (![3, 2, 0, 1] : State → State) x then 1 / 4 else 0

private def secondCompetitor : Table := fun x y z =>
  if y = (![3, 0, 1, 2] : State → State) x ∧
    z = (![1, 3, 2, 0] : State → State) x then 1 / 4 else 0

private theorem firstCompetitor_feasible : Feasible firstCompetitor := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y z
    unfold firstCompetitor
    split <;> norm_num
  all_goals
    intro i
    fin_cases i <;> norm_num [firstCompetitor, Fin.sum_univ_succ]

private theorem secondCompetitor_feasible : Feasible secondCompetitor := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y z
    unfold secondCompetitor
    split <;> norm_num
  all_goals
    intro i
    fin_cases i <;> norm_num [secondCompetitor, Fin.sum_univ_succ]

private theorem sum_joint_lower (p f g : Table) (hp : Feasible p)
    (hf : Close firstHinge f) (hg : Close secondHinge g) :
    9 ≤ reading p f + reading p g := by
  let A : State → ℝ := fun x => 24 + 2 * (value x : ℝ) - (potential₁ x : ℝ)
  let B : State → ℝ := fun y => 3 * (value y : ℝ) - (potential₂ y : ℝ)
  let C : State → ℝ := fun z => 4 * (value z : ℝ) - (potential₃ z : ℝ)
  have hpoint (x y z : State) : A x + B y + C z ≤ f x y z + g x y z := by
    have h := pointwise_certificate x y z
    have hc : (24 : ℝ) + (weightedSum x y z : ℝ) -
        (potential₁ x : ℝ) - (potential₂ y : ℝ) - (potential₃ z : ℝ) ≤
        (firstHinge x y z : ℝ) + (secondHinge x y z : ℝ) := by exact_mod_cast h
    push_cast [weightedSum] at hc
    linarith [(hf x y z).1, (hg x y z).1]
  have hx : (∑ x, ∑ y, ∑ z, p x y z * A x) = ∑ x, (1 / 4 : ℝ) * A x := by
    apply Finset.sum_congr rfl
    intro x _
    rw [← hp.2.1 x]
    simp only [Finset.sum_mul]
  have hy : (∑ x, ∑ y, ∑ z, p x y z * B y) = ∑ y, (1 / 4 : ℝ) * B y := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [← hp.2.2.1 y]
    simp only [Finset.sum_mul]
  have hz : (∑ x, ∑ y, ∑ z, p x y z * C z) = ∑ z, (1 / 4 : ℝ) * C z := by
    calc
      _ = ∑ x, ∑ z, ∑ y, p x y z * C z := by
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.sum_comm]
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro z _
        rw [← hp.2.2.2 z]
        simp only [Finset.sum_mul]
  have hnum : (∑ x, (1 / 4 : ℝ) * A x) +
      (∑ y, (1 / 4 : ℝ) * B y) + (∑ z, (1 / 4 : ℝ) * C z) = 9 := by
    norm_num [A, B, C, value, potential₁, potential₂, potential₃, Fin.sum_univ_succ]
  have hsum := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) =>
    Finset.sum_le_sum (fun y (_ : y ∈ Finset.univ) =>
      Finset.sum_le_sum (fun z (_ : z ∈ Finset.univ) =>
        mul_le_mul_of_nonneg_left (hpoint x y z) (hp.1 x y z))))
  simpa only [mul_add, Finset.sum_add_distrib, hx, hy, hz, hnum, reading] using hsum

/-- Any two allowed perturbations have incompatible minimizing joint tables. -/
theorem result : ¬ claim := by
  rintro ⟨f, g, hf, hg, p, hp, hmin₁, hmin₂⟩
  have hcompetitor (q : Table) (hq : Feasible q)
      (h : State → State → State → ℤ) (u : Table) (hu : Close h u) :
      reading q u ≤ reading q (fun x y z => (h x y z : ℝ) + 1 / 100) := by
    exact Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun y _ =>
      Finset.sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left
        (hu x y z).2 (hq.1 x y z))))
  have h₁ := hcompetitor firstCompetitor firstCompetitor_feasible firstHinge f hf
  have h₂ := hcompetitor secondCompetitor secondCompetitor_feasible secondHinge g hg
  have hw₁ : reading firstCompetitor (fun x y z => (firstHinge x y z : ℝ) + 1 / 100)
      = 8 + 1 / 100 := by
    norm_num [reading, firstCompetitor, firstHinge, weightedSum, value,
      Fin.sum_univ_succ, max_def]
  have hw₂ : reading secondCompetitor (fun x y z => (secondHinge x y z : ℝ) + 1 / 100)
      = 3 / 4 + 1 / 100 := by
    norm_num [reading, secondCompetitor, secondHinge, weightedSum, value,
      Fin.sum_univ_succ, max_def]
  linarith [sum_joint_lower p f g hp hf hg, hmin₁ firstCompetitor firstCompetitor_feasible,
    hmin₂ secondCompetitor secondCompetitor_feasible]

end

end D5.S3.Geometry.ProbabilityTransport.ThreeLegPrimeCouplingRefutation
