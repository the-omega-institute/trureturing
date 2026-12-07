/- GID: D5/S3/Estimation/DecisionRisk/RationalReadoutCollision
   generality: G
   mirror-B: D5/B/S3/Estimation/DecisionRisk/RationalReadoutCollision
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Opposite mass discrepancies bound the number of indistinguishable samples of rational readout families. -/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.SplitIfs

noncomputable section
namespace D5.S3.Estimation.DecisionRisk.RationalReadoutCollision

open Polynomial
open scoped BigOperators

variable {I K : Type*} [Field K]

/-- The observed mass at value `z` for a finite weighted rational readout. -/
def mass (s : Finset I) (P Q : I → K[X]) (w : I → ℝ) (t z : K) : ℝ := by
  classical
  exact ∑ j ∈ s, if (P j).eval t / (Q j).eval t = z then w j else 0

/-- Indices that have greater weight in the second protocol. -/
def opponents (s : Finset I) (a b : I → ℝ) : Finset I :=
  s.filter fun j => a j < b j

/-- Cross-multiplied difference of two rational curves. -/
def cross (P Q : I → K[X]) (i j : I) := P i * Q j - P j * Q i

/-- Candidate parameters where an opposite residual atom lands on the witness reading. -/
def exceptional (s : Finset I) (P Q : I → K[X]) (a b : I → ℝ) (i : I) : Finset K := by
  classical
  exact (opponents s a b).biUnion fun j => (cross P Q i j).roots.toFinset

private theorem mass_gap (s : Finset I) (P Q : I → K[X]) (a b : I → ℝ) (i : I)
    (hi : i ∈ s) (hpos : b i < a i) (t : K) (regular : (Q i).eval t ≠ 0 ∧ ∀ j ∈ opponents s a b, (Q j).eval t ≠ 0)
    (distinct : ∀ j ∈ opponents s a b, cross P Q i j ≠ 0)
    (outside : t ∉ exceptional s P Q a b i) :
    mass s P Q b t ((P i).eval t / (Q i).eval t) <
      mass s P Q a t ((P i).eval t / (Q i).eval t) := by
  classical
  have nonneg (j : I) (hj : j ∈ s)
      (eq : (P j).eval t / (Q j).eval t = (P i).eval t / (Q i).eval t) : b j ≤ a j := by
    by_contra! bad
    have opponent : j ∈ opponents s a b := Finset.mem_filter.mpr ⟨hj,bad⟩
    have zero : (cross P Q i j).eval t=0 := by
      rw [cross,eval_sub,eval_mul,eval_mul,sub_eq_zero]
      exact (div_eq_div_iff regular.1 (regular.2 j opponent)).mp eq.symm
    apply outside
    exact Finset.mem_biUnion.mpr ⟨j,opponent,Multiset.mem_toFinset.mpr ((mem_roots (distinct j opponent)).mpr zero)⟩
  unfold mass
  apply Finset.sum_lt_sum
  · intro j hj
    split_ifs with h
    · exact nonneg j hj h
    · exact le_rfl
  · exact ⟨i,hi,by simpa using hpos⟩

/-- At a parameter where the witness denominator and every opposite-residual denominator
are nonzero, hiding the witness's positive excess requires a root of a cross difference
with an opposite residual. Every finite equal-law sample set consisting of such regular
parameters has cardinality at most the sum of the opposite cross-difference degrees. -/
theorem rational_readout_collision (s : Finset I) (P Q : I → K[X]) (a b : I → ℝ) (i : I)
    (hi : i ∈ s) (hpos : b i < a i)
    (distinct : ∀ j ∈ opponents s a b, cross P Q i j ≠ 0) :
    (∀ t, ((Q i).eval t ≠ 0 ∧ ∀ j ∈ opponents s a b, (Q j).eval t ≠ 0) → t ∉ exceptional s P Q a b i →
      mass s P Q b t ((P i).eval t / (Q i).eval t) <
        mass s P Q a t ((P i).eval t / (Q i).eval t)) ∧
    (exceptional s P Q a b i).card ≤ ∑ j ∈ opponents s a b, (cross P Q i j).natDegree ∧
    (∀ T : Finset K, (∀ t ∈ T, (Q i).eval t ≠ 0 ∧ ∀ j ∈ opponents s a b, (Q j).eval t ≠ 0) →
      (∀ t ∈ T, mass s P Q a t = mass s P Q b t) →
      T ⊆ exceptional s P Q a b i ∧
        T.card ≤ ∑ j ∈ opponents s a b, (cross P Q i j).natDegree) := by
  classical
  have card : (exceptional s P Q a b i).card ≤ ∑ j ∈ opponents s a b, (cross P Q i j).natDegree := by
    exact Finset.card_biUnion_le.trans <| Finset.sum_le_sum fun j _ =>
      (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)
  have gap := mass_gap s P Q a b i hi hpos
  refine ⟨fun t h out => gap t h distinct out,card,?_⟩
  intro T hr he
  have sub : T ⊆ exceptional s P Q a b i := by
    intro t ht
    by_contra out
    have bad := gap t (hr t ht) distinct out
    rw [he t ht] at bad
    exact (lt_irrefl _ bad)
  exact ⟨sub,(Finset.card_le_card sub).trans card⟩

end D5.S3.Estimation.DecisionRisk.RationalReadoutCollision
