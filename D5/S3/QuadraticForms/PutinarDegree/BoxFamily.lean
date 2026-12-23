/- GID: D5/S3/QuadraticForms/PutinarDegree/BoxFamily
   generality: G
   mirror-B: D5/B/S3/QuadraticForms/PutinarDegree/BoxFamily
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Restriction of an SOS certificate to the top face preserves the full weighted degree cap. -/

import D5.S3.QuadraticForms.PutinarDegree.ZeroShift
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.SumsOfSquares
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace D5.S3.QuadraticForms.PutinarDegree.BoxFamily

open D5.S3.QuadraticForms.PutinarDegree.ZeroShift

open MvPolynomial
open scoped BigOperators

noncomputable section

abbrev BoxPoly := MvPolynomial (Fin 3) ℝ

def boxGenerators : Fin 3 → BoxPoly :=
  ![1 - X 0 ^ 2, 1 - X 1 ^ 2, X 2 * (1 - X 2)]

def boxFamily (ε δ : ℝ) : BoxPoly :=
  C ε * (1 - X 2) ^ 2 * (X 0 ^ 2 + X 1 ^ 2) +
    boxGenerators 2 + X 2 ^ 2 * (boxGenerators 0 * boxGenerators 1 + C δ)

/-- The degree cap applies to the unweighted term and to each full weighted product. -/
def PutinarAtMost {σ ι : Type*} [Fintype ι]
    (g : ι → MvPolynomial σ ℝ) (d : ℕ) (p : MvPolynomial σ ℝ) : Prop :=
  ∃ (s₀ : MvPolynomial σ ℝ) (s : ι → MvPolynomial σ ℝ),
    IsSumSq s₀ ∧ (∀ i, IsSumSq (s i)) ∧
    s₀.totalDegree ≤ d ∧ (∀ i, (s i * g i).totalDegree ≤ d) ∧
    p = s₀ + ∑ i, s i * g i

/-- An SOS representation has a finite cap on the full weighted terms. -/
theorem exists_putinar_at_most_of_sos {σ ι : Type*} [Fintype ι]
    {g : ι → MvPolynomial σ ℝ} {p s₀ : MvPolynomial σ ℝ} {s : ι → MvPolynomial σ ℝ}
    (hs₀ : IsSumSq s₀) (hs : ∀ i, IsSumSq (s i)) (heq : p = s₀ + ∑ i, s i * g i) :
    ∃ d : ℕ, PutinarAtMost g d p := by
  let d := max s₀.totalDegree (∑ i, (s i * g i).totalDegree)
  refine ⟨d, s₀, s, hs₀, hs, le_max_left _ _, ?_, heq⟩
  intro i
  exact (Finset.single_le_sum (f := fun j : ι => (s j * g j).totalDegree)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (le_max_right _ _)

private def atOneValues : Fin 3 → SquarePoly := ![X 0, X 1, 1]

/-- Restrict a box polynomial to the face with `z = 1`. -/
def atOne : BoxPoly →+* SquarePoly := eval₂Hom C atOneValues

@[simp] private theorem at_one_c (r : ℝ) : atOne (C r) = C r :=
  eval₂Hom_C C atOneValues r

@[simp] private theorem at_one_x_zero : atOne (X 0) = X 0 :=
  eval₂Hom_X' C atOneValues 0

@[simp] private theorem at_one_x_one : atOne (X 1) = X 1 :=
  eval₂Hom_X' C atOneValues 1

@[simp] private theorem at_one_x_two : atOne (X 2) = 1 :=
  eval₂Hom_X' C atOneValues 2

@[simp] theorem at_one_generator_x : atOne (boxGenerators 0) = generator 0 := by
  change atOne (1 - X 0 ^ 2) = generator 0
  simp [generator]

@[simp] theorem at_one_generator_y : atOne (boxGenerators 1) = generator 1 := by
  change atOne (1 - X 1 ^ 2) = generator 1
  simp [generator]

@[simp] theorem at_one_generator_z : atOne (boxGenerators 2) = 0 := by
  change atOne (X 2 * (1 - X 2)) = 0
  simp

@[simp] theorem at_one_box_family (ε δ : ℝ) : atOne (boxFamily ε δ) = squareShift δ := by
  simp [boxFamily, squareShift]

theorem at_one_weighted_x (s : BoxPoly) :
    atOne (s * boxGenerators 0) = atOne s * generator 0 := by
  rw [map_mul, at_one_generator_x]

theorem at_one_weighted_y (s : BoxPoly) :
    atOne (s * boxGenerators 1) = atOne s * generator 1 := by
  rw [map_mul, at_one_generator_y]

theorem at_one_weighted_z (s : BoxPoly) : atOne (s * boxGenerators 2) = 0 := by
  rw [map_mul, at_one_generator_z, mul_zero]

theorem restrict_equation_at_one {ε δ : ℝ} {s₀ : BoxPoly} {s : Fin 3 → BoxPoly}
    (heq : boxFamily ε δ = s₀ + ∑ i, s i * boxGenerators i) :
    squareShift δ = atOne s₀ + atOne (s 0) * generator 0 + atOne (s 1) * generator 1 := by
  rw [Fin.sum_univ_three] at heq
  have h := congrArg (fun p : BoxPoly => atOne p) heq
  simpa only [at_one_box_family, map_add,
    at_one_weighted_x, at_one_weighted_y, at_one_weighted_z, add_zero, add_assoc] using h

theorem is_sum_sq_map_ring_hom {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) {p : R} (hp : IsSumSq p) : IsSumSq (f p) := by
  induction hp with
  | zero => simpa only [map_zero] using (IsSumSq.zero : IsSumSq (0 : S))
  | sq_add a _ ih =>
    simpa only [map_add, map_mul] using IsSumSq.sq_add (f a) ih

theorem at_one_nonnegative {p : BoxPoly} (hp : IsSumSq p) :
    GloballyNonnegative (atOne p) := by
  intro a
  exact (is_sum_sq_map_ring_hom (eval a) (is_sum_sq_map_ring_hom atOne hp)).nonneg

/-- Substituting polynomials of degree at most one does not increase total degree. -/
private theorem total_degree_eval2_hom_le_of_degree_le_one {σ τ R : Type*} [CommSemiring R]
    (v : σ → MvPolynomial τ R) (hv : ∀ i, (v i).totalDegree ≤ 1)
    (p : MvPolynomial σ R) :
    (eval₂Hom C v p).totalDegree ≤ p.totalDegree := by
  classical
  have hmonomial (m : σ →₀ ℕ) (r : R) :
      (eval₂Hom C v (monomial m r)).totalDegree ≤ m.sum (fun _ n => n) := by
    rw [eval₂Hom_monomial, Finsupp.prod, Finsupp.sum]
    calc
      (C r * ∏ i ∈ m.support, v i ^ m i).totalDegree
          ≤ (C r : MvPolynomial τ R).totalDegree +
            (∏ i ∈ m.support, v i ^ m i).totalDegree := totalDegree_mul _ _
      _ = (∏ i ∈ m.support, v i ^ m i).totalDegree := by rw [totalDegree_C, zero_add]
      _ ≤ ∑ i ∈ m.support, (v i ^ m i).totalDegree := totalDegree_finsetProd _ _
      _ ≤ ∑ i ∈ m.support, m i := by
        refine Finset.sum_le_sum ?_
        intro i _
        calc
          (v i ^ m i).totalDegree ≤ m i * (v i).totalDegree := totalDegree_pow _ _
          _ ≤ m i * 1 := Nat.mul_le_mul_left _ (hv i)
          _ = m i := Nat.mul_one _
  have hsum :
      eval₂Hom C v p = ∑ m ∈ p.support, eval₂Hom C v (monomial m (p.coeff m)) := by
    rw [← map_sum, support_sum_monomial_coeff]
  rw [hsum]
  exact totalDegree_finsetSum_le fun m hm => (hmonomial m (p.coeff m)).trans (le_totalDegree hm)

theorem at_one_total_degree_le (p : BoxPoly) : (atOne p).totalDegree ≤ p.totalDegree := by
  change (eval₂Hom C atOneValues p).totalDegree ≤ p.totalDegree
  apply total_degree_eval2_hom_le_of_degree_le_one
  intro i
  fin_cases i <;> simp [atOneValues, Matrix.cons_val]

/-- Restriction keeps the same degree cap for the square decomposition. -/
theorem restrict_certificate_at_one {d : ℕ} {ε δ : ℝ}
    (h : PutinarAtMost boxGenerators d (boxFamily ε δ)) :
    HasDegreeBoundedDecomposition d δ := by
  obtain ⟨s₀, s, hs₀, hs, hd₀, hd, heq⟩ := h
  refine ⟨atOne s₀, atOne (s 0), atOne (s 1), at_one_nonnegative hs₀,
    at_one_nonnegative (hs 0), at_one_nonnegative (hs 1),
    (at_one_total_degree_le s₀).trans hd₀, ?_, ?_, restrict_equation_at_one heq⟩
  · rw [← at_one_weighted_x]
    exact (at_one_total_degree_le (s 0 * boxGenerators 0)).trans (hd 0)
  · rw [← at_one_weighted_y]
    exact (at_one_total_degree_le (s 1 * boxGenerators 1)).trans (hd 1)

end

end D5.S3.QuadraticForms.PutinarDegree.BoxFamily
