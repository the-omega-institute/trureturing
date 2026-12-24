/- GID: D5/S3/QuadraticForms/PutinarDegree/ZeroShift
   generality: G
   mirror-B: D5/B/S3/QuadraticForms/PutinarDegree/ZeroShift
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The mixed derivative obstruction for globally nonnegative square summands. -/

import D5.S3.Analytic.Polynomial.CoordinateDerivative
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.DenselyOrdered

namespace D5.S3.QuadraticForms.PutinarDegree.ZeroShift

open MvPolynomial

noncomputable section

abbrev SquarePoly := MvPolynomial (Fin 2) ℝ

def generator (i : Fin 2) : SquarePoly := 1 - X i ^ 2

def squareShift (δ : ℝ) : SquarePoly := generator 0 * generator 1 + C δ

def GloballyNonnegative (p : SquarePoly) : Prop :=
  ∀ a : Fin 2 → ℝ, 0 ≤ eval a p

/-- Each product with a generator is subject to the full total-degree cap. -/
def HasDegreeBoundedDecomposition (d : ℕ) (δ : ℝ) : Prop :=
  ∃ s₀ sₓ sᵧ : SquarePoly,
    GloballyNonnegative s₀ ∧ GloballyNonnegative sₓ ∧ GloballyNonnegative sᵧ ∧
    s₀.totalDegree ≤ d ∧ (sₓ * generator 0).totalDegree ≤ d ∧
    (sᵧ * generator 1).totalDegree ≤ d ∧
    squareShift δ = s₀ + sₓ * generator 0 + sᵧ * generator 1

private def corner : Fin 2 → ℝ := fun _ => 1

/-- The derivative along one coordinate is evaluation of the formal partial derivative. -/
theorem has_deriv_at_eval_update {σ : Type*} [DecidableEq σ]
    (p : MvPolynomial σ ℝ) (a : σ → ℝ) (i : σ) (t : ℝ) :
    HasDerivAt (fun s => eval (Function.update a i s) p)
      (eval (Function.update a i t) (pderiv i p)) t :=
  D5.S3.Analytic.Polynomial.CoordinateDerivative.has_deriv_at_eval_update p a i t

private theorem eval_pderiv_eq_zero_of_nonnegative (p : SquarePoly) (i : Fin 2)
    (a : Fin 2 → ℝ) (hp : GloballyNonnegative p) (ha : eval a p = 0) :
    eval a (pderiv i p) = 0 := by
  have hmin : IsLocalMin (fun t : ℝ => eval (Function.update a i t) p) (a i) :=
    Filter.Eventually.of_forall fun t => by
      change eval (Function.update a i (a i)) p ≤ eval (Function.update a i t) p
      rw [Function.update_eq_self, ha]
      exact hp _
  simpa only [Function.update_eq_self] using
    hmin.hasDerivAt_eq_zero (has_deriv_at_eval_update p a i (a i))

private theorem normal_and_mixed_eq_zero (p : SquarePoly) (i j : Fin 2)
    (hp : GloballyNonnegative p)
    (hface : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, eval (Function.update corner i t) p = 0) :
    eval corner (pderiv j p) = 0 ∧ eval corner (pderiv i (pderiv j p)) = 0 := by
  let f (t : ℝ) := eval (Function.update corner i t) (pderiv j p)
  have hderiv (t : ℝ) :
      HasDerivAt f (eval (Function.update corner i t) (pderiv i (pderiv j p))) t :=
    has_deriv_at_eval_update (pderiv j p) corner i t
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt
  have hinterval : (-1 : ℝ) < 1 := by norm_num
  have hzero : ∀ t ∈ Set.Icc (-1 : ℝ) 1, f t = 0 := by
    have hclosed : IsClosed {t | f t = 0} := isClosed_eq hcont continuous_const
    have hopen : Set.Ioo (-1 : ℝ) 1 ⊆ {t | f t = 0} :=
      fun t ht => eval_pderiv_eq_zero_of_nonnegative p j _ hp (hface t ht)
    intro t ht
    exact closure_minimal hopen hclosed (by rwa [closure_Ioo hinterval.ne])
  have hright : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨hinterval.le, le_rfl⟩
  have hzero_deriv : HasDerivWithinAt f 0 (Set.Icc (-1 : ℝ) 1) 1 :=
    (hasDerivWithinAt_const (1 : ℝ) (Set.Icc (-1 : ℝ) 1) (0 : ℝ)).congr_of_mem hzero hright
  have hunique := (uniqueDiffOn_Icc hinterval).uniqueDiffWithinAt hright
  have hmixed := UniqueDiffWithinAt.eq_deriv _ hunique
    (hderiv 1).hasDerivWithinAt hzero_deriv
  have hpoint : Function.update corner i (1 : ℝ) = corner :=
    Function.update_eq_self i corner
  exact ⟨by simpa only [f, hpoint] using hzero 1 hright,
    by simpa only [hpoint] using hmixed⟩

@[simp] theorem eval_generator (a : Fin 2 → ℝ) (i : Fin 2) :
    eval a (generator i) = 1 - a i ^ 2 := by
  simp [generator]

@[simp] private theorem eval_generator_corner (i : Fin 2) :
    eval corner (generator i) = 0 := by
  simp [corner]

private theorem pderiv_generator_of_ne {i j : Fin 2} (h : i ≠ j) :
    pderiv j (generator i) = 0 := by
  simp only [generator, pow_two, map_sub, pderiv_mul, pderiv_one, pderiv_X_of_ne h,
    zero_mul, mul_zero, add_zero, sub_zero]

@[simp] private theorem eval_pderiv_generator_self (i : Fin 2) :
    eval corner (pderiv i (generator i)) = -2 := by
  norm_num [generator, pow_two, pderiv_mul, pderiv_one, corner]

private theorem vanish_on_face {i j : Fin 2} (hij : i ≠ j) {s₀ sᵢ sⱼ : SquarePoly}
    (h₀ : GloballyNonnegative s₀) (hᵢ : GloballyNonnegative sᵢ)
    (h : generator i * generator j = s₀ + sᵢ * generator i + sⱼ * generator j)
    (t : ℝ) (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    eval (Function.update corner i t) s₀ = 0 ∧
    eval (Function.update corner i t) sᵢ = 0 := by
  let a := Function.update corner i t
  have he := congrArg (fun p : SquarePoly => eval a p) h
  change eval a (generator i * generator j) =
    eval a (s₀ + sᵢ * generator i + sⱼ * generator j) at he
  have hai : a i = t := Function.update_self i t corner
  have haj : a j = 1 := Function.update_of_ne hij.symm t corner
  simp only [map_add, map_mul, eval_generator, hai, haj, one_pow, sub_self, mul_zero,
    add_zero] at he
  have htpos : 0 < 1 - t ^ 2 := by
    have hl : 0 < 1 + t := by linarith [ht.1]
    nlinarith [mul_pos (sub_pos.mpr ht.2) hl]
  have h₀a := h₀ a
  have hᵢa := mul_nonneg (hᵢ a) htpos.le
  have hproduct : eval a sᵢ * (1 - t ^ 2) = 0 := by linarith
  have hval : eval a sᵢ = 0 := (mul_eq_zero.mp hproduct).resolve_right htpos.ne'
  exact ⟨by linarith, hval⟩

private theorem weighted_mixed_eq_zero {i j : Fin 2} (hij : i ≠ j) {sᵢ : SquarePoly}
    (hᵢ : GloballyNonnegative sᵢ)
    (hface : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, eval (Function.update corner i t) sᵢ = 0) :
    eval corner (pderiv i (pderiv j (sᵢ * generator i))) = 0 := by
  have hnormal := (normal_and_mixed_eq_zero sᵢ i j hᵢ hface).1
  rw [pderiv_mul, pderiv_generator_of_ne hij, mul_zero, add_zero, pderiv_mul]
  simp only [map_add, map_mul, eval_generator_corner, hnormal, mul_zero, zero_mul, add_zero]

/-- Global nonnegativity forces the three mixed partials to vanish at the corner. -/
theorem no_square_product_decomposition (s₀ sₓ sᵧ : SquarePoly)
    (h₀ : GloballyNonnegative s₀) (hₓ : GloballyNonnegative sₓ)
    (hᵧ : GloballyNonnegative sᵧ) :
    generator 0 * generator 1 ≠ s₀ + sₓ * generator 0 + sᵧ * generator 1 := by
  intro h
  have hxy : (0 : Fin 2) ≠ 1 := by decide
  have hxface := vanish_on_face hxy h₀ hₓ h
  have hbase := (normal_and_mixed_eq_zero s₀ 0 1 h₀ (fun t ht => (hxface t ht).1)).2
  have hx := weighted_mixed_eq_zero hxy hₓ (fun t ht => (hxface t ht).2)
  have hswap : generator 1 * generator 0 = s₀ + sᵧ * generator 1 + sₓ * generator 0 := by
    calc
      generator 1 * generator 0 = generator 0 * generator 1 := mul_comm _ _
      _ = s₀ + sₓ * generator 0 + sᵧ * generator 1 := h
      _ = s₀ + sᵧ * generator 1 + sₓ * generator 0 := add_right_comm _ _ _
  have hy := weighted_mixed_eq_zero hxy.symm hᵧ
    (fun t ht => (vanish_on_face hxy.symm h₀ hᵧ hswap t ht).2)
  rw [pderiv_comm] at hy
  have hleft : eval corner (pderiv 0 (pderiv 1 (generator 0 * generator 1))) = 4 := by
    rw [pderiv_mul, pderiv_generator_of_ne hxy, zero_mul, zero_add, pderiv_mul]
    norm_num only [map_add, map_mul, eval_pderiv_generator_self, eval_generator_corner,
      zero_mul, add_zero]
  have hm := congrArg (fun p : SquarePoly => eval corner (pderiv 0 (pderiv 1 p))) h
  change eval corner (pderiv 0 (pderiv 1 (generator 0 * generator 1))) =
    eval corner (pderiv 0 (pderiv 1 (s₀ + sₓ * generator 0 + sᵧ * generator 1))) at hm
  norm_num only [hleft, map_add, hbase, hx, hy, add_zero] at hm

theorem no_zero_shift (d : ℕ) : ¬ HasDegreeBoundedDecomposition d 0 := by
  rintro ⟨s₀, sₓ, sᵧ, h₀, hₓ, hᵧ, _, _, _, h⟩
  exact no_square_product_decomposition s₀ sₓ sᵧ h₀ hₓ hᵧ (by simpa [squareShift] using h)

end

end D5.S3.QuadraticForms.PutinarDegree.ZeroShift
