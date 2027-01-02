/- GID: D5/S3/Analysis/TwoOrthonormalSplittings
   generality: G
   mirror-B: D5/B/S3/Analysis/TwoOrthonormalSplittings
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A measurable sum of functions of x and of y is, for nonzero c and s, also a sum of functions of cx - sy and of sx + cy exactly when it is k(x^2+y^2) + px + qy + d; a sum f(|x|) + f(|y|) is invariant under one rotation with cs nonzero exactly when f(t) = kt^2 + d for t >= 0. -/
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Instances.RealVectorSpace

set_option autoImplicit false

namespace D5.S3.Analysis.TwoOrthonormalSplittings

/-- A measurable additive function on the real line is multiplication by its value at `1`. -/
private theorem additive_apply_eq_mul (g : ℝ →+ ℝ) (hg : Measurable g) (x : ℝ) :
    g x = x * g 1 := by
  simpa using map_real_smul g
    (MeasureTheory.Measure.AddMonoidHom.continuous_of_measurable g hg) x (1 : ℝ)

/-- A measurable function whose second differences do not depend on the base point is a polynomial
of degree at most two. -/
private theorem exists_quadratic_of_second_difference (φ : ℝ → ℝ) (hφ : Measurable φ)
    (h : ∀ a b x, φ (x + a + b) - φ (x + a) - φ (x + b) + φ x
      = φ (a + b) - φ a - φ b + φ 0) :
    ∃ k p d : ℝ, ∀ x, φ x = k * x ^ 2 + p * x + d := by
  let B : ℝ → ℝ →+ ℝ := fun a =>
    { toFun := fun b => φ (a + b) - φ a - φ b + φ 0
      map_zero' := by simp
      map_add' := fun b b' => by
        have := h a b' b
        rw [show b + a + b' = a + (b + b') by ring, show b + a = a + b by ring] at this
        linarith }
  have hB (a b : ℝ) : B a b = φ (a + b) - φ a - φ b + φ 0 := rfl
  have hBm (a : ℝ) : Measurable (B a) := by
    change Measurable fun b => φ (a + b) - φ a - φ b + φ 0
    fun_prop
  have hK (a b : ℝ) : B a b = a * b * B 1 1 := by
    have e : B a 1 = B 1 a := by
      rw [hB, hB, add_comm a 1]
      ring
    rw [additive_apply_eq_mul _ (hBm a) b, e, additive_apply_eq_mul _ (hBm 1) a]
    ring
  let L : ℝ →+ ℝ :=
    { toFun := fun x => φ x - B 1 1 / 2 * x ^ 2 - φ 0
      map_zero' := by simp
      map_add' := fun x y => by
        have := hK x y
        rw [hB x y] at this
        linarith }
  have hL (x : ℝ) : φ x - B 1 1 / 2 * x ^ 2 - φ 0 = x * L 1 :=
    additive_apply_eq_mul L
      (by change Measurable fun x => φ x - B 1 1 / 2 * x ^ 2 - φ 0; fun_prop) x
  exact ⟨B 1 1 / 2, L 1, φ 0, fun x => by linarith [hL x]⟩

/-- The step `(s u, c u)` leaves `c x - s y` unchanged and the step `(c v, -s v)` leaves
`s x + c y` unchanged, so the mixed second difference along these steps vanishes. -/
private theorem mixed_second_difference {φ₁ φ₂ ψ₁ ψ₂ : ℝ → ℝ} {c s : ℝ}
    (h : ∀ x y, φ₁ x + φ₂ y = ψ₁ (c * x - s * y) + ψ₂ (s * x + c * y)) (u v x y : ℝ) :
    (φ₁ (x + c * v + s * u) - φ₁ (x + c * v) - φ₁ (x + s * u) + φ₁ x)
      + (φ₂ (y - s * v + c * u) - φ₂ (y - s * v) - φ₂ (y + c * u) + φ₂ y) = 0 := by
  have e₁ := h (x + c * v + s * u) (y - s * v + c * u)
  have e₂ := h (x + c * v) (y - s * v)
  have e₃ := h (x + s * u) (y + c * u)
  have e₄ := h x y
  rw [show c * (x + c * v + s * u) - s * (y - s * v + c * u)
      = c * (x + c * v) - s * (y - s * v) by ring] at e₁
  rw [show s * (x + c * v) + c * (y - s * v) = s * x + c * y by ring] at e₂
  rw [show c * (x + s * u) - s * (y + c * u) = c * x - s * y by ring,
    show s * (x + s * u) + c * (y + c * u)
      = s * (x + c * v + s * u) + c * (y - s * v + c * u) by ring] at e₃
  linarith

/-- Let `c` and `s` be nonzero real numbers, and let `φ₁` and `φ₂` be Borel measurable. The function
`φ₁ x + φ₂ y` is also the sum of a function of `c x - s y` and a function of `s x + c y` if and only
if it equals `k (x² + y²) + p x + q y + d` for real constants `k, p, q, d`. Nothing is assumed about
the two functions `ψ₁` and `ψ₂` in the second splitting. -/
theorem two_splittings_iff_sq_add_affine {φ₁ φ₂ : ℝ → ℝ} {c s : ℝ}
    (hc : c ≠ 0) (hs : s ≠ 0) (hφ₁ : Measurable φ₁) (hφ₂ : Measurable φ₂) :
    (∃ ψ₁ ψ₂ : ℝ → ℝ, ∀ x y, φ₁ x + φ₂ y = ψ₁ (c * x - s * y) + ψ₂ (s * x + c * y)) ↔
      ∃ k p q d : ℝ, ∀ x y, φ₁ x + φ₂ y = k * (x ^ 2 + y ^ 2) + p * x + q * y + d := by
  refine ⟨fun ⟨ψ₁, ψ₂, h⟩ => ?_, fun ⟨k, p, q, d, e⟩ => ?_⟩
  swap
  · have hr : c ^ 2 + s ^ 2 ≠ 0 := by positivity
    refine ⟨fun u => (k * u ^ 2 + (p * c - q * s) * u) / (c ^ 2 + s ^ 2) + d,
      fun v => (k * v ^ 2 + (p * s + q * c) * v) / (c ^ 2 + s ^ 2), fun x y => ?_⟩
    rw [e]
    field_simp
    ring
  have key := mixed_second_difference h
  have d₁ (a b x : ℝ) : φ₁ (x + a + b) - φ₁ (x + a) - φ₁ (x + b) + φ₁ x
      = φ₁ (a + b) - φ₁ a - φ₁ b + φ₁ 0 := by
    have k₁ := key (b / s) (a / c) x 0
    have k₂ := key (b / s) (a / c) 0 0
    rw [mul_div_cancel₀ _ hc, mul_div_cancel₀ _ hs] at k₁ k₂
    simp only [zero_add] at k₁ k₂
    linarith
  have d₂ (a b y : ℝ) : φ₂ (y + a + b) - φ₂ (y + a) - φ₂ (y + b) + φ₂ y
      = φ₂ (a + b) - φ₂ a - φ₂ b + φ₂ 0 := by
    have k₁ := key (b / c) (-a / s) 0 y
    have k₂ := key (b / c) (-a / s) 0 0
    rw [mul_div_cancel₀ _ hc, mul_div_cancel₀ _ hs] at k₁ k₂
    simp only [zero_add, sub_neg_eq_add] at k₁ k₂
    linarith
  obtain ⟨k, p, d, e₁⟩ := exists_quadratic_of_second_difference φ₁ hφ₁ d₁
  obtain ⟨k', q, d', e₂⟩ := exists_quadratic_of_second_difference φ₂ hφ₂ d₂
  obtain rfl : k = k' := by
    have h₁ := key 1 1 0 0
    simp only [e₁, e₂] at h₁
    have h₂ : (c * s) * (k - k') = 0 := by linear_combination h₁ / 2
    exact sub_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_left (mul_ne_zero hc hs))
  exact ⟨k, p, q, d + d', fun x y => by rw [e₁, e₂]; ring⟩

/-- Let `c² + s² = 1` with `c` and `s` nonzero, and let `x ↦ f |x|` be Borel measurable. The sum
`f |x| + f |y|` is unchanged by the rotation `(x, y) ↦ (c x - s y, s x + c y)` if and only if there
are real constants `k` and `d` with `f t = k t² + d` for every `t ≥ 0`. -/
theorem abs_sum_rotation_invariant_iff {f : ℝ → ℝ} {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
    (hc : c ≠ 0) (hs : s ≠ 0) (hf : Measurable fun x => f |x|) :
    (∀ x y, f |c * x - s * y| + f |s * x + c * y| = f |x| + f |y|) ↔
      ∃ k d : ℝ, ∀ t, 0 ≤ t → f t = k * t ^ 2 + d := by
  constructor
  · intro h
    obtain ⟨k, p, q, d, e⟩ := (two_splittings_iff_sq_add_affine hc hs hf hf).mp
      ⟨fun x => f |x|, fun x => f |x|, fun x y => (h x y).symm⟩
    refine ⟨k, d / 2, fun t ht => ?_⟩
    have h₁ := e t t
    have h₂ := e (-t) (-t)
    simp only [abs_neg, abs_of_nonneg ht] at h₁ h₂
    linear_combination (h₁ + h₂) / 4
  · rintro ⟨k, d, e⟩ x y
    simp only [e _ (abs_nonneg _), sq_abs]
    linear_combination k * (x ^ 2 + y ^ 2) * hcs

end D5.S3.Analysis.TwoOrthonormalSplittings
