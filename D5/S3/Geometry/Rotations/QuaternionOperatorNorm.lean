/- GID: D5/S3/Geometry/Rotations/QuaternionOperatorNorm
   generality: G
   mirror-B: D5/B/S3/Geometry/Rotations/QuaternionOperatorNorm
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Euclidean quaternion rotation distance and the sharp first two-axis splitting limit. -/

import Mathlib.Analysis.Normed.Algebra.QuaternionExponential
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import D5.S3.Quantum.Analysis.TrotterProduct
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import D5.S3.Quantum.Dynamics.TwoPulseOrder
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Euclidean operator distance of quaternion rotations -/

namespace D5.S3.Geometry.Rotations.QuaternionOperatorNorm

open scoped Quaternion
open Quaternion D5.S3.Quantum.Dynamics.TwoPulseOrder

noncomputable section

abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The Euclidean coordinates as a pure Hamilton quaternion. -/
def pure : Space →ₗᵢ[ℝ] ℍ[ℝ] where
  toLinearMap :=
    { toFun := fun x => ⟨0, x 0, x 1, x 2⟩
      map_add' := fun _ _ => by ext <;> simp
      map_smul' := fun _ _ => by ext <;> simp }
  norm_map' x := by
    have h := EuclideanSpace.real_norm_sq_eq x
    rw [Fin.sum_univ_three] at h
    have hq := normSq_eq_norm_mul_self (⟨0, x 0, x 1, x 2⟩ : ℍ[ℝ])
    rw [normSq_def'] at hq
    simp only [zero_pow (by decide : 2 ≠ 0), zero_add] at hq
    change ‖(⟨0, x 0, x 1, x 2⟩ : ℍ[ℝ])‖ = ‖x‖
    nlinarith [norm_nonneg (⟨0, x 0, x 1, x 2⟩ : ℍ[ℝ]), norm_nonneg x]

private theorem pure_re (x : Space) : (pure x).re = 0 := rfl

private def coords : ℍ[ℝ] →ₗ[ℝ] Space where
  toFun := fun q => WithLp.toLp 2 ![q.imI, q.imJ, q.imK]
  map_add' p q := by ext i; fin_cases i <;> rfl
  map_smul' r q := by ext i; fin_cases i <;> rfl

private theorem pure_coords {q : ℍ[ℝ]} (hq : q.re = 0) : pure (coords q) = q := by
  ext
  · exact hq.symm
  all_goals rfl

private theorem conjugate_re {x : ℍ[ℝ]} (hx : x.re = 0) (q : ℍ[ℝ]) :
    (q * x * star q).re = 0 := by
  apply star_eq_neg.mp
  rw [star_mul, star_star, star_mul, star_eq_neg.mpr hx, neg_mul, mul_neg, mul_assoc]

/-- Conjugation by a quaternion on Euclidean three-space. For unit quaternions this is
the rotation with the quaternion as its Hamilton lift. -/
def rotation (q : ℍ[ℝ]) : Space →L[ℝ] Space :=
  LinearMap.toContinuousLinearMap
    (coords.comp ((LinearMap.mulRight ℝ (star q)).comp
      ((LinearMap.mulLeft ℝ q).comp pure.toLinearMap)))

private theorem pure_rotation (q : ℍ[ℝ]) (x : Space) :
    pure (rotation q x) = q * pure x * star q :=
  pure_coords (conjugate_re (pure_re x) q)

private theorem commutator_norm_sq (q x : ℍ[ℝ]) :
    ‖q * x - x * q‖ ^ 2 = 4 * (‖q.im‖ ^ 2 * ‖x.im‖ ^ 2 - axisDot q x ^ 2) := by
  simp only [sq, ← normSq_eq_norm_mul_self, normSq_def', re_sub, imI_sub, imJ_sub, imK_sub,
    re_mul, imI_mul, imJ_mul, imK_mul, re_im, imI_im, imJ_im, imK_im, axisDot]
  ring

private theorem norm_rotation_sub_apply {p q : ℍ[ℝ]} (hp : normSq p = 1) (hq : normSq q = 1)
    (x : Space) :
    ‖(rotation p - rotation q) x‖ = ‖(star p * q) * pure x - pure x * (star p * q)‖ := by
  have hp' : star p * p = 1 := by rw [star_mul_self, hp, coe_one]
  have hq' : star q * q = 1 := by rw [star_mul_self, hq, coe_one]
  have hp_norm : ‖p‖ = 1 := by
    rw [normSq_eq_norm_mul_self] at hp
    nlinarith [norm_nonneg p]
  have hq_norm : ‖q‖ = 1 := by
    rw [normSq_eq_norm_mul_self] at hq
    nlinarith [norm_nonneg q]
  rw [← pure.norm_map ((rotation p - rotation q) x), sub_apply,
    map_sub, pure_rotation, pure_rotation]
  calc
    _ = ‖star p * (q * pure x * star q - p * pure x * star p) * q‖ := by
      rw [norm_mul, norm_mul, Quaternion.norm_star, hp_norm, hq_norm, one_mul, mul_one,
        norm_sub_rev]
    _ = _ := by
      congr 1
      simp only [mul_sub, sub_mul]
      calc
        _ = (star p * q) * pure x * (star q * q) -
            (star p * p) * pure x * (star p * q) := by simp only [mul_assoc]
        _ = _ := by rw [hq', hp', mul_one, one_mul]

private theorem pointwise_norm_sq {p q : ℍ[ℝ]} (hp : normSq p = 1) (hq : normSq q = 1)
    (x : Space) :
    ‖(rotation p - rotation q) x‖ ^ 2 =
      4 * (‖(star p * q).im‖ ^ 2 * ‖x‖ ^ 2 - axisDot (star p * q) (pure x) ^ 2) := by
  have hx : (pure x).im = pure x := by ext <;> simp [pure_re]
  rw [norm_rotation_sub_apply hp hq, commutator_norm_sq, hx, pure.norm_map]

/-- The induced Euclidean operator norm of the difference is twice the length
of the imaginary part of the relative unit quaternion. -/
theorem norm_rotation_sub {p q : ℍ[ℝ]} (hp : normSq p = 1) (hq : normSq q = 1) :
    ‖rotation p - rotation q‖ = 2 * ‖(star p * q).im‖ := by
  apply le_antisymm
  · refine (rotation p - rotation q).opNorm_le_bound (by positivity) (fun x => ?_)
    have h := pointwise_norm_sq hp hq x
    have hd := sq_nonneg (axisDot (star p * q) (pure x))
    have hb : 0 ≤ 2 * ‖(star p * q).im‖ * ‖x‖ := by positivity
    apply le_of_sq_le_sq _ hb
    nlinarith only [h, hd]
  · obtain ⟨x, ⟨hre, hunit⟩, hdot⟩ := perpendicular_unit (star p * q)
    have hnorm : ‖coords x‖ = 1 := by
      rw [← pure.norm_map (coords x), pure_coords hre]
      rw [normSq_eq_norm_mul_self] at hunit
      nlinarith [norm_nonneg x]
    have hs := pointwise_norm_sq hp hq (coords x)
    rw [hnorm, pure_coords hre, hdot] at hs
    have heq : ‖(rotation p - rotation q) (coords x)‖ = 2 * ‖(star p * q).im‖ := by
      nlinarith [norm_nonneg ((rotation p - rotation q) (coords x)), norm_nonneg (star p * q).im]
    have hop := (rotation p - rotation q).le_opNorm (coords x)
    rwa [heq, hnorm, mul_one] at hop

open NormedSpace Nat

/-- The skew generator sending each vector to its cross product with the axis on the left. -/
def generator (a : Space) : Space →L[ℝ] Space :=
  ((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap.comp
    ((crossProduct (WithLp.ofLp a)).comp
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap)).toContinuousLinearMap

private theorem pure_generator (a x : Space) :
    pure (generator a x) = (1 / 2 : ℝ) • (pure a * pure x - pure x * pure a) := by
  ext <;>
    simp [generator, pure, cross_apply] <;> ring

private abbrev Q := ℍ[ℝ]
private abbrev QEnd := Q →L[ℝ] Q

private def leftMul : Q →ₐ[ℝ] QEnd :=
  { NonUnitalAlgHom.Lmul ℝ Q with
    map_one' := by ext1 x; exact one_mul x
    commutes' := fun _ => by ext1 x; exact Algebra.smul_def _ _ |>.symm }

private def rightMul : Qᵐᵒᵖ →ₐ[ℝ] QEnd where
  toFun q := (ContinuousLinearMap.mul ℝ Q).flip q.unop
  map_zero' := by ext1 x; exact mul_zero x
  map_one' := by ext1 x; exact mul_one x
  map_add' a b := by ext1 x; exact mul_add x a.unop b.unop
  map_mul' a b := by ext1 x; exact (mul_assoc x b.unop a.unop).symm
  commutes' r := by
    ext1 x
    change x * algebraMap ℝ Q r = r • x
    rw [Algebra.smul_def, Algebra.commutes r x]

private theorem exp_mul_apply (a x : Q) :
    exp (leftMul a + rightMul (MulOpposite.op (-a))) x = exp a * x * exp (-a) := by
  have hcomm : Commute (leftMul a) (rightMul (MulOpposite.op (-a))) := by
    ext1 y
    exact (mul_assoc a y (-a)).symm
  have hl : Continuous leftMul := (ContinuousLinearMap.mul ℝ Q).continuous
  have hr : Continuous rightMul :=
    (ContinuousLinearMap.mul ℝ Q).flip.continuous.comp MulOpposite.continuous_unop
  rw [exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hcomm
    (by simp [expSeries_radius_eq_top]) (by simp [expSeries_radius_eq_top]),
    ← map_exp_of_mem_ball (𝕂 := ℝ) leftMul hl _ (by simp [expSeries_radius_eq_top]),
    ← map_exp_of_mem_ball (𝕂 := ℝ) rightMul hr _ (by simp [expSeries_radius_eq_top]),
    exp_op]
  exact (mul_assoc (exp a) x (exp (-a))).symm

private theorem exp_intertwines (f : Space →L[ℝ] Q) (A : Space →L[ℝ] Space) (B : QEnd)
    (h : ∀ x, f (A x) = B (f x)) (x : Space) : f (exp A x) = exp B (f x) := by
  have hpow (n : ℕ) (y : Space) : f ((A ^ n) y) = (B ^ n) (f y) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ' A n, pow_succ' B n]
      exact (h ((A ^ n) y)).trans (congrArg B ih)
  let F := f.comp (ContinuousLinearMap.apply ℝ Space x)
  let G := ContinuousLinearMap.apply ℝ Q (f x)
  change F (exp A) = G (exp B)
  rw [exp_eq_tsum ℝ, exp_eq_tsum ℝ, F.map_tsum (expSeries_summable' (𝕂 := ℝ) A),
    G.map_tsum (expSeries_summable' (𝕂 := ℝ) B)]
  apply tsum_congr
  intro n
  rw [map_smul, map_smul]
  exact congrArg ((n !⁻¹ : ℝ) • ·) (hpow n x)

/-- Exponentiating the cross-product generator gives Hamilton conjugation
by the exponential of the pure half-axis. -/
theorem exp_generator (a : Space) :
    exp (generator a) = rotation (exp ((1 / 2 : ℝ) • pure a)) := by
  let u := (1 / 2 : ℝ) • pure a
  have hu : star u = -u := star_eq_neg.mpr (by simp [u, pure_re])
  ext1 x
  apply pure.injective
  change pure (exp (generator a) x) = pure (rotation (exp u) x)
  rw [pure_rotation, star_exp, hu]
  calc
    _ = exp (leftMul u + rightMul (MulOpposite.op (-u))) (pure x) := by
      apply exp_intertwines pure.toContinuousLinearMap
      intro y
      rw [show pure.toContinuousLinearMap (generator a y) = pure (generator a y) from rfl,
        pure_generator]
      change (1 / 2 : ℝ) • (pure a * pure y - pure y * pure a) =
        u * pure y + pure y * (-u)
      simp [u, sub_eq_add_neg]
    _ = _ := exp_mul_apply _ _

private def rotationHom : ℍ[ℝ] →* (Space →L[ℝ] Space) where
  toFun := rotation
  map_one' := by
    ext1 x
    apply pure.injective
    change pure (rotation 1 x) = pure x
    rw [pure_rotation, star_one, one_mul, mul_one]
  map_mul' p q := by
    ext1 x
    apply pure.injective
    change pure (rotation (p * q) x) = pure (rotation p (rotation q x))
    simp only [pure_rotation, star_mul, mul_assoc]

private theorem generator_smul (t : ℝ) (a : Space) : generator (t • a) = t • generator a := by
  ext1 x
  apply pure.injective
  change pure (generator (t • a) x) = pure (t • generator a x)
  rw [pure_generator, pure.map_smul, pure.map_smul, pure_generator]
  simp only [smul_sub, smul_mul_assoc, mul_smul_comm, smul_comm t (1 / 2 : ℝ)]

/-- The unit Hamilton lift associated with a Euclidean rotation vector. -/
def lift (a : Space) : ℍ[ℝ] := exp ((1 / 2 : ℝ) • pure a)

private theorem lift_unit (a : Space) : normSq (lift a) = 1 := by
  rw [lift, normSq_exp]
  simp [pure_re]

/-- The left factor acts last. The norm is that of the actual product of
cross-product exponentials acting on Euclidean three-space. -/
theorem norm_trotter_error (a b : Space) (n : ℕ) :
    ‖(exp ((n : ℝ)⁻¹ • generator a) * exp ((n : ℝ)⁻¹ • generator b)) ^ n -
      exp (generator (a + b))‖ =
      2 * ‖(star ((lift ((n : ℝ)⁻¹ • a) * lift ((n : ℝ)⁻¹ • b)) ^ n) *
        lift (a + b)).im‖ := by
  simp only [← generator_smul, exp_generator]
  change ‖(rotationHom (lift ((n : ℝ)⁻¹ • a)) *
    rotationHom (lift ((n : ℝ)⁻¹ • b))) ^ n - rotationHom (lift (a + b))‖ = _
  rw [← map_mul, ← map_pow]
  exact norm_rotation_sub (by simp [map_mul, map_pow, lift_unit]) (lift_unit _)

private theorem lift_form (a : Space) :
    ∃ u v : ℝ, lift a = (u : ℍ[ℝ]) + v • pure a := by
  rw [lift, exp_of_re_eq_zero _ (by simp [pure_re])]
  exact ⟨_, _, by rw [smul_smul]⟩

private theorem relative_step_re (a b : Space) (t : ℝ) :
    (star (lift (a + b)) * (lift (t • a) * lift (t • b))).re =
      (star (lift (a + b)) * (lift (t • b) * lift (t • a))).re := by
  obtain ⟨ar, ai, ha⟩ := lift_form (t • a)
  obtain ⟨br, bi, hb⟩ := lift_form (t • b)
  obtain ⟨er, ei, he⟩ := lift_form (a + b)
  rw [ha, hb, he, pure.map_smul, pure.map_smul, pure.map_add]
  simp [pure]
  ring

private theorem pow_succ_succ_unit {q : ℍ[ℝ]} (hq : normSq q = 1) (n : ℕ) :
    q ^ (n + 2) = (2 * q.re) • q ^ (n + 1) - q ^ n := by
  have h := congrArg (q * ·) (self_add_star' q)
  rw [mul_add, self_mul_star, hq, coe_one] at h
  change q * q + 1 = q * algebraMap ℝ ℍ[ℝ] (2 * q.re) at h
  rw [← Algebra.commutes, ← Algebra.smul_def] at h
  have hq2 : q * q = (2 * q.re) • q - 1 := eq_sub_of_add_eq h
  calc
    q ^ (n + 2) = q ^ n * (q * q) := by rw [pow_add, pow_two]
    _ = _ := by rw [hq2, mul_sub, mul_smul_comm, ← pow_succ, mul_one]

private theorem re_mul_pow_eq_of_re_eq {p q : ℍ[ℝ]} (hp : normSq p = 1)
    (hq : normSq q = 1) (h : p.re = q.re) (z : ℍ[ℝ])
    (hz : (z * p).re = (z * q).re) (n : ℕ) :
    (z * p ^ n).re = (z * q ^ n).re := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simpa using hz
  | more n ih ih' =>
    rw [pow_succ_succ_unit hp, pow_succ_succ_unit hq, h, mul_sub, mul_sub, mul_smul_comm,
      mul_smul_comm, re_sub, re_sub, re_smul, re_smul, ih, ih']

private theorem normSq_eq_re_sq_add_im_norm_sq (q : ℍ[ℝ]) :
    normSq q = q.re ^ 2 + ‖q.im‖ ^ 2 := by
  simp [sq, ← normSq_eq_norm_mul_self, normSq_def', add_assoc]

private theorem im_norm_eq_of_re_eq {p q : ℍ[ℝ]} (hp : normSq p = 1)
    (hq : normSq q = 1) (h : p.re = q.re) : ‖p.im‖ = ‖q.im‖ := by
  rw [normSq_eq_re_sq_add_im_norm_sq, h] at hp
  rw [normSq_eq_re_sq_add_im_norm_sq] at hq
  nlinarith [norm_nonneg p.im, norm_nonneg q.im]

/-- Exchanging the two factors preserves the operator norm of the error for every step count. -/
theorem norm_trotter_error_reverse (a b : Space) (n : ℕ) :
    ‖(exp ((n : ℝ)⁻¹ • generator a) * exp ((n : ℝ)⁻¹ • generator b)) ^ n -
      exp (generator (a + b))‖ =
    ‖(exp ((n : ℝ)⁻¹ • generator b) * exp ((n : ℝ)⁻¹ • generator a)) ^ n -
      exp (generator (b + a))‖ := by
  rw [norm_trotter_error, norm_trotter_error, add_comm b a]
  let e := lift (a + b)
  have h (p : ℍ[ℝ]) : (star p * e).re = (star e * p).re := by
    rw [← re_star (star p * e), star_mul, star_star]
  congr 1
  apply im_norm_eq_of_re_eq (by simp [map_mul, map_pow, lift_unit])
    (by simp [map_mul, map_pow, lift_unit])
  rw [h, h]
  exact re_mul_pow_eq_of_re_eq (by simp [map_mul, lift_unit])
    (by simp [map_mul, lift_unit]) (by simp; ring) _
    (relative_step_re a b (n : ℝ)⁻¹) n

/-- When the axes have zero cross product, the splitting is exact at every positive count. -/
theorem trotter_eq_of_cross_eq_zero (a b : Space) (n : ℕ) (hn : n ≠ 0)
    (hc : generator a b = 0) :
    (exp ((n : ℝ)⁻¹ • generator a) * exp ((n : ℝ)⁻¹ • generator b)) ^ n =
      exp (generator (a + b)) := by
  let : NormedAlgebra ℚ ℍ[ℝ] := NormedAlgebra.restrictScalars ℚ ℝ _
  have hcomm : Commute (pure a) (pure b) := by
    have h := pure_generator a b
    rw [hc, map_zero, eq_comm, smul_eq_zero] at h
    exact sub_eq_zero.mp (h.resolve_left (by norm_num))
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hstep (x : Space) :
      lift ((n : ℝ)⁻¹ • x) = exp ((n : ℝ)⁻¹ • ((1 / 2 : ℝ) • pure x)) := by
    rw [lift, pure.map_smul, smul_comm]
  have hprod : (lift ((n : ℝ)⁻¹ • a) * lift ((n : ℝ)⁻¹ • b)) ^ n = lift (a + b) := by
    have huv : Commute ((n : ℝ)⁻¹ • (1 / 2 : ℝ) • pure a)
        ((n : ℝ)⁻¹ • (1 / 2 : ℝ) • pure b) :=
      (((hcomm.smul_left (1 / 2 : ℝ)).smul_right (1 / 2 : ℝ)).smul_left
        (n : ℝ)⁻¹).smul_right (n : ℝ)⁻¹
    rw [hstep, hstep, ← exp_add_of_commute huv,
      ← smul_add, ← exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      mul_inv_cancel₀ hn', one_smul, ← smul_add, ← pure.map_add]
    rfl
  simp only [← generator_smul, exp_generator]
  change (rotationHom (lift ((n : ℝ)⁻¹ • a)) * rotationHom (lift ((n : ℝ)⁻¹ • b))) ^ n =
    rotationHom (lift (a + b))
  rw [← map_mul, ← map_pow, hprod]

/-- At a full turn the target rotation is the identity. -/
theorem exp_generator_full_turn (a : Space) (m : ℕ) (h : ‖a‖ = 2 * Real.pi * m) :
    exp (generator a) = 1 := by
  rw [exp_generator]
  have hnorm : ‖(1 / 2 : ℝ) • pure a‖ = (m : ℝ) * Real.pi := by
    rw [norm_smul, pure.norm_map, h, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    ring
  have hs : Real.sin ((m : ℝ) * Real.pi) = 0 := Real.sin_nat_mul_pi m
  have he : exp ((1 / 2 : ℝ) • pure a) = ((Real.cos ((m : ℝ) * Real.pi) : ℝ) : ℍ[ℝ]) := by
    rw [exp_of_re_eq_zero _ (by simp [pure_re]), hnorm, hs, zero_div, zero_smul, add_zero]
  have hc : Real.cos ((m : ℝ) * Real.pi) * Real.cos ((m : ℝ) * Real.pi) = 1 := by
    simpa [hs, pow_two] using Real.cos_sq_add_sin_sq ((m : ℝ) * Real.pi)
  rw [he]
  ext1 x
  apply pure.injective
  change pure (rotation _ x) = pure x
  rw [pure_rotation, Quaternion.star_coe,
    mul_coe_eq_smul, coe_mul_eq_smul, smul_smul, hc, one_smul]

/-- A repeated ordered step is the symmetric product conjugated by its first half-step. -/
theorem trotter_symmetric_conjugation (a b : Space) (h : ℝ) (n : ℕ) :
    (exp (h • generator a) * exp (h • generator b)) ^ n =
      exp ((h / 2) • generator a) *
        (exp ((h / 2) • generator a) * exp (h • generator b) *
          exp ((h / 2) • generator a)) ^ n *
        exp ((-(h / 2)) • generator a) := by
  let : NormedAlgebra ℚ (Space →L[ℝ] Space) := NormedAlgebra.restrictScalars ℚ ℝ _
  let A := (h / 2) • generator a
  let B := exp (h • generator b)
  have hA : A + A = h • generator a := by
    rw [← add_smul, show h / 2 + h / 2 = h by ring]
  have hi : exp A * exp (-A) = 1 := by
    rw [← exp_add_of_commute (Commute.refl A).neg_right, add_neg_cancel, exp_zero]
  have hA' : -(A) = (-(h / 2)) • generator a := by rw [neg_smul]
  rw [← hA, exp_add_of_commute (Commute.refl A), ← hA']
  change (exp A * exp A * B) ^ n = exp A * (exp A * B * exp A) ^ n * exp (-A)
  have hs : SemiconjBy (exp A) (exp A * B * exp A) (exp A * exp A * B) := by
    unfold SemiconjBy
    simp only [mul_assoc]
  calc
    _ = (exp A * exp A * B) ^ n * (exp A * exp (-A)) := by rw [hi, mul_one]
    _ = _ := by rw [← mul_assoc, ← (hs.pow_right n).eq]

open Filter
open scoped Topology

private theorem unit_norm {q : ℍ[ℝ]} (h : normSq q = 1) : ‖q‖ = 1 := by
  rw [normSq_eq_norm_mul_self] at h
  nlinarith [norm_nonneg q]

private theorem lift_sinc (a : Space) :
    lift a = (Real.cos (‖a‖ / 2) : ℍ[ℝ]) +
      (Real.sinc (‖a‖ / 2) / 2) • pure a := by
  rw [lift, exp_of_re_eq_zero _ (by simp [pure_re]), norm_smul, pure.norm_map,
    Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
    show (1 / 2 : ℝ) * ‖a‖ = ‖a‖ / 2 by ring]
  by_cases h : ‖a‖ / 2 = 0
  · have ha : a = 0 := norm_eq_zero.mp (by linarith)
    simp [ha]
  · rw [Real.sinc_of_ne_zero h, smul_smul]
    ring_nf

private theorem commutator_lift_norm (a b : Space) :
    ‖lift (a + b) * ((1 / 4 : ℝ) • pure a) -
      ((1 / 4 : ℝ) • pure a) * lift (a + b)‖ =
      ‖generator a b‖ * |Real.sinc (‖a + b‖ / 2)| / 4 := by
  have hcomm : pure (a + b) * pure a - pure a * pure (a + b) =
      -(2 : ℝ) • pure (generator a b) := by
    rw [pure_generator, smul_smul, show -(2 : ℝ) * (1 / 2) = -1 by norm_num,
      neg_one_smul, pure.map_add]
    noncomm_ring
  let k := Real.sinc (‖a + b‖ / 2) / 2
  let c := Real.cos (‖a + b‖ / 2)
  have he :
      lift (a + b) * ((1 / 4 : ℝ) • pure a) -
        ((1 / 4 : ℝ) • pure a) * lift (a + b) =
        ((1 / 4 : ℝ) * k) • (pure (a + b) * pure a - pure a * pure (a + b)) := by
    rw [lift_sinc]
    change ((c : ℍ[ℝ]) + k • pure (a + b)) * ((1 / 4 : ℝ) • pure a) -
      ((1 / 4 : ℝ) • pure a) * ((c : ℍ[ℝ]) + k • pure (a + b)) = _
    simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, coe_mul_eq_smul,
      mul_coe_eq_smul, smul_add, smul_sub, add_sub_add_left_eq_sub, smul_smul, mul_comm k (1 / 4)]
  rw [he, hcomm, smul_smul, norm_smul, pure.norm_map, Real.norm_eq_abs]
  change |(1 / 4 : ℝ) * (Real.sinc (‖a + b‖ / 2) / 2) * -2| * _ = _
  rw [show (1 / 4 : ℝ) * (Real.sinc (‖a + b‖ / 2) / 2) * -2 =
    -(Real.sinc (‖a + b‖ / 2)) / 4 by ring, abs_div, abs_neg,
    abs_of_nonneg (by norm_num : 0 ≤ (4 : ℝ))]
  ring

private def imagCLM : Q →L[ℝ] Q :=
  pure.toContinuousLinearMap.comp coords.toContinuousLinearMap

private theorem imagCLM_apply (x : Q) : imagCLM x = x.im := by
  ext <;> rfl

/-- The conjugated target contributes the sharp first-order coefficient to the ordered
splitting error. The parameter tends to zero through positive steps. -/
theorem tendsto_endpoint_conjugation (a b : Space) :
    Tendsto (fun h : ℝ => h⁻¹ *
      ‖exp ((h / 2) • generator a) * exp (generator (a + b)) *
        exp ((-(h / 2)) • generator a) - exp (generator (a + b))‖)
      (𝓝[>] (0 : ℝ)) (𝓝 (‖generator a b‖ * |Real.sinc (‖a + b‖ / 2)| / 2)) := by
  let u : Q := (1 / 4 : ℝ) • pure a
  let e := lift (a + b)
  let g : ℝ → Q := fun h => exp (h • u) * star e * exp (h • (-u)) * e
  let d := u - star e * u * e
  have hunit : normSq e = 1 := lift_unit _
  have hinv : star e * e = 1 := by rw [star_mul_self, hunit, coe_one]
  have hinv' : e * star e = 1 := by rw [self_mul_star, hunit, coe_one]
  have hu : star u = -u := star_eq_neg.mpr (by simp [u, pure_re])
  have h0 : g 0 = 1 := by simp [g, hinv]
  have hd : d.re = 0 := by
    have hp : (star e * u * e).re = 0 := by
      simpa only [star_star] using conjugate_re (x := u) (by simp [u, pure_re]) (star e)
    change u.re - (star e * u * e).re = 0
    rw [hp, sub_zero]
    simp [u, pure_re]
  have hleft : HasDerivAt (fun h : ℝ => exp (h • u)) u 0 := by
    simpa using hasDerivAt_exp_smul_const u (0 : ℝ)
  have hright : HasDerivAt (fun h : ℝ => exp (h • (-u))) (-u) 0 := by
    simpa using hasDerivAt_exp_smul_const (-u) (0 : ℝ)
  have hdiff : HasDerivAt g d 0 := by
    convert ((hleft.mul_const (star e)).mul hright).mul_const e using 1
    simp only [zero_smul, exp_zero, mul_one, one_mul, mul_neg, add_mul,
      neg_mul, mul_assoc, hinv, sub_eq_add_neg, d]
  have hD : ‖d‖ = ‖generator a b‖ * |Real.sinc (‖a + b‖ / 2)| / 4 := by
    calc
      ‖d‖ = ‖e * d‖ := by rw [norm_mul, unit_norm hunit, one_mul]
      _ = ‖e * u - u * e‖ := by
        change ‖e * (u - star e * u * e)‖ = _
        rw [mul_sub, ← mul_assoc e (star e * u) e, ← mul_assoc e (star e) u, hinv', one_mul]
      _ = _ := commutator_lift_norm a b
  have hs : Tendsto (fun h : ℝ => h⁻¹ • (g h - 1)) (𝓝[≠] 0) (𝓝 d) := by
    convert hdiff.tendsto_slope using 1
    ext1 h
    simp [slope_def_module, h0]
  have hi := (imagCLM.continuous.tendsto _).comp hs
  have him : d.im = d := by ext <;> simp [hd]
  have hi' : Tendsto (fun h : ℝ => h⁻¹ • (g h).im) (𝓝[≠] (0 : ℝ)) (𝓝 d) := by
    simpa [Function.comp_def, map_smul, map_sub, imagCLM_apply, him] using hi
  have hnorm := tendsto_const_nhds (x := (2 : ℝ)) |>.mul
    (hi'.norm.mono_left (nhdsGT_le_nhdsNE (0 : ℝ)))
  have hnorm' : (2 : ℝ) * ‖d‖ = ‖generator a b‖ * |Real.sinc (‖a + b‖ / 2)| / 2 := by
    rw [hD]; ring
  rw [hnorm'] at hnorm
  refine hnorm.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  have hk (t : ℝ) : exp ((t / 2) • generator a) = rotationHom (exp (t • u)) := by
    rw [← generator_smul, exp_generator]
    change rotation _ = rotation _
    dsimp only [u]
    rw [pure.map_smul, smul_smul, smul_smul]
    rw [show (1 / 2 : ℝ) * (t / 2) = t * (1 / 4) by ring]
  rw [show -(h / 2) = -h / 2 by ring, hk h, hk (-h), exp_generator]
  change 2 * ‖h⁻¹ • (g h).im‖ = h⁻¹ *
    ‖rotationHom (exp (h • u)) * rotationHom e * rotationHom (exp ((-h) • u)) -
      rotationHom e‖
  rw [← map_mul, ← map_mul]
  change 2 * ‖h⁻¹ • (g h).im‖ = h⁻¹ *
    ‖rotation (exp (h • u) * e * exp ((-h) • u)) - rotation e‖
  have hexp (t : ℝ) : normSq (exp (t • u)) = 1 := by
    rw [normSq_exp]; simp [u, pure_re]
  have hku : normSq (exp (h • u) * e * exp ((-h) • u)) = 1 := by
    rw [map_mul, map_mul, hexp, hexp, hunit, one_mul, mul_one]
  rw [norm_rotation_sub hku hunit]
  have hrel : star (exp (h • u) * e * exp ((-h) • u)) * e = g h := by
    simp only [g, star_mul, star_exp, star_neg, Quaternion.star_smul, hu, smul_neg, neg_smul,
      neg_neg, mul_assoc]
  rw [hrel, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ h⁻¹)]
  ring

open Asymptotics

private theorem symmetric_defect {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    [CompleteSpace R] (X Y : R) :
    (fun h : ℝ => exp (h • X) * exp (h • Y) * exp (h • X) -
      exp (h • (X + Y + X))) =o[𝓝 0] fun h => h ^ 2 := by
  let Z := X + Y + X
  let F : ℝ → R := fun h => exp (h • X)
  let G : ℝ → R := fun h => exp (h • Y)
  let H : ℝ → R := fun h => exp (h • Z)
  let f : ℝ → R := fun h => F h * G h * F h - H h
  let df : ℝ → R := fun h =>
    (F h * X * G h + F h * (G h * Y)) * F h + F h * G h * (F h * X) - H h * Z
  have hF (h : ℝ) : HasDerivAt F (F h * X) h := hasDerivAt_exp_smul_const X h
  have hG (h : ℝ) : HasDerivAt G (G h * Y) h := hasDerivAt_exp_smul_const Y h
  have hH (h : ℝ) : HasDerivAt H (H h * Z) h := hasDerivAt_exp_smul_const Z h
  have hdiff (h : ℝ) : HasDerivAt f (df h) h :=
    (((hF h).mul (hG h)).mul (hF h)).sub (hH h)
  have hF0 : F 0 = 1 := by simp [F]
  have hG0 : G 0 = 1 := by simp [G]
  have hH0 : H 0 = 1 := by simp [H]
  have df0 : df 0 = 0 := by simp [df, hF0, hG0, hH0, Z]
  have hdf : HasDerivAt df 0 0 := by
    have hp := (((hF 0).mul_const X).mul (hG 0)).add
      ((hF 0).mul ((hG 0).mul_const Y))
    have hq := (((hF 0).mul (hG 0)).mul ((hF 0).mul_const X))
    convert ((hp.mul (hF 0)).add hq).sub ((hH 0).mul_const Z) using 1
    simp only [Pi.add_apply, Pi.mul_apply, hF0, hG0, hH0, one_mul, mul_one, Z]
    noncomm_ring
  have ho : df =o[𝓝 (0 : ℝ)] fun h => (h - 0) ^ 1 := by
    simpa [df0] using hdf.isLittleO
  have hr := (convex_univ (𝕜 := ℝ) (E := ℝ)).isLittleO_pow_succ_real
    (Set.mem_univ (0 : ℝ)) (fun x _ => (hdiff x).hasDerivWithinAt)
    (by simpa only [nhdsWithin_univ] using ho)
  have hf0 : f 0 = 0 := by simp [f, hF0, hG0, hH0]
  simpa [f, F, G, H, Z, hf0] using hr

private theorem generator_add (a b : Space) : generator (a + b) = generator a + generator b := by
  ext1 x
  apply pure.injective
  rw [add_apply, pure.map_add, pure_generator, pure_generator, pure_generator, pure.map_add,
    add_mul, mul_add, ← smul_add]
  congr 1
  abel

private theorem exp_generator_norm_le (a : Space) : ‖exp (generator a)‖ ≤ 1 := by
  rw [exp_generator]
  have h := unit_norm (lift_unit a)
  apply (rotation (lift a)).opNorm_le_bound zero_le_one
  intro x
  change ‖rotation (lift a) x‖ ≤ 1 * ‖x‖
  rw [← pure.norm_map (rotation (lift a) x), pure_rotation, norm_mul, norm_mul,
    Quaternion.norm_star, h, one_mul, mul_one, pure.norm_map, one_mul]

/-- The sharp first-order limit for the ordered two-axis product in Euclidean operator norm. -/
theorem tendsto_trotter_error (a b : Space) :
    Tendsto (fun n : ℕ => (n : ℝ) *
      ‖(exp ((n : ℝ)⁻¹ • generator a) * exp ((n : ℝ)⁻¹ • generator b)) ^ n -
        exp (generator (a + b))‖) atTop
      (𝓝 (‖generator a b‖ * |Real.sinc (‖a + b‖ / 2)| / 2)) := by
  let : NormedAlgebra ℚ (Space →L[ℝ] Space) := NormedAlgebra.restrictScalars ℚ ℝ _
  let h : ℕ → ℝ := fun n => (n : ℝ)⁻¹
  let L := fun t : ℝ => exp ((t / 2) • generator a)
  let R := fun t : ℝ => exp ((-(t / 2)) • generator a)
  let S := fun t : ℝ => L t * exp (t • generator b) * L t
  let U := fun t : ℝ => exp (t • generator (a + b))
  let E := exp (generator (a + b))
  have hZ : (1 / 2 : ℝ) • generator a + generator b + (1 / 2 : ℝ) • generator a =
      generator (a + b) := by
    rw [generator_add, add_right_comm, ← add_smul, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
      one_smul]
  have hlocal : (fun t => S t - U t) =o[𝓝 0] fun t => t ^ 2 := by
    have hdefect := symmetric_defect ((1 / 2 : ℝ) • generator a) (generator b)
    rw [hZ] at hdefect
    simpa only [S, L, U, smul_smul, ← div_eq_mul_inv, one_div] using hdefect
  have hh : Tendsto h atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have hnz := eventually_ne_atTop (0 : ℕ)
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < h n := hnz.mono fun n hn =>
    inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
  have hh' : Tendsto h atTop (𝓝[>] (0 : ℝ)) := tendsto_nhdsWithin_iff.mpr ⟨hh, hpos⟩
  have hrem : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * ‖S (h n) - U (h n)‖) atTop (𝓝 0) := by
    have ho := (hlocal.comp_tendsto hh).norm_left
    have hquot := (isLittleO_iff_tendsto' (hpos.mono (fun n hp hz =>
      False.elim ((pow_pos hp 2).ne' hz)))).mp ho
    apply hquot.congr
    intro n
    change ‖S (h n) - U (h n)‖ / h n ^ 2 = _
    dsimp only [h]
    rw [div_eq_mul_inv, inv_pow, inv_inv, mul_comm]
  have hL (t : ℝ) : ‖L t‖ ≤ 1 := by
    simpa only [L, generator_smul] using exp_generator_norm_le ((t / 2) • a)
  have hR (t : ℝ) : ‖R t‖ ≤ 1 := by
    simpa only [R, generator_smul] using exp_generator_norm_le ((-(t / 2)) • a)
  have hS (t : ℝ) : ‖S t‖ ≤ 1 := by
    have hb : ‖exp (t • generator b)‖ ≤ 1 := by
      simpa only [generator_smul] using exp_generator_norm_le (t • b)
    have hab : ‖L t * exp (t • generator b)‖ ≤ 1 :=
      (norm_mul_le _ _).trans (by simpa using mul_le_mul (hL t) hb (norm_nonneg _) zero_le_one)
    exact (norm_mul_le _ _).trans (by
      simpa using mul_le_mul hab (hL t) (norm_nonneg _) zero_le_one)
  have hU (t : ℝ) : ‖U t‖ ≤ 1 := by
    simpa only [U, generator_smul] using exp_generator_norm_le (t • (a + b))
  have hpow (n : ℕ) (hn : n ≠ 0) : U (h n) ^ n = E := by
    change exp ((n : ℝ)⁻¹ • generator (a + b)) ^ n = E
    rw [← exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn), one_smul]
  let g := fun n : ℕ => (n : ℝ) * ‖L (h n) * S (h n) ^ n * R (h n) - E‖
  let g₀ := fun n : ℕ => (n : ℝ) * ‖L (h n) * E * R (h n) - E‖
  have hnear : Tendsto g₀ atTop (𝓝 (‖generator a b‖ * |Real.sinc (‖a + b‖ / 2)| / 2)) := by
    simpa [g₀, E, L, R, h, Function.comp_def] using
      (tendsto_endpoint_conjugation a b).comp hh'
  have hdiff : Tendsto (fun n => g n - g₀ n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrem
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [hnz] with n hn
    let P := S (h n) ^ n
    let Q := U (h n) ^ n
    let l := L (h n)
    let r := R (h n)
    have hp : ‖P - Q‖ ≤ (n : ℝ) * ‖S (h n) - U (h n)‖ := by
      simpa only [P, Q, one_pow, mul_one] using
        norm_pow_sub_pow_le_of_norm_le le_rfl (hS (h n)) (hU (h n)) n
    have hb : ‖l * (P - Q) * r‖ ≤ ‖P - Q‖ := by
      calc
        ‖l * (P - Q) * r‖ ≤ ‖l * (P - Q)‖ :=
          (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (hR _))
        _ ≤ ‖P - Q‖ :=
          (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hL _))
    have hsub : (l * P * r - E) - (l * E * r - E) = l * (P - Q) * r := by
      rw [show Q = E from hpow n hn]
      noncomm_ring
    change ‖(n : ℝ) * ‖l * P * r - E‖ - (n : ℝ) * ‖l * E * r - E‖‖ ≤ _
    rw [← mul_sub, norm_mul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n)]
    calc
      _ ≤ (n : ℝ) * ‖(l * P * r - E) - (l * E * r - E)‖ := by
        gcongr
        simpa only [Real.norm_eq_abs] using abs_norm_sub_norm_le (l * P * r - E) (l * E * r - E)
      _ ≤ (n : ℝ) * ((n : ℝ) * ‖S (h n) - U (h n)‖) := by
        rw [hsub]
        gcongr
        exact hb.trans hp
      _ = _ := by ring
  have hout := hdiff.add hnear
  rw [zero_add] at hout
  refine hout.congr fun n => ?_
  rw [sub_add_cancel]
  simp only [g, L, R, S, h, E, trotter_symmetric_conjugation]

private theorem re_pow_eq_cos {q : ℍ[ℝ]} (hq : normSq q = 1) (n : ℕ) :
    (q ^ n).re = Real.cos ((n : ℝ) * Real.arccos q.re) := by
  have hsq := normSq_eq_re_sq_add_im_norm_sq q
  rw [hq] at hsq
  have hl : -1 ≤ q.re := by nlinarith [sq_nonneg ‖q.im‖]
  have hu : q.re ≤ 1 := by nlinarith [sq_nonneg ‖q.im‖]
  let t := Real.arccos q.re
  have ht : Real.cos t = q.re := Real.cos_arccos hl hu
  change (q ^ n).re = Real.cos ((n : ℝ) * t)
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simpa using ht.symm
  | more n ih ih' =>
    rw [pow_succ_succ_unit hq, re_sub, re_smul, ih', ih, ← ht]
    simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, smul_eq_mul]
    rw [show ((n : ℝ) + 2) * t = ((n : ℝ) + 1) * t + t by ring, Real.cos_add,
      show (n : ℝ) * t = ((n : ℝ) + 1) * t - t by ring, Real.cos_sub]
    ring

private theorem im_norm_pow_eq_abs_sin {q : ℍ[ℝ]} (hq : normSq q = 1) (n : ℕ) :
    ‖(q ^ n).im‖ = |Real.sin ((n : ℝ) * Real.arccos q.re)| := by
  have hs : normSq (q ^ n) = 1 := by simp [map_pow, hq]
  rw [normSq_eq_re_sq_add_im_norm_sq, re_pow_eq_cos hq] at hs
  have hc := Real.cos_sq_add_sin_sq ((n : ℝ) * Real.arccos q.re)
  have ha := sq_abs (Real.sin ((n : ℝ) * Real.arccos q.re))
  nlinarith [norm_nonneg (q ^ n).im, abs_nonneg (Real.sin ((n : ℝ) * Real.arccos q.re))]

/-- At a full turn the norm error is the sine magnitude of the powered half-angle,
with a factor of two from the Euclidean operator norm. -/
theorem norm_trotter_error_full_turn (a b : Space) (m n : ℕ)
    (hr : ‖a + b‖ = 2 * Real.pi * m) :
    ‖(exp ((n : ℝ)⁻¹ • generator a) * exp ((n : ℝ)⁻¹ • generator b)) ^ n -
      exp (generator (a + b))‖ =
      2 * |Real.sin ((n : ℝ) * Real.arccos
        (lift ((n : ℝ)⁻¹ • a) * lift ((n : ℝ)⁻¹ • b)).re)| := by
  rw [exp_generator_full_turn _ m hr]
  simp only [← generator_smul, exp_generator]
  let p := lift ((n : ℝ)⁻¹ • a) * lift ((n : ℝ)⁻¹ • b)
  change ‖(rotationHom (lift ((n : ℝ)⁻¹ • a)) * rotationHom (lift ((n : ℝ)⁻¹ • b))) ^ n -
    1‖ = 2 * |Real.sin ((n : ℝ) * Real.arccos p.re)|
  rw [← map_mul, ← map_pow, ← map_one rotationHom]
  change ‖rotation (p ^ n) - rotation 1‖ = _
  rw [norm_sub_rev, norm_rotation_sub (map_one normSq)
    (by simp [p, map_mul, map_pow, lift_unit]), star_one, one_mul,
    im_norm_pow_eq_abs_sin (by simp [p, map_mul, lift_unit])]

/-- The real part of the step lift in terms of the two axis lengths and their dot product. -/
theorem step_lift_re (a b : Space) (h : ℝ) :
    (lift (h • a) * lift (h • b)).re =
      Real.cos (‖h • a‖ / 2) * Real.cos (‖h • b‖ / 2) -
        (h ^ 2 / 4) * Real.sinc (‖h • a‖ / 2) * Real.sinc (‖h • b‖ / 2) *
          inner ℝ a b := by
  rw [lift_sinc, lift_sinc, pure.map_smul, pure.map_smul]
  have hi : inner ℝ a b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp [mul_comm]
  rw [hi]
  simp [pure]
  ring

/-- The first coefficient vanishes exactly for commuting axes and positive full turns. -/
theorem first_coefficient_eq_zero_iff (a b : Space) :
    ‖generator a b‖ * |Real.sinc (‖a + b‖ / 2)| / 2 = 0 ↔
      generator a b = 0 ∨ ∃ m : ℕ, 0 < m ∧ ‖a + b‖ = 2 * Real.pi * m := by
  simp only [div_eq_zero_iff, or_iff_left (by norm_num : (2 : ℝ) ≠ 0),
    _root_.mul_eq_zero, norm_eq_zero, abs_eq_zero]
  apply or_congr_right
  let r := ‖a + b‖ / 2
  have hr : 0 ≤ r := by positivity
  change Real.sinc r = 0 ↔ _
  constructor
  · intro hz
    have hr' : r ≠ 0 := by
      intro h0
      rw [h0, Real.sinc_zero] at hz
      exact one_ne_zero hz
    rw [Real.sinc_of_ne_zero hr', div_eq_zero_iff, or_iff_left hr', Real.sin_eq_zero_iff] at hz
    obtain ⟨k, hk⟩ := hz
    have hkpos : (0 : ℝ) < k := by
      by_contra! hle
      have := mul_nonpos_of_nonpos_of_nonneg hle Real.pi_pos.le
      linarith [lt_of_le_of_ne hr (Ne.symm hr')]
    have hkpos' : 0 < k := by exact_mod_cast hkpos
    refine ⟨k.toNat, by omega, ?_⟩
    have hcast : (k.toNat : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hkpos'.le
    rw [hcast]
    dsimp [r] at hk
    linarith [show (2 : ℝ) * Real.pi * k = 2 * (k * Real.pi) by ring]
  · rintro ⟨m, hm, he⟩
    have hre : r = (m : ℝ) * Real.pi := by
      dsimp [r]
      rw [he]
      ring
    rw [hre, Real.sinc_of_ne_zero (by positivity), Real.sin_nat_mul_pi, zero_div]

end

end D5.S3.Geometry.Rotations.QuaternionOperatorNorm
