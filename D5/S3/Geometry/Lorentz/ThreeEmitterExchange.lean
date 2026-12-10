/- GID: D5/S3/Geometry/Lorentz/ThreeEmitterExchange
   generality: G
   mirror-B: D5/B/S3/Geometry/Lorentz/ThreeEmitterExchange
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exchange-mismatch linewidth identity for reflection-symmetric emitters. -/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Lorentz.ThreeEmitterExchange

/-- Each square root of the complex even-sector discriminant gives the modal
linewidth splitting. Its magnitude is bounded by the dissipative splitting,
with equality precisely when the exchange and dissipation parameters align.
The squared splitting deficit quantifies the mismatch even at degeneracy. -/
theorem modal_linewidth (x j a b : ℝ) (w : ℂ)
    (hw : w ^ 2 = ((x : ℂ) - (b : ℂ) / 2 * Complex.I) ^ 2 +
      8 * ((j : ℂ) - (a : ℂ) / 2 * Complex.I) ^ 2) :
    let p := x ^ 2 + 8 * j ^ 2
    let q := b ^ 2 / 4 + 2 * a ^ 2
    (q - w.im ^ 2) * (p + w.im ^ 2) = 2 * (a * x - b * j) ^ 2 ∧
    |w.im| ≤ Real.sqrt q ∧
    (|w.im| = Real.sqrt q ↔ a * x = b * j) ∧
    w.im ^ 2 =
      (Real.sqrt ((p - q) ^ 2 + 4 * (x * b / 2 + 4 * j * a) ^ 2) - (p - q)) / 2 ∧
    (0 < q → Real.sqrt q - |w.im| =
      (q - w.im ^ 2) / (Real.sqrt q + |w.im|)) := by
  let p := x ^ 2 + 8 * j ^ 2
  let q := b ^ 2 / 4 + 2 * a ^ 2
  let d := x * b / 2 + 4 * j * a
  change (q - w.im ^ 2) * (p + w.im ^ 2) = 2 * (a * x - b * j) ^ 2 ∧
    |w.im| ≤ Real.sqrt q ∧ (|w.im| = Real.sqrt q ↔ a * x = b * j) ∧
    w.im ^ 2 = (Real.sqrt ((p - q) ^ 2 + 4 * d ^ 2) - (p - q)) / 2 ∧
    (0 < q → Real.sqrt q - |w.im| =
      (q - w.im ^ 2) / (Real.sqrt q + |w.im|))
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hr : w.re ^ 2 - w.im ^ 2 = p - q := by
    have h := congrArg Complex.re hw
    norm_num [pow_two, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im,
      Complex.normSq_apply] at h
    dsimp [p, q]
    linarith
  have hi : w.re * w.im = -d := by
    have h := congrArg Complex.im hw
    norm_num [pow_two, Complex.sub_re, Complex.sub_im, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im,
      Complex.normSq_apply] at h
    dsimp [d]
    linarith
  have hgram : p * q - d ^ 2 = 2 * (a * x - b * j) ^ 2 := by
    dsimp [p, q, d]
    ring
  have hsq : (p - q + w.im ^ 2) * w.im ^ 2 = d ^ 2 := by
    rw [show p - q + w.im ^ 2 = w.re ^ 2 by linarith [hr]]
    rw [← mul_pow, hi, neg_sq]
  have hproduct : (q - w.im ^ 2) * (p + w.im ^ 2) =
      2 * (a * x - b * j) ^ 2 := by
    calc
      _ = p * q - (p - q + w.im ^ 2) * w.im ^ 2 := by ring
      _ = p * q - d ^ 2 := by rw [hsq]
      _ = _ := hgram
  have hvsq : w.im ^ 2 ≤ q := by
    by_contra! hv
    have hneg : (q - w.im ^ 2) * (p + w.im ^ 2) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) (by linarith)
    rw [hproduct] at hneg
    exact (not_lt_of_ge (by positivity : 0 ≤ 2 * (a * x - b * j) ^ 2)) hneg
  have hsqrt : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq
  have habs : |w.im| ^ 2 = w.im ^ 2 := sq_abs _
  have hbound : |w.im| ≤ Real.sqrt q := by
    apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [habs, hsqrt]
    exact hvsq
  have htune : |w.im| = Real.sqrt q ↔ a * x = b * j := by
    constructor
    · intro heq
      rw [← habs, heq, hsqrt, sub_self, zero_mul] at hproduct
      nlinarith
    · intro heq
      rw [heq, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] at hproduct
      have hqv : q = w.im ^ 2 := by
        rcases mul_eq_zero.mp hproduct with hz | hz
        · linarith
        · have hvzero : w.im ^ 2 = 0 := by nlinarith [sq_nonneg w.im]
          have hpzero : p = 0 := by linarith
          have hqzero : q = 0 := by nlinarith [sq_nonneg w.re]
          linarith
      apply le_antisymm hbound
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (abs_nonneg _)).mp
      rw [hsqrt, hqv, habs]
  have hnorm : (w.re ^ 2 + w.im ^ 2) ^ 2 = (p - q) ^ 2 + 4 * d ^ 2 := by
    have hd2 : (w.re * w.im) ^ 2 = d ^ 2 := by rw [hi, neg_sq]
    rw [← hr, ← hd2]
    ring
  have hroot : Real.sqrt ((p - q) ^ 2 + 4 * d ^ 2) =
      w.re ^ 2 + w.im ^ 2 := by
    rw [← hnorm, Real.sqrt_sq (by positivity : 0 ≤ w.re ^ 2 + w.im ^ 2)]
  refine ⟨hproduct, hbound, htune, ?_, ?_⟩
  · rw [hroot, ← hr]
    ring
  · intro hqpos
    have hden : Real.sqrt q + |w.im| ≠ 0 :=
      ne_of_gt (add_pos_of_pos_of_nonneg (Real.sqrt_pos.2 hqpos) (abs_nonneg _))
    apply (eq_div_iff hden).mpr
    calc
      _ = Real.sqrt q ^ 2 - |w.im| ^ 2 := by ring
      _ = _ := by rw [hsqrt, habs]

end D5.S3.Geometry.Lorentz.ThreeEmitterExchange
