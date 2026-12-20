/- GID: D5/S3/Quantum/AURICOmega/Subdivision/MirrorConeCriterion
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/Subdivision/MirrorConeCriterion
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The central step s -> 2 / (s + 1) maps the part of the closed right half-plane inside the open wedge of slope kappa with apex -1 into the closed disc of radius 1 about 1 cut by the open cone of slope kappa at the origin; a set S that contains the image of the cut disc under s -> s / y + 2, is mapped into itself, lies in the wedge and in the closed right half-plane and avoids the ray through the conjugate y, with kappa * Re y at most |Im y|, gives the complete classification of the rational starts that reach 1 or 2; a rectangle in the closed lower half-plane supplies such an S for every non-real conjugate y with Re y > 0 and |y|^2 - Re y at least 3/2. -/

import D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
The mirror-line reading `mirrorStep lam` of `MirrorLineAddress` sends `t > 2` to `lam * (t - 2)`
(corner step) and `t ≤ 2` to `2 / t - 1` (central step). By `mirrorStep_hits_iff_of_ray` of
`MirrorConjugateDisc`, a set `U ⊆ ℂ` containing `1` and `2`, mapped into itself by
`h s = y⁻¹ * s + 2` and by `c s = 2 / (s + 1)`, where `y = σ lam` for an embedding
`σ : ℚ⟮lam⟯ →+* ℂ`, and avoiding the ray `{y * x : x > 0}`, gives the complete classification
of the rational starts that reach `1` or `2`.

The image of `c` on the closed right half-plane is the closed disc `D₁` of radius `1` about `1`.
For `Re y > 0` the ray meets `D₁` near the origin, so `U` cannot contain all of `D₁`. Since
`|Im c s| / Re c s = |Im s| / (1 + Re s)`, the map `c` sends the points of the closed right
half-plane in the open wedge `|Im s| < κ * (1 + Re s)` (apex `-1`) into the open cone
`|Im s| < κ * Re s` (apex `0`). The cone criterion `mirrorStep_hits_iff_of_cone` takes
`U = S ∪ T`, where `T` is `D₁` cut by the cone and `S` is a set that contains `h` of `T`, is
mapped into itself by `h`, lies in the wedge and in the closed right half-plane, and avoids the
ray; the condition `κ * Re y ≤ |Im y|` keeps the ray out of `T`.

`mirrorStep_hits_iff_of_right` applies the criterion to a conjugate `y = a + b i` with `a > 0`,
`b ≠ 0` and `N - a ≥ 3/2`, where `N = a² + b²`. For `b > 0` take `κ = b / a` and the rectangle
`S = {w : 0 ≤ Re w ≤ U, -I ≤ Im w ≤ 0, -Im w < κ (1 + Re w)}` with
`U = max (2N / m) (2 + (2a + b) / N)`, `I = max (b U / m) (min (4b) (2b + a) / N)` and
`m = N - a`. The identity `κ (1 + Re h s) + Im h s = (3b + Im s) / a` reduces the wedge
condition for `h s` to `Im s > -3b`; the other conditions are linear or low-degree polynomial
inequalities in `a` and `b`. For `b < 0` compose `σ` with complex conjugation.
-/

namespace D5.S3.Quantum.AURICOmega.Subdivision.MirrorConeCriterion

open IntermediateField Complex
open D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
open D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc

/-- The central step `c s = 2 / (s + 1)` maps a point of the closed right half-plane in the
open wedge `|Im s| < κ * (1 + Re s)` (apex `-1`) into the closed disc of radius `1` about `1`
and into the open cone `|Im w| < κ * Re w` (apex `0`). -/
private theorem central_mem_cone {κ : ℝ} {s : ℂ} (hre : 0 ≤ s.re)
    (him : |s.im| < κ * (1 + s.re)) :
    ‖2 / (s + 1) - 1‖ ≤ 1 ∧ |(2 / (s + 1)).im| < κ * (2 / (s + 1)).re := by
  have hs1 : s + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this; linarith
  have hN : 0 < Complex.normSq (s + 1) := Complex.normSq_pos.2 hs1
  constructor
  · have e : 2 / (s + 1) - 1 = (1 - s) / (s + 1) := by
      field_simp; ring
    rw [e, norm_div, div_le_one (norm_pos_iff.mpr hs1)]
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    simp
    nlinarith
  · have hre' : (2 / (s + 1)).re = 2 * (1 + s.re) / Complex.normSq (s + 1) := by
      rw [Complex.div_re]; simp; ring
    have him' : (2 / (s + 1)).im = -(2 * s.im) / Complex.normSq (s + 1) := by
      rw [Complex.div_im]; simp; ring
    rw [hre', him', abs_div, abs_of_pos hN, abs_neg, abs_mul, abs_two, mul_div_assoc',
      div_lt_div_iff_of_pos_right hN]
    linarith

/-- Cone criterion. Let `y = σ lam` and `κ > 0` with `κ * Re y ≤ |Im y|`. If a set `S` contains
the image under `s ↦ y⁻¹ * s + 2` of the closed disc of radius `1` about `1` cut by the open
cone `|Im s| < κ * Re s`, is mapped into itself by that map, lies in the closed right half-plane
and in the open wedge `|Im s| < κ * (1 + Re s)`, and contains no point `y * x` with `x` a
positive rational, then the rational starts whose orbit reaches `1` or `2` are exactly the
trivial ones. -/
theorem mirrorStep_hits_iff_of_cone {lam : ℝ} (σ : ℚ⟮lam⟯ →+* ℂ) {κ : ℝ} (hκ0 : 0 < κ)
    {S : Set ℂ}
    (hD : ∀ s : ℂ, ‖s - 1‖ ≤ 1 → |s.im| < κ * s.re →
      (σ (AdjoinSimple.gen ℚ lam))⁻¹ * s + 2 ∈ S)
    (hS : ∀ s ∈ S, (σ (AdjoinSimple.gen ℚ lam))⁻¹ * s + 2 ∈ S)
    (hre : ∀ s ∈ S, 0 ≤ s.re)
    (him : ∀ s ∈ S, |s.im| < κ * (1 + s.re))
    (hray : ∀ x : ℚ, 0 < x → σ (AdjoinSimple.gen ℚ lam) * (x : ℂ) ∉ S)
    (hκ : κ * (σ (AdjoinSimple.gen ℚ lam)).re ≤ |(σ (AdjoinSimple.gen ℚ lam)).im|) (q : ℚ) :
    (∃ n : ℕ, (mirrorStep lam)^[n] (q : ℝ) = 1 ∨ (mirrorStep lam)^[n] (q : ℝ) = 2) ↔
      q = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (q - 1) = q + 2 := by
  set T : Set ℂ := {s | ‖s - 1‖ ≤ 1 ∧ |s.im| < κ * s.re} with hT
  have hTre : ∀ s ∈ T, 0 < s.re := by
    intro s hs
    have := abs_nonneg s.im
    by_contra h; push Not at h
    nlinarith [hs.2]
  refine mirrorStep_hits_iff_of_ray σ (U := S ∪ T) (Or.inr ⟨by simp, by simpa using hκ0⟩)
    (Or.inr ⟨by norm_num, by simp; linarith⟩) ?_ ?_ ?_ q
  · rintro s (hs | hs)
    · exact Or.inl (hS s hs)
    · exact Or.inl (hD s hs.1 hs.2)
  · rintro s (hs | hs)
    · exact Or.inr (central_mem_cone (hre s hs) (him s hs))
    · have h0 := hTre s hs
      exact Or.inr (central_mem_cone h0.le (by nlinarith [hs.2]))
  · intro x hx hmem
    rcases hmem with hm | hm
    · exact hray x hx hm
    · have hx' : (0 : ℝ) < x := by exact_mod_cast hx
      have ecast : ((x : ℚ) : ℂ) = ((x : ℝ) : ℂ) := by push_cast; rfl
      have e1 : (σ (AdjoinSimple.gen ℚ lam) * ((x : ℚ) : ℂ)).re
          = (σ (AdjoinSimple.gen ℚ lam)).re * x := by
        rw [ecast, Complex.mul_re]; simp
      have e2 : (σ (AdjoinSimple.gen ℚ lam) * ((x : ℚ) : ℂ)).im
          = (σ (AdjoinSimple.gen ℚ lam)).im * x := by
        rw [ecast, Complex.mul_im]; simp
      have h2 := hm.2
      rw [e1, e2, abs_mul, abs_of_pos hx'] at h2
      nlinarith

/-! ### Real inequalities -/

/-- `|y|² - Re y ≥ 3/2` bounds `Im y` by `|y|² - Re y`. -/
private theorem im_le_of_three_halves {a b : ℝ} (hm : 3 / 2 ≤ a ^ 2 + b ^ 2 - a) :
    b ≤ a ^ 2 + b ^ 2 - a := by
  rcases le_or_gt b (3/2) with h | h
  · linarith
  · nlinarith [sq_nonneg (a - 1/2)]

/-- A polynomial inequality in `a ≥ 0` and `p = |y|² - Re y - 3/2 ≥ 0`, used for the bound
`b * I ≤ 2N` of the rectangle. -/
private theorem quartic_nonneg {a p : ℝ} (ha : 0 ≤ a) (hp : 0 ≤ p)
    (ht : 0 ≤ p + 3 / 2 + a - a ^ 2) :
    0 ≤ -2*a^4/5 + 24*a^3/5 + 24*a^2*p/5 + 137*a^2/40 + 4*a*p^2 + 26*a*p/5 - 73*a/40 + 2*p^3
      + 33*p^2/5 + 227*p/40 + 33/80 := by
  nlinarith [mul_nonneg (sq_nonneg a) ht, pow_nonneg ha 3, mul_nonneg (sq_nonneg a) hp,
    mul_nonneg ha (sq_nonneg p), mul_nonneg ha hp, pow_nonneg hp 3, sq_nonneg p,
    sq_nonneg (a - 73/274)]

/-- `b² (2N + 2a + b) ≤ 2N² m` for `a > 0` and `m = N - a ≥ 3/2`. -/
private theorem im_sq_mul_le {a b : ℝ} (ha : 0 < a) (hm : 3 / 2 ≤ a ^ 2 + b ^ 2 - a) :
    b ^ 2 * (2 * (a ^ 2 + b ^ 2) + 2 * a + b) ≤ 2 * (a ^ 2 + b ^ 2) ^ 2 * (a ^ 2 + b ^ 2 - a) := by
  have hb' : b ≤ 2 / 5 * b ^ 2 + 5 / 8 := by nlinarith [sq_nonneg (b - 5/4)]
  have h3 : b ^ 3 ≤ b ^ 2 * (2 / 5 * b ^ 2 + 5 / 8) := by
    have := mul_le_mul_of_nonneg_left hb' (sq_nonneg b)
    nlinarith
  have hD := quartic_nonneg (p := a ^ 2 + b ^ 2 - a - 3 / 2) ha.le (by linarith) (by nlinarith)
  nlinarith [hD, h3]

/-- The numerical facts about the rectangle constants `U` and `I`. -/
private theorem rectangle_bounds {a b N m U I : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hN : N = a ^ 2 + b ^ 2) (hmd : m = N - a) (hm : 3 / 2 ≤ m)
    (hU : U = max (2 * N / m) (2 + (2 * a + b) / N))
    (hI : I = max (b * U / m) (min (4 * b) (2 * b + a) / N)) :
    3 / 2 ≤ N ∧ 2 * N ≤ U * m ∧ 2 * N + 2 * a + b ≤ U * N ∧ b * U ≤ I * m ∧
      min (4 * b) (2 * b + a) ≤ I * N ∧ I < 3 * b ∧ b * I ≤ 2 * N := by
  have hN32 : 3 / 2 ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  have hm0 : 0 < m := by linarith
  have hbm : b ≤ m := by rw [hmd, hN]; exact im_le_of_three_halves (by rw [← hN, ← hmd]; exact hm)
  have hhard := im_sq_mul_le ha (by rw [← hN, ← hmd]; exact hm)
  rw [← hN, ← hmd] at hhard
  have e2 : 2 + (2 * a + b) / N = (2 * N + 2 * a + b) / N := by field_simp; ring
  have hU1 : 2 * N ≤ U * m := by
    rw [← div_le_iff₀ hm0, hU]; exact le_max_left _ _
  have hU2 : 2 * N + 2 * a + b ≤ U * N := by
    rw [← div_le_iff₀ hN0, hU, ← e2]; exact le_max_right _ _
  have hU3 : U < 3 * m := by
    rw [hU, e2]
    apply max_lt
    · rw [div_lt_iff₀ hm0]
      have h1 : a ^ 2 - a ≤ m := by nlinarith
      by_contra h
      have h2 : 5 / 4 * m ≤ a := by nlinarith
      have h3 : 5 / 4 * m * (5 / 4 * m - 1) ≤ a * (a - 1) :=
        mul_le_mul h2 (by linarith) (by nlinarith) (by linarith)
      nlinarith
    · rw [div_lt_iff₀ hN0]
      nlinarith [sq_nonneg (a - 1), sq_nonneg (b - 1/2)]
  have hI1 : b * U ≤ I * m := by
    rw [← div_le_iff₀ hm0, hI]; exact le_max_left _ _
  have hI2 : min (4 * b) (2 * b + a) ≤ I * N := by
    rw [← div_le_iff₀ hN0, hI]; exact le_max_right _ _
  have hI3 : I < 3 * b := by
    rw [hI]
    apply max_lt
    · rw [div_lt_iff₀ hm0]; nlinarith
    · rw [div_lt_iff₀ hN0]
      have := min_le_left (4 * b) (2 * b + a)
      nlinarith
  have hI4 : b * I ≤ 2 * N := by
    rw [mul_comm, ← le_div_iff₀ hb, hI]
    apply max_le
    · have hb2 : 0 < b ^ 2 := by positivity
      have hUb : U ≤ 2 * N * m / b ^ 2 := by
        rw [hU]
        apply max_le
        · rw [div_le_div_iff₀ hm0 hb2]
          nlinarith [mul_le_mul hbm hbm hb.le hm0.le]
        · rw [e2, div_le_div_iff₀ hN0 hb2]
          nlinarith
      rw [le_div_iff₀ hb2] at hUb
      rw [div_le_div_iff₀ hm0 hb]
      nlinarith
    · rw [div_le_div_iff₀ hN0 hb]
      have := min_le_right (4 * b) (2 * b + a)
      nlinarith [sq_nonneg (a - b), mul_le_mul_of_nonneg_left this hb.le]
  exact ⟨hN32, hU1, hU2, hI1, hI2, hI3, hI4⟩

/-! ### The region -/

/-- Real and imaginary parts of `y⁻¹ * s + 2` with `y = a + b i` and `N = a² + b²`. -/
private theorem corner_re_im {y s : ℂ} {a b N : ℝ} (ha : y.re = a) (hb : y.im = b)
    (hN : N = a ^ 2 + b ^ 2) (hN0 : 0 < N) :
    (y⁻¹ * s + 2).re = (2 * N + a * s.re + b * s.im) / N ∧
      (y⁻¹ * s + 2).im = (a * s.im - b * s.re) / N := by
  have hns : Complex.normSq y = N := by rw [Complex.normSq_apply, ha, hb, hN]; ring
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.inv_re,
    Complex.inv_im, hns, ha, hb]
  constructor
  · simp; field_simp; ring
  · simp; field_simp; ring

/-- Membership in the rectangle of the point with real part `(2N + a u + b v) / N` and imaginary
part `(a v - b u) / N`, which is `y⁻¹ * (u + v i) + 2`; the last condition rests on the identity
`κ (1 + Re h s) + Im h s = (3b + v) / a`. -/
private theorem mem_rectangle {a b N U I u v : ℝ} (ha : 0 < a) (hN : N = a ^ 2 + b ^ 2)
    (hN0 : 0 < N)
    (h1 : -(2 * N) ≤ a * u + b * v) (h2 : a * u + b * v ≤ U * N - 2 * N)
    (h3 : b * u - a * v ≤ I * N) (h4 : a * v ≤ b * u) (h5 : 0 < 3 * b + v) :
    0 ≤ (2 * N + a * u + b * v) / N ∧ (2 * N + a * u + b * v) / N ≤ U ∧
      -I ≤ (a * v - b * u) / N ∧ (a * v - b * u) / N ≤ 0 ∧
      -((a * v - b * u) / N) < b / a * (1 + (2 * N + a * u + b * v) / N) := by
  refine ⟨div_nonneg (by linarith) hN0.le, ?_, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ hN0]; linarith
  · rw [le_div_iff₀ hN0]; linarith
  · rw [div_le_iff₀ hN0]; linarith
  · have e : b / a * (1 + (2 * N + a * u + b * v) / N) + (a * v - b * u) / N
        = (3 * b + v) / a := by
      subst hN; field_simp; ring
    have := div_pos h5 ha
    linarith

/-- The conditions of `mem_rectangle` for the points of the cut disc. -/
private theorem rectangle_conds_of_disc {a b N m U I u v : ℝ} (hre : 0 < a) (him : 0 < b)
    (hN : N = a ^ 2 + b ^ 2) (hmd : m = N - a) (hm : 3 / 2 ≤ m) (hbm : b ≤ m)
    (hU2 : 2 * N + 2 * a + b ≤ U * N) (hI2 : min (4 * b) (2 * b + a) ≤ I * N)
    (hs2 : (u - 1) ^ 2 + v ^ 2 ≤ 1) (hc : a * |v| < b * u) :
    -(2 * N) ≤ a * u + b * v ∧ a * u + b * v ≤ U * N - 2 * N ∧
      b * u - a * v ≤ I * N ∧ a * v ≤ b * u ∧ 0 < 3 * b + v := by
  have hv1 := neg_abs_le v
  have hv2 := le_abs_self v
  have hv3 := sq_abs v
  have ht0 := abs_nonneg v
  have ht1 : |v| ≤ 1 := by nlinarith
  have hu0 : 0 < u := by
    by_contra h; push Not at h; nlinarith [mul_nonneg hre.le ht0]
  have hu2 : u ≤ 2 := by nlinarith
  have hbv1 : -b ≤ b * v := by
    nlinarith [mul_le_mul_of_nonneg_left hv1 him.le, mul_le_mul_of_nonneg_left ht1 him.le]
  have hbv2 : b * v ≤ b := by
    nlinarith [mul_le_mul_of_nonneg_left hv2 him.le, mul_le_mul_of_nonneg_left ht1 him.le]
  have hau2 : a * u ≤ 2 * a := by nlinarith [mul_le_mul_of_nonneg_left hu2 hre.le]
  have hau0 : 0 < a * u := mul_pos hre hu0
  have hav1 : -(a * |v|) ≤ a * v := by nlinarith [mul_le_mul_of_nonneg_left hv1 hre.le]
  have hav2 : a * v ≤ a * |v| := mul_le_mul_of_nonneg_left hv2 hre.le
  have hat1 : a * |v| ≤ a := by nlinarith [mul_le_mul_of_nonneg_left ht1 hre.le]
  have hbu2 : b * u ≤ 2 * b := by nlinarith [mul_le_mul_of_nonneg_left hu2 him.le]
  refine ⟨by linarith, by linarith, le_trans (le_min (by linarith) (by linarith)) hI2,
    by linarith, ?_⟩
  rcases le_or_gt (2 / 3) a with ha23 | ha23
  · have : 2 / 3 * b ≤ a * b := by nlinarith
    nlinarith
  · have hb2 : 3 / 2 < b ^ 2 := by nlinarith
    nlinarith

/-- The conditions of `mem_rectangle` for the points of the rectangle. -/
private theorem rectangle_conds_of_rectangle {a b N m U I u v : ℝ} (hre : 0 < a) (him : 0 < b)
    (hU1 : 2 * N ≤ U * m) (hI1 : b * U ≤ I * m) (hI3 : I < 3 * b) (hI4 : b * I ≤ 2 * N)
    (hmd : m = N - a) (r0 : 0 ≤ u) (rU : u ≤ U) (iI : -I ≤ v) (i0 : v ≤ 0) :
    -(2 * N) ≤ a * u + b * v ∧ a * u + b * v ≤ U * N - 2 * N ∧
      b * u - a * v ≤ I * N ∧ a * v ≤ b * u ∧ 0 < 3 * b + v := by
  have e1 := mul_le_mul_of_nonneg_left iI him.le
  have e2 := mul_nonneg hre.le r0
  have e3 := mul_le_mul_of_nonneg_left rU hre.le
  have e4 : b * v ≤ 0 := mul_nonpos_iff.2 (Or.inl ⟨him.le, i0⟩)
  have e5 := mul_le_mul_of_nonneg_left rU him.le
  have e6 := mul_le_mul_of_nonneg_left iI hre.le
  have e7 := mul_nonneg him.le r0
  have e8 : a * v ≤ 0 := mul_nonpos_iff.2 (Or.inl ⟨hre.le, i0⟩)
  subst hmd
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- The right half-plane criterion for a conjugate in the upper half-plane. -/
private theorem hits_iff_of_right_of_im_pos {lam : ℝ} (σ : ℚ⟮lam⟯ →+* ℂ)
    (hre : 0 < (σ (AdjoinSimple.gen ℚ lam)).re) (him : 0 < (σ (AdjoinSimple.gen ℚ lam)).im)
    (hm : 3 / 2 ≤ ‖σ (AdjoinSimple.gen ℚ lam)‖ ^ 2 - (σ (AdjoinSimple.gen ℚ lam)).re) (q : ℚ) :
    (∃ n : ℕ, (mirrorStep lam)^[n] (q : ℝ) = 1 ∨ (mirrorStep lam)^[n] (q : ℝ) = 2) ↔
      q = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (q - 1) = q + 2 := by
  obtain ⟨a, ha_def⟩ : ∃ a, (σ (AdjoinSimple.gen ℚ lam)).re = a := ⟨_, rfl⟩
  obtain ⟨b, hb_def⟩ : ∃ b, (σ (AdjoinSimple.gen ℚ lam)).im = b := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = a ^ 2 + b ^ 2 := ⟨_, rfl⟩
  obtain ⟨m, hmd⟩ : ∃ m, m = N - a := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = max (2 * N / m) (2 + (2 * a + b) / N) := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I, I = max (b * U / m) (min (4 * b) (2 * b + a) / N) := ⟨_, rfl⟩
  rw [ha_def] at hre hm
  rw [hb_def] at him
  rw [Complex.sq_norm, Complex.normSq_apply, ha_def, hb_def, ← sq, ← sq, ← hN, ← hmd] at hm
  obtain ⟨hN32, hU1, hU2, hI1, hI2, hI3, hI4⟩ := rectangle_bounds hre him hN hmd hm hU hI
  have hN0 : 0 < N := by linarith
  have hbm : b ≤ m := by rw [hmd, hN]; exact im_le_of_three_halves (by rw [← hN, ← hmd]; exact hm)
  have hw := fun s : ℂ => corner_re_im (s := s) ha_def hb_def hN hN0
  set S : Set ℂ := {w : ℂ | 0 ≤ w.re ∧ w.re ≤ U ∧ -I ≤ w.im ∧ w.im ≤ 0 ∧
    -w.im < b / a * (1 + w.re)} with hS_def
  have hmem : ∀ s : ℂ, -(2 * N) ≤ a * s.re + b * s.im → a * s.re + b * s.im ≤ U * N - 2 * N →
      b * s.re - a * s.im ≤ I * N → a * s.im ≤ b * s.re → 0 < 3 * b + s.im →
      (σ (AdjoinSimple.gen ℚ lam))⁻¹ * s + 2 ∈ S := by
    intro s h1 h2 h3 h4 h5
    rw [hS_def, Set.mem_ofPred_eq, (hw s).1, (hw s).2]
    exact mem_rectangle hre hN hN0 h1 h2 h3 h4 h5
  refine mirrorStep_hits_iff_of_cone σ (κ := b / a) (S := S) (div_pos him hre) ?_ ?_ ?_ ?_ ?_ ?_ q
  · -- the disc
    intro s hs hcone
    have hs2 : (s.re - 1) ^ 2 + s.im ^ 2 ≤ 1 := by
      have h := pow_le_pow_left₀ (norm_nonneg _) hs 2
      rw [Complex.sq_norm, Complex.normSq_apply] at h
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero] at h
      nlinarith
    have hc : a * |s.im| < b * s.re := by
      have := mul_lt_mul_of_pos_left hcone hre
      rwa [show a * (b / a * s.re) = b * s.re by field_simp] at this
    obtain ⟨h1, h2, h3, h4, h5⟩ := rectangle_conds_of_disc hre him hN hmd hm hbm hU2 hI2 hs2 hc
    exact hmem s h1 h2 h3 h4 h5
  · intro s hs
    obtain ⟨r0, rU, iI, i0, _⟩ := hs
    obtain ⟨h1, h2, h3, h4, h5⟩ :=
      rectangle_conds_of_rectangle hre him hU1 hI1 hI3 hI4 hmd r0 rU iI i0
    exact hmem s h1 h2 h3 h4 h5
  · intro s hs; exact hs.1
  · intro s hs
    rw [abs_of_nonpos hs.2.2.2.1]; exact hs.2.2.2.2
  · intro x hx hmem'
    have hx' : (0 : ℝ) < x := by exact_mod_cast hx
    have ecast : ((x : ℚ) : ℂ) = ((x : ℝ) : ℂ) := by push_cast; rfl
    have e2 : (σ (AdjoinSimple.gen ℚ lam) * ((x : ℚ) : ℂ)).im = b * x := by
      rw [ecast, Complex.mul_im]; simp [hb_def]
    have := hmem'.2.2.2.1
    rw [e2] at this
    nlinarith
  · rw [ha_def, hb_def, div_mul_cancel₀ _ hre.ne', abs_of_pos him]

/-- Right half-plane criterion. If `ℚ⟮lam⟯` has an embedding `σ` into `ℂ` whose image `y` of `lam`
is not real, has `Re y > 0` and satisfies `3/2 ≤ |y|² - Re y`, then the rational starts whose
orbit reaches `1` or `2` are exactly the trivial ones. -/
theorem mirrorStep_hits_iff_of_right {lam : ℝ} (σ : ℚ⟮lam⟯ →+* ℂ)
    (hre : 0 < (σ (AdjoinSimple.gen ℚ lam)).re) (him : (σ (AdjoinSimple.gen ℚ lam)).im ≠ 0)
    (hm : 3 / 2 ≤ ‖σ (AdjoinSimple.gen ℚ lam)‖ ^ 2 - (σ (AdjoinSimple.gen ℚ lam)).re) (q : ℚ) :
    (∃ n : ℕ, (mirrorStep lam)^[n] (q : ℝ) = 1 ∨ (mirrorStep lam)^[n] (q : ℝ) = 2) ↔
      q = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (q - 1) = q + 2 := by
  rcases him.lt_or_gt with hneg | hpos
  · have e : ((starRingEnd ℂ).comp σ) (AdjoinSimple.gen ℚ lam)
        = (starRingEnd ℂ) (σ (AdjoinSimple.gen ℚ lam)) := rfl
    refine hits_iff_of_right_of_im_pos ((starRingEnd ℂ).comp σ) ?_ ?_ ?_ q
    · rw [e, Complex.conj_re]; exact hre
    · rw [e, Complex.conj_im]; linarith
    · rw [e, Complex.conj_re, Complex.norm_conj]; exact hm
  · exact hits_iff_of_right_of_im_pos σ hre hpos hm q

end D5.S3.Quantum.AURICOmega.Subdivision.MirrorConeCriterion
