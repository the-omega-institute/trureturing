/- GID: D5/S3/Quantum/AURICOmega/Subdivision/MirrorLargeConjugate
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/Subdivision/MirrorLargeConjugate
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The union V of the closed discs of radius 5/12 about 11/12 and of radius 1 about 2 contains 1 and 2 and is mapped into itself by s -> tau * s + 2 for norm of tau at most 1/3 and by s -> 2 / (s + 1); along a mirror-line orbit that reaches 1 or 2 the absolute imaginary part of the conjugate image does not decrease, so a real multiplier lam with a non-real conjugate mu of norm at least 3 and at least 2 * lam gives the complete classification of the rational starts that reach 1 or 2, on the line and on the face. -/

import D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
The mirror-line reading `mirrorStep lam` of `MirrorLineAddress` sends `t > 2` to `lam * (t - 2)`
(corner step) and `t ≤ 2` to `2 / t - 1` (central step). By the mechanism of
`MirrorConjugateDisc`, a set `U ⊆ ℂ` containing `1` and `2` and mapped into itself by
`h s = τ * s + 2` with `τ = (σ lam)⁻¹` and by `c s = 2 / (s + 1)` contains the image under
`σ : ℚ⟮lam⟯ →+* ℂ` of every start whose orbit reaches `1` or `2`.

Here `U = V = closedBall (11/12) (5/12) ∪ closedBall 2 1`. On `V` the norm is at most `3`, so for
`‖τ‖ ≤ 1/3` the map `h` sends `V` into `closedBall 2 1`; the map `c` sends both discs into
`closedBall (11/12) (5/12)`. On `V` the real part lies in `[1/2, 3]` and the imaginary part in
`[-1, 1]`.

Let `μ = σ lam` with `‖μ‖ ≥ 3`. Along an orbit that reaches `1` or `2`, every point has its
image in `V`. A central step `z ↦ 2 / z - 1` with image of real part at least `1/2` has
`‖z‖ ≤ 4/3` and multiplies the absolute imaginary part by at least `9/8`. A corner step
`z ↦ μ * (z - 2)` has imaginary part `μ.re * z.im + μ.im * (z.re - 2)`; with
`|z.re - 2| ≤ 3/2`, `|μ.re| ≥ 3/2` and `3 * |μ.im| ≤ |z.im|` it does not decrease the absolute
imaginary part. An orbit that starts with non-real image and `3 * |μ.im| ≤ |Im|` therefore keeps
a non-real image and never reaches the real points `1` and `2`.

For a positive rational `x` the start `lam * x` has image `μ * x`. If `μ` is not real, the
image is not real; if the orbit reached `1` or `2`, then `μ * x ∈ V` forces `lam * x ≤ 3/2`
(using `2 * lam ≤ ‖μ‖`), the first step is central, its image in `V` forces `‖μ * x‖ ≤ 4/3`,
the next point exceeds `2`, and the second step is a corner step landing at image
`2 / x - 3 * μ`, of imaginary part `-3 * μ.im`. Membership in `V` gives `3 * |μ.im| ≤ 1`, hence
`|μ.re| ≥ 3/2`, and the previous paragraph excludes the hit. With the criterion of
`MirrorConjugateDisc` this gives the complete classification of the rational starts, and with
the face reduction of `MirrorLineAddress` the statement on the face.
-/

namespace D5.S3.Quantum.AURICOmega.Subdivision.MirrorLargeConjugate

open IntermediateField Metric
open D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
open D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc

/-- The invariant set: two closed discs on the real axis. -/
local notation "𝒱" => (closedBall (11/12 : ℂ) (5/12) ∪ closedBall (2 : ℂ) 1)

/-! ### The invariant set -/

private theorem one_mem_V : (1 : ℂ) ∈ 𝒱 := by
  left
  rw [mem_closedBall, dist_eq_norm]
  have : (1 : ℂ) - 11/12 = ((1/12 : ℝ) : ℂ) := by push_cast; ring
  rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  norm_num

private theorem two_mem_V : (2 : ℂ) ∈ 𝒱 := by
  right
  rw [mem_closedBall, dist_self]
  norm_num

/-- Coordinate form of membership in a closed ball with real centre. -/
private theorem mem_closedBall_real_iff (s : ℂ) (a r : ℝ) (hr : 0 ≤ r) :
    s ∈ closedBall (a : ℂ) r ↔ (s.re - a) ^ 2 + s.im ^ 2 ≤ r ^ 2 := by
  rw [mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) hr, Complex.sq_norm,
    Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
  constructor <;> intro h <;> nlinarith

private theorem mem_V_iff (s : ℂ) :
    s ∈ 𝒱 ↔
      (s.re - 11/12) ^ 2 + s.im ^ 2 ≤ (5/12) ^ 2 ∨ (s.re - 2) ^ 2 + s.im ^ 2 ≤ 1 := by
  have e1 : (11/12 : ℂ) = ((11/12 : ℝ) : ℂ) := by push_cast; ring
  have e2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by push_cast; ring
  rw [Set.mem_union, e1, e2, mem_closedBall_real_iff s _ _ (by norm_num),
    mem_closedBall_real_iff s _ _ (by norm_num)]
  norm_num

private theorem V_bounds {s : ℂ} (hs : s ∈ 𝒱) :
    1/2 ≤ s.re ∧ s.re ≤ 3 ∧ |s.im| ≤ 1 ∧ ‖s‖ ≤ 3 := by
  rw [mem_V_iff] at hs
  have hn : ‖s‖ ^ 2 = s.re ^ 2 + s.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have key : 1/2 ≤ s.re ∧ s.re ≤ 3 ∧ s.im ^ 2 ≤ 1 ∧ s.re ^ 2 + s.im ^ 2 ≤ 9 := by
    rcases hs with h | h
    · refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg s.im, sq_nonneg (s.re - 11/12)]
    · refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg s.im, sq_nonneg (s.re - 2)]
  obtain ⟨h1, h2, h3, h4⟩ := key
  refine ⟨h1, h2, ?_, ?_⟩
  · have : |s.im| ^ 2 ≤ 1 ^ 2 := by rw [sq_abs]; linarith
    exact (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp this
  · have : ‖s‖ ^ 2 ≤ 3 ^ 2 := by rw [hn]; linarith
    exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp this

private theorem h_maps_V {τ s : ℂ} (hτ : ‖τ‖ ≤ 1/3) (hs : s ∈ 𝒱) : τ * s + 2 ∈ 𝒱 := by
  have hb := (V_bounds hs).2.2.2
  right
  rw [mem_closedBall, dist_eq_norm, add_sub_cancel_right, norm_mul]
  calc ‖τ‖ * ‖s‖ ≤ (1/3) * 3 :=
        mul_le_mul hτ hb (norm_nonneg _) (by norm_num)
    _ = 1 := by norm_num

private theorem c_maps_V {s : ℂ} (hs : s ∈ 𝒱) : 2 / (s + 1) ∈ 𝒱 := by
  have hb := V_bounds hs
  rw [mem_V_iff] at hs
  left
  set w := s + 1 with hw
  have hwre : w.re = s.re + 1 := by simp [hw]
  have hwim : w.im = s.im := by simp [hw]
  have hw0 : w ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith [hb.1]
  have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have heq : 2 / w - 11/12 = (2 - 11/12 * w) / w := by field_simp
  -- the preimage of the target disc is the disc `‖w - 11/4‖ ≤ 5/4`
  have hineq : w.re ^ 2 + w.im ^ 2 - (11/2) * w.re + 6 ≤ 0 := by
    rw [hwre, hwim]
    rcases hs with h | h
    · nlinarith [sq_nonneg s.im, sq_nonneg (s.re - 11/12)]
    · nlinarith [sq_nonneg s.im, sq_nonneg (s.re - 2)]
  rw [mem_closedBall, dist_eq_norm, heq, norm_div, div_le_iff₀ hpos,
    ← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  have r1 : (2 - 11/12 * w).re = 2 - 11/12 * w.re := by simp
  have r2 : (2 - 11/12 * w).im = -(11/12 * w.im) := by simp
  rw [r1, r2]
  nlinarith

/-- **L1, invariant set.** For `‖τ‖ ≤ 1/3`, the union `V` of the closed discs of radius `5/12`
about `11/12` and of radius `1` about `2` contains `1` and `2`, is mapped into itself by
`s ↦ τ * s + 2` and by `s ↦ 2 / (s + 1)`, and on `V` the real part lies in `[1/2, 3]`, the
imaginary part in `[-1, 1]` and the norm is at most `3`. -/
theorem largeConj_invariant {τ : ℂ} (hτ : ‖τ‖ ≤ 1/3) :
    (1 : ℂ) ∈ closedBall (11/12 : ℂ) (5/12) ∪ closedBall (2 : ℂ) 1 ∧
      (2 : ℂ) ∈ closedBall (11/12 : ℂ) (5/12) ∪ closedBall (2 : ℂ) 1 ∧
      (∀ s ∈ closedBall (11/12 : ℂ) (5/12) ∪ closedBall (2 : ℂ) 1,
        τ * s + 2 ∈ closedBall (11/12 : ℂ) (5/12) ∪ closedBall (2 : ℂ) 1) ∧
      (∀ s ∈ closedBall (11/12 : ℂ) (5/12) ∪ closedBall (2 : ℂ) 1,
        2 / (s + 1) ∈ closedBall (11/12 : ℂ) (5/12) ∪ closedBall (2 : ℂ) 1) ∧
      ∀ s ∈ closedBall (11/12 : ℂ) (5/12) ∪ closedBall (2 : ℂ) 1,
        1/2 ≤ s.re ∧ s.re ≤ 3 ∧ |s.im| ≤ 1 ∧ ‖s‖ ≤ 3 :=
  ⟨one_mem_V, two_mem_V, fun _ hs => h_maps_V hτ hs, fun _ hs => c_maps_V hs,
    fun _ hs => V_bounds hs⟩

/-! ### Estimates for one step -/

/-- A central step whose image has real part at least `1/2` starts from a point of norm at most
`4/3` and multiplies the absolute imaginary part by at least `9/8`. -/
private theorem central_est {z : ℂ} (hre : 1/2 ≤ (2 / z - 1).re) :
    ‖z‖ ≤ 4/3 ∧ (9/8) * |z.im| ≤ |(2 / z - 1).im| := by
  have hz : z ≠ 0 := by
    rintro rfl; norm_num at hre
  have hN : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz
  have e : 2 / z = 2 * z⁻¹ := div_eq_mul_inv _ _
  have hr : (2 / z - 1).re = 2 * (z.re / Complex.normSq z) - 1 := by
    rw [e]; simp [Complex.inv_re]
  have hi : (2 / z - 1).im = 2 * (-z.im / Complex.normSq z) := by
    rw [e]; simp [Complex.inv_im]
  rw [hr] at hre
  have h1 : 3 * Complex.normSq z ≤ 4 * z.re := by
    have : 3/4 ≤ z.re / Complex.normSq z := by linarith
    rw [le_div_iff₀ hN] at this; linarith
  have hn : ‖z‖ ^ 2 = Complex.normSq z := Complex.sq_norm z
  have hre_le : z.re ≤ ‖z‖ := Complex.re_le_norm z
  have hnorm : ‖z‖ ≤ 4/3 := by nlinarith [norm_nonneg z]
  have hN2 : Complex.normSq z ≤ 16/9 := by nlinarith [norm_nonneg z]
  refine ⟨hnorm, ?_⟩
  rw [hi, abs_mul, abs_div, abs_neg, abs_of_pos hN, abs_two]
  rw [mul_div_assoc', le_div_iff₀ hN]
  nlinarith [abs_nonneg z.im]

/-- A corner step does not decrease the absolute imaginary part when `|z.re - 2| ≤ 3/2`,
`|μ.re| ≥ 3/2` and `3 * |μ.im| ≤ |z.im|`. -/
private theorem corner_est {μ z : ℂ} (hre : |z.re - 2| ≤ 3/2) (hμ : 3/2 ≤ |μ.re|)
    (him : 3 * |μ.im| ≤ |z.im|) : |z.im| ≤ |(μ * (z - 2)).im| := by
  have e : (μ * (z - 2)).im = μ.re * z.im + μ.im * (z.re - 2) := by
    simp only [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.re_ofNat,
      Complex.im_ofNat, sub_zero]
  rw [e]
  have h1 : |μ.im * (z.re - 2)| ≤ |z.im| / 2 := by
    rw [abs_mul]
    nlinarith [abs_nonneg μ.im, abs_nonneg (z.re - 2)]
  have h2 : |μ.re * z.im| ≥ (3/2) * |z.im| := by
    rw [abs_mul]; nlinarith [abs_nonneg z.im]
  have h3 : |μ.re * z.im| ≤ |μ.re * z.im + μ.im * (z.re - 2)| + |μ.im * (z.re - 2)| := by
    calc |μ.re * z.im| ≤ |μ.re * z.im + μ.im * (z.re - 2)| + |-(μ.im * (z.re - 2))| := by
          have := abs_add_le (μ.re * z.im + μ.im * (z.re - 2)) (-(μ.im * (z.re - 2)))
          simpa using this
      _ = _ := by rw [abs_neg]
  linarith

private theorem re_large_of_norm {μ : ℂ} (h3 : 3 ≤ ‖μ‖) (him : |μ.im| ≤ 1/3) :
    3/2 ≤ |μ.re| := by
  have hn : ‖μ‖ ^ 2 = μ.re ^ 2 + μ.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hi : μ.im ^ 2 ≤ 1/9 := by
    rw [← sq_abs]; nlinarith [abs_nonneg μ.im]
  have : (3/2) ^ 2 ≤ |μ.re| ^ 2 := by
    rw [sq_abs]; nlinarith [norm_nonneg μ]
  exact (sq_le_sq₀ (by norm_num) (abs_nonneg _)).mp this

/-- After a central step from `μ * x` and a corner step, the image is `2 / x - 3 * μ`. -/
private theorem second_point_im {μ : ℂ} {x : ℝ} (hx : x ≠ 0) (hμ : μ ≠ 0) :
    (μ * ((2 / (μ * (x : ℂ)) - 1) - 2)).im = -3 * μ.im := by
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx
  have e : μ * ((2 / (μ * (x : ℂ)) - 1) - 2) = ((2 / x : ℝ) : ℂ) - 3 * μ := by
    push_cast
    field_simp
    ring
  rw [e, Complex.sub_im, Complex.ofReal_im]
  simp

/-! ### Orbits in `ℚ⟮lam⟯` -/

/-- A rational number of `ℚ⟮lam⟯`, read in `ℝ`. -/
private theorem coe_ratCast_adjoin (lam : ℝ) (q : ℚ) : (((q : ℚ⟮lam⟯)) : ℝ) = q := by
  change algebraMap ℚ⟮lam⟯ ℝ (q : ℚ⟮lam⟯) = q
  rw [map_ratCast]

private theorem coe_two_adjoin (lam : ℝ) : ((2 : ℚ⟮lam⟯) : ℝ) = 2 := by
  change algebraMap ℚ⟮lam⟯ ℝ 2 = 2; rw [map_ofNat]

/-- A start of `ℚ⟮lam⟯` with non-real image is neither `1` nor `2`. -/
private theorem not_hit_zero {lam : ℝ} (σ : ℚ⟮lam⟯ →+* ℂ) {t : ℚ⟮lam⟯}
    (him : (σ t).im ≠ 0) : ¬ ((t : ℝ) = 1 ∨ (t : ℝ) = 2) := by
  rintro (h | h)
  · have : t = 1 := Subtype.ext h
    rw [this, map_one, Complex.one_im] at him
    exact him rfl
  · have : t = 2 := Subtype.ext (by rw [h, coe_two_adjoin])
    rw [this, map_ofNat] at him
    exact him (by simp)

/-- For `‖σ lam‖ ≥ 3`, every start whose orbit reaches `1` or `2` has its image in `V`. -/
private theorem mem_of_hit {lam : ℝ} (σ : ℚ⟮lam⟯ →+* ℂ)
    (h3 : 3 ≤ ‖σ (AdjoinSimple.gen ℚ lam)‖) (n : ℕ) (t : ℚ⟮lam⟯)
    (hit : (mirrorStep lam)^[n] (t : ℝ) = 1 ∨ (mirrorStep lam)^[n] (t : ℝ) = 2) :
    σ t ∈ 𝒱 := by
  have hτ : ‖(σ (AdjoinSimple.gen ℚ lam))⁻¹‖ ≤ 1/3 := by
    rw [norm_inv]
    exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; exact h3)
  by_contra hU
  have := mirrorStep_iterate_ne_of_not_mem σ one_mem_V two_mem_V
    (fun s hs => h_maps_V hτ hs) (fun s hs => c_maps_V hs) hU n
  rcases hit with h | h
  · exact this.1 h
  · exact this.2 h

/-- The two step cases, written in `ℚ⟮lam⟯`. -/
private theorem step_corner {lam : ℝ} {t : ℚ⟮lam⟯} (h2t : (2 : ℝ) < t) :
    mirrorStep lam (t : ℝ) = ((AdjoinSimple.gen ℚ lam * (t - 2) : ℚ⟮lam⟯) : ℝ) := by
  have hgc : ((AdjoinSimple.gen ℚ lam : ℚ⟮lam⟯) : ℝ) = lam := AdjoinSimple.coe_gen ℚ lam
  simp only [mirrorStep, h2t, ite_true]
  push_cast [hgc]; rfl

private theorem step_central {lam : ℝ} {t : ℚ⟮lam⟯} (h2t : ¬ (2 : ℝ) < t) :
    mirrorStep lam (t : ℝ) = ((2 / t - 1 : ℚ⟮lam⟯) : ℝ) := by
  simp only [mirrorStep, h2t, ite_false]
  push_cast; rfl

/-! ### The imaginary part along an orbit -/

private theorem ne_zero_of_abs_le {a b : ℝ} (ha : a ≠ 0) (h : |a| ≤ |b|) : b ≠ 0 := by
  intro hb
  rw [hb, abs_zero] at h
  exact ha (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))

/-- **L2, the imaginary part does not decrease.** Let `σ : ℚ⟮lam⟯ →+* ℂ` with `μ = σ lam`,
`‖μ‖ ≥ 3` and `|μ.re| ≥ 3/2`. A start `t ∈ ℚ⟮lam⟯` whose image is not real and satisfies
`3 * |μ.im| ≤ |(σ t).im|` never reaches `1` or `2` under `mirrorStep lam`. -/
theorem iterate_ne_of_im_le {lam : ℝ} (σ : ℚ⟮lam⟯ →+* ℂ)
    (h3 : 3 ≤ ‖σ (AdjoinSimple.gen ℚ lam)‖) (hre : 3/2 ≤ |(σ (AdjoinSimple.gen ℚ lam)).re|)
    {t : ℚ⟮lam⟯} (him0 : (σ t).im ≠ 0)
    (him : 3 * |(σ (AdjoinSimple.gen ℚ lam)).im| ≤ |(σ t).im|) (n : ℕ) :
    (mirrorStep lam)^[n] (t : ℝ) ≠ 1 ∧ (mirrorStep lam)^[n] (t : ℝ) ≠ 2 := by
  set g := AdjoinSimple.gen ℚ lam with hg
  suffices H : ∀ (n : ℕ) (t : ℚ⟮lam⟯), (σ t).im ≠ 0 → 3 * |(σ g).im| ≤ |(σ t).im| →
      ¬ ((mirrorStep lam)^[n] (t : ℝ) = 1 ∨ (mirrorStep lam)^[n] (t : ℝ) = 2) by
    exact ⟨fun h => H n t him0 him (Or.inl h), fun h => H n t him0 him (Or.inr h)⟩
  intro n
  induction n with
  | zero => intro t him0 _ hit; exact not_hit_zero σ him0 hit
  | succ n ih =>
    intro t him0 him hit
    have hV := mem_of_hit σ h3 (n + 1) t hit
    rw [Function.iterate_succ_apply] at hit
    by_cases h2t : (2 : ℝ) < t
    · rw [step_corner h2t] at hit
      have hV' := mem_of_hit σ h3 n _ hit
      have hσ : σ (g * (t - 2)) = σ g * (σ t - 2) := by
        simp only [map_mul, map_sub, map_ofNat]
      have hb := V_bounds hV
      have hre2 : |(σ t).re - 2| ≤ 3/2 := abs_le.mpr ⟨by linarith [hb.1], by linarith [hb.2.1]⟩
      have hest := corner_est hre2 hre him
      rw [← hσ] at hest
      exact ih _ (ne_zero_of_abs_le him0 hest) (him.trans hest) hit
    · rw [step_central h2t] at hit
      have hV' := mem_of_hit σ h3 n _ hit
      have hσ : σ (2 / t - 1) = 2 / σ t - 1 := by
        simp only [map_sub, map_div₀, map_ofNat, map_one]
      rw [hσ] at hV'
      have hest := (central_est (V_bounds hV').1).2
      have hle : |(σ t).im| ≤ |(σ (2 / t - 1)).im| := by
        rw [hσ]; nlinarith [abs_nonneg (σ t).im]
      exact ih _ (ne_zero_of_abs_le him0 hle) (him.trans hle) hit


/-! ### Positive rational multiples of the multiplier -/

/-- **L3, no positive rational multiple of `lam` reaches `1` or `2`.** Let
`σ : ℚ⟮lam⟯ →+* ℂ` with `μ = σ lam` not real, `‖μ‖ ≥ 3` and `2 * lam ≤ ‖μ‖`. Then for every
rational `x > 0` the orbit of `lam * x` under `mirrorStep lam` never reaches `1` or `2`. -/
theorem iterate_lam_mul_ne {lam : ℝ} (σ : ℚ⟮lam⟯ →+* ℂ)
    (him : (σ (AdjoinSimple.gen ℚ lam)).im ≠ 0) (h3 : 3 ≤ ‖σ (AdjoinSimple.gen ℚ lam)‖)
    (h2l : 2 * lam ≤ ‖σ (AdjoinSimple.gen ℚ lam)‖) :
    ∀ x : ℚ, 0 < x → ∀ n : ℕ,
      (mirrorStep lam)^[n] (lam * (x : ℝ)) ≠ 1 ∧ (mirrorStep lam)^[n] (lam * (x : ℝ)) ≠ 2 := by
  intro x hx n
  have hxr : (0 : ℝ) < x := by exact_mod_cast hx
  by_cases hl : lam ≤ 0
  · have := iterate_nonpos lam (mul_nonpos_of_nonpos_of_nonneg hl hxr.le) n
    constructor <;> intro h <;> rw [h] at this <;> norm_num at this
  replace hl : 0 < lam := lt_of_not_ge hl
  set g := AdjoinSimple.gen ℚ lam with hg
  set μ := σ g with hμ
  have hgc : ((g : ℚ⟮lam⟯) : ℝ) = lam := AdjoinSimple.coe_gen ℚ lam
  have h2x : 2 * lam * x ≤ ‖μ‖ * x := mul_le_mul_of_nonneg_right h2l hxr.le
  have hnx : ‖μ * ((x : ℝ) : ℂ)‖ = ‖μ‖ * x := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hxr]
  set t₀ : ℚ⟮lam⟯ := g * (x : ℚ⟮lam⟯) with ht₀
  have ht₀r : ((t₀ : ℚ⟮lam⟯) : ℝ) = lam * x := by
    rw [ht₀, MulMemClass.coe_mul, hgc, coe_ratCast_adjoin]
  have hσt₀ : σ t₀ = μ * ((x : ℝ) : ℂ) := by
    rw [ht₀, map_mul, map_ratCast, Complex.ofReal_ratCast]
  have hμ0 : μ ≠ 0 := by
    intro h; rw [h, norm_zero] at h3; norm_num at h3
  have him₀ : (σ t₀).im ≠ 0 := by
    rw [hσt₀, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
    exact mul_ne_zero him hxr.ne'
  rw [← ht₀r]
  suffices H : ¬ ((mirrorStep lam)^[n] (t₀ : ℝ) = 1 ∨ (mirrorStep lam)^[n] (t₀ : ℝ) = 2) from
    ⟨fun h => H (Or.inl h), fun h => H (Or.inr h)⟩
  intro hit
  cases n with
  | zero => exact not_hit_zero σ him₀ hit
  | succ m =>
  -- the image of the start lies in `V`, so the first step is central
  have hn₀ : ‖μ‖ * x ≤ 3 := by
    have := (V_bounds (mem_of_hit σ h3 _ _ hit)).2.2.2
    rwa [hσt₀, hnx] at this
  have hlt : ¬ (2 : ℝ) < t₀ := by rw [ht₀r]; nlinarith
  rw [Function.iterate_succ_apply, step_central hlt] at hit
  set t₁ : ℚ⟮lam⟯ := 2 / t₀ - 1 with ht₁
  have hσt₁ : σ t₁ = 2 / (μ * ((x : ℝ) : ℂ)) - 1 := by
    rw [ht₁, map_sub, map_div₀, map_ofNat, map_one, hσt₀]
  have hV₁ := mem_of_hit σ h3 _ _ hit
  rw [hσt₁] at hV₁
  obtain ⟨hn1, hi1⟩ := central_est (V_bounds hV₁).1
  have him₁ : (σ t₁).im ≠ 0 := by
    have hle : |(σ t₀).im| ≤ |(σ t₁).im| := by
      rw [hσt₁, hσt₀]; nlinarith [abs_nonneg (μ * ((x : ℝ) : ℂ)).im]
    exact ne_zero_of_abs_le him₀ hle
  -- the image of the next point lies in `V`, so the next point exceeds `2`
  rw [hnx] at hn1
  have hpos : 0 < lam * x := mul_pos hl hxr
  have ht₁r : ((t₁ : ℚ⟮lam⟯) : ℝ) = 2 / (lam * x) - 1 := by
    rw [ht₁, ← ht₀r]; push_cast; rfl
  have hge : (2 : ℝ) ≤ t₁ := by
    rw [ht₁r, le_sub_iff_add_le, le_div_iff₀ hpos]; nlinarith
  have hgt : (2 : ℝ) < t₁ :=
    lt_of_le_of_ne hge (fun h => not_hit_zero σ him₁ (Or.inr h.symm))
  cases m with
  | zero => exact not_hit_zero σ him₁ hit
  | succ k =>
  -- the second step is a corner step, landing at image `2 / x - 3 * μ`
  rw [Function.iterate_succ_apply, step_corner hgt] at hit
  have hi2 : (σ (g * (t₁ - 2))).im = -3 * μ.im := by
    simp only [map_mul, map_sub, map_ofNat]
    rw [hσt₁]
    exact second_point_im hxr.ne' hμ0
  have hb2 := (V_bounds (mem_of_hit σ h3 _ _ hit)).2.2.1
  rw [hi2, abs_mul] at hb2
  norm_num at hb2
  have hre := re_large_of_norm h3 (by linarith)
  have := iterate_ne_of_im_le σ h3 hre (t := g * (t₁ - 2))
    (by rw [hi2]; exact mul_ne_zero (by norm_num) him) (by rw [hi2, abs_mul]; norm_num; rfl) k
  rcases hit with h | h
  · exact this.1 h
  · exact this.2 h


/-- The hypothesis that `μ` is not real cannot be dropped: for `lam = 2 - √2`, whose conjugate
`2 + √2` is real, at least `3` and at least `2 * lam`, the rational start `28/13` reaches `2` in
five steps. -/
example : (mirrorStep (2 - √2))^[5] ((28/13 : ℚ) : ℝ) = 2 := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : (1.41 : ℝ) < √2 ∧ √2 < 1.42 := by
    constructor <;> nlinarith [Real.sqrt_nonneg 2]
  have c1 : (2 : ℝ) < ((28/13 : ℚ) : ℝ) := by norm_num
  have c2 : ¬ (2 : ℝ) < 2 / 13 * (2 - √2) := by nlinarith
  have c3 : (2 : ℝ) < 12 + 13 / 2 * √2 := by nlinarith
  have c4 : (2 : ℝ) < 7 + 3 * √2 := by nlinarith
  have c5 : (2 : ℝ) < 4 + √2 := by nlinarith
  have e1 : mirrorStep (2 - √2) ((28/13 : ℚ) : ℝ) = 2 / 13 * (2 - √2) := by
    simp only [mirrorStep, c1, ↓reduceIte]; push_cast; ring
  have e2 : mirrorStep (2 - √2) (2 / 13 * (2 - √2)) = 12 + 13 / 2 * √2 := by
    simp only [mirrorStep, c2, ↓reduceIte]
    have : (2 - √2) ≠ 0 := by nlinarith
    field_simp; nlinarith
  have e3 : mirrorStep (2 - √2) (12 + 13 / 2 * √2) = 7 + 3 * √2 := by
    simp only [mirrorStep, c3, ↓reduceIte]; nlinarith
  have e4 : mirrorStep (2 - √2) (7 + 3 * √2) = 4 + √2 := by
    simp only [mirrorStep, c4, ↓reduceIte]; nlinarith
  have e5 : mirrorStep (2 - √2) (4 + √2) = 2 := by
    simp only [mirrorStep, c5, ↓reduceIte]; nlinarith
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
  rw [e1, e2, e3, e4, e5]

/-! ### Classification -/

/-- **L4, complete classification on the mirror line.** Let `σ : ℚ⟮lam⟯ →+* ℂ` with
`μ = σ lam` not real, `‖μ‖ ≥ 3` and `2 * lam ≤ ‖μ‖`. A rational start `q` reaches `1` or `2`
under `mirrorStep lam` exactly when `q = 1` or `4 * (-2) ^ k * (q - 1) = q + 2` for some `k`. -/
theorem mirrorStep_hits_iff_of_large {lam : ℝ} (σ : ℚ⟮lam⟯ →+* ℂ)
    (him : (σ (AdjoinSimple.gen ℚ lam)).im ≠ 0) (h3 : 3 ≤ ‖σ (AdjoinSimple.gen ℚ lam)‖)
    (h2l : 2 * lam ≤ ‖σ (AdjoinSimple.gen ℚ lam)‖) (q : ℚ) :
    (∃ n : ℕ, (mirrorStep lam)^[n] (q : ℝ) = 1 ∨ (mirrorStep lam)^[n] (q : ℝ) = 2) ↔
      q = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (q - 1) = q + 2 :=
  (mirrorStep_hits_iff_forall_iff lam).2 (iterate_lam_mul_ne σ him h3 h2l) q

/-- **L5, complete classification on the face.** Let `0 < lam` and `σ : ℚ⟮lam⟯ →+* ℂ` with
`μ = σ lam` not real, `‖μ‖ ≥ 3` and `2 * lam ≤ ‖μ‖`. For `a, b > 0` with `a / b` rational and a
face point `P` with coordinates `a, b, b` in some order, the orbit of `P` under
`faceStep (1 / lam)` reaches a vertex or the centre exactly when `a = b` or
`4 * (-2) ^ k * (a - b) = a + 2 * b` for some `k`. -/
theorem face_hits_iff_of_large {lam : ℝ} (hlam : 0 < lam) (σ : ℚ⟮lam⟯ →+* ℂ)
    (him : (σ (AdjoinSimple.gen ℚ lam)).im ≠ 0) (h3 : 3 ≤ ‖σ (AdjoinSimple.gen ℚ lam)‖)
    (h2l : 2 * lam ≤ ‖σ (AdjoinSimple.gen ℚ lam)‖) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hq : ∃ q : ℚ, a / b = q)
    {P : ℝ × ℝ × ℝ} (hP : P = (a, b, b) ∨ P = (b, a, b) ∨ P = (b, b, a)) :
    (∃ n : ℕ, IsVertex ((faceStep (1 / lam))^[n] P) ∨ IsCentre ((faceStep (1 / lam))^[n] P)) ↔
      a = b ∨ ∃ k : ℕ, 4 * (-2) ^ k * (a - b) = a + 2 * b := by
  obtain ⟨q, hq⟩ := hq
  exact face_hits_iff_of_mirror_hits_iff hlam ha hb hq
    (mirrorStep_hits_iff_of_large σ him h3 h2l q) hP

end D5.S3.Quantum.AURICOmega.Subdivision.MirrorLargeConjugate
