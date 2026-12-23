/- GID: D5/S3/Geometry/Lorentz/StaggeredMassiveCubic
   generality: G
   mirror-B: D5/B/S3/Geometry/Lorentz/StaggeredMassiveCubic
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Strict staggered CFL excludes signed cubic phase resonances for equal positive scalar masses. -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

open scoped BigOperators

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Lorentz.StaggeredMassiveCubic

universe v
variable {ι : Type v} [Fintype ι]

/-- Spatial contribution to the staggered massless dispersion. -/
noncomputable def spatialWeight (weight p : ι → ℝ) : ℝ :=
  ∑ i, weight i * Real.sin (p i / 2) ^ 2

/-- The positive time-step phase with rescaled mass square `M`. -/
noncomputable def phase (weight : ι → ℝ) (M : ℝ) (p : ι → ℝ) : ℝ :=
  2 * Real.arcsin (Real.sqrt (M + spatialWeight weight p))

private theorem spatialWeight_nonneg (weight p : ι → ℝ)
    (hweight : ∀ i, 0 ≤ weight i) : 0 ≤ spatialWeight weight p := by
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hweight i) (sq_nonneg _)

private theorem spatialWeight_le (weight p : ι → ℝ)
    (hweight : ∀ i, 0 ≤ weight i) : spatialWeight weight p ≤ ∑ i, weight i := by
  apply Finset.sum_le_sum
  intro i _
  have hsin : Real.sin (p i / 2) ^ 2 ≤ 1 := by
    nlinarith only [Real.sin_sq_add_cos_sq (p i / 2), sq_nonneg (Real.cos (p i / 2))]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hsin (hweight i)

private theorem spatialWeight_pos (weight p : ι → ℝ)
    (hweight : ∀ i, 0 ≤ weight i) (hp : ∃ i, 0 < weight i ∧ Real.sin (p i / 2) ≠ 0) :
    0 < spatialWeight weight p := by
  obtain ⟨i, hiweight, hi⟩ := hp
  have hterm : weight i * Real.sin (p i / 2) ^ 2 ≤ spatialWeight weight p :=
    Finset.single_le_sum (fun j _ => mul_nonneg (hweight j) (sq_nonneg (Real.sin (p j / 2))))
      (Finset.mem_univ i)
  exact lt_of_lt_of_le (mul_pos hiweight (sq_pos_of_ne_zero hi)) hterm

private theorem phase_bounds (weight : ι → ℝ) (M : ℝ) (p : ι → ℝ)
    (hlo : 0 < M + spatialWeight weight p) (hhi : M + spatialWeight weight p < 1) :
    0 < phase weight M p ∧ phase weight M p < Real.pi := by
  have hsqrt : Real.sqrt (M + spatialWeight weight p) < 1 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by simpa using hhi)
  have ha := Real.arcsin_pos.mpr (Real.sqrt_pos.mpr hlo)
  have hb := Real.arcsin_lt_pi_div_two.mpr hsqrt
  unfold phase
  constructor <;> linarith

private theorem cos_phase (weight : ι → ℝ) (M : ℝ) (p : ι → ℝ)
    (hlo : 0 ≤ M + spatialWeight weight p) (hhi : M + spatialWeight weight p ≤ 1) :
    Real.cos (phase weight M p) = 1 - 2 * (M + spatialWeight weight p) := by
  have hsqrt : Real.sqrt (M + spatialWeight weight p) ≤ 1 :=
    Real.sqrt_le_left (by norm_num) |>.2 (by simpa using hhi)
  rw [phase, Real.cos_two_mul_eq_one_sub,
    Real.sin_arcsin (by linarith only [Real.sqrt_nonneg (M + spatialWeight weight p)]) hsqrt,
    Real.sq_sqrt hlo]

private theorem cosine_half (x : ℝ) : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
  conv_lhs => rw [show x = 2 * (x / 2) by ring]
  exact Real.cos_two_mul_eq_one_sub _

/-- Squared norm of a combination of the three vectors in one spatial phase plane. -/
private noncomputable def planeNorm (u v z p k : ℝ) : ℝ :=
  (u + v * Real.cos p + z * Real.cos k) ^ 2 + (v * Real.sin p + z * Real.sin k) ^ 2

private theorem planeNorm_eq (u v z p k : ℝ) :
    planeNorm u v z p k =
      u ^ 2 + v ^ 2 + z ^ 2 + 2 * u * v * Real.cos p +
        2 * v * z * Real.cos (k - p) + 2 * u * z * Real.cos k := by
  unfold planeNorm
  rw [Real.cos_sub]
  linear_combination v ^ 2 * Real.cos_sq_add_sin_sq p + z ^ 2 * Real.cos_sq_add_sin_sq k

/-- The common coordinate, opposite mass coordinate, and spatial phase planes. -/
private noncomputable def normForm (weight : ι → ℝ) (M : ℝ)
    (p k : ι → ℝ) (u v z : ℝ) : ℝ :=
  (1 - M - ∑ i, weight i) * (u + v + z) ^ 2 + M * (u - v + z) ^ 2 +
    ∑ i, weight i * planeNorm u v z (p i) (k i)

private theorem normForm_eq (weight : ι → ℝ) (M : ℝ) (p k : ι → ℝ)
    (u v z : ℝ) :
    normForm weight M p k u v z = u ^ 2 + v ^ 2 + z ^ 2 +
      2 * u * v * (1 - 2 * (M + spatialWeight weight p)) +
      2 * v * z * (1 - 2 * (M + spatialWeight weight (fun i => k i - p i))) +
      2 * u * z * (1 - 2 * spatialWeight weight k) := by
  unfold normForm
  have hsum :
      (∑ i, weight i * planeNorm u v z (p i) (k i)) =
        (∑ i, weight i) * (u ^ 2 + v ^ 2 + z ^ 2 + 2 * u * v + 2 * v * z + 2 * u * z) -
          4 * u * v * spatialWeight weight p -
          4 * v * z * spatialWeight weight (fun i => k i - p i) -
          4 * u * z * spatialWeight weight k := by
    unfold spatialWeight
    rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [planeNorm_eq, cosine_half (p i), cosine_half (k i - p i), cosine_half (k i)]
    ring
  rw [hsum]
  ring

private theorem normForm_pos (weight : ι → ℝ) (M : ℝ) (p k : ι → ℝ)
    (hweight : ∀ i, 0 ≤ weight i) (hM : 0 < M) (hstrict : M + ∑ i, weight i < 1)
    (hk : ∃ i, 0 < weight i ∧ Real.sin (k i / 2) ≠ 0) (u v z : ℝ) (hz : z ≠ 0) :
    0 < normForm weight M p k u v z := by
  have hslack : 0 < 1 - M - ∑ i, weight i := by linarith
  have hcommon := mul_nonneg hslack.le (sq_nonneg (u + v + z))
  have hmass := mul_nonneg hM.le (sq_nonneg (u - v + z))
  have hplanes (i : ι) : 0 ≤ weight i * planeNorm u v z (p i) (k i) :=
    mul_nonneg (hweight i) (by unfold planeNorm; positivity)
  have hspatial : 0 ≤ ∑ i, weight i * planeNorm u v z (p i) (k i) :=
    Finset.sum_nonneg (fun i _ => hplanes i)
  by_contra! h
  unfold normForm at h
  have hc : (1 - M - ∑ i, weight i) * (u + v + z) ^ 2 = 0 := by linarith
  have hm : M * (u - v + z) ^ 2 = 0 := by linarith
  have hp : ∑ i, weight i * planeNorm u v z (p i) (k i) = 0 := by linarith
  have hz1 := (sq_eq_zero_iff.mp ((mul_eq_zero.mp hc).resolve_left hslack.ne'))
  have hz2 := (sq_eq_zero_iff.mp ((mul_eq_zero.mp hm).resolve_left hM.ne'))
  have hv : v = 0 := by linarith
  have hu : u = -z := by linarith
  obtain ⟨i, hiweight, hi⟩ := hk
  have hplane : planeNorm u v z (p i) (k i) = 0 :=
    (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hplanes j)).mp
      hp i (Finset.mem_univ i))).resolve_left hiweight.ne'
  have hcoord : u + v * Real.cos (p i) + z * Real.cos (k i) = 0 := by
    unfold planeNorm at hplane
    have hx := sq_nonneg (u + v * Real.cos (p i) + z * Real.cos (k i))
    have hy := sq_nonneg (v * Real.sin (p i) + z * Real.sin (k i))
    exact sq_eq_zero_iff.mp (by linarith only [hplane, hx, hy])
  rw [hu, hv] at hcoord
  have hcos : Real.cos (k i) = 1 := by
    have hf : z * (Real.cos (k i) - 1) = 0 := by linarith only [hcoord]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_left hz)
  rw [cosine_half] at hcos
  exact hi (sq_eq_zero_iff.mp (by linarith only [hcos]))

private def gramDet (a b c : ℝ) : ℝ :=
  1 + 2 * a * b * c - a ^ 2 - b ^ 2 - c ^ 2

/-- The vector obtained by projecting the third row off the first two gives a positive determinant. -/
private theorem gramDet_pos (weight : ι → ℝ) (M : ℝ) (p k : ι → ℝ)
    (hweight : ∀ i, 0 ≤ weight i) (hM : 0 < M) (hstrict : M + ∑ i, weight i < 1)
    (hk : ∃ i, 0 < weight i ∧ Real.sin (k i / 2) ≠ 0) :
    0 < gramDet (1 - 2 * (M + spatialWeight weight p))
      (1 - 2 * (M + spatialWeight weight (fun i => k i - p i)))
      (1 - 2 * spatialWeight weight k) := by
  let a := 1 - 2 * (M + spatialWeight weight p)
  let b := 1 - 2 * (M + spatialWeight weight (fun i => k i - p i))
  let c := 1 - 2 * spatialWeight weight k
  have ha₁ : -1 < a := by
    dsimp [a]
    linarith only [hstrict, spatialWeight_le weight p hweight]
  have ha₂ : a < 1 := by
    dsimp [a]
    linarith only [hM, spatialWeight_nonneg weight p hweight]
  have hz : 0 < 1 - a ^ 2 := by
    nlinarith only [mul_pos (sub_pos.mpr ha₂) (by linarith only [ha₁] : 0 < 1 + a)]
  have hp := normForm_pos weight M p k hweight hM hstrict hk (a * b - c) (a * c - b)
    (1 - a ^ 2) hz.ne'
  have hnorm := normForm_eq weight M p k (a * b - c) (a * c - b) (1 - a ^ 2)
  change normForm weight M p k (a * b - c) (a * c - b) (1 - a ^ 2) =
    (a * b - c) ^ 2 + (a * c - b) ^ 2 + (1 - a ^ 2) ^ 2 +
    2 * (a * b - c) * (a * c - b) * a + 2 * (a * c - b) * (1 - a ^ 2) * b +
    2 * (a * b - c) * (1 - a ^ 2) * c at hnorm
  have hfactor : normForm weight M p k (a * b - c) (a * c - b) (1 - a ^ 2) =
      (1 - a ^ 2) * gramDet a b c := by rw [hnorm, gramDet]; ring
  rw [hfactor] at hp
  exact pos_of_mul_pos_right hp hz.le

private theorem cos_signed (s θ : ℝ) (hs : s ^ 2 = 1) :
    Real.cos (s * θ) = Real.cos θ := by
  rcases sq_eq_one_iff.mp hs with rfl | rfl <;> simp

private theorem gramDet_of_resonance (α β γ : ℝ) (s t u : ℝ) (n : ℤ)
    (hs : s ^ 2 = 1) (ht : t ^ 2 = 1) (hu : u ^ 2 = 1)
    (h : s * α + t * β + u * γ = n * (2 * Real.pi)) :
    gramDet (Real.cos α) (Real.cos β) (Real.cos γ) = 0 := by
  have hsum : s * α + t * β = n * (2 * Real.pi) - u * γ := by linarith only [h]
  have hc : Real.cos γ = Real.cos (s * α) * Real.cos (t * β) -
      Real.sin (s * α) * Real.sin (t * β) := by
    rw [← Real.cos_add, hsum, Real.cos_int_mul_two_pi_sub, cos_signed u γ hu]
  rw [cos_signed s α hs, cos_signed t β ht] at hc
  have hsines : (Real.cos γ - Real.cos α * Real.cos β) ^ 2 =
      (1 - Real.cos α ^ 2) * (1 - Real.cos β ^ 2) := by
    have hx := Real.sin_sq_add_cos_sq (s * α)
    have hy := Real.sin_sq_add_cos_sq (t * β)
    rw [cos_signed s α hs] at hx
    rw [cos_signed t β ht] at hy
    calc
      _ = Real.sin (s * α) ^ 2 * Real.sin (t * β) ^ 2 := by rw [hc]; ring
      _ = _ := by
        rw [show Real.sin (s * α) ^ 2 = 1 - Real.cos α ^ 2 by linarith only [hx],
          show Real.sin (t * β) ^ 2 = 1 - Real.cos β ^ 2 by linarith only [hy]]
  unfold gramDet
  nlinarith only [hsines]

/-- At strict CFL, both equal-mass scalar phases and the nonzero TT phase lie in
the open half-circle, and their signed sum is never a multiple of a full turn. -/
theorem strict_equal_mass_staggered_nonresonance (ι : Type v) [Fintype ι] (weight : ι → ℝ)
    (hweight : ∀ i, 0 ≤ weight i) (M : ℝ) (hM : 0 < M)
    (hstrict : M + ∑ i, weight i < 1) (p k : ι → ℝ)
    (hk : ∃ i, 0 < weight i ∧ Real.sin (k i / 2) ≠ 0) :
    (0 < phase weight M p ∧ phase weight M p < Real.pi) ∧
    (0 < phase weight M (fun i => k i - p i) ∧
      phase weight M (fun i => k i - p i) < Real.pi) ∧
    (0 < phase weight 0 k ∧ phase weight 0 k < Real.pi) ∧
    (∀ (s t u : ℝ) (n : ℤ), s ^ 2 = 1 → t ^ 2 = 1 → u ^ 2 = 1 →
      s * phase weight M p + t * phase weight M (fun i => k i - p i) +
        u * phase weight 0 k ≠ n * (2 * Real.pi)) := by
  have hlo (q : ι → ℝ) : 0 < M + spatialWeight weight q :=
    add_pos_of_pos_of_nonneg hM (spatialWeight_nonneg weight q hweight)
  have hhi (q : ι → ℝ) : M + spatialWeight weight q < 1 := by
    linarith only [hstrict, spatialWeight_le weight q hweight]
  have hklo : 0 < 0 + spatialWeight weight k := by
    simpa only [zero_add] using spatialWeight_pos weight k hweight hk
  have hkhi : 0 + spatialWeight weight k < 1 := by
    linarith only [hstrict, hM, spatialWeight_le weight k hweight]
  refine ⟨phase_bounds weight M p (hlo p) (hhi p),
    phase_bounds weight M _ (hlo _) (hhi _), phase_bounds weight 0 k hklo hkhi, ?_⟩
  intro s t u n hs ht hu hres
  have hzero := gramDet_of_resonance _ _ _ s t u n hs ht hu hres
  rw [cos_phase _ _ _ (hlo p).le (hhi p).le,
    cos_phase _ _ _ (hlo (fun i => k i - p i)).le (hhi (fun i => k i - p i)).le,
    cos_phase _ _ _ hklo.le hkhi.le, zero_add] at hzero
  exact (gramDet_pos weight M p k hweight hM hstrict hk).ne' hzero

end D5.S3.Geometry.Lorentz.StaggeredMassiveCubic
