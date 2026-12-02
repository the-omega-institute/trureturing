/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/ThreeMoments
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Radial and harmonic moment control ensures positive mass in each icosahedral cluster. -/

import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.Spherical

namespace KLLChordalGap

open Finset
open scoped BigOperators

/-- Variance of the radial factors is controlled by the shortfall of their
weighted sum from the full-rank value. -/
theorem radial_variance_bound {I : Type*} [Fintype I] (μ r : I → ℝ)
    {d c : ℝ} (hμ : ∑ i, μ i ≤ 1)
    (hr2 : ∑ i, μ i * (r i)^2 = d) (hc : c^2 = d) :
    (∑ i, μ i * (r i - c)^2) ≤ 2 * d - 2 * c * ∑ i, μ i * r i := by
  have he (i : I) : μ i * (r i - c)^2 =
      μ i * (r i)^2 - 2 * c * (μ i * r i) + c^2 * μ i := by ring
  simp only [he, sum_add_distrib, sum_sub_distrib, ← mul_sum, hr2, hc]
  nlinarith only [mul_le_mul_of_nonneg_left hμ (show 0 ≤ d by rw [← hc]; positivity)]

/-- Normalized radial weights are close to the squared directional weights
from the same Parseval identity, in every directional second moment. -/
theorem normalized_directional_moment_bound {I : Type*} [Fintype I]
    (μ r a : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (hμ₁ : ∑ i, μ i ≤ 1)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) {d S : ℝ}
    (hS : 0 < S) (hd : 0 < d)
    (hSdef : ∑ i, μ i * r i = S)
    (hddef : ∑ i, μ i * (r i)^2 = d)
    (hparseval : ∑ i, μ i * (r i)^2 * a i = 1)
    (hdefect : 0 ≤ d - S^2) :
    |(∑ i, μ i * r i / S * a i) - 1 / d| ≤ Real.sqrt (d - S^2) / (2 * S) := by
  let c (i : I) := μ i * r i * (1 / S - r i / d)
  have hcz : ∑ i, c i = 0 := by
    have he (i : I) : c i = (μ i * r i) / S - (μ i * (r i)^2) / d := by
      dsimp [c]
      ring
    simp only [he, sum_sub_distrib, ← sum_div, hSdef, hddef, div_self hS.ne', div_self hd.ne',
      sub_self]
  have he : (∑ i, μ i * r i / S * a i) - 1 / d =
      ∑ i, c i * (a i - 1 / 2) := by
    have hpt (i : I) : c i * (a i - 1 / 2) =
        μ i * r i / S * a i - (μ i * (r i)^2 * a i) / d - c i / 2 := by
      dsimp [c]
      ring
    simp only [hpt, sum_sub_distrib, ← sum_div, hparseval, hcz, zero_div, sub_zero]
  rw [he]
  have hab : ∀ i, |a i - 1 / 2| ≤ 1 / 2 := fun i => abs_le.mpr ⟨by linarith [(ha i).1],
    by linarith [(ha i).2]⟩
  have hlin : |∑ i, c i * (a i - 1 / 2)| ≤ (∑ i, |c i|) / 2 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [sum_div]
    exact sum_le_sum fun i _ => by
      rw [abs_mul, show |c i| / 2 = |c i| * (1 / 2) by ring]
      exact mul_le_mul_of_nonneg_left (hab i) (abs_nonneg _)
  refine hlin.trans ?_
  have hpt (i : I) : |c i| =
      |Real.sqrt (μ i) * r i| * |Real.sqrt (μ i) * (1 / S - r i / d)| := by
    have he' : c i = (Real.sqrt (μ i) * r i) * (Real.sqrt (μ i) * (1 / S - r i / d)) := by
      dsimp [c]
      linear_combination -r i * (1 / S - r i / d) * Real.sq_sqrt (hμ i)
    rw [he', abs_mul]
  have ha2 : (∑ i, |Real.sqrt (μ i) * r i|^2) = d := by
    simp only [sq_abs, mul_pow]
    simp_rw [Real.sq_sqrt (hμ _)]
    exact hddef
  have hb2 : (∑ i, |Real.sqrt (μ i) * (1 / S - r i / d)|^2) ≤
      (d - S^2) / (d * S^2) := by
    have hp (i : I) :
        |Real.sqrt (μ i) * (1 / S - r i / d)|^2 =
          μ i / S^2 - 2 * (μ i * r i) / (S * d) + μ i * (r i)^2 / d^2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt (hμ i)]
      field_simp
      ring
    simp only [hp, sum_add_distrib, sum_sub_distrib, ← sum_div, ← mul_sum, hSdef, hddef]
    have hm : (∑ i, μ i) / S^2 ≤ 1 / S^2 :=
      div_le_div_of_nonneg_right hμ₁ (sq_nonneg _)
    have hdS : d * S^2 ≠ 0 := mul_ne_zero hd.ne' (pow_ne_zero _ hS.ne')
    have hscalar : 1 / S ^ 2 - 2 * S / (S * d) + d / d^2 =
        (d - S^2) / (d * S^2) := by
      field_simp
      ring
    linarith only [hm, hscalar]
  have hC := sum_mul_sq_le_sq_mul_sq univ
    (fun i => |Real.sqrt (μ i) * r i|)
    (fun i => |Real.sqrt (μ i) * (1 / S - r i / d)|)
  simp only [← hpt, ha2] at hC
  have hD : d * ((d - S^2) / (d * S^2)) = (d - S^2) / S^2 := by
    field_simp
  have hc : (∑ i, |c i|)^2 ≤ (d - S^2) / S^2 :=
    hC.trans (hD ▸ mul_le_mul_of_nonneg_left hb2 hd.le)
  have hx : 0 ≤ ∑ i, |c i| := sum_nonneg fun i _ => abs_nonneg _
  have hy : 0 ≤ Real.sqrt (d - S^2) / S := by positivity
  have hz : (Real.sqrt (d - S^2) / S)^2 = (d - S^2) / S^2 := by
    rw [div_pow, Real.sq_sqrt hdefect]
  rw [← hz] at hc
  have hm := (sq_le_sq₀ hx hy).mp hc
  linarith only [hm, show Real.sqrt (d - S^2) / (2 * S) =
    (Real.sqrt (d - S^2) / S) / 2 by ring]

noncomputable def loc3 (t : ℝ) : ℝ := ((t^2 - 1 / 5) / (4 / 5))^2

private theorem loc3_identity (t : ℝ) :
    loc3 t = 1 / 6 + (25 / 16) * (H4 3 t + (16 / 35) * (t^2 - 1 / 3)) := by
  unfold loc3 H4
  norm_num
  ring

/-- Uniform directional harmonic and second-moment bounds control the
localized fourth moment which detects one icosahedral line. -/
theorem dim_three_localized_moment {I : Type*} [Fintype I]
    (u : I → Fin 3 → ℝ) (τ : I → ℝ) (v : Fin 3 → ℝ)
    (hτ₁ : ∑ i, τ i = 1) (hu : ∀ i, dot (u i) (u i) = 1) (hv : dot v v = 1)
    {H D : ℝ} (hH : 0 ≤ H)
    (harm : (∑ i, ∑ j, τ i * τ j * H4 3 (dot (u i) (u j))) ≤ H)
    (hsecond : |(∑ i, τ i * (dot (u i) v)^2) - 1 / 3| ≤ D) :
    |(∑ i, τ i * loc3 (dot (u i) v)) - 1 / 6| ≤
      (25 / 16) * (Real.sqrt ((8 / 35) * H) + (16 / 35) * D) := by
  let L : ℝ := ∑ i, τ i * H4 3 (dot (u i) v)
  let T : ℝ := ∑ i, τ i * (dot (u i) v)^2
  have hcs := harmonic_directional_cauchy u τ hu v hv
  have hH₁ : H4 3 1 = (8 / 35 : ℝ) := by norm_num [H4]
  rw [hH₁] at hcs
  have hL : L^2 ≤ (8 / 35 : ℝ) * H :=
    hcs.trans (mul_le_mul_of_nonneg_left harm (by norm_num))
  have hp : 0 ≤ (8 / 35 : ℝ) * H := by positivity
  have hL' : |L| ≤ Real.sqrt ((8 / 35 : ℝ) * H) := by
    apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
    rwa [sq_abs, Real.sq_sqrt hp]
  have hsum : (∑ i, τ i * loc3 (dot (u i) v)) - 1 / 6 =
      (25 / 16) * (L + (16 / 35) * (T - 1 / 3)) := by
    simp only [loc3_identity, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, ← sum_mul]
    have e₁ (i : I) : τ i * ((25 / 16) * H4 3 (dot (u i) v)) =
        (25 / 16) * (τ i * H4 3 (dot (u i) v)) := by ring
    have e₂ (i : I) : τ i * ((25 / 16) * ((16 / 35) * (dot (u i) v)^2)) =
        ((25 / 16) * (16 / 35)) * (τ i * (dot (u i) v)^2) := by ring
    simp only [e₁, e₂, ← mul_sum, hτ₁, one_mul]
    unfold L T
    ring
  rw [hsum, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 25 / 16)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 16 / 35)]
  exact add_le_add hL' (mul_le_mul_of_nonneg_left hsecond (by norm_num))

#print axioms dim_three_localized_moment

private theorem loc3_le_one {t : ℝ} (ht : |t| ≤ 1) : loc3 t ≤ 1 := by
  have hsq := (sq_le_sq₀ (abs_nonneg t) zero_le_one).mpr ht
  rw [sq_abs] at hsq
  have hb : |(t^2 - 1 / 5) / (4 / 5)| ≤ 1 := by
    apply abs_le.mpr
    constructor <;> linarith [sq_nonneg t]
  unfold loc3
  have he := (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr hb
  rwa [sq_abs, one_pow] at he

private theorem loc3_off_bound {t r : ℝ} (hr : 0 ≤ r)
    (h : |t^2 - 1 / 5| ≤ 6 * r) : loc3 t ≤ 57 * r^2 := by
  have hh := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ (6 : ℝ) * r)).mpr h
  rw [sq_abs] at hh
  unfold loc3
  norm_num [div_pow] at hh ⊢
  nlinarith only [hh, sq_nonneg r]

private theorem sq_dot_sub_le_of_dist (u v w : Fin 3 → ℝ)
    (hu : dot u u = 1) (hv : dot v v = 1) (hw : dot w w = 1) {r : ℝ}
    (hr : dist u v ≤ r) :
    |(dot u w)^2 - (dot v w)^2| ≤ 6 * r := by
  have hd (a : Fin 3) : |u a - v a| ≤ r := by
    have h := dist_le_pi_dist u v a
    simpa only [Real.dist_eq] using h.trans hr
  have hwcoord (a : Fin 3) : |w a| ≤ 1 := by
    have hs := single_le_sum (f := fun j => (w j)^2) (fun j _ => sq_nonneg (w j))
      (mem_univ a)
    have he : (∑ j, (w j)^2) = 1 := by simpa [dot, pow_two] using hw
    rw [he] at hs
    exact (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by simpa only [sq_abs, one_pow])
  have hdots : |dot u w - dot v w| ≤ 3 * r := by
    unfold dot
    rw [← sum_sub_distrib]
    have he (a : Fin 3) : u a * w a - v a * w a = (u a - v a) * w a := by ring
    simp only [he]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ a : Fin 3, r := sum_le_sum fun a _ => by
        rw [abs_mul]
        exact (mul_le_mul (hd a) (hwcoord a) (abs_nonneg _)
          (le_trans (abs_nonneg _) (hd a))).trans_eq (mul_one r)
      _ = _ := by norm_num [nsmul_eq_mul]
  have hsum : |dot u w + dot v w| ≤ 2 := by
    have h₁ := dot_abs_le_one u w hu hw
    have h₂ := dot_abs_le_one v w hv hw
    exact (abs_add_le _ _).trans (by linarith only [h₁, h₂])
  have hf : (dot u w)^2 - (dot v w)^2 = (dot u w - dot v w) * (dot u w + dot v w) := by ring
  rw [hf, abs_mul]
  calc
    _ ≤ (3 * r) * 2 := mul_le_mul hdots hsum (abs_nonneg _)
      (le_trans (abs_nonneg _) hdots)
    _ = _ := by ring

private theorem dim_three_s_sq : (kllS 3)^2 = 1 / 5 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  unfold kllS
  norm_num only [Nat.cast_ofNat, show (3 + 2 : ℝ) = 5 by norm_num]
  rw [inv_pow, hs]
  norm_num

/-- A directional quartic average yields a lower bound on every cluster
mass. The contribution of an assigned direction from a different frame line
is of order the square of its coordinate distance. -/
theorem dim_three_mass_lower {I : Type*} [Fintype I]
    (u : I → Fin 3 → ℝ) (τ : I → ℝ) (hu : ∀ i, dot (u i) (u i) = 1)
    (hτ : ∀ i, 0 ≤ τ i) (hτ₁ : ∑ i, τ i = 1)
    (w : Fin 6 → Fin 3 → ℝ) (hw : ∀ j, dot (w j) (w j) = 1)
    (hoff : ∀ j k, j ≠ k → |dot (w j) (w k)| = kllS 3)
    (label : I → Fin 6) (orientation : I → Bool) (assigned : I → Bool)
    {r b L : ℝ} (hr : 0 ≤ r)
    (hassign : ∀ i, assigned i = true →
      dist (u i) (if orientation i then w (label i) else -w (label i)) ≤ r)
    (hbad : (∑ i, if assigned i then 0 else τ i) ≤ b)
    (hloc : ∀ j, 1 / 6 - L ≤ ∑ i, τ i * loc3 (dot (u i) (w j))) :
    ∀ j, 1 / 6 - L - b - 57 * r^2 ≤
      ∑ i, @ite ℝ (assigned i = true ∧ label i = j) (Classical.propDecidable _) (τ i) 0 := by
  classical
  intro j
  let A (i : I) := if assigned i then 0 else τ i
  let B (i : I) := @ite ℝ (assigned i = true ∧ label i = j) (Classical.propDecidable _) (τ i) 0
  have hpoint (i : I) : τ i * loc3 (dot (u i) (w j)) ≤ A i + B i + τ i * (57 * r^2) := by
    have hc : loc3 (dot (u i) (w j)) ≤ 1 := loc3_le_one (dot_abs_le_one _ _ (hu i) (hw j))
    have hn : 0 ≤ τ i * (57 * r^2) := mul_nonneg (hτ i) (by positivity)
    cases ha : assigned i
    · have he := mul_le_mul_of_nonneg_left hc (hτ i)
      simp [A, B, ha]
      linarith
    by_cases hlabel : label i = j
    · have he := mul_le_mul_of_nonneg_left hc (hτ i)
      simp [A, B, ha, hlabel]
      linarith
    · let v := if orientation i then w (label i) else -w (label i)
      have hv : dot v v = 1 := by
        unfold v
        split_ifs
        · exact hw _
        · simpa [dot] using hw (label i)
      have hdot : (dot v (w j))^2 = 1 / 5 := by
        have he := congrArg (fun x : ℝ => x^2) (hoff (label i) j hlabel)
        rw [sq_abs, dim_three_s_sq] at he
        unfold v
        split_ifs
        · exact he
        · simpa [dot, neg_mul, sum_neg_distrib, neg_sq] using he
      have hd := sq_dot_sub_le_of_dist (u i) v (w j) (hu i) hv (hw j) (hassign i ha)
      rw [hdot] at hd
      have h := loc3_off_bound hr hd
      simpa [A, B, ha, hlabel] using mul_le_mul_of_nonneg_left h (hτ i)
  have hs := sum_le_sum (s := univ) (fun i _ => hpoint i)
  simp only [sum_add_distrib, ← sum_mul, hτ₁, one_mul] at hs
  change 1 / 6 - L - b - 57 * r^2 ≤ ∑ i, B i
  exact (by linarith only [hs, hloc j, show (∑ i, A i) ≤ b from hbad])

#print axioms dim_three_mass_lower

end KLLChordalGap
