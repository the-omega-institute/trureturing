/- GID: D5/S3/Geometry/Distances/KhandhawitEighthPower/HarmonicExtraction
   generality: G
   mirror-B: D5/B/S3/Geometry/Distances/KhandhawitEighthPower/HarmonicExtraction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Harmonic separation derives weighted zonal rows from the original constant distance potential. -/

import D5.S3.Geometry.Distances.KhandhawitEighthPower.Pairing
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators InnerProductSpace
open MvPolynomial

/-! Harmonic separation of the constant eighth-power potential on a sphere. -/

namespace D5.S3.Geometry.Distances.KhandhawitEighthPower.HarmonicExtraction

open ScalarKernel Pairing

abbrev Poly (d : ℕ) := MvPolynomial (Fin d) ℝ
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable def Q (d : ℕ) : Poly d := ∑ i : Fin d, X i ^ 2

noncomputable def T {d : ℕ} (u : Space d) : Poly d := ∑ i : Fin d, C (u i) * X i

noncomputable def lap {d : ℕ} : Poly d →ₗ[ℝ] Poly d :=
  ∑ i : Fin d, (pderiv i).toLinearMap.comp (pderiv i).toLinearMap

private theorem lap_apply {d : ℕ} (p : Poly d) : lap p = ∑ i : Fin d, pderiv i (pderiv i p) := by
  simp [lap]

@[simp] lemma lap_C {d : ℕ} (c : ℝ) : lap (C c : Poly d) = 0 := by
  simp [lap_apply]

@[simp] lemma lap_C_mul {d : ℕ} (c : ℝ) (p : Poly d) : lap (C c * p) = C c * lap p := by
  simp only [C_mul', map_smul]

private theorem pderiv_Q {d : ℕ} (i : Fin d) : pderiv i (Q d) = C (2 : ℝ) * X i := by
  classical
  simp [Q, Pi.single_apply, show (C (2 : ℝ) : Poly d) = 2 from C_eq_coe_nat 2]

private theorem pderiv_T {d : ℕ} (u : Space d) (i : Fin d) : pderiv i (T u) = C (u i) := by
  classical
  simp [T, Pi.single_apply]

private theorem lap_Q (d : ℕ) : lap (Q d) = C (2 * (d : ℝ)) := by
  simp [lap_apply, pderiv_Q, mul_comm]

private theorem lap_T {d : ℕ} (u : Space d) : lap (T u) = 0 := by
  simp [lap_apply, pderiv_T]

private theorem homogeneous_Q (d : ℕ) : (Q d).IsHomogeneous 2 := by
  exact IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_X_pow i 2

private theorem homogeneous_T {d : ℕ} (u : Space d) : (T u).IsHomogeneous 1 := by
  exact IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X (u i) i

private theorem lap_mul {d : ℕ} (p q : Poly d) :
    lap (p * q) = lap p * q + 2 * (∑ i : Fin d, pderiv i p * pderiv i q) + p * lap q := by
  simp only [lap_apply, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [pderiv_mul, map_add]
  ring

/-- Radial multiplication and Euler's identity for a homogeneous polynomial. -/
private theorem lap_Q_mul {d n : ℕ} (p : Poly d) (hp : p.IsHomogeneous n) :
    lap (Q d * p) = C (2 * (d : ℝ) + 4 * (n : ℝ)) * p + Q d * lap p := by
  rw [lap_mul, lap_Q]
  simp only [pderiv_Q, mul_assoc, ← Finset.mul_sum, hp.sum_X_mul_pderiv, nsmul_eq_mul]
  rw [← C_eq_coe_nat (R := ℝ) (σ := Fin d) n, map_add, map_mul, map_ofNat]
  rw [show (4 * (n : ℝ)) = (4 : ℝ) * (n : ℝ) by rfl, map_mul, map_ofNat]
  ring

private theorem lap_Q_sq (d : ℕ) : lap (Q d ^ 2) = C (4 * ((d : ℝ) + 2)) * Q d := by
  rw [pow_two, lap_Q_mul _ (homogeneous_Q d), lap_Q]
  norm_num only [Nat.cast_ofNat]
  simp only [map_add, map_mul, map_ofNat]
  ring

private theorem lap_T_pow {d n : ℕ} (u : Space d) (hn : 2 ≤ n) :
    lap (T u ^ n) =
      C ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * ∑ i : Fin d, u i ^ 2) * T u ^ (n - 2) := by
  simp only [lap_apply, pderiv_pow, pderiv_T, pderiv_mul, pderiv_C, mul_zero, add_zero]
  have hnat (m : ℕ) (i : Fin d) : pderiv i (m : Poly d) = 0 := by
    rw [← C_eq_coe_nat]
    exact pderiv_C
  simp only [hnat, zero_mul, zero_add]
  rw [show n - 1 - 1 = n - 2 by omega]
  simp only [map_mul, C_eq_coe_nat, map_sum, map_pow, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

noncomputable def Z₁ {d : ℕ} (u : Space d) : Poly d := T u

noncomputable def Z₂ {d : ℕ} (u : Space d) : Poly d :=
  T u ^ 2 - C (1 / (d : ℝ)) * Q d

noncomputable def Z₃ {d : ℕ} (u : Space d) : Poly d :=
  T u ^ 3 - C (3 / ((d : ℝ) + 2)) * (Q d * T u)

noncomputable def Z₄ {d : ℕ} (u : Space d) : Poly d :=
  T u ^ 4 - C (6 / ((d : ℝ) + 4)) * (Q d * T u ^ 2) +
    C (3 / (((d : ℝ) + 2) * ((d : ℝ) + 4))) * Q d ^ 2

private theorem homogeneous_Z₁ {d : ℕ} (u : Space d) : (Z₁ u).IsHomogeneous 1 := homogeneous_T u

private theorem homogeneous_Z₂ {d : ℕ} (u : Space d) : (Z₂ u).IsHomogeneous 2 :=
  ((homogeneous_T u).pow 2).sub ((homogeneous_Q d).C_mul _)

private theorem homogeneous_Z₃ {d : ℕ} (u : Space d) : (Z₃ u).IsHomogeneous 3 :=
  ((homogeneous_T u).pow 3).sub (((homogeneous_Q d).mul (homogeneous_T u)).C_mul _)

private theorem homogeneous_Z₄ {d : ℕ} (u : Space d) : (Z₄ u).IsHomogeneous 4 :=
  (((homogeneous_T u).pow 4).sub
    (((homogeneous_Q d).mul ((homogeneous_T u).pow 2)).C_mul _)).add
      (((homogeneous_Q d).pow 2).C_mul _)

private theorem harmonic_Z₁ {d : ℕ} (u : Space d) : lap (Z₁ u) = 0 := lap_T u

private theorem harmonic_Z₂ {d : ℕ} (hd : 0 < d) (u : Space d) (hu : ‖u‖ = 1) : lap (Z₂ u) = 0 := by
  have hu' : ∑ i : Fin d, u i ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, hu, one_pow]
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [Z₂, map_sub, lap_C_mul, lap_Q, lap_T_pow u (by decide : 2 ≤ 2), hu']
  norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_zero, mul_one, ← map_mul, ← map_sub,
    ← C_0 (R := ℝ) (σ := Fin d)]
  have hc : (2 : ℝ) - 1 / (d : ℝ) * (2 * (d : ℝ)) = 0 := by
    field_simp
    ring
  simp only [hc, map_zero]

private theorem harmonic_Z₃ {d : ℕ} (u : Space d) (hu : ‖u‖ = 1) : lap (Z₃ u) = 0 := by
  have hu' : ∑ i : Fin d, u i ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, hu, one_pow]
  rw [Z₃, map_sub, lap_C_mul, lap_Q_mul _ (homogeneous_T u), lap_T,
    lap_T_pow u (by decide : 2 ≤ 3), hu']
  norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, Nat.cast_one, mul_zero, add_zero,
    ← mul_assoc, ← map_mul, ← sub_mul]
  rw [← map_sub]
  have hc : (6 : ℝ) - 3 / ((d : ℝ) + 2) * (2 * (d : ℝ) + 4) = 0 := by
    have h : (d : ℝ) + 2 ≠ 0 := by positivity
    field_simp
    ring
  rw [hc, map_zero, zero_mul]

private theorem harmonic_Z₄ {d : ℕ} (u : Space d) (hu : ‖u‖ = 1) : lap (Z₄ u) = 0 := by
  have hu' : ∑ i : Fin d, u i ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, hu, one_pow]
  have h₂ : (d : ℝ) + 2 ≠ 0 := by positivity
  have h₄ : (d : ℝ) + 4 ≠ 0 := by positivity
  rw [Z₄, map_add, map_sub, lap_C_mul, lap_C_mul, lap_Q_sq,
    lap_Q_mul _ ((homogeneous_T u).pow 2), lap_T_pow u (by decide : 2 ≤ 4),
    lap_T_pow u (by decide : 2 ≤ 2), hu']
  norm_num only [one_mul, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, mul_one]
  have ht : (12 : ℝ) - 6 / ((d : ℝ) + 4) * (2 * (d : ℝ) + 8) = 0 := by
    field_simp
    ring
  have hq : 3 / (((d : ℝ) + 2) * ((d : ℝ) + 4)) * (4 * ((d : ℝ) + 2)) -
      6 / ((d : ℝ) + 4) * 2 = 0 := by
    field_simp
    ring
  calc
    C 12 * T u ^ 2 - C (6 / ((d : ℝ) + 4)) *
          (C (2 * (d : ℝ) + 8) * T u ^ 2 + Q d * C 2) +
        C (3 / (((d : ℝ) + 2) * ((d : ℝ) + 4))) *
          (C (4 * ((d : ℝ) + 2)) * Q d) =
      C (12 - 6 / ((d : ℝ) + 4) * (2 * (d : ℝ) + 8)) * T u ^ 2 +
        C (3 / (((d : ℝ) + 2) * ((d : ℝ) + 4)) * (4 * ((d : ℝ) + 2)) -
          6 / ((d : ℝ) + 4) * 2) * Q d := by
      simp only [map_mul (C (σ := Fin d) (R := ℝ)), map_add (C (σ := Fin d) (R := ℝ)),
        map_sub (C (σ := Fin d) (R := ℝ))]
      ring
    _ = 0 := by simp [ht, hq]

private theorem eval_Q {d : ℕ} (x : Space d) : eval (fun i => x i) (Q d) = ‖x‖ ^ 2 := by
  simp [Q, EuclideanSpace.real_norm_sq_eq]

private theorem eval_T {d : ℕ} (x u : Space d) : eval (fun i => x i) (T u) = ⟪x, u⟫_ℝ := by
  simp [T, PiLp.inner_apply, RCLike.inner_apply]

private theorem eval_scale {d n : ℕ} {p : Poly d} (hp : p.IsHomogeneous n) (a : ℝ) (x : Fin d → ℝ) :
    eval (fun i => a * x i) p = a ^ n * eval x p := by
  simp only [eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [hp.degree_eq_sum_deg_support hm]
  simp only [mul_pow, Finset.prod_mul_distrib]
  rw [← Finset.prod_pow_eq_pow_sum]
  ring

private theorem homogeneous_zero_of_sphere {d n : ℕ} {p : Poly d} (hp : p.IsHomogeneous n)
    (hn : 0 < n) (h : ∀ x : Space d, ‖x‖ = 1 → eval (fun i => x i) p = 0) : p = 0 := by
  apply hp.eq_zero_of_forall_eval_eq_zero
  intro coords
  let x : Space d := WithLp.toLp 2 coords
  change eval (fun i => x i) p = 0
  by_cases hx : x = 0
  · calc
      eval (fun i => x i) p = eval (fun i => (0 : ℝ) * x i) p := by simp [hx]
      _ = 0 := by rw [eval_scale hp, zero_pow hn.ne', zero_mul]
  · have hnorm := norm_ne_zero_iff.mpr hx
    let y : Space d := ‖x‖⁻¹ • x
    have hy : ‖y‖ = 1 := by
      rw [show y = ‖x‖⁻¹ • x by rfl, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ hnorm]
    have hxy : x = ‖x‖ • y := by
      rw [show y = ‖x‖⁻¹ • x by rfl, smul_smul, mul_inv_cancel₀ hnorm, one_smul]
    calc
      eval (fun i => x i) p = eval (fun i => ‖x‖ * y i) p := by
        conv_lhs => rw [hxy]
        simp only [PiLp.smul_apply, smul_eq_mul]
      _ = 0 := by rw [eval_scale hp, h y hy, mul_zero]

private theorem eval_neg {d n : ℕ} {p : Poly d} (hp : p.IsHomogeneous n) (x : Space d) :
    eval (fun i => (-x) i) p = (-1 : ℝ) ^ n * eval (fun i => x i) p := by
  simpa only [neg_one_mul, WithLp.ofLp_neg, Pi.neg_apply] using eval_scale hp (-1) (fun i => x i)

private theorem eq_zero_of_C_mul {d : ℕ} {c : ℝ} {p : Poly d} (hc : c ≠ 0)
    (h : C c * p = 0) : p = 0 := by
  rw [C_mul', smul_eq_zero] at h
  exact h.resolve_left hc

set_option maxHeartbeats 600000 in
/-- Harmonic polynomials of degrees one through four and a constant separate on the unit sphere. -/
theorem separate {d : ℕ} (hd : 0 < d)
    {p₁ p₂ p₃ p₄ : Poly d} {c : ℝ}
    (hh₁ : p₁.IsHomogeneous 1) (hh₂ : p₂.IsHomogeneous 2)
    (hh₃ : p₃.IsHomogeneous 3) (hh₄ : p₄.IsHomogeneous 4)
    (hl₁ : lap p₁ = 0) (hl₂ : lap p₂ = 0) (hl₃ : lap p₃ = 0) (hl₄ : lap p₄ = 0)
    (h : ∀ x : Space d, ‖x‖ = 1 → eval (fun i => x i) (p₁ + p₂ + p₃ + p₄ + C c) = 0) :
    p₁ = 0 ∧ p₂ = 0 ∧ p₃ = 0 ∧ p₄ = 0 ∧ c = 0 := by
  have parity (x : Space d) (hx : ‖x‖ = 1) :
      eval (fun i => x i) p₁ + eval (fun i => x i) p₃ = 0 ∧
      eval (fun i => x i) p₂ + eval (fun i => x i) p₄ + c = 0 := by
    have hp := h x hx
    have hm := h (-x) (by simpa only [norm_neg] using hx)
    simp only [map_add, eval_C] at hp hm
    rw [eval_neg hh₁, eval_neg hh₂, eval_neg hh₃, eval_neg hh₄] at hm
    norm_num at hm
    constructor <;> linarith
  -- Homogenize the odd and even restrictions separately.
  have hodd : Q d * p₁ + p₃ = 0 := by
    apply homogeneous_zero_of_sphere (((homogeneous_Q d).mul hh₁).add hh₃) (by decide)
    intro x hx
    simpa only [map_add, map_mul, eval_Q, hx, one_pow, one_mul] using (parity x hx).1
  have heven : Q d * p₂ + p₄ + C c * Q d ^ 2 = 0 := by
    apply homogeneous_zero_of_sphere
      ((((homogeneous_Q d).mul hh₂).add hh₄).add (((homogeneous_Q d).pow 2).C_mul c))
      (by decide)
    intro x hx
    simpa only [map_add, map_mul, map_pow, eval_C, eval_Q, hx, one_pow, one_mul, mul_one]
      using (parity x hx).2
  -- Apply one Laplacian to the odd identity and two to the even identity.
  have h₁ : p₁ = 0 := by
    have hh := congrArg (fun p : Poly d => lap p) hodd
    simp only [map_add, map_zero, lap_Q_mul _ hh₁, hl₁, hl₃, mul_zero, add_zero] at hh
    have hcoef : (2 * (d : ℝ) + 4 * ((1 : ℕ) : ℝ)) ≠ 0 := by positivity
    exact eq_zero_of_C_mul hcoef (by simpa only [map_add] using hh)
  have h₃ : p₃ = 0 := by simpa [h₁] using hodd
  have hΔeven : C (2 * (d : ℝ) + 4 * ((2 : ℕ) : ℝ)) * p₂ +
      C c * (C (4 * ((d : ℝ) + 2)) * Q d) = 0 := by
    have hh := congrArg (fun p : Poly d => lap p) heven
    simpa only [map_add, map_zero, lap_Q_mul _ hh₂, hl₂, hl₄, mul_zero, add_zero,
      lap_C_mul, lap_Q_sq] using hh
  have hc : c = 0 := by
    have hh := congrArg (fun p : Poly d => lap p) hΔeven
    rw [map_add lap, lap_C_mul, hl₂, mul_zero, zero_add, lap_C_mul, lap_C_mul,
      lap_Q, map_zero lap, ← map_mul, ← map_mul] at hh
    have hn : c * (4 * ((d : ℝ) + 2) * (2 * (d : ℝ))) = 0 := by
      exact (C_injective (σ := Fin d) ℝ) (hh.trans (map_zero C).symm)
    have hpos : 0 < (d : ℝ) := by exact_mod_cast hd
    exact (mul_eq_zero.mp hn).resolve_right (by positivity)
  have h₂ : p₂ = 0 := by
    have hcoef : (2 * (d : ℝ) + 4 * ((2 : ℕ) : ℝ)) ≠ 0 := by positivity
    apply eq_zero_of_C_mul (c := 2 * (d : ℝ) + 4 * ((2 : ℕ) : ℝ)) hcoef
    simpa [hc] using hΔeven
  have h₄ : p₄ = 0 := by simpa [h₂, hc] using heven
  exact ⟨h₁, h₂, h₃, h₄, hc⟩

private theorem eval_Z_on_sphere {d : ℕ} (x u : Space d) (hx : ‖x‖ = 1) :
    eval (fun i => x i) (Z₁ u) = H1 ⟪x, u⟫_ℝ ∧
    eval (fun i => x i) (Z₂ u) = H2 d ⟪x, u⟫_ℝ ∧
    eval (fun i => x i) (Z₃ u) = H3 d ⟪x, u⟫_ℝ ∧
    eval (fun i => x i) (Z₄ u) = H4 d ⟪x, u⟫_ℝ := by
  simp only [Z₁, Z₂, Z₃, Z₄, H1, H2, H3, H4, map_add, map_sub, map_mul, map_pow,
    eval_C, eval_T, eval_Q, hx, one_pow, mul_one, one_mul, div_mul_eq_mul_div, and_self]

/-- The constant harmonic coefficient, including at radius zero. -/
noncomputable def f0 (d : ℕ) (r : ℝ) : ℝ :=
  (1 + r ^ 2) ^ 4 / 16 + 3 * r ^ 2 * (1 + r ^ 2) ^ 2 / (2 * (d : ℝ)) +
    3 * r ^ 4 / ((d : ℝ) * ((d : ℝ) + 2))

private theorem radial_expansion {d : ℕ} (hd : 0 < d) (r z : ℝ) :
    (1 + r ^ 2 - 2 * r * z) ^ 4 =
      16 * (f0 d r - 4 * f1 d r * H1 z + 6 * f2 d r * H2 d z -
        4 * f3 r * H3 d z + f4 r * H4 d z) := by
  by_cases hr : r = 0
  · subst r
    norm_num [f0, f1, f2, f3, f4]
  · have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
    have hbase : 1 + r ^ 2 - 2 * r * z = 2 * r * (tau r - z) := by
      unfold tau
      field_simp
      ring
    have h0 : f0 d r = r ^ 4 * G0 d (tau r) := by
      unfold f0 G0 tau
      field_simp
      ring
    rw [hbase, mul_pow, ScalarKernel.distance_expansion hd', h0]
    unfold f1 f2 f3 f4
    ring

private theorem distance_base {d : ℕ} {x u : Space d} (hx : ‖x‖ = 1) (hu : ‖u‖ = 1)
    (r : ℝ) :
    ‖x - r • u‖ ^ 2 = 1 + r ^ 2 - 2 * r * ⟪x, u⟫_ℝ := by
  rw [norm_sub_sq_real, norm_smul, hx, hu, mul_one, Real.norm_eq_abs, sq_abs,
    real_inner_smul_right]
  ring

private theorem distance_expansion {d : ℕ} (hd : 0 < d) {x u : Space d} (hx : ‖x‖ = 1)
    (hu : ‖u‖ = 1) (r : ℝ) :
    ‖x - r • u‖ ^ 8 =
      16 * (f0 d r - 4 * f1 d r * H1 ⟪x, u⟫_ℝ +
        6 * f2 d r * H2 d ⟪x, u⟫_ℝ - 4 * f3 r * H3 d ⟪x, u⟫_ℝ +
        f4 r * H4 d ⟪x, u⟫_ℝ) := by
  rw [show (8 : ℕ) = 2 * 4 by decide, pow_mul, distance_base hx hu, radial_expansion hd]

set_option maxHeartbeats 700000 in
theorem unit_zonal_rows {d : ℕ} (hd : 0 < d) {ι : Type*} [Fintype ι]
    (r : ι → ℝ) (u : ι → Space d) (hu : ∀ i, ‖u i‖ = 1) (k : ℝ)
    (h : ∀ x : Space d, ‖x‖ = 1 → ∑ i, ‖x - r i • u i‖ ^ 8 = k) :
    ∀ x : Space d, ‖x‖ = 1 → WeightedZonalMoments (d : ℝ) Finset.univ r (fun i => ⟪x, u i⟫_ℝ) := by
  let p₁ : Poly d := ∑ i, C (f1 d (r i)) * Z₁ (u i)
  let p₂ : Poly d := ∑ i, C (f2 d (r i)) * Z₂ (u i)
  let p₃ : Poly d := ∑ i, C (f3 (r i)) * Z₃ (u i)
  let p₄ : Poly d := ∑ i, C (f4 (r i)) * Z₄ (u i)
  let c : ℝ := (∑ i, f0 d (r i)) - k / 16
  have heval (x : Space d) (hx : ‖x‖ = 1) :
      eval (fun i => x i) p₁ = (∑ i, f1 d (r i) * H1 ⟪x, u i⟫_ℝ) ∧
      eval (fun i => x i) p₂ = (∑ i, f2 d (r i) * H2 d ⟪x, u i⟫_ℝ) ∧
      eval (fun i => x i) p₃ = (∑ i, f3 (r i) * H3 d ⟪x, u i⟫_ℝ) ∧
      eval (fun i => x i) p₄ = (∑ i, f4 (r i) * H4 d ⟪x, u i⟫_ℝ) := by
    simp only [p₁, p₂, p₃, p₄, map_sum, map_mul, eval_C,
      (eval_Z_on_sphere x (u _) hx).1, (eval_Z_on_sphere x (u _) hx).2.1,
      (eval_Z_on_sphere x (u _) hx).2.2.1, (eval_Z_on_sphere x (u _) hx).2.2.2, and_self]
  have hvanish (x : Space d) (hx : ‖x‖ = 1) :
      eval (fun i => x i) (C (-4) * p₁ + C 6 * p₂ + C (-4) * p₃ + p₄ + C c) = 0 := by
    obtain ⟨he₁, he₂, he₃, he₄⟩ := heval x hx
    have hk := h x hx
    simp_rw [distance_expansion hd hx (hu _), ← Finset.mul_sum] at hk
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum] at hk
    simp only [map_add, map_mul, eval_C, he₁, he₂, he₃, he₄, c]
    linarith
  have hh₁ : p₁.IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ fun i _ => (homogeneous_Z₁ (u i)).C_mul _
  have hh₂ : p₂.IsHomogeneous 2 :=
    IsHomogeneous.sum _ _ _ fun i _ => (homogeneous_Z₂ (u i)).C_mul _
  have hh₃ : p₃.IsHomogeneous 3 :=
    IsHomogeneous.sum _ _ _ fun i _ => (homogeneous_Z₃ (u i)).C_mul _
  have hh₄ : p₄.IsHomogeneous 4 :=
    IsHomogeneous.sum _ _ _ fun i _ => (homogeneous_Z₄ (u i)).C_mul _
  have hl₁ : lap p₁ = 0 := by simp [p₁, harmonic_Z₁]
  have hl₂ : lap p₂ = 0 := by simp [p₂, harmonic_Z₂ hd _ (hu _)]
  have hl₃ : lap p₃ = 0 := by simp [p₃, harmonic_Z₃ _ (hu _)]
  have hl₄ : lap p₄ = 0 := by simp [p₄, harmonic_Z₄ _ (hu _)]
  obtain ⟨hp₁, hp₂, hp₃, hp₄, _⟩ := separate hd
    (hh₁.C_mul (-4)) (hh₂.C_mul 6) (hh₃.C_mul (-4)) hh₄
    (by simp [hl₁]) (by simp [hl₂]) (by simp [hl₃]) hl₄ hvanish
  have hz₁ : p₁ = 0 := eq_zero_of_C_mul (by norm_num : (-4 : ℝ) ≠ 0) hp₁
  have hz₂ : p₂ = 0 := eq_zero_of_C_mul (by norm_num : (6 : ℝ) ≠ 0) hp₂
  have hz₃ : p₃ = 0 := eq_zero_of_C_mul (by norm_num : (-4 : ℝ) ≠ 0) hp₃
  intro x hx
  simpa only [WeightedZonalMoments, hz₁, hz₂, hz₃, hp₄, map_zero, eq_comm (a := (0 : ℝ))] using heval x hx

private theorem exists_unit_polar {d : ℕ} (hd : 0 < d) (v : Space d) :
    ∃ u : Space d, ‖u‖ = 1 ∧ v = ‖v‖ • u := by
  by_cases hv : v = 0
  · let i : Fin d := ⟨0, hd⟩
    refine ⟨PiLp.single 2 i 1, ?_, by simp [hv]⟩
    rw [PiLp.norm_single]
    norm_num
  · have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    · rw [smul_smul, mul_inv_cancel₀ hn, one_smul]

/-- A centered and scaled finite distance potential gives four zonal identities at every
unit test direction. The radii are relative to the radius of the testing sphere. -/
theorem sphere_zonal_rows {d : ℕ} (hd : 0 < d) {ι : Type*} [Fintype ι]
    (a : ι → Space d) (center : Space d) {radius : ℝ} (hr : 0 < radius) (k : ℝ)
    (h : ∀ x : Space d, ‖x - center‖ = radius → ∑ i, ‖x - a i‖ ^ 8 = k) :
    ∃ u : ι → Space d, (∀ i, ‖u i‖ = 1) ∧
      (∀ i, a i - center = ‖a i - center‖ • u i) ∧
      ∀ x : Space d, ‖x‖ = 1 →
        WeightedZonalMoments (d : ℝ) Finset.univ (fun i => ‖a i - center‖ / radius)
          (fun i => ⟪x, u i⟫_ℝ) := by
  choose u hu hpolar using fun i => exists_unit_polar hd (a i - center)
  refine ⟨u, hu, hpolar, unit_zonal_rows hd _ u hu (k / radius ^ 8) ?_⟩
  intro x hx
  have htest : ‖center + radius • x - center‖ = radius := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hx, mul_one]
  have hdist (i : ι) :
      center + radius • x - a i =
      radius • (x - (‖a i - center‖ / radius) • u i) := by
    rw [smul_sub, smul_smul, mul_div_cancel₀ _ hr.ne', ← hpolar i]
    abel
  have hsum := h _ htest
  simp only [hdist, norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_pow,
    ← Finset.mul_sum] at hsum
  exact (eq_div_iff (pow_ne_zero 8 hr.ne')).mpr (by simpa only [mul_comm] using hsum)

end D5.S3.Geometry.Distances.KhandhawitEighthPower.HarmonicExtraction
