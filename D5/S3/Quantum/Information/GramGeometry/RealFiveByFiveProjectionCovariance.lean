/- GID: D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveProjectionCovariance
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:kernel-checked-matrix-proof)
   anchors: []
   utility: none
   digest: Two-sided contraction defects and projected covariance bounds. -/

import D5.S3.QuantumBounds.SpectralTracePrefix
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveProjectionCovariance

section

set_option autoImplicit false

open scoped RealInnerProductSpace

/-- A lower bound valid at every positive parameter transfers to the optimal bound,
including when an infimum occurs only at a limiting endpoint. -/
private theorem le_two_sqrt_mul_of_forall_div_add_mul {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : ∀ s : ℝ, 0 < s → c ≤ a / s + b * s) :
    c ≤ 2 * Real.sqrt a * Real.sqrt b := by
  by_cases ha0 : a = 0
  · subst a
    simp only [Real.sqrt_zero, mul_zero, zero_mul]
    apply le_of_forall_pos_le_add
    intro ε hε
    have hp : 0 < b + 1 := by positivity
    have he := h (ε / (b + 1)) (div_pos hε hp)
    simp only [zero_div, zero_add] at he
    calc
      c ≤ b * (ε / (b + 1)) := he
      _ = (b * ε) / (b + 1) := (mul_div_assoc _ _ _).symm
      _ ≤ 0 + ε := (div_le_iff₀ hp).2 (by nlinarith)
  by_cases hb0 : b = 0
  · subst b
    simp only [Real.sqrt_zero, mul_zero]
    apply le_of_forall_pos_le_add
    intro ε hε
    have hp : 0 < a + 1 := by positivity
    have he := h ((a + 1) / ε) (div_pos hp hε)
    simp only [zero_mul, add_zero] at he
    calc
      c ≤ a / ((a + 1) / ε) := he
      _ = (a * ε) / (a + 1) := by rw [div_div_eq_mul_div]
      _ ≤ 0 + ε := (div_le_iff₀ hp).2 (by nlinarith)
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.2 (lt_of_le_of_ne ha (Ne.symm ha0))
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.2 (lt_of_le_of_ne hb (Ne.symm hb0))
  refine (h (Real.sqrt a / Real.sqrt b) (div_pos hsa hsb)).trans_eq ?_
  calc
    a / (Real.sqrt a / Real.sqrt b) + b * (Real.sqrt a / Real.sqrt b) =
        (Real.sqrt a) ^ 2 / (Real.sqrt a / Real.sqrt b) +
          (Real.sqrt b) ^ 2 * (Real.sqrt a / Real.sqrt b) := by
      rw [Real.sq_sqrt ha, Real.sq_sqrt hb]
    _ = _ := by
      field_simp
      ring

/-- The exact infimum of the scalar family after substituting s = t². -/
private theorem isGLB_div_sq_add_mul_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IsGLB ((fun t : ℝ => a / t ^ 2 + t ^ 2 * b) '' Set.Ioi 0)
      (2 * Real.sqrt a * Real.sqrt b) := by
  constructor
  · rintro _ ⟨t, ht, rfl⟩
    have ht' : 0 < t := ht
    have ht2 : 0 < t ^ 2 := pow_pos ht' _
    have hamgm :=
      two_mul_le_add_of_sq_le_mul (div_nonneg ha ht2.le)
        (mul_nonneg ht2.le hb) (r := Real.sqrt a * Real.sqrt b)
        (show (Real.sqrt a * Real.sqrt b) ^ 2 ≤ (a / t ^ 2) * (t ^ 2 * b) by
          rw [mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb]
          field_simp
          exact le_rfl)
    linarith only [hamgm]
  · intro c hc
    apply le_two_sqrt_mul_of_forall_div_add_mul ha hb
    intro s hs
    have hm : Real.sqrt s ∈ Set.Ioi (0 : ℝ) := Real.sqrt_pos.2 hs
    have hh := hc (show a / (Real.sqrt s) ^ 2 + (Real.sqrt s) ^ 2 * b ∈
      (fun t : ℝ => a / t ^ 2 + t ^ 2 * b) '' Set.Ioi 0 from ⟨Real.sqrt s, hm, rfl⟩)
    simpa only [Real.sq_sqrt hs.le, mul_comm s b] using hh

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Average the two squared contractions. The linear retained cross term cancels,
while the scalar output squares agree. -/
private theorem averaged_contraction_le_at {d b y : E} {c t : ℝ} (ht : 0 < t)
    (hplus : ‖(d + (t ^ 2 * ⟪d, b⟫) • b) + t • y‖ ^ 2 + (t * c) ^ 2 ≤
      (1 + t ^ 2) * (1 + t ^ 2 * ⟪d, b⟫ ^ 2))
    (hminus : ‖(d + (t ^ 2 * ⟪d, b⟫) • b) - t • y‖ ^ 2 + (-t * c) ^ 2 ≤
      (1 + t ^ 2) * (1 + t ^ 2 * ⟪d, b⟫ ^ 2)) :
    ‖y‖ ^ 2 + c ^ 2 + ⟪d, b⟫ ^ 2 - 1 ≤
      (1 - ‖d‖ ^ 2) / t ^ 2 + t ^ 2 * (⟪d, b⟫ ^ 2 * (1 - ‖b‖ ^ 2)) := by
  have havg :
      ‖d + (t ^ 2 * ⟪d, b⟫) • b‖ ^ 2 + t ^ 2 * ‖y‖ ^ 2 + t ^ 2 * c ^ 2 ≤
        (1 + t ^ 2) * (1 + t ^ 2 * ⟪d, b⟫ ^ 2) := by
    rw [norm_add_sq_real] at hplus
    rw [norm_sub_sq_real] at hminus
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hplus hminus
    linarith only [hplus, hminus]
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    at havg
  have hpoly :
      (‖y‖ ^ 2 + c ^ 2 + ⟪d, b⟫ ^ 2 - 1) * t ^ 2 ≤
        (1 - ‖d‖ ^ 2) + t ^ 4 * (⟪d, b⟫ ^ 2 * (1 - ‖b‖ ^ 2)) := by
    linarith only [havg]
  calc
    _ ≤ ((1 - ‖d‖ ^ 2) + t ^ 4 * (⟪d, b⟫ ^ 2 * (1 - ‖b‖ ^ 2))) / t ^ 2 :=
      (le_div_iff₀ (pow_pos ht _)).2 hpoly
    _ = _ := by field_simp

/-- Transfer the signed squared contractions to the pointwise covariance bound. -/
private theorem averaged_contraction_le {d b y : E} {c : ℝ}
    (hd : ‖d‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hplus : ∀ t : ℝ, 0 < t →
      ‖(d + (t ^ 2 * ⟪d, b⟫) • b) + t • y‖ ^ 2 + (t * c) ^ 2 ≤
        (1 + t ^ 2) * (1 + t ^ 2 * ⟪d, b⟫ ^ 2))
    (hminus : ∀ t : ℝ, 0 < t →
      ‖(d + (t ^ 2 * ⟪d, b⟫) • b) - t • y‖ ^ 2 + (-t * c) ^ 2 ≤
        (1 + t ^ 2) * (1 + t ^ 2 * ⟪d, b⟫ ^ 2)) :
    ‖y‖ ^ 2 + c ^ 2 + ⟪d, b⟫ ^ 2 - 1 ≤
      2 * Real.sqrt (1 - ‖d‖ ^ 2) * |⟪d, b⟫| * Real.sqrt (1 - ‖b‖ ^ 2) := by
  have hd' : 0 ≤ 1 - ‖d‖ ^ 2 := sub_nonneg.mpr (by simpa using pow_le_pow_left₀ (norm_nonneg d) hd 2)
  have hb' : 0 ≤ 1 - ‖b‖ ^ 2 := sub_nonneg.mpr (by simpa using pow_le_pow_left₀ (norm_nonneg b) hb 2)
  have h := (isGLB_div_sq_add_mul_sq hd' (mul_nonneg (sq_nonneg ⟪d, b⟫) hb')).2
    (show ‖y‖ ^ 2 + c ^ 2 + ⟪d, b⟫ ^ 2 - 1 ∈
      lowerBounds ((fun t : ℝ =>
        (1 - ‖d‖ ^ 2) / t ^ 2 + t ^ 2 * (⟪d, b⟫ ^ 2 * (1 - ‖b‖ ^ 2))) ''
          Set.Ioi (0 : ℝ)) from by
      rintro _ ⟨t, ht, rfl⟩
      exact averaged_contraction_le_at ht (hplus t ht) (hminus t ht))
  rw [Real.sqrt_mul (sq_nonneg ⟪d, b⟫), Real.sqrt_sq_eq_abs, ← mul_assoc] at h
  exact h

-- Staged retained block: d = D x, y = X x, scalar output = ⟪c, x⟫.
example {D X : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)}
    {x b c : EuclideanSpace ℝ (Fin 4)} {h : ℝ}
    (hdef : h = 1 - ‖D x‖ ^ 2) (hd : ‖D x‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hplus : ∀ t : ℝ, 0 < t →
      ‖(D x + (t ^ 2 * ⟪D x, b⟫) • b) + t • X x‖ ^ 2 + (t * ⟪c, x⟫) ^ 2 ≤
        (1 + t ^ 2) * (1 + t ^ 2 * ⟪D x, b⟫ ^ 2))
    (hminus : ∀ t : ℝ, 0 < t →
      ‖(D x + (t ^ 2 * ⟪D x, b⟫) • b) - t • X x‖ ^ 2 + (-t * ⟪c, x⟫) ^ 2 ≤
        (1 + t ^ 2) * (1 + t ^ 2 * ⟪D x, b⟫ ^ 2)) :
    ‖X x‖ ^ 2 + ⟪c, x⟫ ^ 2 + ⟪D x, b⟫ ^ 2 - 1 ≤
      2 * Real.sqrt h * |⟪D x, b⟫| * Real.sqrt (1 - ‖b‖ ^ 2) := by
  rw [hdef]
  exact averaged_contraction_le hd hb hplus hminus


end

section

open Matrix
open scoped BigOperators InnerProductSpace RealInnerProductSpace

/-- The two squared contraction estimates at the positive and negative displacements. -/
def SignedDisplacement {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p y b : E) (c : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t →
    ‖(p + (t ^ 2 * ⟪p, b⟫_ℝ) • b) + t • y‖ ^ 2 + (t * c) ^ 2 ≤
      (1 + t ^ 2) * (1 + t ^ 2 * ⟪p, b⟫_ℝ ^ 2) ∧
    ‖(p + (t ^ 2 * ⟪p, b⟫_ℝ) • b) - t • y‖ ^ 2 + (-t * c) ^ 2 ≤
      (1 + t ^ 2) * (1 + t ^ 2 * ⟪p, b⟫_ℝ ^ 2)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "E" => EuclideanSpace ℝ ι

private theorem diag_apply (d : ι → ℝ) (x : E) (j : ι) :
    ((diagonal d).toEuclideanLin x) j = d j * x j := by
  change (diagonal d *ᵥ x.ofLp) j = _
  rw [mulVec_diagonal]

private theorem trace_projection (W : Submodule ℝ E) (e : OrthonormalBasis (Fin 2) ℝ W)
    (C : Matrix ι ι ℝ) :
    let P : Matrix ι ι ℝ := Matrix.toEuclideanLin.symm W.starProjection.toLinearMap
    (P * C).trace = ∑ i, ⟪(e i : E), C.toEuclideanLin (e i : E)⟫_ℝ := by
  intro P
  have hmat : LinearMap.trace ℝ E (P * C).toEuclideanLin = (P * C).trace := by
    rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun ι ℝ).toBasis]
    change (Matrix.toEuclideanLin.symm (Matrix.toEuclideanLin (P * C))).trace = _
    rw [LinearEquiv.symm_apply_apply]
  have hproj : P.toEuclideanLin = W.subtype ∘ₗ W.orthogonalProjectionOnto.toLinearMap := by
    rw [show P = Matrix.toEuclideanLin.symm W.starProjection.toLinearMap from rfl,
      LinearEquiv.apply_symm_apply]
    rfl
  rw [← hmat, Matrix.toLpLin_mul_same, hproj, LinearMap.comp_assoc,
    LinearMap.trace_comp_comm' _ W.subtype, LinearMap.trace_eq_sum_inner _ e]
  exact Finset.sum_congr rfl (fun i _ =>
    W.inner_orthogonalProjectionOnto_eq_of_mem_left (e i) _)

private theorem gram_eval (A : Matrix ι ι ℝ) (x : E) :
    ⟪x, (Aᵀ * A).toEuclideanLin x⟫_ℝ = ‖A.toEuclideanLin x‖ ^ 2 := by
  rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply,
    ← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]

private theorem outer_eval (b x : E) :
    ⟪x, (vecMulVec b.ofLp b.ofLp).toEuclideanLin x⟫_ℝ = ⟪x, b⟫_ℝ ^ 2 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  change (vecMulVec b.ofLp b.ofLp *ᵥ x.ofLp) ⬝ᵥ x.ofLp = _
  rw [vecMulVec_mulVec, op_smul_eq_smul, smul_dotProduct, smul_eq_mul, pow_two]

/-- Bound the covariance trace on any real two-plane containing both borders.
The signed displacements for the retained block and its transpose are the inputs. -/
theorem covariance_projection_trace_le
    (d : ι → ℝ) (X : Matrix ι ι ℝ) (W : Submodule ℝ E)
    (hW : Module.finrank ℝ W = 2) (b c : E) (hbW : b ∈ W) (hcW : c ∈ W)
    (hd0 : ∀ j, 0 ≤ d j) (hd1 : ∀ j, d j ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) :
    let D := (diagonal d).toEuclideanLin
    let u : ℝ := ∑ j, (1 - d j ^ 2)
    let S := (1 / 2 : ℝ) • (X + Xᵀ)
    let K := (1 / 2 : ℝ) • (X - Xᵀ)
    let C := Kᵀ * K + S * S + vecMulVec b.ofLp b.ofLp + vecMulVec c.ofLp c.ofLp
    let P : Matrix ι ι ℝ := Matrix.toEuclideanLin.symm W.starProjection.toLinearMap
    u ≤ 1 →
    (∀ x : W, ‖x‖ = 1 → SignedDisplacement (D x) (X.toEuclideanLin x) b ⟪c, (x : E)⟫_ℝ) →
    (∀ x : W, ‖x‖ = 1 → SignedDisplacement (D x) (Xᵀ.toEuclideanLin x) c ⟪b, (x : E)⟫_ℝ) →
    (P * C).trace ≤ 2 + Real.sqrt u + u := by
  intro D u S K C P hu hX hXt
  classical
  let e : OrthonormalBasis (Fin 2) ℝ W := (stdOrthonormalBasis ℝ W).reindex (finCongr hW)
  let x (i : Fin 2) : E := e i
  let h (i : Fin 2) : ℝ := 1 - ‖D (x i)‖ ^ 2
  have hx (i : Fin 2) : ‖x i‖ = 1 := e.orthonormal.norm_eq_one i
  have hd (v : E) (j : ι) : (D v) j = d j * v j := diag_apply d v j
  have hweight (j : ι) : 0 ≤ 1 - d j ^ 2 :=
    sub_nonneg.mpr (by simpa using pow_le_pow_left₀ (hd0 j) (hd1 j) 2)
  have hu0 : 0 ≤ u := Finset.sum_nonneg (fun j _ => hweight j)
  have hcontract (v : E) : ‖D v‖ ≤ ‖v‖ := by
    apply le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
    simp only [EuclideanSpace.real_norm_sq_eq, hd, mul_pow]
    exact Finset.sum_le_sum fun j _ =>
      mul_le_of_le_one_left (sq_nonneg _) (sub_nonneg.mp (hweight j))
  have hh0 (i : Fin 2) : 0 ≤ h i := by
    have hv := hcontract (x i)
    rw [hx] at hv
    exact sub_nonneg.mpr (by simpa using pow_le_pow_left₀ (norm_nonneg _) hv 2)
  have projected_sq (v : E) :
      (∑ i, ⟪x i, v⟫_ℝ ^ 2) = ‖W.starProjection v‖ ^ 2 := by
    rw [show ‖W.starProjection v‖ = ‖W.orthogonalProjectionOnto v‖ from rfl]
    simpa only [x, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left] using
      e.sum_sq_inner_right (W.orthogonalProjectionOnto v)
  have in_plane_sq (v : E) (hv : v ∈ W) :
      (∑ i, ⟪x i, v⟫_ℝ ^ 2) = ‖v‖ ^ 2 := by
    rw [projected_sq, W.starProjection_eq_self_iff.mpr hv]
  have hbudget : ∑ i, h i ≤ u := by
    have hcoord (j : ι) : ∑ i, (x i j) ^ 2 ≤ 1 := by
      have hp := W.norm_starProjection_apply_le (EuclideanSpace.single j (1 : ℝ))
      rw [PiLp.norm_single, norm_one] at hp
      have hs := pow_le_pow_left₀ (norm_nonneg _) hp 2
      rw [← projected_sq] at hs
      simpa [EuclideanSpace.inner_single_right] using hs
    have hexpand (i : Fin 2) : h i = ∑ j, (1 - d j ^ 2) * (x i j) ^ 2 := by
      have hunit := congrArg (fun a : ℝ => a ^ 2) (hx i)
      rw [EuclideanSpace.real_norm_sq_eq, one_pow] at hunit
      dsimp [h]
      conv_lhs => rw [← hunit, EuclideanSpace.real_norm_sq_eq, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [hd]; ring
    calc
      ∑ i, h i = ∑ j, (1 - d j ^ 2) * ∑ i, (x i j) ^ 2 := by
        simp_rw [hexpand]
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
      _ ≤ u := Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (hweight j) (hcoord j)
  have hpair (v w : E) : ⟪D v, w⟫_ℝ = ⟪v, D w⟫_ℝ := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, hd]
    exact Finset.sum_congr rfl fun j _ => by ring
  have border_loss (v : E) (hv : v ∈ W) (hcap : ‖v‖ ≤ 1) :
      ‖v‖ ^ 2 - ‖W.starProjection (D v)‖ ^ 2 ≤ u := by
    have hmin (j : ι) : Real.sqrt (1 - u) ≤ d j := by
      apply (Real.sqrt_le_iff).2
      exact ⟨hd0 j, by
        have h := Finset.single_le_sum (f := fun j => 1 - d j ^ 2)
          (fun k _ => hweight k) (Finset.mem_univ j)
        linarith⟩
    have hlower : Real.sqrt (1 - u) * ‖v‖ ^ 2 ≤ ⟪v, D v⟫_ℝ := by
      rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, hd]
      apply Finset.sum_le_sum
      intro j _
      calc
        _ ≤ d j * (v j) ^ 2 := mul_le_mul_of_nonneg_right (hmin j) (sq_nonneg _)
        _ = _ := by ring
    have hp : ⟪v, W.starProjection (D v)⟫_ℝ = ⟪v, D v⟫_ℝ := by
      rw [← W.inner_starProjection_left_eq_right, W.starProjection_eq_self_iff.mpr hv]
    have hnorm : Real.sqrt (1 - u) * ‖v‖ ≤ ‖W.starProjection (D v)‖ := by
      by_cases hzero : ‖v‖ = 0
      · simp [hzero]
      · apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero))
        calc
          ‖v‖ * (Real.sqrt (1 - u) * ‖v‖) = Real.sqrt (1 - u) * ‖v‖ ^ 2 := by ring
          _ ≤ ⟪v, D v⟫_ℝ := hlower
          _ ≤ _ := hp ▸ real_inner_le_norm v (W.starProjection (D v))
    have hs := pow_le_pow_left₀ (by positivity : 0 ≤ Real.sqrt (1 - u) * ‖v‖) hnorm 2
    rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hu)] at hs
    have hv2 : ‖v‖ ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg _) hcap 2
    linarith only [hs, mul_le_of_le_one_right hu0 hv2]
  have orientation (Y : Matrix ι ι ℝ) (v w : E) (hw : w ∈ W) (hv : ‖v‖ ≤ 1)
      (hY : ∀ a : W, ‖a‖ = 1 →
        SignedDisplacement (D a) (Y.toEuclideanLin a) v ⟪w, (a : E)⟫_ℝ) :
      (∑ i, ‖Y.toEuclideanLin (x i)‖ ^ 2) + ‖w‖ ^ 2 +
        ‖W.starProjection (D v)‖ ^ 2 ≤ 2 + Real.sqrt u := by
    let r (i : Fin 2) : ℝ := ⟪x i, D v⟫_ℝ
    have hvdef : 0 ≤ 1 - ‖v‖ ^ 2 :=
      sub_nonneg.mpr (by simpa using pow_le_pow_left₀ (norm_nonneg _) hv 2)
    have hpoint (i : Fin 2) :
        ‖Y.toEuclideanLin (x i)‖ ^ 2 + ⟪x i, w⟫_ℝ ^ 2 + r i ^ 2 - 1 ≤
          2 * Real.sqrt (h i) * |r i| * Real.sqrt (1 - ‖v‖ ^ 2) := by
      have hsign := hY (e i) (hx i)
      have hDi := (hcontract (x i)).trans (hx i).le
      simpa only [h, r, hpair, real_inner_comm w (x i)] using
        (averaged_contraction_le hDi hv (fun t ht => (hsign t ht).1)
          (fun t ht => (hsign t ht).2))
    have hcs : (∑ i, Real.sqrt (h i) * |r i|) ≤ Real.sqrt u * ‖v‖ := by
      calc
        _ ≤ Real.sqrt (∑ i, h i) * ‖W.starProjection (D v)‖ := by
          have hs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
            (fun i => Real.sqrt (h i)) (fun i => |r i|)
          simpa only [Real.sq_sqrt (hh0 _), sq_abs, r, projected_sq, Real.sqrt_sq (norm_nonneg _)]
            using hs
        _ ≤ _ := mul_le_mul (Real.sqrt_le_sqrt hbudget)
          ((W.norm_starProjection_apply_le (D v)).trans (hcontract v)) (norm_nonneg _) (by positivity)
    have hhalf : 2 * (‖v‖ * Real.sqrt (1 - ‖v‖ ^ 2)) ≤ 1 := by
      nlinarith only [sq_nonneg (‖v‖ - Real.sqrt (1 - ‖v‖ ^ 2)), Real.sq_sqrt hvdef]
    have herr : 2 * (∑ i, Real.sqrt (h i) * |r i|) * Real.sqrt (1 - ‖v‖ ^ 2) ≤ Real.sqrt u := by
      calc
        _ ≤ 2 * (Real.sqrt u * ‖v‖) * Real.sqrt (1 - ‖v‖ ^ 2) := by
          gcongr
        _ = Real.sqrt u * (2 * (‖v‖ * Real.sqrt (1 - ‖v‖ ^ 2))) := by ring
        _ ≤ _ := mul_le_of_le_one_right (Real.sqrt_nonneg _) hhalf
    have hrhs (i : Fin 2) :
        2 * Real.sqrt (h i) * |r i| * Real.sqrt (1 - ‖v‖ ^ 2) =
          (2 * Real.sqrt (1 - ‖v‖ ^ 2)) * (Real.sqrt (h i) * |r i|) := by ring
    have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hpoint i)
    simp_rw [hrhs, ← Finset.mul_sum] at hsum
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, in_plane_sq w hw,
      show (fun i => r i ^ 2) = (fun i => ⟪x i, D v⟫_ℝ ^ 2) from rfl,
      projected_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat, mul_one] at hsum
    linarith only [hsum, herr]
  have hS : Sᵀ = S := by
    simp [S, transpose_smul, transpose_add, add_comm]
  have hplus : S + K = X := by
    ext i j
    simp [S, K]
    ring
  have hminus : S - K = Xᵀ := by
    ext i j
    simp [S, K]
    ring
  have havg (a : E) :
      ‖X.toEuclideanLin a‖ ^ 2 + ‖Xᵀ.toEuclideanLin a‖ ^ 2 =
        2 * (‖S.toEuclideanLin a‖ ^ 2 + ‖K.toEuclideanLin a‖ ^ 2) := by
    calc
      _ = ‖(S + K).toEuclideanLin a‖ ^ 2 + ‖(S - K).toEuclideanLin a‖ ^ 2 := by
        rw [hplus, hminus]
      _ = _ := by
        simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
          norm_add_sq_real, norm_sub_sq_real]
        ring
  have htrace : (P * C).trace =
      (∑ i, (‖S.toEuclideanLin (x i)‖ ^ 2 + ‖K.toEuclideanLin (x i)‖ ^ 2)) +
        ‖b‖ ^ 2 + ‖c‖ ^ 2 := by
    rw [trace_projection W e]
    change (∑ i, ⟪x i, C.toEuclideanLin (x i)⟫_ℝ) = _
    have hSS : S * S = Sᵀ * S := congrArg (· * S) hS.symm
    simp only [C, hSS, map_add, LinearMap.add_apply, inner_add_right,
      gram_eval, outer_eval, Finset.sum_add_distrib, in_plane_sq b hbW, in_plane_sq c hcW]
    ring
  have hnorms := congrArg (fun f : Fin 2 → ℝ => ∑ i, f i) (funext (fun i => havg (x i)))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hnorms
  rw [htrace, Finset.sum_add_distrib]
  linarith only [hnorms, orientation X b c hcW hb hX, orientation Xᵀ c b hbW hc hXt,
    border_loss b hbW hb, border_loss c hcW hc]


end

section

set_option autoImplicit false

open Matrix
open scoped BigOperators RealInnerProductSpace

namespace SymmetricDefect

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def sqNorm (x : ι → ℝ) : ℝ := x ⬝ᵥ x

private theorem trace_on_basis (A : Matrix ι ι ℝ)
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) :
    (∑ i, (b i).ofLp ⬝ᵥ (A *ᵥ (b i).ofLp)) = A.trace := by
  have h := LinearMap.trace_eq_sum_inner A.toEuclideanLin b
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
  rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun ι ℝ).toBasis] at h
  change (Matrix.toEuclideanLin.symm (Matrix.toEuclideanLin A)).trace =
    ∑ i, (A *ᵥ (b i).ofLp) ⬝ᵥ (b i).ofLp at h
  simpa only [LinearEquiv.symm_apply_apply, dotProduct_comm] using h.symm

private theorem diagonal_pairing (d x : ι → ℝ) :
    x ⬝ᵥ (diagonal d *ᵥ x) = ∑ i, d i * x i ^ 2 := by
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl (fun i _ => by ring)

omit [DecidableEq ι] in
private theorem pointwise_bound (p x k : ι → ℝ) (s h r c mSq L : ℝ)
    (hx : sqNorm x = 1) (hh : 0 ≤ h)
    (hL : L ≤ (p ⬝ᵥ x)^2) (hm : mSq ≤ sqNorm k)
    (hplus : (p ⬝ᵥ (s • x + k))^2 ≤ h * (1 - sqNorm (s • x + k) - c^2))
    (hminus : (p ⬝ᵥ (s • x - k))^2 ≤ h * (1 - sqNorm (s • x - k) - r^2)) :
    L * s^2 ≤ h * (1 - mSq) := by
  have hlin : (p ⬝ᵥ (s • x + k))^2 + (p ⬝ᵥ (s • x - k))^2 =
      2 * ((p ⬝ᵥ x)^2 * s^2 + (p ⬝ᵥ k)^2) := by
    simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    ring
  have hpar : sqNorm (s • x + k) + sqNorm (s • x - k) =
      2 * (s^2 + sqNorm k) := by
    unfold sqNorm at hx ⊢
    simp only [add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hx]
    ring
  have havg := add_le_add hplus hminus
  have hrhs : h * (1 - sqNorm (s • x + k) - c^2) + h * (1 - sqNorm (s • x - k) - r^2) =
      2 * h * (1 - s^2 - sqNorm k) - h * c^2 - h * r^2 := by
    calc
      _ = h * (2 - (sqNorm (s • x + k) + sqNorm (s • x - k)) - c^2 - r^2) := by ring
      _ = _ := by rw [hpar]; ring
  rw [hlin, hrhs] at havg
  have hmain : (p ⬝ᵥ x)^2 * s^2 ≤ h * (1 - mSq) := by
    linarith only [havg, sq_nonneg (p ⬝ᵥ k), mul_nonneg hh (sq_nonneg c),
      mul_nonneg hh (sq_nonneg r), mul_nonneg hh (sq_nonneg s), mul_le_mul_of_nonneg_left hm hh]
  exact (mul_le_mul_of_nonneg_right hL (sq_nonneg s)).trans hmain

/-- The retained symmetric Frobenius bound from the two coefficient defect estimates. -/
theorem symmetric_frobenius_sq_le
    (d : ι → ℝ) (X : Matrix ι ι ℝ) (b c : ι → ℝ) (mSq : ℝ)
    (hd0 : ∀ j, 0 ≤ d j) (hd1 : ∀ j, d j ≤ 1) :
    let D := diagonal d
    let H := (1 : Matrix ι ι ℝ) - D * D
    let u := H.trace
    let S := (1 / 2 : ℝ) • (X + Xᵀ)
    let K := (1 / 2 : ℝ) • (X - Xᵀ)
    u < 1 →
    (∀ x : ι → ℝ, x ⬝ᵥ x = 1 → mSq ≤ (K *ᵥ x) ⬝ᵥ (K *ᵥ x)) →
    (∀ x : ι → ℝ, x ⬝ᵥ x = 1 →
      ((D *ᵥ x) ⬝ᵥ (X *ᵥ x))^2 ≤
        (x ⬝ᵥ (H *ᵥ x)) * (1 - (X *ᵥ x) ⬝ᵥ (X *ᵥ x) - (c ⬝ᵥ x)^2)) →
    (∀ x : ι → ℝ, x ⬝ᵥ x = 1 →
      ((D *ᵥ x) ⬝ᵥ (Xᵀ *ᵥ x))^2 ≤
        (x ⬝ᵥ (H *ᵥ x)) * (1 - (Xᵀ *ᵥ x) ⬝ᵥ (Xᵀ *ᵥ x) - (b ⬝ᵥ x)^2)) →
    (∑ i, ∑ j, S i j ^ 2) ≤ (u / (1 - u)) * (1 - mSq) := by
  intro D H u S K hu hm hplus hminus
  have hS : S.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [S, Matrix.transpose_smul, Matrix.transpose_add, add_comm]
  have hSK : S + K = X := by
    ext i j
    simp [S, K]
    ring
  have hST : S - K = Xᵀ := by
    ext i j
    simp [S, K]
    ring
  have hH : H = diagonal (fun j => 1 - d j ^ 2) := by
    change (1 : Matrix ι ι ℝ) - diagonal d * diagonal d = _
    rw [diagonal_mul_diagonal, ← diagonal_one, ← diagonal_sub]
    simp only [pow_two]
  have hdSq (j : ι) : 0 ≤ 1 - d j ^ 2 := by
    have h := (sq_le_sq₀ (hd0 j) zero_le_one).2 (hd1 j)
    linarith
  have hDfloor (j : ι) : Real.sqrt (1 - u) ≤ d j := by
    have hsum : 1 - d j ^ 2 ≤ u := by
      dsimp only [u]
      rw [hH, Matrix.trace_diagonal]
      exact Finset.single_le_sum (fun i _ => hdSq i) (Finset.mem_univ j)
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (hd0 j)).1
    rw [Real.sq_sqrt (sub_nonneg.mpr hu.le)]
    linarith
  let e := hS.eigenvectorBasis
  let v (i : ι) := (e i).ofLp
  let σ := hS.eigenvalues
  have hv (i : ι) : sqNorm (v i) = 1 := by
    have h := congrArg (fun r : ℝ => r ^ 2) (e.norm_eq_one i)
    rw [EuclideanSpace.real_norm_sq_eq, one_pow] at h
    simpa only [sqNorm, dotProduct, pow_two] using h
  have heig (i : ι) : S *ᵥ v i = σ i • v i := hS.mulVec_eigenvectorBasis i
  have hlocal (i : ι) :
      (1 - u) * σ i ^ 2 ≤ (v i ⬝ᵥ (H *ᵥ v i)) * (1 - mSq) := by
    have hn : 0 ≤ v i ⬝ᵥ (H *ᵥ v i) := by
      rw [hH, diagonal_pairing]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (hdSq j) (sq_nonneg _)
    have hpair : Real.sqrt (1 - u) ≤ (D *ᵥ v i) ⬝ᵥ v i := by
      rw [dotProduct_comm (D *ᵥ v i), show D = diagonal d by rfl, diagonal_pairing]
      have hv' : (∑ j, v i j ^ 2) = 1 := by simpa only [sqNorm, dotProduct, pow_two] using hv i
      calc
        Real.sqrt (1 - u) = ∑ j, Real.sqrt (1 - u) * v i j ^ 2 := by
          rw [← Finset.mul_sum, hv', mul_one]
        _ ≤ _ := Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_right (hDfloor j) (sq_nonneg _)
    have hL : 1 - u ≤ ((D *ᵥ v i) ⬝ᵥ v i)^2 := by
      have hh := (sq_le_sq₀ (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans hpair)).2 hpair
      simpa only [Real.sq_sqrt (sub_nonneg.mpr hu.le)] using hh
    have hp := hplus (v i) (hv i)
    have ht := hminus (v i) (hv i)
    rw [← hSK, add_mulVec, heig i] at hp
    rw [← hST, sub_mulVec, heig i] at ht
    exact pointwise_bound (D *ᵥ v i) (v i) (K *ᵥ v i) (σ i) _ (b ⬝ᵥ v i) (c ⬝ᵥ v i)
      mSq (1 - u) (hv i) hn hL (hm (v i) (hv i)) hp ht
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hlocal i
  rw [← Finset.mul_sum, ← Finset.sum_mul, trace_on_basis H e] at hsum
  have henergy : (∑ i, ∑ j, S i j ^ 2) = ∑ i, σ i ^ 2 := by
    have hSt : Sᵀ = S := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.eq
    calc
      _ = (Sᵀ * S).trace := by
        rw [Matrix.trace]
        simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, pow_two]
        exact Finset.sum_comm
      _ = _ := by
        rw [hSt, ← pow_two]
        exact D5.S3.QuantumBounds.SpectralTracePrefix.trace_sq_eq_sum_eigenvalue_sq hS
  rw [henergy]
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hu), mul_comm]
  exact hsum

end SymmetricDefect

end

end D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveProjectionCovariance
