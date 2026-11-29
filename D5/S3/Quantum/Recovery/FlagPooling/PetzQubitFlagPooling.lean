/- GID: D5/S3/Quantum/Recovery/FlagPooling/PetzQubitFlagPooling
   generality: G
   mirror-B: D5/B/S3/Quantum/Recovery/FlagPooling/PetzQubitFlagPooling
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Rigidity and quantitative norm bounds for actual positive-root qubit flag pooling. -/

import D5.S3.Quantum.Recovery.FlagPooling.PetzQubitFlagPoolingBasic
import OmegaBuild.Commands

/-! Rigidity and norm bounds for the actual qubit flag-pooling defect. -/

compile_only_with_mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder InnerProductSpace
open D5.S3.Quantum.Measurement.FourQubitParentConstruction (B_formula_core scalarB)
open D5.S3.Quantum.Information.ActualPureQubitCostInfimum
  (bloch blochMatrix bloch_blochMatrix bloch_geometry_of_isHermitian)
open D5.S3.Quantum.Foundation.FiniteTraceDistance (traceNorm)

namespace D5.S3.Quantum.Recovery.PetzQubitFlagPooling

open Internal
  (lengthSq_norm weight_nonneg weight_zero vector_zero lengthSq_nonneg
    denom_pos denom_nonneg denom_zero pooled_psd pooled_weight pooled_vector
    pooled_zero totalDenom_pos blochVariance_nonneg)

section Proportionality

variable {ι : Type*} [Fintype ι]

private theorem lengthSq_eq_zero {x : Vec} (hx : lengthSq x = 0) : x = 0 := by
  rw [lengthSq_norm] at hx
  have h : WithLp.toLp 2 x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hx)
  exact (WithLp.toLp_eq_zero 2).mp h

private theorem real_scale_weight (c : ℝ) (S : Qubit) :
    weight ((c : ℂ) • S) = c * weight S := by
  simp [weight, Matrix.trace_smul, Complex.mul_re]

private theorem real_scale_vector (c : ℝ) (S : Qubit) :
    vector ((c : ℂ) • S) = c • vector S := by
  funext k
  fin_cases k <;> simp [vector, bloch, Complex.mul_re, Complex.mul_im] <;> ring

private theorem real_scale_radial (c : ℝ) (hc : 0 ≤ c) (S : Qubit) :
    radial ((c : ℂ) • S) = c * radial S := by
  rw [radial, real_scale_weight, real_scale_vector, lengthSq,
    smul_dotProduct, dotProduct_smul]
  change Real.sqrt ((c * weight S) ^ 2 - c * (c * lengthSq (vector S))) = _
  rw [show (c * weight S) ^ 2 - c * (c * lengthSq (vector S)) =
    c ^ 2 * (weight S ^ 2 - lengthSq (vector S)) by ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc] <;> rfl

/-- All blocks lie on the same positive matrix ray, with the natural weights
    given by their traces. Zero blocks are included in the identity. -/
def proportional (S : ι → Qubit) : Prop :=
  ∀ j, S j = ((weight (S j) / weight (pooled S) : ℝ) : ℂ) • pooled S

/-- Strict concavity equality for the denominators, in actual matrix form. -/
theorem denom_gap_zero_iff (S : ι → Qubit) (hS : ∀ j, (S j).PosSemidef) :
    denom (pooled S) = totalDenom S ↔ proportional S := by
  by_cases hw : weight (pooled S) = 0
  · have hz := pooled_zero hS hw
    have hp := weight_zero (pooled_psd S hS) hw
    simp [proportional, hz, hp, totalDenom, denom, radial, weight,
      vector_zero, lengthSq]
  have hwpos := lt_of_le_of_ne (weight_nonneg (pooled_psd S hS)) (Ne.symm hw)
  constructor
  · intro he
    have hv : blochVariance S = 0 := by
      have h := denom_gap_ge_variance S hS
      rw [he, sub_self] at h
      linarith [blochVariance_nonneg S hS]
    have hj := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => mul_nonneg (weight_nonneg (hS j)) (lengthSq_nonneg _))).mp hv
    intro j
    by_cases hjw : weight (S j) = 0
    · rw [hjw]
      simpa using weight_zero (hS j) hjw
    · have hvj := (mul_eq_zero.mp (hj j (Finset.mem_univ j))).resolve_left hjw
      have heq : (weight (S j))⁻¹ • vector (S j) =
          (weight (pooled S))⁻¹ • vector (pooled S) :=
        sub_eq_zero.mp (lengthSq_eq_zero hvj)
      have hvj' : vector (S j) =
          (weight (S j) / weight (pooled S)) • vector (pooled S) := by
        have h := congrArg (fun x : Vec => weight (S j) • x) heq
        simpa only [smul_smul, mul_inv_cancel₀ hjw, one_smul, ← div_eq_mul_inv] using h
      have hjrepr := (bloch_geometry_of_isHermitian (S j) (hS j).isHermitian).1
      have hprepr := (bloch_geometry_of_isHermitian (pooled S)
        (pooled_psd S hS).isHermitian).1
      calc
        S j = blochMatrix (weight (S j)) (WithLp.toLp 2 (vector (S j))) := by
          simpa [weight, vector] using hjrepr
        _ = ((weight (S j) / weight (pooled S) : ℝ) : ℂ) • pooled S := by
          change pooled S = blochMatrix (weight (pooled S))
            (WithLp.toLp 2 (vector (pooled S))) at hprepr
          set c : ℝ := weight (S j) / weight (pooled S)
          have hweight : c * weight (pooled S) = weight (S j) := div_mul_cancel₀ _ hw
          have hscaled := congrArg (fun A : Qubit => (c : ℂ) • A) hprepr
          rw [hscaled, hvj', ← hweight]
          ext i k
          fin_cases i <;> fin_cases k <;> apply Complex.ext <;>
            simp [blochMatrix, Complex.mul_re, Complex.mul_im] <;> ring

  · intro he
    have hq (j : ι) :
        radial (S j) = (weight (S j) / weight (pooled S)) * radial (pooled S) := by
      conv_lhs => rw [he j]
      exact real_scale_radial _ (div_nonneg (weight_nonneg (hS j)) hwpos.le) _
    have hsum : (∑ j, radial (S j)) = radial (pooled S) := by
      simp_rw [hq, ← Finset.sum_mul, ← Finset.sum_div, ← pooled_weight,
        div_self hw, one_mul]
    simp only [denom, totalDenom]
    rw [Finset.sum_add_distrib, ← pooled_weight, hsum]

end Proportionality

/-- All two-by-two minors of the pair of Bloch vectors vanish. -/
def parallel (v m : Vec) : Prop := ∀ i j : Fin 3, v i * m j = v j * m i

private def wedgeSq (v m : Vec) : ℝ :=
  (v 0 * m 1 - v 1 * m 0) ^ 2 +
  (v 0 * m 2 - v 2 * m 0) ^ 2 +
  (v 1 * m 2 - v 2 * m 1) ^ 2

private theorem wedge_nonneg (v m : Vec) : 0 ≤ wedgeSq v m := by
  unfold wedgeSq
  positivity

private theorem parallel_of_minors {v m : Vec}
    (h01 : v 0 * m 1 = v 1 * m 0) (h02 : v 0 * m 2 = v 2 * m 0)
    (h12 : v 1 * m 2 = v 2 * m 1) : parallel v m := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    first | rfl | exact h01 | exact h02 | exact h12 | exact h01.symm | exact h02.symm | exact h12.symm

private theorem wedge_zero_iff (v m : Vec) : wedgeSq v m = 0 ↔ parallel v m := by
  constructor
  · intro h
    have h01 : v 0 * m 1 = v 1 * m 0 := by
      apply sub_eq_zero.mp
      apply sq_eq_zero_iff.mp
      unfold wedgeSq at h
      linarith only [h, sq_nonneg (v 0 * m 1 - v 1 * m 0), sq_nonneg (v 0 * m 2 - v 2 * m 0),
        sq_nonneg (v 1 * m 2 - v 2 * m 1)]
    have h02 : v 0 * m 2 = v 2 * m 0 := by
      apply sub_eq_zero.mp
      apply sq_eq_zero_iff.mp
      unfold wedgeSq at h
      linarith only [h, sq_nonneg (v 0 * m 2 - v 2 * m 0), sq_nonneg (v 0 * m 1 - v 1 * m 0),
        sq_nonneg (v 1 * m 2 - v 2 * m 1)]
    have h12 : v 1 * m 2 = v 2 * m 1 := by
      apply sub_eq_zero.mp
      apply sq_eq_zero_iff.mp
      unfold wedgeSq at h
      linarith only [h, sq_nonneg (v 1 * m 2 - v 2 * m 1), sq_nonneg (v 0 * m 1 - v 1 * m 0),
        sq_nonneg (v 0 * m 2 - v 2 * m 0)]
    exact parallel_of_minors h01 h02 h12
  · intro h
    simp [wedgeSq, h 0 1, h 0 2, h 1 2]

private theorem parallel_smul (v m : Vec) (h : parallel v m) (c : ℝ) :
    parallel (c • v) m := by
  intro i j
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, h i j]

private theorem parallel_sub (v u m : Vec) (hv : parallel v m) (hu : parallel u m) :
    parallel (v - u) m := by
  intro i j
  simp only [Pi.sub_apply, sub_mul, hv i j, hu i j]

private theorem parallel_add (v u m : Vec) (hv : parallel v m) (hu : parallel u m) :
    parallel (v + u) m := by
  intro i j
  simp only [Pi.add_apply, add_mul, hv i j, hu i j]

private theorem matrix_parallel_iff (w m0 : ℝ) (v m : Vec) :
    Commute (blochMatrix w (WithLp.toLp 2 v)) (scalarB m0 (WithLp.toLp 2 m)) ↔
      parallel v m := by
  constructor
  · intro h
    have ha := congrArg (fun A : Qubit => (A 0 0).im) h.eq
    have hb := congrArg (fun A : Qubit => (A 0 1).re) h.eq
    have hc := congrArg (fun A : Qubit => (A 0 1).im) h.eq
    simp [blochMatrix, scalarB, B_formula_core, Matrix.mul_apply,
      Matrix.one_apply, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im] at ha hb hc
    exact parallel_of_minors (by nlinarith only [ha]) (by nlinarith only [hb])
      (by nlinarith only [hc])
  · intro h
    have ha := h 0 1
    have hb := h 0 2
    have hc := h 1 2
    change blochMatrix w (WithLp.toLp 2 v) * scalarB m0 (WithLp.toLp 2 m) =
      scalarB m0 (WithLp.toLp 2 m) * blochMatrix w (WithLp.toLp 2 v)
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [blochMatrix, scalarB, B_formula_core, Matrix.mul_apply,
        Matrix.one_apply, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im] <;>
      nlinarith

/-- The alignment condition is precisely commutation of the two complex
    Hermitian qubit matrices, with no assumption on the likelihood's spectrum. -/
theorem commute_iff_parallel (S : Qubit) (hS : S.IsHermitian) (m0 : ℝ) (m : Vec) :
    Commute S (scalarB m0 (WithLp.toLp 2 m)) ↔ parallel (vector S) m := by
  have h := matrix_parallel_iff (weight S) m0 (vector S) m
  simpa [weight, vector, ← (bloch_geometry_of_isHermitian S hS).1] using h

private theorem complement_outer_quadratic (v m : Vec) :
    m ⬝ᵥ (complement (vecMulVec v v) *ᵥ m) = wedgeSq v m := by
  rw [complement, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.trace_vecMulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul, dotProduct_sub,
    dotProduct_smul, dotProduct_smul]
  simp [wedgeSq, dotProduct, Fin.sum_univ_three]
  ring

/-- The transverse quadratic form as a real-linear functional of the covariance. -/
private def transverseForm (m : Vec) : Covariance →ₗ[ℝ] ℝ where
  toFun C := m ⬝ᵥ (complement C *ᵥ m)
  map_add' C D := by
    simp only [complement, Matrix.trace_add, add_smul, Matrix.sub_mulVec,
      Matrix.add_mulVec, dotProduct_sub, dotProduct_add]
    ring
  map_smul' c C := by
    simp only [complement, Matrix.trace_smul, Matrix.sub_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      RingHom.id_apply]
    ring

section Equality

variable {ι : Type*} [Fintype ι]

private theorem transverse_quadratic_decomposition (S : ι → Qubit)
    (hS : ∀ j, (S j).PosSemidef) (hw : 0 < weight (pooled S)) (m : Vec) :
    m ⬝ᵥ (transverse S *ᵥ m) =
      (∑ j, denom (S j) * wedgeSq
        ((denom (S j))⁻¹ • vector (S j) -
          (totalDenom S)⁻¹ • vector (pooled S)) m) +
        ((denom (pooled S) - totalDenom S) /
          (totalDenom S * denom (pooled S))) * wedgeSq (vector (pooled S)) m := by
  change transverseForm m (covariance S) = _
  rw [covariance_decomposition S hS hw, map_add, map_sum]
  simp only [map_smul, smul_eq_mul]
  simp_rw [show ∀ v : Vec, transverseForm m (vecMulVec v v) = wedgeSq v m
    from fun v => complement_outer_quadratic v m]

/-- Equality in the actual pooling identity is exactly proportional reference
    blocks or commutation of every block with the likelihood. -/
theorem actual_pooling_zero_iff (S : ι → Qubit) (hS : ∀ j, (S j).PosSemidef)
    (m0 : ℝ) (m : Vec) :
    defect S (scalarB m0 (WithLp.toLp 2 m)) = 0 ↔
      proportional S ∨ ∀ j, Commute (S j) (scalarB m0 (WithLp.toLp 2 m)) := by
  by_cases hw : weight (pooled S) = 0
  · rw [zero_weight_defect S hS hw]
    have hz := pooled_zero hS hw
    have hp := weight_zero (pooled_psd S hS) hw
    simp [proportional, hz, hp]
  by_cases hm : m = 0
  · subst m
    have hM : scalarB m0 (WithLp.toLp 2 (0 : Vec)) = (m0 : ℂ) • (1 : Qubit) := by
      rw [scalarB, B_formula_core]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    refine iff_of_true ?_ (Or.inr fun j => ?_)
    · rw [hM, actual_pooling_scalar S hS]
    · exact (commute_iff_parallel _ (hS j).isHermitian m0 0).mpr (by simp [parallel])
  have hp := lt_of_le_of_ne (weight_nonneg (pooled_psd S hS)) (Ne.symm hw)
  have hd := denom_pos hp
  have hD := totalDenom_pos hS hp
  let a := (denom (pooled S) - totalDenom S) / (totalDenom S * denom (pooled S))
  let b (j : ι) : Vec :=
    (denom (S j))⁻¹ • vector (S j) - (totalDenom S)⁻¹ • vector (pooled S)
  have hn (j : ι) : 0 ≤ denom (S j) * wedgeSq (b j) m :=
    mul_nonneg (denom_nonneg (hS j)) (wedge_nonneg _ _)
  have hdecomp := transverse_quadratic_decomposition S hS hp m
  change m ⬝ᵥ (transverse S *ᵥ m) =
    (∑ j, denom (S j) * wedgeSq (b j) m) + a * wedgeSq (vector (pooled S)) m at hdecomp
  have hz : defect S (scalarB m0 (WithLp.toLp 2 m)) = 0 ↔
      transverse S *ᵥ m = 0 := by
    rw [actual_pooling_scalarB S hS]
    constructor
    · intro h
      have hv := congrArg vector h
      rw [vector_zero] at hv
      simpa [vector, bloch_blochMatrix] using hv
    · intro h
      simp [h, blochMatrix]
      <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp
  rw [hz]
  constructor
  · intro he
    by_cases hg : denom (pooled S) = totalDenom S
    · exact Or.inl ((denom_gap_zero_iff S hS).mp hg)
    · right
      have hgap := lt_of_le_of_ne (totalDenom_le S hS) (Ne.symm hg)
      have ha : 0 < a := div_pos (sub_pos.mpr hgap) (mul_pos hD hd)
      rw [he, dotProduct_zero] at hdecomp
      have htail : a * wedgeSq (vector (pooled S)) m = 0 := by
        linarith [Finset.sum_nonneg (s := Finset.univ) (fun j _ => hn j),
          mul_nonneg ha.le (wedge_nonneg (vector (pooled S)) m)]
      have hV := (wedge_zero_iff _ _).mp ((mul_eq_zero.mp htail).resolve_left ha.ne')
      have hsum : (∑ j, denom (S j) * wedgeSq (b j) m) = 0 := by linarith
      have hterms := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn j)).mp hsum
      intro j
      apply (commute_iff_parallel _ (hS j).isHermitian _ _).mpr
      by_cases hj : denom (S j) = 0
      · simp [parallel, denom_zero (hS j) hj, vector_zero]
      · have hb := (wedge_zero_iff _ _).mp ((mul_eq_zero.mp
          (hterms j (Finset.mem_univ _))).resolve_left hj)
        have h := parallel_add _ _ m hb (parallel_smul _ _ hV (totalDenom S)⁻¹)
        change parallel ((denom (S j))⁻¹ • vector (S j) -
          (totalDenom S)⁻¹ • vector (pooled S) +
          (totalDenom S)⁻¹ • vector (pooled S)) m at h
        rw [sub_add_cancel] at h
        simpa [smul_smul, mul_inv_cancel₀ hj] using
          parallel_smul _ _ h (denom (S j))
  · rintro (hprop | hcomm)
    · have hgap := (denom_gap_zero_iff S hS).mpr hprop
      have ht : (covariance S).trace = 0 := by rw [covariance_trace S hS, hgap, sub_self]
      have hc := (covariance_psd S hS).trace_eq_zero_iff.mp ht
      simp [transverse, complement, hc]
    · have hv (j : ι) := (commute_iff_parallel _ (hS j).isHermitian _ _).mp (hcomm j)
      have hV : parallel (vector (pooled S)) m := by
        intro i k
        rw [pooled_vector, Finset.sum_apply, Finset.sum_apply]
        simp_rw [Finset.sum_mul, hv _ i k]
      have hb (j : ι) : parallel (b j) m :=
        parallel_sub _ _ _ (parallel_smul _ _ (hv j) _)
          (parallel_smul _ _ hV _)
      apply (transverse_psd S hS).dotProduct_mulVec_zero_iff.mp
      change m ⬝ᵥ (transverse S *ᵥ m) = 0
      have hzero (j : ι) := (wedge_zero_iff _ _).mpr (hb j)
      rw [hdecomp]
      simp [hzero, (wedge_zero_iff _ _).mpr hV]

end Equality

section Bounds

variable {ι : Type*} [Fintype ι]

/-- The transverse trace in a unit direction. -/
def perpendicularTrace (S : ι → Qubit) (u : Vec) : ℝ :=
  ((1 - vecMulVec u u) * covariance S).trace

private theorem trace_outer_mul (u : Vec) (C : Covariance) :
    (vecMulVec u u * C).trace = u ⬝ᵥ (C *ᵥ u) := by
  rw [Matrix.trace_mul_comm, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]

/-- The transverse trace is the quadratic form of the complement. -/
theorem perpendicularTrace_eq (S : ι → Qubit) (u : Vec)
    (hu : ‖WithLp.toLp 2 u‖ = 1) :
    perpendicularTrace S u = u ⬝ᵥ (transverse S *ᵥ u) := by
  have hs : lengthSq u = 1 := by rw [lengthSq_norm, hu]; norm_num
  unfold perpendicularTrace transverse complement
  rw [sub_mul, one_mul, Matrix.trace_sub, trace_outer_mul,
    Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul]
  change (covariance S).trace - u ⬝ᵥ (covariance S *ᵥ u) =
    (covariance S).trace * lengthSq u - u ⬝ᵥ (covariance S *ᵥ u)
  rw [hs, mul_one]

/-- The real-matrix polynomial H^2 ≤ (tr C) H. -/
theorem transverse_square_bound (S : ι → Qubit) (hS : ∀ j, (S j).PosSemidef) :
    ((denom (pooled S) - totalDenom S) • transverse S -
      transverse S * transverse S).PosSemidef := by
  let C := covariance S
  let H := transverse S
  have hC : C.PosSemidef := covariance_psd S hS
  have hH : H.PosSemidef := transverse_psd S hS
  have hcomm : Commute C H := by
    change C * (C.trace • 1 - C) = (C.trace • 1 - C) * C
    simp [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hprod : (C * H).PosSemidef :=
    (Commute.mul_nonneg hC.nonneg hH.nonneg hcomm).posSemidef
  have he : C.trace • H - H * H = C * H := by
    have h : C.trace • (1 : Covariance) - H = C := by
      change C.trace • (1 : Covariance) - (C.trace • 1 - C) = C
      abel
    calc
      _ = (C.trace • (1 : Covariance) - H) * H := by
        rw [sub_mul, Matrix.smul_mul, one_mul]
      _ = _ := by rw [h]
  rw [← covariance_trace S hS]
  change (C.trace • H - H * H).PosSemidef
  rw [he]
  exact hprod

private theorem transverse_action_bound (S : ι → Qubit) (hS : ∀ j, (S j).PosSemidef)
    (m : Vec) :
    lengthSq (transverse S *ᵥ m) ≤
      (denom (pooled S) - totalDenom S) * (m ⬝ᵥ (transverse S *ᵥ m)) := by
  let H := transverse S
  have ht : Hᵀ = H := by
    ext i j
    have hh := congrArg (fun C : Covariance => C i j) (transverse_psd S hS).isHermitian.eq
    simpa only [Matrix.conjTranspose_apply, star_trivial, Matrix.transpose_apply] using hh
  have he : m ⬝ᵥ (H *ᵥ (H *ᵥ m)) = lengthSq (H *ᵥ m) := by
    simpa only [ht, lengthSq] using Matrix.dotProduct_transpose_mulVec H m (H *ᵥ m)
  have hp := (transverse_square_bound S hS).dotProduct_mulVec_nonneg m
  change 0 ≤ star m ⬝ᵥ
    (((denom (pooled S) - totalDenom S) • H - H * H) *ᵥ m) at hp
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
    ← Matrix.mulVec_mulVec, smul_eq_mul, star_trivial, he] at hp
  exact sub_nonneg.mp hp

/-- The two-sided trace-norm estimate with u = m/|m|. -/
theorem actual_pooling_norm_bounds (S : ι → Qubit) (hS : ∀ j, (S j).PosSemidef)
    (m0 : ℝ) (m : Vec) (hm : m ≠ 0) :
    let n := ‖WithLp.toLp 2 m‖
    let u := n⁻¹ • m
    let c := perpendicularTrace S u
    n * c ≤ traceNorm (defect S (scalarB m0 (WithLp.toLp 2 m))) ∧
      traceNorm (defect S (scalarB m0 (WithLp.toLp 2 m))) ≤
        n * Real.sqrt ((denom (pooled S) - totalDenom S) * c) := by
  dsimp only
  let n := ‖WithLp.toLp 2 m‖
  let u := n⁻¹ • m
  let c := perpendicularTrace S u
  let H := transverse S
  change n * c ≤ traceNorm (defect S (scalarB m0 (WithLp.toLp 2 m))) ∧
    traceNorm (defect S (scalarB m0 (WithLp.toLp 2 m))) ≤
      n * Real.sqrt ((denom (pooled S) - totalDenom S) * c)
  have hn : 0 < n := norm_pos_iff.mpr ((WithLp.toLp_eq_zero 2).not.mpr hm)
  have hu : ‖WithLp.toLp 2 u‖ = 1 := by
    rw [show u = n⁻¹ • m from rfl, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hn)]
    exact inv_mul_cancel₀ hn.ne'
  have hc : c = u ⬝ᵥ (H *ᵥ u) := perpendicularTrace_eq S u hu
  have hcn : 0 ≤ c := by
    rw [hc]
    simpa using (transverse_psd S hS).dotProduct_mulVec_nonneg u
  have hmu : m = n • u := by
    simp [u, smul_smul, mul_inv_cancel₀ hn.ne']
  have hq : m ⬝ᵥ (H *ᵥ m) = n ^ 2 * c := by
    conv_lhs => rw [hmu]
    rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, hc]
    simp [smul_eq_mul, pow_two, mul_assoc]
  rw [actual_pooling_traceNorm S hS]
  constructor
  · have hcs := real_inner_le_norm (WithLp.toLp 2 m) (WithLp.toLp 2 (H *ᵥ m))
    rw [EuclideanSpace.inner_toLp_toLp] at hcs
    have hcs' : m ⬝ᵥ (H *ᵥ m) ≤ n * ‖WithLp.toLp 2 (H *ᵥ m)‖ := by
      simpa [dotProduct_comm] using hcs
    rw [hq] at hcs'
    exact le_of_mul_le_mul_left (by nlinarith only [hcs']) hn
  · have hs := transverse_action_bound S hS m
    change lengthSq (H *ᵥ m) ≤ _ at hs
    rw [lengthSq_norm, hq] at hs
    have hgap := sub_nonneg.mpr (totalDenom_le S hS)
    have hrad := Real.sq_sqrt (mul_nonneg hgap hcn)
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hn.le (Real.sqrt_nonneg _))).mp
    rw [mul_pow, hrad]
    nlinarith only [hs]

end Bounds

end D5.S3.Quantum.Recovery.PetzQubitFlagPooling
