/- GID: D5/S3/Quantum/Entanglement/Marginals/FixedMarginalInradius
   generality: G
   mirror-B: D5/B/S3/Quantum/Entanglement/Marginals/FixedMarginalInradius
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Sharp Hilbert–Schmidt positivity radius with two fixed marginals. -/

import D5.S3.Quantum.GNSMatrix
import D5.S3.Quantum.Information.PartialTraceMutualInformation
import D5.S3.Quantum.Foundation.FiniteTraceDistance
import D5.S3.Resource.SeparableConeResidualWitness

/-! The centered Hilbert–Schmidt ball in the two-marginal slice of Quantum Geometry §13.1. -/

open Matrix Complex Finset
open scoped BigOperators ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.Frobenius
open D5.S3.Quantum.Information.PartialTraceMutualInformation
open D5.S3.Quantum.Foundation.FiniteTraceDistance (traceNorm traceNorm_of_posSemidef)
open D5.S3.Resource.CompositeConeDuality (pairing)
open D5.S3.Resource.SeparableConeResidualWitness (entryEquiv entry_inner pairing_symm)

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Entanglement.Marginals.FixedMarginalInradius

noncomputable section

abbrev Joint (k l : ℕ) := Matrix (Fin k × Fin l) (Fin k × Fin l) ℂ

variable {k l : ℕ}

/-- The two partial-trace kernels intersected with the Hermitian matrices. -/
def Correlation (X : Joint k l) : Prop :=
  X.IsHermitian ∧ partialTraceRight X = 0 ∧ partialTraceLeft X = 0

/-- The maximally mixed matrix on a single factor. -/
def mixed (d : ℕ) : Matrix (Fin d) (Fin d) ℂ := ((d : ℝ)⁻¹) • 1

/-- The maximally mixed joint matrix. -/
def center (k l : ℕ) : Joint k l := mixed k ⊗ₖ mixed l

/-- Hilbert–Schmidt norm in the existing Euclidean entry coordinates. -/
def hs (X : Joint k l) : ℝ := ‖entryEquiv X‖

/-- Unit vectors for the unnormalized complex dot product. -/
def IsUnitVector (v : Fin k × Fin l → ℂ) : Prop := star v ⬝ᵥ v = 1

/-- The real quadratic form of a joint matrix. -/
def quadratic (X : Joint k l) (v : Fin k × Fin l → ℂ) : ℝ :=
  (star v ⬝ᵥ (X *ᵥ v)).re

/-- The orthogonal rank-one projector when the vector is unit. -/
def projector (v : Fin k × Fin l → ℂ) : Joint k l := vecMulVec v (star v)

/-- The projection of a unit rank-one projector onto the two marginal kernels. -/
def normal (v : Fin k × Fin l → ℂ) : Joint k l :=
  projector v - (partialTraceRight (projector v) ⊗ₖ mixed l)
    - (mixed k ⊗ₖ partialTraceLeft (projector v)) + center k l

/-- Square of the maximal norm of a projected pure state. -/
def bound (k : ℕ) : ℝ := 1 - (k : ℝ)⁻¹ ^ 2

/-- The reciprocal joint dimension. -/
def height (k l : ℕ) : ℝ := (k : ℝ)⁻¹ * (l : ℝ)⁻¹

/-- The relative positivity radius. -/
def radius (k l : ℕ) : ℝ := height k l / Real.sqrt (bound k)

private theorem trace_left_sub (X Y : Joint k l) :
    partialTraceLeft (X - Y) = partialTraceLeft X - partialTraceLeft Y := by
  ext i j
  simp [partialTraceLeft, sum_sub_distrib]

private theorem trace_right_sub (X Y : Joint k l) :
    partialTraceRight (X - Y) = partialTraceRight X - partialTraceRight Y := by
  ext i j
  simp [partialTraceRight, sum_sub_distrib]

private theorem trace_mixed (h : 0 < k) : trace (mixed k) = 1 := by
  have hk : (k : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  simp [mixed, trace_smul, trace_one, Complex.real_smul, hk]

private theorem center_scalar : center k l = height k l • (1 : Joint k l) := by
  simp [center, mixed, smul_kronecker, kronecker_smul, smul_smul, height, mul_comm]

private theorem mixed_hermitian (d : ℕ) : (mixed d).IsHermitian :=
  isHermitian_one.smul (IsSelfAdjoint.all _)

private theorem center_hermitian : (center k l).IsHermitian := by
  rw [center_scalar]
  exact isHermitian_one.smul (IsSelfAdjoint.all _)

private theorem projector_psd (v : Fin k × Fin l → ℂ) : (projector v).PosSemidef :=
  posSemidef_vecMulVec_self_star v

private theorem projector_trace {v : Fin k × Fin l → ℂ} (hv : IsUnitVector v) :
    trace (projector v) = 1 := by
  rw [projector, trace_vecMulVec, dotProduct_comm]
  exact hv

private theorem projector_sq {v : Fin k × Fin l → ℂ} (hv : IsUnitVector v) :
    projector v * projector v = projector v := by
  simp [projector, vecMulVec_mul_vecMulVec, show star v ⬝ᵥ v = 1 from hv]

private theorem trace_right_kron (A : Matrix (Fin k) (Fin k) ℂ)
    (B : Matrix (Fin l) (Fin l) ℂ) :
    partialTraceRight (A ⊗ₖ B) = trace B • A :=
  partialTraceRight_kronecker A B

private theorem trace_left_kron (A : Matrix (Fin k) (Fin k) ℂ)
    (B : Matrix (Fin l) (Fin l) ℂ) :
    partialTraceLeft (A ⊗ₖ B) = trace A • B :=
  partialTraceLeft_kronecker A B

private theorem normal_correlation (hk : 0 < k) (hl : 0 < l)
    {v : Fin k × Fin l → ℂ} (hv : IsUnitVector v) : Correlation (normal v) := by
  have hp := projector_psd v
  refine ⟨(((hp.isHermitian.sub (isHermitian_kronecker
      (partialTraceRight_posSemidef hp).isHermitian (mixed_hermitian l))).sub
      (isHermitian_kronecker (mixed_hermitian k)
        (partialTraceLeft_posSemidef hp).isHermitian)).add center_hermitian), ?_, ?_⟩
  · rw [normal, center, partialTraceRight_add, trace_right_sub, trace_right_sub,
      trace_right_kron, trace_right_kron, trace_right_kron,
      trace_mixed hl, trace_partialTraceLeft, projector_trace hv]
    simp
  · rw [normal, center, partialTraceLeft_add, trace_left_sub, trace_left_sub,
      trace_left_kron, trace_left_kron, trace_left_kron,
      trace_mixed hk, trace_partialTraceRight, projector_trace hv]
    simp

private theorem trace_mul_kron_right (A : Matrix (Fin k) (Fin k) ℂ) (X : Joint k l) :
    trace ((A ⊗ₖ (1 : Matrix (Fin l) (Fin l) ℂ)) * X) =
      trace (A * partialTraceRight X) := by
  have h : ∀ i j : Fin k, ∀ a b : Fin l,
      ((A ⊗ₖ (1 : Matrix (Fin l) (Fin l) ℂ)) * X) (i,a) (j,b) =
        ∑ t, A i t * X (t,a) (j,b) := by
    intro i j a b
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, mul_ite, ite_mul]
  rw [← trace_partialTraceRight]
  congr 1
  ext i j
  simp only [partialTraceRight, h, Matrix.mul_apply, mul_sum]
  exact sum_comm

private theorem trace_mul_kron_left (B : Matrix (Fin l) (Fin l) ℂ) (X : Joint k l) :
    trace (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ B) * X) =
      trace (B * partialTraceLeft X) := by
  have h : ∀ i j : Fin k, ∀ a b : Fin l,
      (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ B) * X) (i,a) (j,b) =
        ∑ t, B a t * X (i,t) (j,b) := by
    intro i j a b
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, ite_mul]
  rw [← trace_partialTraceLeft]
  congr 1
  ext i j
  simp only [partialTraceLeft, h, Matrix.mul_apply, mul_sum]
  exact sum_comm

private theorem pairing_hermitian {X : Joint k l} (hX : X.IsHermitian) (Y : Joint k l) :
    pairing X Y = (trace (X * Y)).re := by
  simp [pairing, hX.eq]

private theorem pairing_projector (X : Joint k l) (v : Fin k × Fin l → ℂ) :
    pairing (projector v) X = quadratic X v := by
  rw [pairing_hermitian (projector_psd v).isHermitian, quadratic, trace_mul_comm]
  simp only [projector, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]

private theorem trace_normal_mul (X : Joint k l) (v : Fin k × Fin l → ℂ) :
    trace (normal v * X) = trace (projector v * X)
      - (l : ℂ)⁻¹ * trace (partialTraceRight (projector v) * partialTraceRight X)
      - (k : ℂ)⁻¹ * trace (partialTraceLeft (projector v) * partialTraceLeft X)
      + (height k l : ℂ) * trace X := by
  simp [normal, center_scalar, mixed, add_mul, sub_mul, kronecker_smul, smul_kronecker,
    trace_add, trace_sub, trace_smul, trace_mul_kron_right,
    trace_mul_kron_left, Complex.real_smul, one_mul]

private theorem normal_pairing {X : Joint k l} (hX : Correlation X) (hk : 0 < k) (hl : 0 < l)
    {v : Fin k × Fin l → ℂ} (hv : IsUnitVector v) :
    pairing (normal v) X = quadratic X v := by
  have ht : trace X = 0 := by rw [← trace_partialTraceRight, hX.2.1, trace_zero]
  rw [pairing_hermitian (normal_correlation hk hl hv).1, trace_normal_mul,
    hX.2.1, hX.2.2, ht]
  simpa [← pairing_hermitian (projector_psd v).isHermitian X] using pairing_projector X v

private theorem hs_sq (X : Joint k l) : hs X ^ 2 = pairing X X := by
  rw [← entry_inner, real_inner_self_eq_norm_sq, hs]

private theorem hs_scale (a : ℝ) (X : Joint k l) : hs (a • X) = |a| * hs X := by
  simp [hs, norm_smul, Real.norm_eq_abs]

private theorem pairing_bound (X Y : Joint k l) : |pairing X Y| ≤ hs X * hs Y := by
  simpa only [entry_inner, hs, Real.norm_eq_abs] using
    (norm_inner_le_norm (𝕜 := ℝ) (entryEquiv X) (entryEquiv Y))

private theorem purity_eq (v : Fin k × Fin l → ℂ) :
    trace (partialTraceRight (projector v) * partialTraceRight (projector v)) =
      trace (partialTraceLeft (projector v) * partialTraceLeft (projector v)) := by
  let C : Matrix (Fin k) (Fin l) ℂ := fun i j => v (i,j)
  have hA : partialTraceRight (projector v) = C * Cᴴ := by
    ext i j
    rfl
  have hB : partialTraceLeft (projector v) = (Cᴴ * C)ᵀ := by
    ext i j
    change (∑ a : Fin k, v (a,i) * star (v (a,j))) = (Cᴴ * C) j i
    rw [Matrix.mul_apply]
    apply sum_congr rfl
    intro a _
    change v (a,i) * star (v (a,j)) = star (v (a,j)) * v (a,i)
    exact mul_comm _ _
  rw [hA, hB, trace_transpose_mul]
  simp only [Matrix.mul_assoc]
  simpa only [Matrix.mul_assoc] using trace_mul_comm C (Cᴴ * (C * Cᴴ))

private theorem purity_shift (hk : 0 < k) {A : Matrix (Fin k) (Fin k) ℂ}
    (hA : A.IsHermitian) (ht : trace A = 1) :
    (trace (A * A)).re = (k : ℝ)⁻¹ + ‖A - mixed k‖ ^ 2 := by
  classical
  rw [← Complex.ofReal_re (‖A - mixed k‖ ^ 2),
    D5.S3.Quantum.GNSMatrix.frobenius_norm_sq_eq_trace, (hA.sub (mixed_hermitian k)).eq]
  have hu : trace ((A - mixed k) * (A - mixed k)) =
      trace (A * A) - (k : ℂ)⁻¹ := by
    have hk₀ : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    simp [sub_mul, mul_sub, trace_sub, mixed, trace_smul, Complex.real_smul, ht, hk₀]
  rw [hu, Complex.sub_re, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]
  ring

private theorem normal_sq (hk : 0 < k) (hl : 0 < l)
    {v : Fin k × Fin l → ℂ} (hv : IsUnitVector v) :
    hs (normal v) ^ 2 = bound k -
      ((k : ℝ)⁻¹ + (l : ℝ)⁻¹) * ‖partialTraceRight (projector v) - mixed k‖ ^ 2 := by
  have hP := projector_psd v
  rw [hs_sq, normal_pairing (normal_correlation hk hl hv) hk hl hv,
    ← pairing_projector, pairing_symm, pairing_hermitian (normal_correlation hk hl hv).1,
    trace_normal_mul, projector_sq hv, projector_trace hv, ← purity_eq]
  have hA := purity_shift hk (partialTraceRight_posSemidef hP).isHermitian
    (by rw [trace_partialTraceRight, projector_trace hv])
  simp only [Complex.sub_re, Complex.add_re, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.one_re, mul_one]
  rw [hA]
  unfold bound height
  ring

private theorem bound_pos (hk : 2 ≤ k) : 0 < bound k := by
  have h : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hi : (k : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h
  have hn : 0 ≤ (k : ℝ)⁻¹ := by positivity
  unfold bound
  nlinarith [mul_nonneg (sub_nonneg.mpr hi.le) hn]

private theorem normal_le (hk : 2 ≤ k) (hl : 0 < l) {v : Fin k × Fin l → ℂ}
    (hv : IsUnitVector v) : hs (normal v) ≤ Real.sqrt (bound k) := by
  have h := normal_sq (by omega : 0 < k) hl hv
  have hn : 0 ≤ ((k : ℝ)⁻¹ + (l : ℝ)⁻¹) * ‖partialTraceRight (projector v) - mixed k‖ ^ 2 :=
    by positivity
  have hsqrt := Real.sq_sqrt (bound_pos hk).le
  have hs_nonneg : 0 ≤ hs (normal v) := norm_nonneg _
  apply (sq_le_sq₀ hs_nonneg (Real.sqrt_nonneg _)).mp
  linarith

private theorem quadratic_center {v : Fin k × Fin l → ℂ} (hv : IsUnitVector v) (X : Joint k l) :
    quadratic (center k l + X) v = height k l + quadratic X v := by
  simp [quadratic, center_scalar, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul,
    show star v ⬝ᵥ v = 1 from hv, Complex.real_smul]

private theorem centered_lower (hk : 2 ≤ k) (hl : 0 < l) {R : ℝ} {X : Joint k l}
    (hX : Correlation X) (hR : hs X ≤ R) {v : Fin k × Fin l → ℂ}
    (hv : IsUnitVector v) :
    height k l - R * Real.sqrt (bound k) ≤ quadratic (center k l + X) v := by
  rw [quadratic_center hv, ← normal_pairing hX (by omega) hl hv]
  have h := (abs_le.mp (pairing_bound (normal v) X)).1
  have hmul := mul_le_mul (normal_le hk hl hv) hR (norm_nonneg _)
    (Real.sqrt_nonneg _)
  rw [mul_comm (Real.sqrt _)] at hmul
  linarith

private def matched (hkl : k ≤ l) (p : Fin k × Fin l) : ℂ :=
  if Fin.castLE hkl p.1 = p.2 then ((Real.sqrt k)⁻¹ : ℝ) else 0

private theorem matched_marginal (hk : 0 < k) (hkl : k ≤ l) :
    partialTraceRight (projector (matched hkl)) = mixed k := by
  have hinv : ((Real.sqrt k)⁻¹ : ℝ) * (Real.sqrt k)⁻¹ = (k : ℝ)⁻¹ := by
    rw [← mul_inv, ← pow_two, Real.sq_sqrt (by positivity)]
  ext i j
  by_cases hij : i = j
  · subst j
    have he (a : Fin l) : matched hkl (i,a) * star (matched hkl (i,a)) =
        if Fin.castLE hkl i = a then ((k : ℝ)⁻¹ : ℂ) else 0 := by
      by_cases ha : Fin.castLE hkl i = a
      · rw [matched, ite_eq_left ha, ite_eq_left ha]
        rw [show star (((Real.sqrt k)⁻¹ : ℝ) : ℂ) = (((Real.sqrt k)⁻¹ : ℝ) : ℂ) by simp]
        exact_mod_cast hinv
      · simp [matched, ha]
    change (∑ a, matched hkl (i,a) * star (matched hkl (i,a))) = mixed k i i
    simp_rw [he]
    simp [mixed]
  · have hcast : Fin.castLE hkl i ≠ Fin.castLE hkl j :=
      fun e => hij (Fin.ext (congrArg (fun a : Fin l => a.val) e))
    simp only [partialTraceRight, projector, vecMulVec_apply, Pi.star_apply, mixed,
      Matrix.smul_apply, Matrix.one_apply, ite_eq_right hij, smul_zero]
    apply sum_eq_zero
    intro a _
    by_cases ha : Fin.castLE hkl i = a
    · have hb : Fin.castLE hkl j ≠ a := fun e => hcast (ha.trans e.symm)
      simp [matched, ha, hb]
    · simp [matched, ha]

private theorem matched_unit (hk : 0 < k) (hkl : k ≤ l) : IsUnitVector (matched hkl) := by
  have h := trace_mixed hk
  rw [← matched_marginal hk hkl, trace_partialTraceRight, projector, trace_vecMulVec,
    dotProduct_comm] at h
  exact h

/-- Exact lower envelope of unit quadratic forms over the relative closed ball. -/
theorem exact_quadratic (hk : 2 ≤ k) (hkl : k ≤ l) (R : ℝ) (hR : 0 ≤ R) :
    (∀ X : Joint k l, Correlation X → hs X ≤ R →
      ∀ v : Fin k × Fin l → ℂ, IsUnitVector v →
        height k l - R * Real.sqrt (bound k) ≤ quadratic (center k l + X) v) ∧
    ∃ (X : Joint k l) (v : Fin k × Fin l → ℂ), Correlation X ∧
      hs X = R ∧ IsUnitVector v ∧
      quadratic (center k l + X) v = height k l - R * Real.sqrt (bound k) := by
  have hk' : 0 < k := by omega
  have hl : 0 < l := by omega
  let v := matched hkl
  have hv : IsUnitVector v := matched_unit hk' hkl
  have hQ := normal_correlation hk' hl hv
  have hsq : hs (normal v) ^ 2 = bound k := by
    rw [normal_sq hk' hl hv, matched_marginal hk' hkl, sub_self, norm_zero]
    ring
  let s := Real.sqrt (bound k)
  have hspos : 0 < s := Real.sqrt_pos.2 (bound_pos hk)
  have hsQ : hs (normal v) = s := by
    have hs2 := Real.sq_sqrt (bound_pos hk).le
    exact (sq_eq_sq₀ (norm_nonneg _) hspos.le).mp (hsq.trans hs2.symm)
  let a := -(R / s)
  let X : Joint k l := a • normal v
  have hX : Correlation X := by
    refine ⟨hQ.1.smul (IsSelfAdjoint.all _), ?_, ?_⟩
    · ext i j
      have h := congrArg (fun M : Matrix (Fin k) (Fin k) ℂ => M i j) hQ.2.1
      change (∑ b, normal v (i,b) (j,b)) = 0 at h
      change (∑ b, a • normal v (i,b) (j,b)) = 0
      rw [← smul_sum, h, smul_zero]
    · ext i j
      have h := congrArg (fun M : Matrix (Fin l) (Fin l) ℂ => M i j) hQ.2.2
      change (∑ b, normal v (b,i) (b,j)) = 0 at h
      change (∑ b, a • normal v (b,i) (b,j)) = 0
      rw [← smul_sum, h, smul_zero]
  refine ⟨fun _ hY hRY _ hw => centered_lower hk hl hY hRY hw, X, v, hX, ?_, hv, ?_⟩
  · rw [show X = a • normal v from rfl, hs_scale, hsQ]
    simp [a, abs_of_nonneg (div_nonneg hR hspos.le), hspos.ne']
  · rw [quadratic_center hv, ← normal_pairing hX hk' hl hv, show X = a • normal v from rfl,
      ← entry_inner, map_smul, real_inner_smul_right, real_inner_self_eq_norm_sq, ← hs, hsQ]
    dsimp only [a]
    field_simp
    ring

private theorem height_pos (hk : 0 < k) (hl : 0 < l) : 0 < height k l := by
  unfold height
  positivity

private theorem radius_mul (hk : 2 ≤ k) :
    radius k l * Real.sqrt (bound k) = height k l :=
  div_mul_cancel₀ _ (Real.sqrt_pos.2 (bound_pos hk)).ne'

private theorem rescale_unit {x : Fin k × Fin l → ℂ} (hx : x ≠ 0) :
    ∃ (t : ℝ) (v : Fin k × Fin l → ℂ), 0 < t ∧ IsUnitVector v ∧ x = (t : ℂ) • v := by
  let z := star x ⬝ᵥ x
  have hz : 0 < z := dotProduct_star_self_pos_iff.mpr hx
  let t := Real.sqrt z.re
  have ht : 0 < t := Real.sqrt_pos.2 (Complex.pos_iff.mp hz).1
  have ht₂ : (t : ℂ) ^ 2 = z := by
    apply Complex.ext
    · rw [← Complex.ofReal_pow, Complex.ofReal_re, Real.sq_sqrt (Complex.pos_iff.mp hz).1.le]
    · rw [← Complex.ofReal_pow, Complex.ofReal_im, ← (Complex.pos_iff.mp hz).2]
  have ht₀ : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  let v := ((t : ℂ)⁻¹) • x
  refine ⟨t, v, ht, ?_, ?_⟩
  · change star (((t : ℂ)⁻¹) • x) ⬝ᵥ (((t : ℂ)⁻¹) • x) = 1
    simp only [star_smul, star_inv₀, Complex.star_def, Complex.conj_ofReal, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, ← show z = star x ⬝ᵥ x from rfl, ← ht₂]
    field_simp
  · simp [v, smul_smul, ht₀]

private theorem quadratic_scale (X : Joint k l) (t : ℝ) (v : Fin k × Fin l → ℂ) :
    quadratic X ((t : ℂ) • v) = t ^ 2 * quadratic X v := by
  simp [quadratic, star_smul, mulVec_smul, smul_dotProduct,
    dotProduct_smul, pow_two, Complex.mul_re, mul_assoc]

private theorem psd_of_unit {X : Joint k l} (hX : X.IsHermitian)
    (hq : ∀ v, IsUnitVector v → 0 ≤ quadratic X v) : X.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg hX fun x => ?_
  apply Complex.nonneg_iff.mpr
  refine ⟨?_, (hX.im_star_dotProduct_mulVec_self x).symm⟩
  change 0 ≤ quadratic X x
  by_cases hx : x = 0
  · simp [hx, quadratic]
  · obtain ⟨t, v, _, hv, rfl⟩ := rescale_unit hx
    rw [quadratic_scale]
    exact mul_nonneg (sq_nonneg _) (hq v hv)

private theorem pd_of_unit {X : Joint k l} (hX : X.IsHermitian)
    (hq : ∀ v, IsUnitVector v → 0 < quadratic X v) : X.PosDef := by
  refine posDef_iff_dotProduct_mulVec.mpr ⟨hX, fun x hx => ?_⟩
  apply Complex.pos_iff.mpr
  refine ⟨?_, (hX.im_star_dotProduct_mulVec_self x).symm⟩
  change 0 < quadratic X x
  obtain ⟨t, v, ht, hv, rfl⟩ := rescale_unit hx
  rw [quadratic_scale]
  exact mul_pos (sq_pos_of_pos ht) (hq v hv)

private theorem centered_psd (hk : 2 ≤ k) (hl : 0 < l) {X : Joint k l}
    (hX : Correlation X) (hR : hs X ≤ radius k l) : (center k l + X).PosSemidef := by
  refine psd_of_unit (center_hermitian.add hX.1) fun v hv => ?_
  simpa only [radius_mul (l := l) hk, sub_self] using centered_lower hk hl hX hR hv

/-- The closed relative ball is positive semidefinite exactly up to the sharp radius. -/
theorem closed_ball_iff (hk : 2 ≤ k) (hkl : k ≤ l) (R : ℝ) (hR : 0 ≤ R) :
    (∀ X : Joint k l, Correlation X → hs X ≤ R → (center k l + X).PosSemidef) ↔
      R ≤ radius k l := by
  constructor
  · intro h
    obtain ⟨X, v, hX, hn, _, hq⟩ := (exact_quadratic hk hkl R hR).2
    have hp := (Complex.nonneg_iff.mp
      ((h X hX hn.le).dotProduct_mulVec_nonneg v)).1
    change 0 ≤ quadratic (center k l + X) v at hp
    rw [hq] at hp
    exact (le_div_iff₀ (Real.sqrt_pos.2 (bound_pos hk))).2 (sub_nonneg.mp hp)
  · intro h X hX hXR
    exact centered_psd hk (by omega) hX (hXR.trans h)

/-- For every larger radius the sharp witness is an actual nonpositive obstruction. -/
theorem larger_ball_witness (hk : 2 ≤ k) (hkl : k ≤ l) {R : ℝ} (hR : radius k l < R) :
    ∃ (X : Joint k l) (v : Fin k × Fin l → ℂ), Correlation X ∧ hs X = R ∧
      IsUnitVector v ∧ quadratic (center k l + X) v < 0 ∧
      ¬ (center k l + X).PosSemidef := by
  have hr : 0 < radius k l :=
    div_pos (height_pos (by omega) (by omega)) (Real.sqrt_pos.2 (bound_pos hk))
  obtain ⟨X, v, hX, hn, hv, hq⟩ := (exact_quadratic hk hkl R (hr.trans hR).le).2
  have hneg : quadratic (center k l + X) v < 0 := by
    rw [hq]
    apply sub_neg.mpr
    rw [← radius_mul (l := l) hk]
    exact mul_lt_mul_of_pos_right hR (Real.sqrt_pos.2 (bound_pos hk))
  refine ⟨X, v, hX, hn, hv, hneg, fun hp => ?_⟩
  exact hneg.not_ge (Complex.nonneg_iff.mp (hp.dotProduct_mulVec_nonneg v)).1

/-- Every perturbation in the open relative ball is positive definite. -/
theorem open_ball_posDef (hk : 2 ≤ k) (hl : 0 < l) {X : Joint k l}
    (hX : Correlation X) (hR : hs X < radius k l) : (center k l + X).PosDef := by
  refine pd_of_unit (center_hermitian.add hX.1) fun v hv => ?_
  have hb := centered_lower hk hl hX le_rfl hv
  have ht := mul_lt_mul_of_pos_right hR (Real.sqrt_pos.2 (bound_pos hk))
  rw [radius_mul (l := l) hk] at ht
  linarith

/-- In the scalar-factor case the correlation kernel consists only of zero. -/
theorem scalar_factor (X : Joint 1 l) : Correlation X ↔ X = 0 := by
  constructor
  · intro h
    ext ⟨i, a⟩ ⟨j, b⟩
    have e := congrArg (fun B : Matrix (Fin l) (Fin l) ℂ => B a b) h.2.2
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst i
    subst j
    simpa [partialTraceLeft] using e
  · rintro rfl
    refine ⟨isHermitian_zero, ?_, ?_⟩ <;> ext i j
    · simp [partialTraceRight]
    · simp [partialTraceLeft]

/-- With a scalar first factor, every finite relative ball consists of the center
when its radius is nonnegative. -/
theorem scalar_ball (R : ℝ) :
    ∀ X : Joint 1 l, Correlation X → hs X ≤ R → (center 1 l + X).PosSemidef := by
  intro X hX _
  rw [scalar_factor] at hX
  rw [hX, add_zero, center_scalar]
  exact PosSemidef.one.smul (by unfold height; positivity)

/-- The sharp radius in terms of the two dimensions. -/
theorem radius_formula (hk : 2 ≤ k) (hl : 0 < l) :
    radius k l = 1 / ((l : ℝ) * Real.sqrt ((k : ℝ) ^ 2 - 1)) := by
  have hkp : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have he : (k : ℝ) ^ 2 - 1 = (k : ℝ) ^ 2 * bound k := by
    unfold bound
    field_simp
  rw [he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hkp.le]
  unfold radius height
  field_simp [(Real.sqrt_pos.2 (bound_pos hk)).ne']

private theorem contact_at_zero (hk : 2 ≤ k) (hl : 0 < l)
    {X : Joint k l} (hX : Correlation X) (hXR : hs X ≤ radius k l)
    {v : Fin k × Fin l → ℂ} (hv : IsUnitVector v)
    (hz : quadratic (center k l + X) v = 0) :
    partialTraceRight (projector v) = mixed k ∧
      X = -(height k l / bound k) • normal v := by
  let Q := normal v
  let s := Real.sqrt (bound k)
  let r := radius k l
  let h := height k l
  have hk' : 0 < k := by omega
  have hb : 0 < bound k := bound_pos hk
  have hspos : 0 < s := Real.sqrt_pos.2 hb
  have hss : s ^ 2 = bound k := Real.sq_sqrt hb.le
  have hh : 0 < h := height_pos hk' hl
  have hrs : r * s = h := radius_mul hk
  have hr : 0 < r := div_pos hh hspos
  have hp : pairing Q X = -h := by
    rw [show pairing Q X = quadratic X v from normal_pairing hX hk' hl hv]
    rw [quadratic_center hv] at hz
    linarith
  have hn : hs Q = s := by
    have hp₁ := pairing_bound Q X
    rw [hp, abs_neg, abs_of_pos hh] at hp₁
    have hp₂ := mul_le_mul_of_nonneg_left hXR (show 0 ≤ hs Q from norm_nonneg _)
    apply le_antisymm (normal_le hk hl hv)
    apply (le_of_mul_le_mul_left _ hr)
    rw [hrs, mul_comm r]
    exact hp₁.trans hp₂
  have hq : hs Q ^ 2 = bound k := by rw [hn, hss]
  have hM : partialTraceRight (projector v) = mixed k := by
    have he := normal_sq hk' hl hv
    change hs Q ^ 2 = _ at he
    rw [hq] at he
    have hz' : ((k : ℝ)⁻¹ + (l : ℝ)⁻¹) *
        ‖partialTraceRight (projector v) - mixed k‖ ^ 2 = 0 := by linarith
    have hp' : 0 < (k : ℝ)⁻¹ + (l : ℝ)⁻¹ := by positivity
    have heq := (mul_eq_zero.mp hz').resolve_left hp'.ne'
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith : ‖_‖ = 0))
  let a := h / bound k
  have har : a * s = r := by
    change h / bound k * s = h / s
    rw [← hss]
    field_simp
  have ha : 0 < a := div_pos hh hb
  have hXX : hs X ^ 2 ≤ r ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) hr.le).mpr hXR
  have he := norm_add_sq_real (entryEquiv X) (entryEquiv (a • Q))
  rw [← map_add, ← hs, ← hs, ← hs, hs_scale, abs_of_pos ha, hn, har,
    map_smul, real_inner_smul_right, entry_inner, pairing_symm X Q, hp] at he
  have harh : r ^ 2 = a * h := by
    calc
      r ^ 2 = (a * s) * r := by rw [har, pow_two]
      _ = a * h := by rw [mul_assoc, mul_comm s r, hrs]
  have hxzero : hs (X + a • Q) = 0 := by
    rw [harh] at he hXX
    have hn' : 0 ≤ hs (X + a • Q) := norm_nonneg _
    nlinarith
  have heq : X + a • Q = 0 :=
    (entryEquiv.injective (by simpa only [map_zero] using (norm_eq_zero.mp hxzero)))
  refine ⟨hM, ?_⟩
  calc
    X = -(a • Q) := eq_neg_of_add_eq_zero_left heq
    _ = _ := by rw [neg_smul]

/-- Inside the sharp closed ball, the singular states are exactly the displayed contacts. -/
theorem singular_iff_contact (hk : 2 ≤ k) (hl : 0 < l) {X : Joint k l}
    (hX : Correlation X) (hXR : hs X ≤ radius k l) :
    (center k l + X).det = 0 ↔
      ∃ v : Fin k × Fin l → ℂ, IsUnitVector v ∧
        partialTraceRight (projector v) = mixed k ∧
        X = -(height k l / bound k) • normal v := by
  constructor
  · intro hdet
    obtain ⟨x, hx, hxker⟩ := exists_mulVec_eq_zero_iff.mpr hdet
    obtain ⟨t, v, ht, hv, rfl⟩ := rescale_unit hx
    have hz : quadratic (center k l + X) ((t : ℂ) • v) = 0 := by
      rw [quadratic, hxker, dotProduct_zero, Complex.zero_re]
    rw [quadratic_scale] at hz
    have hz' := (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ ht.ne')
    exact ⟨v, hv, contact_at_zero hk hl hX hXR hv hz'⟩
  · rintro ⟨v, hv, hm, he⟩
    have hsQ : hs (normal v) ^ 2 = bound k := by
      rw [normal_sq (by omega : 0 < k) hl hv, hm, sub_self, norm_zero]
      ring
    have hz : quadratic (center k l + X) v = 0 := by
      rw [quadratic_center hv, ← normal_pairing hX (by omega) hl hv, he,
        ← entry_inner, map_smul, real_inner_smul_right, real_inner_self_eq_norm_sq, ← hs, hsQ]
      field_simp [(bound_pos hk).ne']
      ring
    have hpsd := centered_psd hk hl hX hXR
    have hcomplex : star v ⬝ᵥ ((center k l + X) *ᵥ v) = 0 :=
      Complex.ext hz (hpsd.isHermitian.im_star_dotProduct_mulVec_self v)
    apply exists_mulVec_eq_zero_iff.mp
    refine ⟨v, ?_, hpsd.dotProduct_mulVec_zero_iff.mp hcomplex⟩
    rintro rfl
    simp [IsUnitVector] at hv

/-- Every translate has the prescribed marginal matrices, and its PSD members
have trace norm one. -/
private theorem marginals_and_traceNorm (hk : 0 < k) (hl : 0 < l) {X : Joint k l}
    (hX : Correlation X) (hp : (center k l + X).PosSemidef) :
    partialTraceRight (center k l + X) = mixed k ∧
    partialTraceLeft (center k l + X) = mixed l ∧ traceNorm (center k l + X) = 1 := by
  have hright : partialTraceRight (center k l + X) = mixed k := by
    rw [partialTraceRight_add, center, trace_right_kron, hX.2.1, trace_mixed hl, one_smul,
      add_zero]
  have hleft : partialTraceLeft (center k l + X) = mixed l := by
    rw [partialTraceLeft_add, center, trace_left_kron, hX.2.2, trace_mixed hk, one_smul,
      add_zero]
  have ht : trace (center k l + X) = 1 := by
    rw [← trace_partialTraceRight, hright, trace_mixed hk]
  refine ⟨hright, hleft, ?_⟩
  have he : (traceNorm (center k l + X) : ℂ) = trace (center k l + X) :=
    traceNorm_of_posSemidef hp
  exact_mod_cast he.trans ht

/-- The sharp radius is attained by a singular positive semidefinite state of trace one
with both marginals maximally mixed. -/
theorem closest_singular_exists (hk : 2 ≤ k) (hkl : k ≤ l) :
    ∃ X : Joint k l, Correlation X ∧ hs X = radius k l ∧
      (center k l + X).PosSemidef ∧ (center k l + X).det = 0 ∧
      partialTraceRight (center k l + X) = mixed k ∧
      partialTraceLeft (center k l + X) = mixed l ∧ traceNorm (center k l + X) = 1 := by
  have hk' : 0 < k := by omega
  have hl : 0 < l := by omega
  have hr : 0 < radius k l :=
    div_pos (height_pos hk' hl) (Real.sqrt_pos.2 (bound_pos hk))
  obtain ⟨X, v, hX, hn, hv, hq⟩ := (exact_quadratic hk hkl (radius k l) hr.le).2
  rw [radius_mul hk, sub_self] at hq
  have hP := centered_psd hk hl hX hn.le
  refine ⟨X, hX, hn, hP, ?_, marginals_and_traceNorm hk' hl hX hP⟩
  exact (singular_iff_contact hk hl hX hn.le).mpr
    ⟨v, hv, contact_at_zero hk hl hX hn.le hv hq⟩

end

end D5.S3.Quantum.Entanglement.Marginals.FixedMarginalInradius
