/- GID: D5/S3/QuantumBounds/Designs/FourObservableCompression
   generality: I
   mirror-B: D5/B/S3/QuantumBounds/Designs/FourObservableCompression
   mirror-E: none(waiver:kernel-checked-matrix-proof)
   anchors: []
   utility: none
   digest: Sharp determinant range of orthogonal four-dimensional skew compressions. -/

import D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveSkewCanonical
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! Orthogonal compression of a skew operator to a real four-plane. -/

noncomputable section

open Matrix LinearMap
open scoped BigOperators InnerProductSpace

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.QuantumBounds.Designs

open D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveSkewCanonical
open SkewBlock (Four skewCanonical)

namespace FourObservableCompression

abbrev Coordinates := EuclideanSpace ℝ Four

abbrev Frame (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  Coordinates →ₗᵢ[ℝ] E

end FourObservableCompression

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

namespace FixedStateFourObservable

open FourObservableCompression (Coordinates)

private abbrev fourBasis := EuclideanSpace.basisFun Four ℝ

/-- The matrix of the pullback of a real bilinear form by four columns. -/
def pullbackMatrix (T : E →ₗ[ℝ] E) (M : Coordinates →ₗ[ℝ] E) : Matrix Four Four ℝ :=
  LinearMap.toMatrixOrthonormal fourBasis (M.adjoint ∘ₗ T ∘ₗ M)

theorem pullbackMatrix_apply (T : E →ₗ[ℝ] E) (M : Coordinates →ₗ[ℝ] E) (i j : Four) :
    pullbackMatrix T M i j = ⟪M (fourBasis i), T (M (fourBasis j))⟫_ℝ := by
  rw [pullbackMatrix, LinearMap.toMatrixOrthonormal_apply_apply]
  exact M.adjoint_inner_right _ _

end FixedStateFourObservable

namespace FourObservableCompression

open FixedStateFourObservable (pullbackMatrix pullbackMatrix_apply)

private abbrev basis := EuclideanSpace.basisFun Four ℝ

private abbrev left (i : Fin 2) : Four := Sum.inl i
private abbrev right (i : Fin 2) : Four := Sum.inr i

/-- The matrix of the compressed skew form in the supplied orthonormal frame. -/
def compression (T : E →ₗ[ℝ] E) (Q : Frame E) : Matrix Four Four ℝ :=
  pullbackMatrix T Q.toLinearMap

@[simp] private theorem compression_apply (T : E →ₗ[ℝ] E) (Q : Frame E) (i j : Four) :
    compression T Q i j = ⟪Q (basis i), T (Q (basis j))⟫_ℝ :=
  pullbackMatrix_apply T Q.toLinearMap i j

@[simp] private theorem compression_toEuclideanLin (T : E →ₗ[ℝ] E) (Q : Frame E) :
    (compression T Q).toEuclideanLin = Q.adjoint ∘ₗ T ∘ₗ Q.toLinearMap := by
  rw [compression, pullbackMatrix, Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact Matrix.toLin_toMatrix _ _ _

private theorem pull_remainder (Q : Frame E) (y : E) :
    ‖y‖ ^ 2 = ‖Q.adjoint y‖ ^ 2 + ‖y - Q (Q.adjoint y)‖ ^ 2 := by
  have h (x : Coordinates) : Q.adjoint (Q x) = x :=
    DFunLike.congr_fun Q.adjoint_comp_self' x
  have hp : ⟪Q (Q.adjoint y), y - Q (Q.adjoint y)⟫_ℝ = 0 := by
    change ⟪Q.toLinearMap (Q.adjoint y), y - Q (Q.adjoint y)⟫_ℝ = 0
    rw [← Q.toLinearMap.adjoint_inner_right, map_sub, h, sub_self, inner_zero_right]
  simpa [pow_two] using (norm_add_sq_eq_norm_sq_add_norm_sq_real hp)

private theorem pull_le (Q : Frame E) (y : E) : ‖Q.adjoint y‖ ≤ ‖y‖ := by
  nlinarith [pull_remainder Q y, sq_nonneg ‖y - Q (Q.adjoint y)‖,
    norm_nonneg y, norm_nonneg (Q.adjoint y)]

private theorem transpose_lin (U : Matrix Four Four ℝ) :
    Uᵀ.toEuclideanLin = U.toEuclideanLin.adjoint := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint]

private theorem mul_lin (U V : Matrix Four Four ℝ) :
    (U * V).toEuclideanLin = U.toEuclideanLin ∘ₗ V.toEuclideanLin := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact Matrix.toLin_mul _ _ _ _ _

private theorem one_lin : (1 : Matrix Four Four ℝ).toEuclideanLin = LinearMap.id := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one]

def orthogonalFrame (U : Matrix Four Four ℝ) (hU : Uᵀ * U = 1) : Frame Coordinates :=
  U.toEuclideanLin.isometryOfInner fun x y => by
    rw [← U.toEuclideanLin.adjoint_inner_right, ← transpose_lin]
    change ⟪x, (Uᵀ.toEuclideanLin ∘ₗ U.toEuclideanLin) y⟫_ℝ = _
    rw [← mul_lin, hU, one_lin, LinearMap.id_apply]

private theorem canonical_det (a b : ℝ) : (skewCanonical a b).det = a ^ 2 * b ^ 2 := by
  apply (SkewBlock.frobSq_det_of_canonical _ 1 a b (by simp) (by simp)).2

private theorem canonical_norm_bounds (a b : ℝ) (hb : 0 ≤ b) (hab : b ≤ a)
    (x : Coordinates) :
    b * ‖x‖ ≤ ‖(skewCanonical a b).toEuclideanLin x‖ ∧
      ‖(skewCanonical a b).toEuclideanLin x‖ ≤ a * ‖x‖ := by
  let S := skewCanonical a b
  let w : Four → ℝ := Sum.elim ![a ^ 2,b ^ 2] ![a ^ 2,b ^ 2]
  have hSq : ‖S.toEuclideanLin x‖ ^ 2 = ∑ i : Four, w i * (x i) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← S.toEuclideanLin.adjoint_inner_right,
      ← transpose_lin]
    change ⟪x, (Sᵀ.toEuclideanLin ∘ₗ S.toEuclideanLin) x⟫_ℝ = _
    rw [← mul_lin, SkewBlock.canonical_gram]
    simp [w, PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
      pow_two, mul_left_comm, mul_comm]
  have hx : ‖x‖ ^ 2 = ∑ i : Four, (x i) ^ 2 := by
    simp [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs]
  have hw (i : Four) : b ^ 2 ≤ w i ∧ w i ≤ a ^ 2 := by
    have hab' : b ^ 2 ≤ a ^ 2 := by gcongr
    rcases i with i | i <;> fin_cases i <;> simp [w, hab']
  have hlo : b ^ 2 * ‖x‖ ^ 2 ≤ ‖S.toEuclideanLin x‖ ^ 2 := by
    rw [hx, Finset.mul_sum, hSq]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hw i).1 (sq_nonneg _)
  have hhi : ‖S.toEuclideanLin x‖ ^ 2 ≤ a ^ 2 * ‖x‖ ^ 2 := by
    rw [hx, Finset.mul_sum, hSq]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hw i).2 (sq_nonneg _)
  have ha := hb.trans hab
  constructor
  · apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (norm_nonneg _)
    simpa only [mul_pow] using hlo
  · apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (mul_nonneg ha (norm_nonneg _))
    simpa only [mul_pow] using hhi

private theorem canonical_on_left (a b : ℝ) :
    (skewCanonical a b).toEuclideanLin (basis (left 0)) = a • basis (right 0) := by
  ext i
  rcases i with i | i <;> fin_cases i <;>
    simp [basis, EuclideanSpace.basisFun_apply, skewCanonical, Matrix.toLpLin_apply]

omit [FiniteDimensional ℝ E] in
/-- A unit vector annihilating the two linear functionals that test the leading plane. -/
private theorem exists_unit_orthogonal (Q : Frame E) (u v : E) :
    ∃ x : Coordinates, ‖x‖ = 1 ∧ ⟪u, Q x⟫_ℝ = 0 ∧ ⟪v, Q x⟫_ℝ = 0 := by
  let R : Coordinates →ₗ[ℝ] ℝ × ℝ :=
    ((innerSL ℝ u).toLinearMap.comp Q.toLinearMap).prod
      ((innerSL ℝ v).toLinearMap.comp Q.toLinearMap)
  have hd : Module.finrank ℝ Coordinates = 4 := by rw [finrank_euclideanSpace]; decide
  have hR : ¬ Function.Injective R := by
    intro hinj
    have h := LinearMap.finrank_le_finrank_of_injective hinj
    rw [hd, Module.finrank_prod, Module.finrank_self] at h
    omega
  rw [← LinearMap.ker_eq_bot] at hR
  obtain ⟨y, hy, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hR
  have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hn
  have hzero : R y = 0 := LinearMap.mem_ker.mp hy
  refine ⟨‖y‖⁻¹ • y, ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hpos.le),
      inv_mul_cancel₀ hpos.ne']
  · have h := congrArg Prod.fst hzero
    change ⟪u, Q y⟫_ℝ = 0 at h
    simp [real_inner_smul_right, h]
  · have h := congrArg Prod.snd hzero
    change ⟪v, Q y⟫_ℝ = 0 at h
    simp [real_inner_smul_right, h]

theorem compression_in_canonical_frame
    (T : E →ₗ[ℝ] E) (Q : Frame E) {a b : ℝ} {U : Matrix Four Four ℝ}
    (hU : Uᵀ * U = 1) (hC : compression T Q = U * skewCanonical a b * Uᵀ) :
    ∀ x : Coordinates, Q.adjoint (T (Q (orthogonalFrame U hU x))) =
      orthogonalFrame U hU ((skewCanonical a b).toEuclideanLin x) := by
  intro x
  have h := congrArg (fun M : Matrix Four Four ℝ => M.toEuclideanLin) hC
  rw [compression_toEuclideanLin, mul_lin, mul_lin] at h
  have hu : Uᵀ.toEuclideanLin (U.toEuclideanLin x) = x := by
    change (Uᵀ.toEuclideanLin ∘ₗ U.toEuclideanLin) x = x
    rw [← mul_lin, hU, one_lin, LinearMap.id_apply]
  have hx := DFunLike.congr_fun h (U.toEuclideanLin x)
  change Q.adjoint (T (Q (U.toEuclideanLin x))) =
    U.toEuclideanLin ((skewCanonical a b).toEuclideanLin
      (Uᵀ.toEuclideanLin (U.toEuclideanLin x))) at hx
  rw [hu] at hx
  exact hx

theorem ordered_blocks
    (T : E →ₗ[ℝ] E) (hT : T.adjoint = -T) (Q : Frame E)
    (a b : ℝ) (u v : E)
    (hlarge : ∀ x, ‖T x‖ ≤ a * ‖x‖)
    (hsmall : ∀ x, ⟪u, x⟫_ℝ = 0 → ⟪v, x⟫_ℝ = 0 → ‖T x‖ ≤ b * ‖x‖) :
    ∃ (M m : ℝ) (U : Matrix Four Four ℝ),
      0 ≤ m ∧ m ≤ M ∧ M ≤ a ∧ m ≤ b ∧
      Uᵀ * U = 1 ∧ compression T Q = U * skewCanonical M m * Uᵀ ∧
      (compression T Q).det = M ^ 2 * m ^ 2 := by
  have hk : (compression T Q)ᵀ = -compression T Q := by
    ext i j
    simp only [transpose_apply, Matrix.neg_apply, compression_apply]
    rw [real_inner_comm, ← T.adjoint_inner_right, hT, LinearMap.neg_apply, inner_neg_right]
  obtain ⟨M, m, U, hm, hmM, hU, hC⟩ := SkewPlane.exists_orthogonal_canonical_four _ hk
  change compression T Q = U * skewCanonical M m * Uᵀ at hC
  let F := orthogonalFrame U hU
  have hF : Function.Surjective F := LinearMap.injective_iff_surjective.mp F.injective
  have hn : ∀ x : Coordinates, m * ‖x‖ ≤ ‖Q.adjoint (T (Q x))‖ := by
    intro x
    obtain ⟨y, rfl⟩ := hF x
    rw [compression_in_canonical_frame T Q hU hC, F.norm_map, F.norm_map]
    exact (canonical_norm_bounds M m hm hmM y).1
  have hM : M ≤ a := by
    let x := basis (left 0)
    have hunit : ‖Q (F x)‖ = 1 := by simp [x]
    have h := (pull_le Q (T (Q (F x)))).trans (hlarge _)
    rw [compression_in_canonical_frame T Q hU hC, F.norm_map, hunit, mul_one,
      canonical_on_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hm.trans hmM)] at h
    simpa using h
  obtain ⟨x, hx, hu, hv⟩ := exists_unit_orthogonal Q u v
  have hmb := (hn x).trans ((pull_le Q _).trans (hsmall _ hu hv))
  rw [Q.norm_map, hx, mul_one, mul_one] at hmb
  exact ⟨M, m, U, hm, hmM, hM, hmb, hU, hC,
    (SkewBlock.frobSq_det_of_canonical _ _ _ _ hU hC).2⟩

/-- Two orthogonal leading rotation planes and the operator bounds they certify. -/
structure LeadingPlanes (T : E →ₗ[ℝ] E) (a b : ℝ) where
  skew : T.adjoint = -T
  nonneg : 0 ≤ b
  ordered : b ≤ a
  frame : Frame E
  action : ∀ x : Coordinates, T (frame x) = frame ((skewCanonical a b).toEuclideanLin x)
  upper : ∀ x, ‖T x‖ ≤ a * ‖x‖
  upper_perp : ∀ x, ⟪frame (basis (left 0)), x⟫_ℝ = 0 →
    ⟪frame (basis (right 0)), x⟫_ℝ = 0 → ‖T x‖ ≤ b * ‖x‖

private theorem leading_compression {T : E →ₗ[ℝ] E} {a b : ℝ}
    (L : LeadingPlanes T a b) : compression T L.frame = skewCanonical a b := by
  apply Matrix.toEuclideanLin.injective
  rw [compression_toEuclideanLin]
  apply LinearMap.ext
  intro x
  change L.frame.adjoint (T (L.frame x)) = _
  rw [L.action]
  exact DFunLike.congr_fun L.frame.adjoint_comp_self' _

private theorem canonical_coordinates_dim : Module.finrank ℝ Coordinates = 4 := by
  rw [finrank_euclideanSpace]
  decide

omit [FiniteDimensional ℝ E] in
private theorem frame_span_four (Q : Frame E) :
    Module.finrank ℝ Q.toLinearMap.range = 4 := by
  rw [LinearMap.finrank_range_of_inj Q.injective, canonical_coordinates_dim]

private theorem frame_det_of_surjective (T : E →ₗ[ℝ] E) (Q : Frame E)
    (hQ : Function.Surjective Q) : (compression T Q).det = LinearMap.det T := by
  let W := LinearIsometryEquiv.ofSurjective Q hQ
  have hAdj : Q.adjoint = W.symm.toLinearEquiv.toLinearMap := by
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := hQ y
    change Q.adjoint (Q x) = W.symm (W x)
    rw [W.symm_apply_apply]
    exact DFunLike.congr_fun Q.adjoint_comp_self' x
  change (LinearMap.toMatrix basis.toBasis basis.toBasis
    (Q.adjoint ∘ₗ T ∘ₗ Q.toLinearMap)).det = _
  rw [LinearMap.det_toMatrix, hAdj]
  exact LinearMap.det_conj T W.symm.toLinearEquiv

private theorem extra_unit (Q : Frame E) (hd : 4 < Module.finrank ℝ E) :
    ∃ f : E, ‖f‖ = 1 ∧ ∀ x : Coordinates, ⟪Q x, f⟫_ℝ = 0 := by
  let P := Q.toLinearMap.range
  have hdim := P.finrank_add_finrank_orthogonal
  change Module.finrank ℝ Q.toLinearMap.range + _ = _ at hdim
  rw [frame_span_four Q] at hdim
  have hne : Pᗮ ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hdim
    omega
  obtain ⟨f, hf, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hp : 0 < ‖f‖ := norm_pos_iff.mpr hn
  have hunit : ‖‖f‖⁻¹ • f‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hp.le),
      inv_mul_cancel₀ hp.ne']
  refine ⟨_, hunit, fun x => ?_⟩
  exact (Pᗮ.smul_mem ‖f‖⁻¹ hf) (Q x) ⟨x, rfl⟩

private def rotateVector (frame : Frame E) (f : E) (t : ℝ) (i : Four) : E :=
  if i = right 1 then t • frame (basis i) + Real.sqrt (1 - t ^ 2) • f else frame (basis i)

private def rotationScale (t : ℝ) (i : Four) : ℝ :=
  if i = right 1 then t else 1

omit [FiniteDimensional ℝ E] in
private theorem rotate_orthonormal (frame : Frame E) (f : E) (hf : ‖f‖ = 1)
    (hperp : ∀ x : Coordinates, ⟪frame x, f⟫_ℝ = 0) (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
    Orthonormal ℝ (rotateVector frame f t) := by
  have hbase (i j : Four) : ⟪frame (basis i), frame (basis j)⟫_ℝ =
      if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp (basis.orthonormal.comp_linearIsometry frame) i j
  have hf' (x : Coordinates) : ⟪f, frame x⟫_ℝ = 0 := by
    rw [real_inner_comm, hperp]
  have hnorm : t ^ 2 + (Real.sqrt (1 - t ^ 2)) ^ 2 = 1 := by
    have h := Real.sq_sqrt (show 0 ≤ 1 - t ^ 2 by nlinarith [ht.1, ht.2])
    linarith
  apply orthonormal_iff_ite.mpr
  intro i j
  by_cases hi : i = right 1 <;> by_cases hj : j = right 1
  · subst i
    subst j
    simp only [rotateVector, ite_true, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hbase, hperp, hf', real_inner_self_eq_norm_sq f, hf]
    nlinarith
  · subst i
    simp only [rotateVector, ite_true, ite_eq_right hj, inner_add_left, real_inner_smul_left,
      hf', hbase, ite_eq_right (Ne.symm hj), mul_zero, add_zero]
  · subst j
    simp only [rotateVector, ite_true, ite_eq_right hi, inner_add_right, real_inner_smul_right,
      hperp, hbase, mul_zero, add_zero]
  · simpa only [rotateVector, ite_eq_right hi, ite_eq_right hj] using hbase i j

private theorem scaled_canonical (t a b : ℝ) (i j : Four) :
    rotationScale t i * rotationScale t j * skewCanonical a b i j =
      skewCanonical a (t * b) i j := by
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [rotationScale, right, skewCanonical]

private theorem rotate_pairing {T : E →ₗ[ℝ] E} {a b : ℝ}
    (L : LeadingPlanes T a b) (f : E)
    (hperp : ∀ x : Coordinates, ⟪L.frame x, f⟫_ℝ = 0) (t : ℝ) (i j : Four) :
    ⟪rotateVector L.frame f t i, T (rotateVector L.frame f t j)⟫_ℝ =
      skewCanonical a (t * b) i j := by
  have hf' (x : Coordinates) : ⟪f, L.frame x⟫_ℝ = 0 := by
    rw [real_inner_comm, hperp]
  have hcross (i : Four) : ⟪L.frame (basis i), T f⟫_ℝ = 0 := by
    rw [← T.adjoint_inner_left, L.skew, LinearMap.neg_apply,
      L.action, inner_neg_left, hperp, neg_zero]
  have hcross' (i : Four) : ⟪f, T (L.frame (basis i))⟫_ℝ = 0 := by
    rw [L.action, hf']
  have hdiag : ⟪f, T f⟫_ℝ = 0 := by
    have h := T.adjoint_inner_right f f
    rw [L.skew, LinearMap.neg_apply, inner_neg_right] at h
    linarith only [h, real_inner_comm (T f) f]
  have hentry (i j : Four) :
      ⟪L.frame (basis i), T (L.frame (basis j))⟫_ℝ = skewCanonical a b i j := by
    rw [← compression_apply, leading_compression L]
  rw [← scaled_canonical t a b i j]
  by_cases hi : i = right 1 <;> by_cases hj : j = right 1 <;>
    simp only [rotateVector, rotationScale, hi, hj, ite_true, ite_false, map_add, map_smul,
      inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hcross,
      hcross', hdiag, hentry] <;> ring

omit [FiniteDimensional ℝ E] in
theorem extend_frame (v : Four → E) (hv : Orthonormal ℝ v) :
    ∃ Q : Frame E, ∀ i : Four, Q (basis i) = v i := by
  let A : Coordinates →ₗ[ℝ] E := basis.toBasis.constr ℝ v
  have hA (i : Four) : A (basis i) = v i := basis.toBasis.constr_basis ℝ v i
  have hAv : Orthonormal ℝ (A ∘ basis.toBasis) := by
    have h : A ∘ basis.toBasis = v := funext hA
    rw [h]
    exact hv
  have hon : Orthonormal ℝ (⇑basis.toBasis) := basis.orthonormal
  refine ⟨A.isometryOfOrthonormal (v := basis.toBasis) hon hAv, ?_⟩
  intro i
  rw [LinearMap.coe_isometryOfOrthonormal]
  exact hA i

private theorem rotation_witness {T : E →ₗ[ℝ] E} {a b : ℝ}
    (L : LeadingPlanes T a b) (f : E) (hf : ‖f‖ = 1)
    (hperp : ∀ x : Coordinates, ⟪L.frame x, f⟫_ℝ = 0)
    (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
    ∃ Q : Frame E,
      Q (basis (right 1)) = t • L.frame (basis (right 1)) + Real.sqrt (1 - t ^ 2) • f ∧
      (∀ i : Four, i ≠ right 1 → Q (basis i) = L.frame (basis i)) ∧
      compression T Q = skewCanonical a (t * b) := by
  obtain ⟨Q, hQ⟩ := extend_frame _ (rotate_orthonormal L.frame f hf hperp t ht)
  refine ⟨Q, ?_, ?_, ?_⟩
  · rw [hQ, rotateVector]
    simp only [ite_true]
  · intro i hi
    rw [hQ, rotateVector]
    exact ite_eq_right hi
  · apply Matrix.ext
    intro i j
    rw [compression_apply, hQ i, hQ j]
    exact rotate_pairing L f hperp t i j

/-- The range is empty below dimension four. In dimension four it is the
singleton given by the two blocks. A fifth orthogonal direction fills the interval. -/
theorem sharp_compression_range (T : E →ₗ[ℝ] E) (a b : ℝ)
    (leading : 4 ≤ Module.finrank ℝ E → LeadingPlanes T a b) :
    Set.range (fun Q : Frame E => (compression T Q).det) =
      if Module.finrank ℝ E < 4 then ∅
      else if Module.finrank ℝ E = 4 then {a ^ 2 * b ^ 2}
      else Set.Icc 0 (a ^ 2 * b ^ 2) := by
  classical
  split_ifs with hlt heq
  · apply Set.eq_empty_iff_forall_notMem.mpr
    rintro r ⟨Q, rfl⟩
    have h := LinearMap.finrank_le_finrank_of_injective Q.injective
    rw [canonical_coordinates_dim] at h
    omega
  · let L := leading heq.ge
    have hQ : Function.Surjective L.frame :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (canonical_coordinates_dim.trans heq.symm)).mp L.frame.injective
    ext r
    constructor
    · rintro ⟨Q, rfl⟩
      change (compression T Q).det ∈ _
      have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (canonical_coordinates_dim.trans heq.symm)).mp Q.injective
      rw [frame_det_of_surjective T Q hsurj, ← frame_det_of_surjective T L.frame hQ,
        leading_compression L, canonical_det]
      exact Set.mem_singleton _
    · intro hr
      rw [Set.mem_singleton_iff] at hr
      exact ⟨L.frame, by
        change (compression T L.frame).det = r
        rw [leading_compression L, canonical_det, hr]⟩
  · have hd : 4 < Module.finrank ℝ E := by omega
    let L := leading hd.le
    ext r
    constructor
    · rintro ⟨Q, rfl⟩
      obtain ⟨M, m, _, hm, hmM, hMa, hmb, _, _, hdet⟩ :=
        ordered_blocks T L.skew Q a b _ _ L.upper L.upper_perp
      change (compression T Q).det ∈ _
      rw [hdet]
      exact ⟨mul_nonneg (sq_nonneg _) (sq_nonneg _), by gcongr <;> exact hm.trans hmM⟩
    · intro hr
      by_cases hzero : a ^ 2 * b ^ 2 = 0
      · exact ⟨L.frame, by
          change (compression T L.frame).det = r
          rw [leading_compression L, canonical_det]
          linarith [hr.1, hr.2]⟩
      · have hpos : 0 < a ^ 2 * b ^ 2 :=
          lt_of_le_of_ne (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm hzero)
        let t := Real.sqrt (r / (a ^ 2 * b ^ 2))
        have hsq : t ^ 2 = r / (a ^ 2 * b ^ 2) := Real.sq_sqrt (div_nonneg hr.1 hpos.le)
        have ht : t ∈ Set.Icc 0 1 := ⟨Real.sqrt_nonneg _, by
          have h := (div_le_one hpos).mpr hr.2
          rw [← hsq] at h
          nlinarith [Real.sqrt_nonneg (r / (a ^ 2 * b ^ 2))]⟩
        obtain ⟨f, hf, hperp⟩ := extra_unit L.frame hd
        obtain ⟨Q, _, _, hQ⟩ := rotation_witness L f hf hperp t ht
        refine ⟨Q, ?_⟩
        change (compression T Q).det = r
        rw [hQ, canonical_det, mul_pow, mul_left_comm, hsq]
        exact div_mul_cancel₀ _ hzero

private abbrev weight (a b : ℝ) : Fin 2 → ℝ := ![a, b]

theorem canonical_action_left (a b : ℝ) (j : Fin 2) :
    (skewCanonical a b).toEuclideanLin (basis (left j)) =
      weight a b j • basis (right j) := by
  ext i

  rcases i with i | i <;> fin_cases j <;> fin_cases i <;>
    simp [basis, EuclideanSpace.basisFun_apply, skewCanonical, Matrix.toLpLin_apply]

theorem canonical_action_right (a b : ℝ) (j : Fin 2) :
    (skewCanonical a b).toEuclideanLin (basis (right j)) =
      (-weight a b j) • basis (left j) := by
  ext i
  rcases i with i | i <;> fin_cases j <;> fin_cases i <;>
    simp [basis, EuclideanSpace.basisFun_apply, skewCanonical, Matrix.toLpLin_apply]

private theorem residual_eq_zero (Q : Frame E) (y : E)
    (h : ‖y‖ ≤ ‖Q.adjoint y‖) : y = Q (Q.adjoint y) := by
  have hsq : ‖y‖ ^ 2 ≤ ‖Q.adjoint y‖ ^ 2 := by gcongr
  have hz : ‖y - Q (Q.adjoint y)‖ = 0 := by
    nlinarith [pull_remainder Q y, sq_nonneg ‖y - Q (Q.adjoint y)‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

private theorem skew_pair (T : E →ₗ[ℝ] E) (hT : T.adjoint = -T) (x y : E) :
    ⟪x, T y⟫_ℝ = -⟪T x, y⟫_ℝ := by
  rw [← T.adjoint_inner_left, hT, LinearMap.neg_apply, inner_neg_left]

/-- A norm maximizer belongs to the leading plane when the two speeds are distinct. -/
private theorem top_norm_mem {T : E →ₗ[ℝ] E} {a b : ℝ}
    (L : LeadingPlanes T a b) (hab : b < a) {x : E} (hx : ‖T x‖ = a * ‖x‖) :
    x ∈ Submodule.span ℝ (Set.range (fun i : Fin 2 =>
      ![L.frame (basis (left 0)), L.frame (basis (right 0))] i)) := by
  let u := L.frame (basis (left 0))
  let v := L.frame (basis (right 0))
  have hu : ⟪u, u⟫_ℝ = 1 := by simp [u]
  have hv : ⟪v, v⟫_ℝ = 1 := by simp [v]
  have huv : ⟪u, v⟫_ℝ = 0 :=
    orthonormal_iff_ite.mp (basis.orthonormal.comp_linearIsometry L.frame) _ _
  have hvu : ⟪v, u⟫_ℝ = 0 := (real_inner_comm _ _).trans huv
  have hTu : T u = a • v := by
    change T (L.frame (basis (left 0))) = _
    rw [L.action, canonical_action_left, map_smul]
    rfl
  have hTv : T v = (-a) • u := by
    change T (L.frame (basis (right 0))) = _
    rw [L.action, canonical_action_right, map_smul]
    rfl
  let α := ⟪u, x⟫_ℝ
  let β := ⟪v, x⟫_ℝ
  let p := α • u + β • v
  let r := x - p
  have hur : ⟪u, r⟫_ℝ = 0 := by
    simp only [r, p, inner_sub_right, inner_add_right, real_inner_smul_right, hu, huv, α]
    ring
  have hvr : ⟪v, r⟫_ℝ = 0 := by
    simp only [r, p, inner_sub_right, inner_add_right, real_inner_smul_right, hv, hvu, β]
    ring
  have hpr : ⟪p, r⟫_ℝ = 0 := by
    simp [p, inner_add_left, real_inner_smul_left, hur, hvr]
  have hTur : ⟪u, T r⟫_ℝ = 0 := by
    rw [skew_pair T L.skew, hTu, real_inner_smul_left, hvr, mul_zero, neg_zero]
  have hTvr : ⟪v, T r⟫_ℝ = 0 := by
    rw [skew_pair T L.skew, hTv, real_inner_smul_left, hur, mul_zero, neg_zero]
  have hTp : T p = (α * a) • v + (β * (-a)) • u := by
    simp only [p, map_add, map_smul, hTu, hTv, smul_smul]
  have hTpr : ⟪T p, T r⟫_ℝ = 0 := by
    simp [hTp, inner_add_left, real_inner_smul_left, hTur, hTvr]
  have hpsq : ‖T p‖ ^ 2 = a ^ 2 * ‖p‖ ^ 2 := by
    simp only [hTp, p, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, hu, hv, huv, hvu]
    ring
  have hx' : p + r = x := by simp [r]
  have hn : ‖p + r‖ ^ 2 = ‖p‖ ^ 2 + ‖r‖ ^ 2 := by
    simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_real hpr
  rw [hx'] at hn
  have hTn : ‖T p + T r‖ ^ 2 = ‖T p‖ ^ 2 + ‖T r‖ ^ 2 := by
    simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_real hTpr
  rw [← map_add, hx', hx, mul_pow, hpsq, hn, mul_add, add_left_cancel_iff] at hTn
  have hbound := L.upper_perp r hur hvr
  have hr : r = 0 := by
    by_contra hr
    have hp := norm_pos_iff.mpr hr
    have hgt : b * ‖r‖ < a * ‖r‖ := mul_lt_mul_of_pos_right hab hp
    have hsq : ‖T r‖ ^ 2 < (a * ‖r‖) ^ 2 := by
      gcongr
      exact hbound.trans_lt hgt
    rw [mul_pow, hTn] at hsq
    exact (lt_irrefl _ hsq)
  have hxP : x = p := sub_eq_zero.mp hr
  rw [hxP]
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
  · exact Submodule.subset_span ⟨0, rfl⟩
  · exact Submodule.subset_span ⟨1, rfl⟩

private theorem squared_product_eq {a b M m : ℝ} (hb : 0 < b) (hab : b ≤ a)
    (hm : 0 ≤ m) (hmM : m ≤ M) (hMa : M ≤ a) (hmb : m ≤ b)
    (hd : M ^ 2 * m ^ 2 = a ^ 2 * b ^ 2) : M = a ∧ m = b := by
  have ha := hb.trans_le hab
  have hM := hm.trans hmM
  have hprod : M * m = a * b := by
    have h := hd
    rw [← mul_pow, ← mul_pow] at h
    nlinarith [mul_nonneg hM hm, mul_pos ha hb]
  have hM' : a ≤ M := by
    by_contra! hn
    have h₁ := mul_le_mul_of_nonneg_left hmb hM
    have h₂ := mul_lt_mul_of_pos_right hn hb
    linarith
  have hm' : b ≤ m := by
    by_contra! hn
    have h₁ := mul_le_mul_of_nonneg_right hMa hm
    have h₂ := mul_lt_mul_of_pos_left hn ha
    linarith
  exact ⟨le_antisymm hMa hM', le_antisymm hmb hm'⟩

/-- For `0 < b`, the compression attains the maximum exactly when an orthogonal rebase of `Q`
intertwines its two canonical rotation blocks of speeds `a` and `b` with `T`.
At tied speeds, maximizing frames can use different ambient rotation planes. -/
theorem compression_maximum_iff {T : E →ₗ[ℝ] E} {a b : ℝ}
    (L : LeadingPlanes T a b) (hb : 0 < b) (Q : Frame E) :
    (compression T Q).det = a ^ 2 * b ^ 2 ↔
      ∃ U : Matrix Four Four ℝ, Uᵀ * U = 1 ∧
        ∀ x : Coordinates,
          T (Q (U.toEuclideanLin x)) =
            Q (U.toEuclideanLin ((skewCanonical a b).toEuclideanLin x)) := by
  constructor
  · intro hmax
    obtain ⟨M, m, U, hm, hmM, hMa, hmb, hU, hC, hd⟩ :=
      ordered_blocks T L.skew Q a b _ _ L.upper L.upper_perp
    obtain ⟨hMa', hmb'⟩ := squared_product_eq hb L.ordered hm hmM hMa hmb (hd.symm.trans hmax)
    subst M
    subst m
    let F := orthogonalFrame U hU
    let R := Q.comp F
    have hon := orthonormal_iff_ite.mp (basis.orthonormal.comp_linearIsometry R)
    have hcomp (x : Coordinates) :
        Q.adjoint (T (R x)) = F ((skewCanonical a b).toEuclideanLin x) :=
      compression_in_canonical_frame T Q hU hC x
    have hleft (j : Fin 2) :
        Q.adjoint (T (R (basis (left j)))) = weight a b j • F (basis (right j)) := by
      rw [hcomp, canonical_action_left, map_smul]
    have hright (j : Fin 2) :
        Q.adjoint (T (R (basis (right j)))) = (-weight a b j) • F (basis (left j)) := by
      rw [hcomp, canonical_action_right, map_smul]
    have hunit (i : Four) : ‖R (basis i)‖ = 1 := by simp [R]
    have hproj (i : Four) :
        ‖Q.adjoint (T (R (basis i)))‖ = Sum.elim (weight a b) (weight a b) i := by
      rcases i with i | i
      · rw [hleft, norm_smul, F.norm_map, basis.norm_eq_one, mul_one]
        fin_cases i <;> simp [weight, Real.norm_eq_abs, abs_of_nonneg hb.le,
          abs_of_nonneg (hb.le.trans L.ordered)]
      · rw [hright, norm_smul, F.norm_map, basis.norm_eq_one, mul_one]
        fin_cases i <;> simp [weight, Real.norm_eq_abs, abs_of_nonneg hb.le,
          abs_of_nonneg (hb.le.trans L.ordered)]
    have hfast (i : Four) (hi : Sum.elim (weight a b) (weight a b) i = a) :
        ‖T (R (basis i))‖ = a * ‖R (basis i)‖ := by
      apply le_antisymm (L.upper _)
      rw [hunit, mul_one, ← hi, ← hproj]
      exact pull_le Q _
    have hcap (i : Four) :
        ‖T (R (basis i))‖ ≤ Sum.elim (weight a b) (weight a b) i := by
      rcases eq_or_lt_of_le L.ordered with he | hs
      · rw [show Sum.elim (weight a b) (weight a b) i = a by
            rcases i with i | i <;> fin_cases i <;> simp [weight, he],
          ← mul_one a, ← hunit i]
        exact L.upper _
      · let X (j : Fin 2) := ![R (basis (left 0)), R (basis (right 0))] j
        let Y (j : Fin 2) := ![L.frame (basis (left 0)), L.frame (basis (right 0))] j
        have hX : Orthonormal ℝ X := by
          apply orthonormal_iff_ite.mpr
          intro j k
          fin_cases j <;> fin_cases k <;> exact hon _ _
        have hY : Orthonormal ℝ Y := by
          apply orthonormal_iff_ite.mpr
          intro j k
          have hY := orthonormal_iff_ite.mp (basis.orthonormal.comp_linearIsometry L.frame)
          fin_cases j <;> fin_cases k <;> exact hY _ _
        have hXY : Submodule.span ℝ (Set.range X) = Submodule.span ℝ (Set.range Y) := by
          apply Submodule.eq_of_le_of_finrank_le
          · apply Submodule.span_le.mpr
            rintro _ ⟨j, rfl⟩
            fin_cases j
            · exact top_norm_mem L hs (hfast (left 0) rfl)
            · exact top_norm_mem L hs (hfast (right 0) rfl)
          · rw [finrank_span_eq_card hX.linearIndependent, finrank_span_eq_card hY.linearIndependent]
        have hslow (i : Four) (h₁ : left 0 ≠ i) (h₂ : right 0 ≠ i) :
            ‖T (R (basis i))‖ ≤ b := by
          have hz : Submodule.span ℝ (Set.range X) ≤
              LinearMap.ker ((innerSL ℝ (R (basis i))).toLinearMap) := by
            apply Submodule.span_le.mpr
            rintro _ ⟨j, rfl⟩
            change X j ∈ LinearMap.ker ((innerSL ℝ (R (basis i))).toLinearMap)
            apply LinearMap.mem_ker.mpr
            change ⟪R (basis i), X j⟫_ℝ = 0
            rw [real_inner_comm]
            fin_cases j
            · exact (hon (left 0) i).trans (ite_eq_right h₁)
            · exact (hon (right 0) i).trans (ite_eq_right h₂)
          rw [hXY] at hz
          have hYz (j : Fin 2) : ⟪Y j, R (basis i)⟫_ℝ = 0 := by
            rw [real_inner_comm]
            exact LinearMap.mem_ker.mp (hz (Submodule.subset_span ⟨j, rfl⟩))
          simpa only [hunit, mul_one] using L.upper_perp _ (hYz 0) (hYz 1)
        rcases i with i | i <;> fin_cases i
        · change ‖T (R (basis (left 0)))‖ ≤ a
          simpa only [hunit, mul_one] using L.upper (R (basis (left 0)))
        · exact hslow (left 1) (by decide) (by decide)
        · change ‖T (R (basis (right 0)))‖ ≤ a
          simpa only [hunit, mul_one] using L.upper (R (basis (right 0)))
        · exact hslow (right 1) (by decide) (by decide)
    have heq (i : Four) :
        T (R (basis i)) = Q (F ((skewCanonical a b).toEuclideanLin (basis i))) := by
      rw [← hcomp]
      exact residual_eq_zero Q _ ((hcap i).trans_eq (hproj i).symm)
    refine ⟨U, hU, ?_⟩
    have hmap : T.comp R.toLinearMap =
        R.toLinearMap.comp (skewCanonical a b).toEuclideanLin :=
      basis.toBasis.ext heq
    exact fun x => DFunLike.congr_fun hmap x
  · rintro ⟨U, hU, hact⟩
    let F := orthogonalFrame U hU
    have hF : Function.Surjective F := LinearMap.injective_iff_surjective.mp F.injective
    have hC : compression T Q = U * skewCanonical a b * Uᵀ := by
      apply Matrix.toEuclideanLin.injective
      rw [compression_toEuclideanLin, mul_lin, mul_lin]
      apply LinearMap.ext
      intro x
      obtain ⟨y, rfl⟩ := hF x
      have hU' : Uᵀ.toEuclideanLin (F y) = y := by
        change (Uᵀ.toEuclideanLin ∘ₗ U.toEuclideanLin) y = y
        rw [← mul_lin, hU, one_lin, LinearMap.id_apply]
      change Q.adjoint (T (Q (F y))) =
        U.toEuclideanLin ((skewCanonical a b).toEuclideanLin (Uᵀ.toEuclideanLin (F y)))
      rw [hU', show T (Q (F y)) = Q (F ((skewCanonical a b).toEuclideanLin y)) from hact y]
      exact DFunLike.congr_fun Q.adjoint_comp_self' _
    exact (SkewBlock.frobSq_det_of_canonical _ _ _ _ hU hC).2

end FourObservableCompression

end D5.S3.QuantumBounds.Designs
