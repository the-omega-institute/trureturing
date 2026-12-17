/- GID: D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSpectralStability/CentredEndpointRank
   generality: I
   mirror-B: none(waiver:internal proof dependency of CentredEndpointFrames)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Rank of positive four-corner frames related by affine interpolation. -/

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic
import Mathlib.Analysis.Matrix.Spectrum

open Matrix
open scoped RealInnerProductSpace ComplexOrder

namespace D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSpectralStability.CentredEndpointFrames

variable {n : Type*} [Fintype n]

private theorem rank_add_upper (A B : Matrix n n ℂ) :
    (A + B).rank ≤ A.rank + B.rank := by
  rw [Matrix.rank, Matrix.mulVecLin_add, Matrix.rank, Matrix.rank]
  exact (Submodule.finrank_mono (LinearMap.range_add_le A.mulVecLin B.mulVecLin)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

private theorem rank_le_psd_add {A B : Matrix n n ℂ}
    (a : A.PosSemidef) (b : B.PosSemidef) : A.rank ≤ (A + B).rank := by
  have inclusion : LinearMap.ker (A + B).mulVecLin ≤ LinearMap.ker A.mulVecLin := by
    intro v hv
    change (A + B) *ᵥ v = 0 at hv
    change A *ᵥ v = 0
    apply a.dotProduct_mulVec_zero_iff.mp
    rw [Matrix.add_mulVec] at hv
    have ht := congrArg (fun w => star v ⬝ᵥ w) hv
    rw [dotProduct_add, dotProduct_zero] at ht
    exact (add_eq_zero_iff_of_nonneg (a.dotProduct_mulVec_nonneg v)
      (b.dotProduct_mulVec_nonneg v)).mp ht |>.1
  have kh := Submodule.finrank_mono inclusion
  have ha := A.mulVecLin.finrank_range_add_finrank_ker
  have hab := (A + B).mulVecLin.finrank_range_add_finrank_ker
  change A.rank + _ = _ at ha
  change (A+B).rank + _ = _ at hab
  omega

private theorem psd_real_smul {A : Matrix n n ℂ} (a : A.PosSemidef)
    {c : ℝ} (hc : 0 ≤ c) : ((c : ℂ) • A).PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨a.isHermitian.smul (by simp [IsSelfAdjoint]), fun v => ?_⟩
  rw [smul_mulVec, dotProduct_smul]
  exact mul_nonneg (Complex.zero_le_real.mpr hc) (a.dotProduct_mulVec_nonneg v)

private theorem rank_real_smul (A : Matrix n n ℂ) {c : ℝ} (hc : c ≠ 0) :
    ((c : ℂ) • A).rank = A.rank :=
  rank_smul_of_mem_nonZeroDivisors A (mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hc))

/-- A nontrivial positive centered interpolation forces rank at most one,
because the rank-one output contains a positive multiple of the full frame. -/
private theorem rank_le_one_of_positive_interpolation {H S T : Matrix n n ℂ} {c d : ℝ}
    (hH : H.PosSemidef) (hS : S.PosSemidef) (hc : 0 < c) (hd : 0 ≤ d)
    (hT : T.rank ≤ 1) (interp : T = (c : ℂ) • H + (d : ℂ) • S) :
    H.rank ≤ 1 := by
  calc
    H.rank = ((c : ℂ) • H).rank := (rank_real_smul H hc.ne').symm
    _ ≤ ((c : ℂ) • H + (d : ℂ) • S).rank :=
      rank_le_psd_add (psd_real_smul hH hc.le) (psd_real_smul hS hd)
    _ ≤ 1 := interp ▸ hT

/-- A negative centered interpolation expresses the frame as a sum of two
rank-one terms, giving the rank-two upper bound. -/
private theorem rank_le_two_of_negative_interpolation {H S T : Matrix n n ℂ} {c d : ℝ}
    (hc : c ≠ 0) (hd : d ≠ 0) (hS : S.rank ≤ 1) (hT : T.rank ≤ 1)
    (interp : (c : ℂ) • H = T + (d : ℂ) • S) :
    H.rank ≤ 2 := by
  have bound : (T + (d : ℂ) • S).rank ≤ T.rank + S.rank := by
    simpa only [rank_real_smul S hd] using rank_add_upper T ((d : ℂ) • S)
  rw [← interp, rank_real_smul H hc] at bound
  omega

/-- On the two-dimensional frame support, complementary rank-one terms
at the negative endpoint have equal centered lengths. -/
private theorem negative_rank_two_coefficient
    (S T : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) {d : ℝ} (positive : 0 < d)
    (total : ∑ i, S i = 1) (rankS : ∀ i, (S i).rank ≤ 1)
    (rankT : ∀ i, (T i).rank ≤ 1)
    (pair : ∀ i, T i = (((1 + d) / 4 : ℝ) : ℂ) • 1 - (d : ℂ) • S i) :
    d = 1 := by
  let c : ℂ := (((1 + d) / 4 : ℝ) : ℂ)
  let e : ℂ := d
  have dpos : e ≠ 0 := by
    dsimp [e]
    exact_mod_cast positive.ne'
  have cpos : c ≠ 0 := by
    dsimp [c]
    exact_mod_cast (by linarith : (1 + d) / 4 ≠ 0)
  have det_zero {A : Matrix (Fin 2) (Fin 2) ℂ} (rank : A.rank ≤ 1) : A.det = 0 := by
    by_contra h
    have hr := Matrix.rank_of_det_ne_zero h
    rw [Fintype.card_fin] at hr
    omega
  have trace_term (i : Fin 4) : (S i).trace = c / e := by
    have equation : (T i).det = c^2 - c*e*(S i).trace + e^2*(S i).det := by
      rw [pair i]
      change (c • 1 - e • S i).det = _
      simp [Matrix.det_fin_two, Matrix.trace_fin_two]
      ring
    rw [det_zero (rankT i), det_zero (rankS i), mul_zero, add_zero] at equation
    have product : c * (e * (S i).trace - c) = 0 := by linear_combination equation
    exact (eq_div_iff dpos).2 (by
      rw [mul_comm]
      exact sub_eq_zero.mp ((mul_eq_zero.mp product).resolve_left cpos))
  have tr : (2 : ℂ) = 4 * (c/e) := by
    have h := congrArg Matrix.trace total
    simpa [Matrix.trace_sum, trace_term, Matrix.trace_one, Fintype.card_fin] using h.symm
  have hc : (2 : ℂ)*e = 4*c := by
    have subst : (2 : ℂ)/4 = c/e := by linear_combination tr / 4
    linear_combination 4 * (eq_div_iff dpos).mp subst
  have hr : (2 : ℝ)*d = 4*((1+d)/4) := by
    dsimp [c, e] at hc
    exact_mod_cast hc
  linarith

variable {n : Type*} [Fintype n]

private theorem negative_coefficient_of_rank_two
    (H : Matrix n n ℂ) (S T : Fin 4 → Matrix n n ℂ)
    (pos : H.PosSemidef) (rank : H.rank = 2) {d : ℝ} (positive : 0 < d)
    (total : ∑ i, S i = H) (rankS : ∀ i, (S i).rank ≤ 1)
    (rankT : ∀ i, (T i).rank ≤ 1)
    (pair : ∀ i, T i = (((1 + d) / 4 : ℝ) : ℂ) • H - (d : ℂ) • S i) :
    d = 1 := by
  classical
  let herm := pos.isHermitian
  have supportCard : Fintype.card {j // herm.eigenvalues j ≠ 0} = 2 :=
    herm.rank_eq_card_non_zero_eigs.symm.trans rank
  let support := (Fintype.equivFinOfCardEq supportCard).symm
  let j (k : Fin 2) : n := (support k).val
  have inj : Function.Injective j := Subtype.val_injective.comp support.injective
  have positiveEigen (k : Fin 2) : 0 < herm.eigenvalues (j k) :=
    lt_of_le_of_ne (pos.eigenvalues_nonneg _) (support k).prop.symm
  let U := herm.eigenvectorUnitary
  let diag : Matrix (Fin 2) (Fin 2) ℂ :=
    diagonal fun k => ((Real.sqrt (herm.eigenvalues (j k)))⁻¹ : ℝ)
  have sub_add (X Y : Matrix n n ℂ) : (X + Y).submatrix j j =
      X.submatrix j j + Y.submatrix j j := rfl
  have sub_smul (c : ℂ) (X : Matrix n n ℂ) : (c • X).submatrix j j =
      c • X.submatrix j j := rfl
  let compress : Matrix n n ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ := {
    toFun X := diag * ((Unitary.conjStarAlgAut ℂ _ (star U) X).submatrix j j) * diag
    map_add' X Y := by
      simp [sub_add, Matrix.mul_add, Matrix.add_mul]
    map_smul' c X := by
      simp [sub_smul] }
  have normalized : compress H = 1 := by
    change diag * ((Unitary.conjStarAlgAut ℂ _ (star U) H).submatrix j j) * diag = 1
    rw [herm.conjStarAlgAut_star_eigenvectorUnitary]
    have reshape :
        (diagonal (RCLike.ofReal ∘ herm.eigenvalues) : Matrix n n ℂ).submatrix j j =
          diagonal (fun k => (herm.eigenvalues (j k) : ℂ)) := by
      ext a b
      by_cases h : a = b
      · subst b
        simp
      · have different : j a ≠ j b := fun bad => h (inj bad)
        simp [diagonal_apply_ne _ different, diagonal_apply_ne _ h]
    rw [reshape]
    ext a b
    simp only [diag, mul_diagonal]
    by_cases eq : a = b
    · subst b
      simp only [diagonal_apply_eq, one_apply_eq]
      have root : Real.sqrt (herm.eigenvalues (j a)) ≠ 0 := (Real.sqrt_pos.2 (positiveEigen a)).ne'
      have square := Real.sq_sqrt (positiveEigen a).le
      norm_cast
      calc
        _ = (Real.sqrt (herm.eigenvalues (j a)))⁻¹ *
          (Real.sqrt (herm.eigenvalues (j a)))^2 *
          (Real.sqrt (herm.eigenvalues (j a)))⁻¹ := by rw [square]
        _ = 1 := by field_simp
    · simp [diagonal_apply_ne _ eq, one_apply_ne eq]
  have rank_compress (X : Matrix n n ℂ) : (compress X).rank ≤ X.rank := by
    change (diag * ((Unitary.conjStarAlgAut ℂ _ (star U) X).submatrix j j) * diag).rank ≤ X.rank
    rw [Unitary.conjStarAlgAut_star_apply]
    exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans
      ((Matrix.rank_submatrix_le _ _ _).trans ((Matrix.rank_mul_le_left _ _).trans
        (Matrix.rank_mul_le_right _ _))))
  apply negative_rank_two_coefficient (compress ∘ S) (compress ∘ T) positive
  · rw [show ∑ i, (compress ∘ S) i = compress (∑ i, S i) by exact (map_sum compress _ _).symm,
      total, normalized]
  · exact fun i => (rank_compress (S i)).trans (rankS i)
  · exact fun i => (rank_compress (T i)).trans (rankT i)
  · intro i
    simpa [Function.comp_def, normalized] using congrArg compress (pair i)

variable {n : Type*} [Fintype n]

/-- At a centred endpoint with unequal nonzero excesses, the common frame can
have rank only one. The negative endpoint has rank at most two generally. -/
theorem unequal_and_negative_endpoint_bounds
    (H : Matrix n n ℂ) (S T : Fin 4 → Matrix n n ℂ) (pos : H.PosSemidef)
    (posS : ∀ i, (S i).PosSemidef) (posT : ∀ i, (T i).PosSemidef)
    (total : ∑ i, S i = H) (rankS : ∀ i, (S i).rank ≤ 1) (rankT : ∀ i, (T i).rank ≤ 1)
    (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (endpoint : c^2 = a*b)
    (interp : ∀ i, T i = (((1-c/a)/4 : ℝ) : ℂ) • H + ((c/a : ℝ) : ℂ) • S i) :
    (a ≠ b → H.rank ≤ 1) ∧ (c < 0 → H.rank ≤ 2) := by
  have cnz : c ≠ 0 := by
    intro zero
    rw [zero, zero_pow (by decide : 2 ≠ 0)] at endpoint
    exact (mul_pos ha hb).ne' endpoint.symm
  let d := c/a
  have dnz : d ≠ 0 := div_ne_zero cnz ha.ne'
  have dSq : d^2 * a = b := by
    apply mul_right_cancel₀ ha.ne'
    calc
      _ = (d*a)^2 := by ring
      _ = _ := by rw [show d*a = c from div_mul_cancel₀ c ha.ne', endpoint, mul_comm]
  have negative (hc : c < 0) : H.rank ≤ 2 := by
    let e := -d
    have he : 0 < e := neg_pos.mpr (div_neg_of_neg_of_pos hc ha)
    have norm : 0 < (1+e)/4 := by positivity
    have flip (i : Fin 4) : (((1+e)/4 : ℝ) : ℂ) • H = T i + (e : ℂ) • S i := by
      rw [interp i]
      change (((1+e)/4 : ℝ) : ℂ) • H =
        (((1-d)/4 : ℝ) : ℂ) • H + (d : ℂ) • S i + (e : ℂ) • S i
      rw [show 1+e = 1-d by rfl, add_assoc, ← add_smul]
      simp [e]
    exact rank_le_two_of_negative_interpolation norm.ne' he.ne' (rankS 0) (rankT 0) (flip 0)
  refine ⟨?_, negative⟩
  intro different
  rcases lt_or_gt_of_ne cnz with hc | hc
  · by_contra! contra
    have exactly : H.rank = 2 := by
      have bound := negative hc
      omega
    let e := -d
    have he : 0 < e := neg_pos.mpr (div_neg_of_neg_of_pos hc ha)
    have flip (i : Fin 4) :
        T i = (((1+e)/4 : ℝ) : ℂ) • H - (e : ℂ) • S i := by
      rw [interp i]
      change (((1-d)/4 : ℝ) : ℂ) • H + (d : ℂ) • S i =
        (((1+e)/4 : ℝ) : ℂ) • H - (e : ℂ) • S i
      simp [e, sub_eq_add_neg]
    have eOne : e = 1 :=
      negative_coefficient_of_rank_two H S T pos exactly he total rankS rankT flip
    have dNeg : d = -1 := by dsimp [e] at eOne; linarith
    rw [dNeg] at dSq
    apply different
    nlinarith
  · have hd : 0 < d := div_pos hc ha
    rcases lt_trichotomy d 1 with dl | deq | dl
    · exact rank_le_one_of_positive_interpolation pos (posS 0)
        (by linarith : 0 < (1-d)/4) hd.le (rankT 0) (interp 0)
    · rw [deq] at dSq
      exact (different (by simpa using dSq)).elim
    · have invert (i : Fin 4) : S i = (((1-d⁻¹)/4 : ℝ) : ℂ) • H +
          ((d⁻¹ : ℝ) : ℂ) • T i := by
        rw [interp i]
        change S i = (((1-d⁻¹)/4 : ℝ) : ℂ) • H +
          ((d⁻¹ : ℝ) : ℂ) • ((((1-d)/4 : ℝ) : ℂ) • H + (d : ℂ) • S i)
        rw [smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]
        push_cast
        have hZero : (1-(d : ℂ)⁻¹)/4 + (d : ℂ)⁻¹ * ((1-(d : ℂ))/4) = 0 := by
          field_simp [show (d : ℂ) ≠ 0 by exact_mod_cast dnz]
          ring
        rw [hZero, inv_mul_cancel₀ (show (d : ℂ) ≠ 0 by exact_mod_cast dnz)]
        simp
      have inv_lt : d⁻¹ < 1 := (inv_lt_one₀ hd).2 dl
      exact rank_le_one_of_positive_interpolation pos (posT 0)
        (by linarith : 0 < (1-d⁻¹)/4) (inv_nonneg.mpr hd.le) (rankS 0) (invert 0)

end D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSpectralStability.CentredEndpointFrames
