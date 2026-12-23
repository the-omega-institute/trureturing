/- GID: D5/S3/Quantum/Information/GramGeometry/RealFlatRectangularFifthPrefix
   generality: I
   mirror-B: D5/B/S3/Quantum/Information/GramGeometry/RealFlatRectangularFifthPrefix
   mirror-E: none(waiver:kernel-checked-matrix-proof)
   anchors: []
   utility: none
   digest: The leading five eigenvalues of a real flat rectangular product Gram. -/

import D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix WithLp
open scoped BigOperators MatrixOrder RealInnerProductSpace

namespace D5.S3.Quantum.Information.GramGeometry.RealFlatRectangularFifthPrefix

open _root_.D5.S3.Quantum.Foundation.FlatRealCompositionGram (productVector)
open _root_.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum
  (contraction_slice_covariance_trace_le)
open _root_.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum.Internal
  (gramSlice)

private theorem norm_sq_eq_dot {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [dotProduct, pow_two]

/-- The raw fifth spectral prefix is at most four per slice and one more,
for an exactly product-flat real rectangular Gram with at least two slices. -/
theorem raw_flat_rectangular_prefix_five_le
    {m : ℕ} (hm : 2 ≤ m)
    (B : Matrix (Fin m × Fin 5) (Fin m × Fin 5) ℝ) (hB : B.PosSemidef)
    (hflat : ∀ (x : Fin m → ℝ) (y : Fin 5 → ℝ),
      productVector x y ⬝ᵥ (B *ᵥ productVector x y) = (x ⬝ᵥ x) * (y ⬝ᵥ y)) :
    (∑ a : Fin 5, hB.isHermitian.eigenvalues₀
      (Fin.castLE (show 5 ≤ Fintype.card (Fin m × Fin 5) by
        simp only [Fintype.card_prod, Fintype.card_fin]
        omega) a)) ≤ 4 * (m : ℝ) + 1 := by
  classical
  let J := Fin m × Fin 5
  have h5 : 5 ≤ Fintype.card J := by
    simp only [J, Fintype.card_prod, Fintype.card_fin]
    omega
  let e : Fin (Fintype.card J) ≃ J := Fintype.equivOfCardEq (Fintype.card_fin _)
  let index (a : Fin 5) : J := e (Fin.castLE h5 a)
  let w (a : Fin 5) := hB.isHermitian.eigenvectorBasis (index a)
  have hw : Orthonormal ℝ w :=
    hB.isHermitian.eigenvectorBasis.orthonormal.comp index
      (e.injective.comp (Fin.castLE_injective h5))
  let F : Matrix J J ℝ := CFC.sqrt B
  have hF : F.PosSemidef := (CFC.sqrt_nonneg B).posSemidef
  have htranspose : Fᵀ = F := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hF.isHermitian.eq
  have hFF : F * F = B := by
    simpa only [F, pow_two] using CFC.sq_sqrt B hB.nonneg
  have hrow : F * Fᵀ = B := by rw [htranspose, hFF]
  have hcol : Fᵀ * F = B := by rw [htranspose, hFF]
  have hnorm (x : EuclideanSpace ℝ (Fin m)) (hx : ‖x‖ = 1) (y : Fin 5 → ℝ) :
      ‖(WithLp.toLp 2 (F *ᵥ productVector x.ofLp y) : EuclideanSpace ℝ J)‖ ^ 2 =
        y ⬝ᵥ y := by
    rw [norm_sq_eq_dot]
    change (F *ᵥ productVector x.ofLp y) ⬝ᵥ (F *ᵥ productVector x.ofLp y) = _
    rw [← Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, hcol, hflat,
      ← norm_sq_eq_dot, hx, one_pow, one_mul]
  let T : Matrix (Fin m) (Fin 5 × Fin 5) ℝ :=
    fun i aj => ∑ k : J, (w aj.1).ofLp k * F k (i, aj.2)
  have hcoords (x : EuclideanSpace ℝ (Fin m)) (y : Fin 5 → ℝ) (a : Fin 5) :
      (gramSlice T x *ᵥ y) a =
        ⟪w a, WithLp.toLp 2 (F *ᵥ productVector x.ofLp y)⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    change (∑ j, (∑ i, x.ofLp i * ∑ k : J, (w a).ofLp k * F k (i, j)) * y j) =
      ∑ k : J, (∑ ij : J, F k ij * (x.ofLp ij.1 * y ij.2)) * (w a).ofLp k
    simp only [J, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
    calc
      _ = ∑ j, ∑ k : Fin m, ∑ l : Fin 5, ∑ i,
          x.ofLp i * ((w a).ofLp (k, l) * F (k, l) (i, j)) * y j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
  have hpair (x : EuclideanSpace ℝ (Fin m)) (hx : ‖x‖ = 1) (u y : Fin 5 → ℝ) :
      (u ⬝ᵥ (gramSlice T x *ᵥ y)) ^ 2 ≤ (u ⬝ᵥ u) * (y ⬝ᵥ y) := by
    have hb := hw.sum_inner_products_le (s := Finset.univ)
      (WithLp.toLp 2 (F *ᵥ productVector x.ofLp y))
    simp only [Real.norm_eq_abs, sq_abs] at hb
    rw [hnorm x hx y] at hb
    have hvec : (gramSlice T x *ᵥ y) ⬝ᵥ (gramSlice T x *ᵥ y) ≤ y ⬝ᵥ y := by
      simpa only [dotProduct, ← pow_two, hcoords] using hb
    have hu : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)
    exact (Finset.sum_mul_sq_le_sq_mul_sq _ u (gramSlice T x *ᵥ y)).trans
      (by simpa only [dotProduct, pow_two] using mul_le_mul_of_nonneg_left hvec hu)
  have htrace : (T * Tᵀ).trace =
      ∑ a : Fin 5, (Fᵀ *ᵥ (w a).ofLp) ⬝ᵥ (Fᵀ *ᵥ (w a).ofLp) := by
    change (∑ i : Fin m, ∑ aj : Fin 5 × Fin 5, T i aj * T i aj) = _
    simp only [Matrix.transpose_apply, dotProduct, Matrix.mulVec,
      J, Fintype.sum_prod_type, T]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [mul_comm]
  have hpref : (T * Tᵀ).trace = ∑ a : Fin 5,
      hB.isHermitian.eigenvalues₀ (Fin.castLE h5 a) := by
    rw [htrace]
    refine Finset.sum_congr rfl fun a _ => ?_
    have he := hB.isHermitian.mulVec_eigenvectorBasis (index a)
    change B *ᵥ (w a).ofLp = _ at he
    have hn : (w a).ofLp ⬝ᵥ (w a).ofLp = 1 := by
      rw [← norm_sq_eq_dot, hw.norm_eq_one a, one_pow]
    rw [← Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec,
      Matrix.transpose_transpose, hrow, he, dotProduct_smul, hn, smul_eq_mul, mul_one]
    exact congrArg hB.isHermitian.eigenvalues₀ (e.symm_apply_apply _)
  change (∑ a : Fin 5, hB.isHermitian.eigenvalues₀ (Fin.castLE h5 a)) ≤ _
  rw [← hpref]
  simpa only [Fintype.card_fin] using
    contraction_slice_covariance_trace_le T hpair (by simpa only [Fintype.card_fin] using hm)

end D5.S3.Quantum.Information.GramGeometry.RealFlatRectangularFifthPrefix
