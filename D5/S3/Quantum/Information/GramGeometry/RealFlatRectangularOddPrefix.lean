/- GID: D5/S3/Quantum/Information/GramGeometry/RealFlatRectangularOddPrefix
   generality: I
   mirror-B: D5/B/S3/Quantum/Information/GramGeometry/RealFlatRectangularOddPrefix
   mirror-E: none(waiver:kernel-checked-matrix-proof)
   anchors: []
   utility: none
   digest: The leading spectral sum of a real product-bounded Gram with odd column dimension. -/

import D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum

/-! An odd square determinant controls the leading spectrum after product compression. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix WithLp
open scoped BigOperators MatrixOrder RealInnerProductSpace

namespace D5.S3.Quantum.Information.GramGeometry.RealFlatRectangularOddPrefix

open _root_.D5.S3.Quantum.Foundation.FlatRealCompositionGram (productVector)
open _root_.D5.S3.LinearAlgebra.Matrix.RealSkewSpectralBounds
  (trace_le_rank_of_complement_posSemidef)

open _root_.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum
  (singular_unit_in_orthonormal_plane rayleigh_of_eigenfamily orderedEigenvector
    ordered_eigenvector_orthonormal ordered_eigenvector_mulVec dot_self_of_norm_one)
open _root_.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum.Internal
  (rectangularGramSlice)

section

variable {n : ℕ} {κ : Type*} [Fintype κ]

private theorem slice_trace (G : Matrix κ (Fin n × Fin n) ℝ) (w : EuclideanSpace ℝ κ) :
    ((rectangularGramSlice G w)ᵀ * rectangularGramSlice G w).trace =
      w.ofLp ⬝ᵥ ((G * Gᵀ) *ᵥ w.ofLp) := by
  let M := rectangularGramSlice G w
  have he : (∑ i : Fin n, ∑ j : Fin n, M i j ^ 2) = (Mᵀ * M).trace := by
    rw [Matrix.trace]
    simpa only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq] using
      (Finset.sum_comm (f := fun i j : Fin n => M i j * M i j))
  change (Mᵀ * M).trace = _
  rw [← he, ← Matrix.mulVec_mulVec, ← Matrix.dotProduct_transpose_mulVec]
  change (∑ i, ∑ j, (∑ l, w l * G l (i,j))^2) =
    ∑ ij, (∑ l, G l ij * w l) * ∑ l, G l ij * w l
  simp only [Fintype.sum_prod_type, pow_two, mul_comm]

end

private theorem rank_add_one_le_of_det_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (h : M.det = 0) :
    M.rank + 1 ≤ n := by
  have hn : M.mulVecLin.ker ≠ ⊥ := by
    intro hbot
    have hi : Function.Injective M.mulVec := LinearMap.ker_eq_bot.mp hbot
    exact (M.isUnit_iff_isUnit_det.mp (Matrix.mulVec_injective_iff_isUnit.mp hi)).ne_zero h
  have hnull : Module.finrank ℝ M.mulVecLin.ker ≠ 0 := fun hz =>
    hn (Submodule.finrank_eq_zero.mp hz)
  have hd := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  change M.rank + Module.finrank ℝ M.mulVecLin.ker = Module.finrank ℝ (Fin n → ℝ) at hd
  simp only [Module.finrank_pi, Fintype.card_fin] at hd
  omega

private theorem trace_gram_le_rank {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (h : ((1 : Matrix (Fin n) (Fin n) ℝ) - Mᵀ * M).PosSemidef) :
    (Mᵀ * M).trace ≤ (M.rank : ℝ) := by
  rw [← Matrix.rank_transpose_mul_self M]
  exact trace_le_rank_of_complement_posSemidef _ h


section

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

private theorem second_eigenvalue_le_of_contracting_slices {n : ℕ} (hodd : Odd n)
    (G : Matrix κ (Fin n × Fin n) ℝ)
    (hcontract : ∀ (x : EuclideanSpace ℝ κ), ‖x‖ = 1 →
      ((1 : Matrix (Fin n) (Fin n) ℝ) -
        (rectangularGramSlice G x)ᵀ * rectangularGramSlice G x).PosSemidef)
    (hS : (G * Gᵀ).IsHermitian) (hk : 2 ≤ Fintype.card κ) :
    hS.eigenvalues₀ ⟨1, by omega⟩ ≤ (n : ℝ) - 1 := by
  let w (i : Fin 2) := orderedEigenvector hS (Fin.castLE hk i)
  have hw : Orthonormal ℝ w :=
    (ordered_eigenvector_orthonormal hS).comp _ (Fin.castLE_injective hk)
  let u := w 0
  let v := w 1
  obtain ⟨a, b, hab, hsing⟩ := singular_unit_in_orthonormal_plane
    (by simpa only [Fintype.card_fin] using hodd) (rectangularGramSlice G) u v
    (hw.norm_eq_one 0) (hw.norm_eq_one 1) (hw.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1))
  have hr : ((rectangularGramSlice G (a • u + b • v)).rank : ℝ) + 1 ≤ (n : ℝ) := by
    exact_mod_cast rank_add_one_le_of_det_zero _ hsing
  have henergy : ((rectangularGramSlice G (a • u + b • v))ᵀ *
      rectangularGramSlice G (a • u + b • v)).trace ≤ (n : ℝ) - 1 :=
    (trace_gram_le_rank _ (hcontract _ hab)).trans (by linarith only [hr])
  rw [slice_trace] at henergy
  let r : Fin 2 → ℝ := ![a,b]
  have hlin : a • u + b • v = ∑ i, r i • w i := by
    simp [Fin.sum_univ_two, r, u, v]
  have hRayleigh := rayleigh_of_eigenfamily (G * Gᵀ) w hw
    (hS.eigenvalues₀ ∘ Fin.castLE hk) r
    (fun i => ordered_eigenvector_mulVec hS (Fin.castLE hk i))
    _ hlin hab (hS.eigenvalues₀ (Fin.castLE hk 1)) (fun i => hS.eigenvalues₀_antitone (by
      change i.val ≤ (1 : ℕ)
      omega))
  exact hRayleigh.trans henergy

end

section

variable {κ : Type*} [Fintype κ]

theorem odd_contraction_slice_covariance_trace_le {n : ℕ} (hodd : Odd n)
    (T : Matrix κ (Fin n × Fin n) ℝ)
    (hcontract : ∀ (w : EuclideanSpace ℝ κ), ‖w‖ = 1 →
      ((1 : Matrix (Fin n) (Fin n) ℝ) - (rectangularGramSlice T w)ᵀ * rectangularGramSlice T w).PosSemidef)
    (hk : 2 ≤ Fintype.card κ) :
    (T * Tᵀ).trace ≤ ((n : ℝ) - 1) * (Fintype.card κ : ℝ) + 1 := by
  classical
  have hS : (T * Tᵀ).IsHermitian := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_mul_conjTranspose_self T
  have hsecond := second_eigenvalue_le_of_contracting_slices hodd T hcontract hS hk
  let top : Fin (Fintype.card κ) := ⟨0, by omega⟩
  let w := orderedEigenvector hS top
  have hw : ‖w‖ = 1 := (ordered_eigenvector_orthonormal hS).norm_eq_one top
  have htop : hS.eigenvalues₀ top ≤ (n : ℝ) := by
    have he := trace_gram_le_rank (rectangularGramSlice T w) (hcontract w hw)
    have hr : ((rectangularGramSlice T w).rank : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Matrix.rank_le_width (rectangularGramSlice T w)
    rw [slice_trace T w, show (T * Tᵀ) *ᵥ w.ofLp =
      hS.eigenvalues₀ top • w.ofLp from ordered_eigenvector_mulVec hS top,
      dotProduct_smul, dot_self_of_norm_one w hw, smul_eq_mul, mul_one] at he
    exact he.trans hr
  have hterm (i : Fin (Fintype.card κ)) :
      hS.eigenvalues₀ i ≤ (n : ℝ) - 1 + if i = top then 1 else 0 := by
    by_cases hi : i = top
    · subst i
      simp only [ite_true, sub_add_cancel]
      exact htop
    · have hpos : (⟨1, by omega⟩ : Fin (Fintype.card κ)) ≤ i := by
        have hz : i.val ≠ 0 := fun h => hi (Fin.ext h)
        change 1 ≤ i.val
        omega
      simpa [hi] using (hS.eigenvalues₀_antitone hpos).trans hsecond
  let e : Fin (Fintype.card κ) ≃ κ := Fintype.equivOfCardEq (Fintype.card_fin _)
  calc
    (T * Tᵀ).trace = ∑ i : Fin (Fintype.card κ), hS.eigenvalues₀ i := by
      rw [hS.trace_eq_sum_eigenvalues]
      change (∑ i : κ, hS.eigenvalues i) = _
      simpa only [Matrix.IsHermitian.eigenvalues, e, Equiv.symm_apply_apply]
        using (e.sum_comp hS.eigenvalues).symm
    _ ≤ ∑ i : Fin (Fintype.card κ), ((n : ℝ) - 1 + if i = top then 1 else 0) :=
      Finset.sum_le_sum fun i _ => hterm i
    _ = _ := by
      simp [Finset.sum_add_distrib, nsmul_eq_mul]
      ring

end

/-- Odd column dimension bounds the leading spectral sum of a real PSD product-bounded Gram. -/
theorem raw_product_bounded_rectangular_prefix_odd_le
    {m n : ℕ} (hm : 2 ≤ m) (hodd : Odd n)
    (B : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) (hB : B.PosSemidef)
    (hbound : ∀ (x : Fin m → ℝ) (y : Fin n → ℝ),
      productVector x y ⬝ᵥ (B *ᵥ productVector x y) ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y)) :
    (∑ a : Fin n, hB.isHermitian.eigenvalues₀
      (Fin.castLE (show n ≤ Fintype.card (Fin m × Fin n) by
        simpa only [Fintype.card_prod, Fintype.card_fin, one_mul] using
          (Nat.mul_le_mul_right n (show 1 ≤ m by omega))) a)) ≤ ((n : ℝ) - 1) * (m : ℝ) + 1 := by
  classical
  let J := Fin m × Fin n
  have hn : n ≤ Fintype.card J := by
    simpa only [J, Fintype.card_prod, Fintype.card_fin, one_mul] using
      (Nat.mul_le_mul_right n (show 1 ≤ m by omega))
  let e : Fin (Fintype.card J) ≃ J := Fintype.equivOfCardEq (Fintype.card_fin _)
  let index (a : Fin n) : J := e (Fin.castLE hn a)
  let w (a : Fin n) := hB.isHermitian.eigenvectorBasis (index a)
  have hw : Orthonormal ℝ w :=
    hB.isHermitian.eigenvectorBasis.orthonormal.comp index
      (e.injective.comp (Fin.castLE_injective hn))
  let F : Matrix J J ℝ := CFC.sqrt B
  have hF : F.PosSemidef := (CFC.sqrt_nonneg B).posSemidef
  have htranspose : Fᵀ = F := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hF.isHermitian.eq
  have hFF : F * F = B := by
    simpa only [F, pow_two] using CFC.sq_sqrt B hB.nonneg
  have hrow : F * Fᵀ = B := by rw [htranspose, hFF]
  have hcol : Fᵀ * F = B := by rw [htranspose, hFF]
  have hnorm (x : EuclideanSpace ℝ (Fin m)) (hx : ‖x‖ = 1) (y : Fin n → ℝ) :
      ‖(WithLp.toLp 2 (F *ᵥ productVector x.ofLp y) : EuclideanSpace ℝ J)‖ ^ 2 ≤
        y ⬝ᵥ y := by
    have hs := hbound x.ofLp y
    rw [dot_self_of_norm_one x hx, one_mul] at hs
    rw [EuclideanSpace.real_norm_sq_eq]
    change (∑ j : J, (F *ᵥ productVector x.ofLp y) j ^ 2) ≤ _
    simp only [pow_two]
    change (F *ᵥ productVector x.ofLp y) ⬝ᵥ (F *ᵥ productVector x.ofLp y) ≤ _
    rwa [← Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, hcol]
  let T : Matrix (Fin m) (Fin n × Fin n) ℝ :=
    fun i aj => ∑ k : J, (w aj.1).ofLp k * F k (i, aj.2)
  have hcoords (x : EuclideanSpace ℝ (Fin m)) (y : Fin n → ℝ) (a : Fin n) :
      (rectangularGramSlice T x *ᵥ y) a =
        ⟪w a, WithLp.toLp 2 (F *ᵥ productVector x.ofLp y)⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    change (∑ j, (∑ i, x.ofLp i * ∑ k : J, (w a).ofLp k * F k (i, j)) * y j) =
      ∑ k : J, (∑ ij : J, F k ij * (x.ofLp ij.1 * y ij.2)) * (w a).ofLp k
    simp only [J, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
    calc
      _ = ∑ j, ∑ k : Fin m, ∑ l : Fin n, ∑ i,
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
  have hcontract (x : EuclideanSpace ℝ (Fin m)) (hx : ‖x‖ = 1) :
      ((1 : Matrix (Fin n) (Fin n) ℝ) -
        (rectangularGramSlice T x)ᵀ * rectangularGramSlice T x).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun y => ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
        Matrix.transpose_transpose]
    · rw [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, sub_nonneg,
        ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec]
      have hb := hw.sum_inner_products_le (s := Finset.univ)
        (WithLp.toLp 2 (F *ᵥ productVector x.ofLp y))
      simp only [Real.norm_eq_abs, sq_abs] at hb
      exact (by simpa only [dotProduct, ← pow_two, hcoords] using hb :
        (rectangularGramSlice T x *ᵥ y) ⬝ᵥ (rectangularGramSlice T x *ᵥ y) ≤ _).trans (hnorm x hx y)
  have htrace : (T * Tᵀ).trace =
      ∑ a : Fin n, (Fᵀ *ᵥ (w a).ofLp) ⬝ᵥ (Fᵀ *ᵥ (w a).ofLp) := by
    change (∑ i : Fin m, ∑ aj : Fin n × Fin n, T i aj * T i aj) = _
    simp only [Matrix.transpose_apply, dotProduct, Matrix.mulVec,
      J, Fintype.sum_prod_type, T]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [mul_comm]
  have hpref : (T * Tᵀ).trace = ∑ a : Fin n,
      hB.isHermitian.eigenvalues₀ (Fin.castLE hn a) := by
    rw [htrace]
    refine Finset.sum_congr rfl fun a _ => ?_
    have he := hB.isHermitian.mulVec_eigenvectorBasis (index a)
    change B *ᵥ (w a).ofLp = _ at he
    have hunit : (w a).ofLp ⬝ᵥ (w a).ofLp = 1 := dot_self_of_norm_one _ (hw.norm_eq_one a)
    rw [← Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec,
      Matrix.transpose_transpose, hrow, he, dotProduct_smul, hunit, smul_eq_mul, mul_one]
    exact congrArg hB.isHermitian.eigenvalues₀ (e.symm_apply_apply _)
  change (∑ a : Fin n, hB.isHermitian.eigenvalues₀ (Fin.castLE hn a)) ≤ _
  rw [← hpref]
  have hm' : 2 ≤ Fintype.card (Fin m) := by simpa only [Fintype.card_fin] using hm
  simpa only [Fintype.card_fin] using odd_contraction_slice_covariance_trace_le hodd T hcontract hm'

end D5.S3.Quantum.Information.GramGeometry.RealFlatRectangularOddPrefix
