/- GID: D5/S3/Quantum/Information/GramGeometry/FiveByFiveMaximizerOrbit
   generality: I
   mirror-B: D5/B/S3/Quantum/Information/GramGeometry/FiveByFiveMaximizerOrbit
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The real flat five-by-five purity maximizers lie in one special orthogonal orbit. -/

import D5.S3.Quantum.Information.GramGeometry.AnchoredFiveByFiveGram
import D5.S3.Quantum.Information.GramGeometry.FiveByFiveFlatProductPurity
import D5.S3.Quantum.Information.GramGeometry.FourPlaneNormComposition
import D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Data.Fin.SuccPred
import Mathlib.LinearAlgebra.Alternating.Curry
import Mathlib.LinearAlgebra.Determinant

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix Module Submodule
open scoped Kronecker

namespace D5.S3.Quantum.Information.GramGeometry.FiveByFiveMaximizerOrbit

open D5.S3.Quantum.Foundation.FlatRealCompositionGram
  (exists_rank_gram_of_flat productVector)
open D5.S3.Quantum.Information.GramGeometry.AnchoredFiveByFiveGram
  (ordered_gram_anchored_alternating_pairing)
open D5.S3.Quantum.Information.GramGeometry.FiveByFiveFlatProductPurity
  (raw_spectrum_of_maximal_flat_purity)
open D5.S3.Quantum.Information.GramGeometry.FourPlaneNormComposition (productVector_single)
open D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum
  (dot_mulVec_mulVec kronecker_productVector)

private abbrev Coord := Fin 5 → ℝ
private abbrev Joint := Fin 5 × Fin 5
private abbrev Rotation := Matrix (Fin 5) (Fin 5) ℝ

private abbrev Space := EuclideanSpace ℝ (Fin 5)

private theorem exists_isometry_det_one_of_norm_eq (x y : Space)
    (hnorm : ‖x‖ = ‖y‖) :
    ∃ R : Space ≃ₗᵢ[ℝ] Space, LinearMap.det R.toLinearMap = 1 ∧ R x = y := by
  by_cases h : x = y
  · exact ⟨1, LinearMap.det_id, h⟩
  have hx : x ≠ 0 := by
    intro hz
    have hy : y = 0 := norm_eq_zero.mp (by simpa [hz] using hnorm.symm)
    exact h (hz.trans hy.symm)
  have hperp : finrank ℝ (ℝ ∙ x)ᗮ = 4 :=
    Submodule.finrank_add_finrank_orthogonal' (by simp [finrank_span_singleton hx])
  have hne : (ℝ ∙ x)ᗮ ≠ ⊥ := by
    intro he
    rw [he, finrank_bot] at hperp
    omega
  obtain ⟨n, hn, hn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  let S := (ℝ ∙ n)ᗮ.reflection
  let T := (ℝ ∙ (x - y))ᗮ.reflection
  refine ⟨S.trans T, ?_, ?_⟩
  · change LinearMap.det (T.toLinearMap ∘ₗ S.toLinearMap) = 1
    dsimp only [S, T]
    rw [LinearMap.det_comp, Submodule.det_reflection, Submodule.det_reflection,
      Submodule.orthogonal_orthogonal, Submodule.orthogonal_orthogonal,
      finrank_span_singleton (sub_ne_zero.mpr h), finrank_span_singleton hn0]
    norm_num
  · have hs : S x = x := by
      apply Submodule.reflection_mem_subspace_eq_self
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
        (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hn)
    change T (S x) = y
    rw [hs]
    exact Submodule.reflection_sub hnorm

/-- Vectors of equal Euclidean length in dimension five are related by a proper rotation. -/
theorem exists_det_one_orthogonal_mulVec (x y : Fin 5 → ℝ)
    (hxy : x ⬝ᵥ x = y ⬝ᵥ y) :
    ∃ R : Matrix (Fin 5) (Fin 5) ℝ, Rᵀ * R = 1 ∧ R.det = 1 ∧ R *ᵥ x = y := by
  let X : Space := WithLp.toLp 2 x
  let Y : Space := WithLp.toLp 2 y
  have hnorm : ‖X‖ = ‖Y‖ := by
    have hsq : ‖X‖ ^ 2 = ‖Y‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      change (∑ i, ‖x i‖ ^ 2) = ∑ i, ‖y i‖ ^ 2
      simpa only [Real.norm_eq_abs, sq_abs, ← pow_two, dotProduct] using hxy
    nlinarith [norm_nonneg X, norm_nonneg Y]
  obtain ⟨U, hdet, hmap⟩ := exists_isometry_det_one_of_norm_eq X Y hnorm
  let R : Matrix (Fin 5) (Fin 5) ℝ := Matrix.toEuclideanLin.symm U.toLinearMap
  have hR : R.toEuclideanLin = U.toLinearMap := LinearEquiv.apply_symm_apply _ _
  refine ⟨R, ?_, ?_, ?_⟩
  · have ht : Rᵀ.toEuclideanLin = U.toLinearMap.adjoint := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hR]
    apply Matrix.toEuclideanLin.injective
    change Matrix.toLpLin 2 2 (Rᵀ * R) = Matrix.toLpLin 2 2 1
    rw [Matrix.toLpLin_mul, Matrix.toLpLin_one]
    change Rᵀ.toEuclideanLin ∘ₗ R.toEuclideanLin = LinearMap.id
    rw [ht, hR]
    exact U.toLinearIsometry.adjoint_comp_self'
  · rw [← hdet, ← hR, Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]
  · have hm : R.toEuclideanLin X = Y :=
      (congrArg (fun f : Space →ₗ[ℝ] Space => f X) hR).trans hmap
    simpa only [Matrix.toLpLin_apply, X, Y, WithLp.ofLp_toLp] using
      congrArg WithLp.ofLp hm

/-- Pulling back a determinant contraction multiplies it by the determinant. -/
theorem determinant_contraction_pullback {n : ℕ}
    (R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (v : Fin (n + 1) → ℝ) (x : Fin n → Fin (n + 1) → ℝ) :
    ((Pi.basisFun ℝ (Fin (n + 1))).det.curryLeft (R *ᵥ v)) (fun i => R *ᵥ x i) =
      R.det * ((Pi.basisFun ℝ (Fin (n + 1))).det.curryLeft v) x := by
  simp only [AlternatingMap.curryLeft_apply_apply]
  have hcols : Matrix.vecCons (R *ᵥ v) (fun i => R *ᵥ x i) =
      Matrix.toLin' R ∘ Matrix.vecCons v x := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [Matrix.toLin'_apply]
    · simp [Matrix.toLin'_apply]
  rw [hcols, Module.Basis.det_comp, ← LinearMap.det_toMatrix', LinearMap.toMatrix'_toLin']

private theorem det_curryLeft_omit {n : ℕ} (v : Fin (n + 1) → ℝ) (m : Fin (n + 1)) :
    ((Pi.basisFun ℝ (Fin (n + 1))).det.curryLeft v)
      (fun i => (Pi.basisFun ℝ (Fin (n + 1))) (m.succAbove i)) =
      (-1 : ℝ) ^ (m : ℕ) * v m := by
  let e := Pi.basisFun ℝ (Fin (n + 1))
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of (Matrix.vecCons v (fun i => e (m.succAbove i)))
  have hm : A.submatrix Fin.succ m.succAbove = 1 := by
    ext i j
    change e (m.succAbove i) (m.succAbove j) = (1 : Matrix (Fin n) (Fin n) ℝ) i j
    simp [e, Pi.basisFun_apply, Pi.single_apply, Matrix.one_apply,
      Fin.succAbove_right_injective.eq_iff, eq_comm]
  have hz (j : Fin (n + 1)) (hjm : j ≠ m) :
      (A.submatrix Fin.succ j.succAbove).det = 0 := by
    have hr : m ∈ Set.range j.succAbove := by
      rw [Fin.range_succAbove]
      simpa using hjm.symm
    obtain ⟨k, hk⟩ := hr
    refine Matrix.det_eq_zero_of_column_eq_zero k ?_
    intro i
    change e (m.succAbove i) (j.succAbove k) = 0
    rw [hk]
    simp [e, Pi.basisFun_apply]
  change e.det.curryLeft v (fun i => e (m.succAbove i)) = _
  rw [AlternatingMap.curryLeft_apply_apply, Pi.basisFun_det_apply]
  change A.det = _
  rw [Matrix.det_succ_row_zero, Finset.sum_eq_single m, hm, Matrix.det_one, mul_one]
  · rfl
  · intro j _ hj
    rw [hz j hj, mul_zero]
  · intro hmNot
    exact (hmNot (Finset.mem_univ _)).elim

/-- A codimension-one alternating form is the determinant contracted by its signed normal. -/
theorem alternating_eq_determinant_contraction {n : ℕ}
    (φ : (Fin (n + 1) → ℝ) [⋀^Fin n]→ₗ[ℝ] ℝ) :
    φ = (Pi.basisFun ℝ (Fin (n + 1))).det.curryLeft (fun m =>
      (-1 : ℝ) ^ (m : ℕ) * φ (fun i => (Pi.basisFun ℝ (Fin (n + 1))) (m.succAbove i))) := by
  let e := Pi.basisFun ℝ (Fin (n + 1))
  let v (m : Fin (n + 1)) : ℝ := (-1 : ℝ) ^ (m : ℕ) * φ (fun i => e (m.succAbove i))
  change φ = e.det.curryLeft v
  have homit (m : Fin (n + 1)) :
      φ (fun i => e (m.succAbove i)) = e.det.curryLeft v (fun i => e (m.succAbove i)) := by
    rw [show e.det.curryLeft v (fun i => e (m.succAbove i)) =
      (-1 : ℝ) ^ (m : ℕ) * v m from det_curryLeft_omit v m]
    simp [v, ← mul_assoc, ← mul_pow]
  apply e.ext_alternating
  intro j hj
  have hns : ¬ Function.Surjective j := by
    intro hs
    have hcard := Fintype.card_le_of_surjective j hs
    simp at hcard
  obtain ⟨m, hm⟩ : ∃ m : Fin (n + 1), ¬∃ i : Fin n, j i = m := by
    by_contra! h
    exact hns h
  have hp (i : Fin n) : ∃ k : Fin n, m.succAbove k = j i := by
    change j i ∈ Set.range m.succAbove
    rw [Fin.range_succAbove]
    have hne : j i ≠ m := fun he => hm ⟨i, he⟩
    simpa using hne
  choose σ hσ using hp
  have hσi : Function.Injective σ := by
    intro i k he
    apply hj
    rw [← hσ i, ← hσ k, he]
  let perm := Equiv.ofBijective σ ⟨hσi, Finite.surjective_of_injective hσi⟩
  have he : (fun i => e (j i)) = (fun i => e (m.succAbove i)) ∘ perm := by
    funext i
    exact congrArg e (hσ i).symm
  rw [he, AlternatingMap.map_perm, AlternatingMap.map_perm, homit m]

/-- A sharp flat-product purity maximizer admits a real norm-composition factor and a unit anchor at five. -/
theorem exists_anchored_factor_of_maximal_flat_purity
    (B : Matrix Joint Joint ℝ) (hB : B.PosSemidef)
    (hflat : ∀ x y, productVector x y ⬝ᵥ (B *ᵥ productVector x y) =
      (25 : ℝ)⁻¹ * ((x ⬝ᵥ x) * (y ⬝ᵥ y)))
    (hmax : (B ^ 2).trace = (89 : ℝ) / 625) :
    ∃ G : Matrix (Fin B.rank) Joint ℝ, Gᵀ * G = (25 : ℝ) • B ∧
      (∀ x y, (G *ᵥ productVector x y) ⬝ᵥ (G *ᵥ productVector x y) =
        (x ⬝ᵥ x) * (y ⬝ᵥ y)) ∧
      ((Gᵀ * G) * (Gᵀ * G)).trace = 89 ∧
      ∃ v : Joint → ℝ, v ⬝ᵥ v = 1 ∧ (Gᵀ * G) *ᵥ v = (5 : ℝ) • v := by
  have hflat' : ∀ x y : Coord,
      productVector x y ⬝ᵥ (B *ᵥ productVector x y) =
        (Fintype.card Joint : ℝ)⁻¹ * ((x ⬝ᵥ x) * (y ⬝ᵥ y)) := by
    simpa [Joint] using hflat
  obtain ⟨G, hG, _, hnorm⟩ := exists_rank_gram_of_flat B hB hflat'
  have hcol : Gᵀ * G = (25 : ℝ) • B := by simpa [Joint] using hG.symm
  let C := (25 : ℝ) • B
  have hC : C.PosSemidef := hB.smul (by norm_num)
  refine ⟨G, hcol, hnorm, ?_, ?_⟩
  · rw [hcol, ← pow_two]
    rw [pow_two, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
    rw [← pow_two B, hmax]
    norm_num
  · let i : Fin (Fintype.card Joint) := Fin.cast (by decide) (0 : Fin 25)
    let e : Fin (Fintype.card Joint) ≃ Joint := Fintype.equivOfCardEq (Fintype.card_fin _)
    let w := hC.isHermitian.eigenvectorBasis (e i)
    have he : hC.isHermitian.eigenvalues₀ i = 5 := by
      simpa [i, C] using raw_spectrum_of_maximal_flat_purity B hB hflat hmax 0
    have he' : hC.isHermitian.eigenvalues (e i) = 5 := by
      simpa only [Matrix.IsHermitian.eigenvalues, e, Equiv.symm_apply_apply] using he
    have hw : ‖w‖ = 1 := hC.isHermitian.eigenvectorBasis.orthonormal.norm_eq_one _
    refine ⟨w.ofLp, ?_, ?_⟩
    · simpa [dotProduct, ← pow_two, hw] using (EuclideanSpace.real_norm_sq_eq w).symm
    · rw [hcol, ← he']
      exact hC.isHermitian.mulVec_eigenvectorBasis (e i)

private theorem transport_gram
    {ρ σ : Type*} [Fintype ρ] [Fintype σ]
    (G : Matrix ρ Joint ℝ) (H : Matrix σ Joint ℝ)
    (g h : Joint → ℝ) (hg : g ⬝ᵥ g = 1) (hh : h ⬝ᵥ h = 1)
    (heg : (Gᵀ * G) *ᵥ g = (5 : ℝ) • g) (heh : (Hᵀ * H) *ᵥ h = (5 : ℝ) • h)
    (hG : ∀ x y : Coord, let z := G *ᵥ productVector x y
      z ⬝ᵥ z = (x ⬝ᵥ x) * (y ⬝ᵥ y))
    (hH : ∀ x y : Coord, let z := H *ᵥ productVector x y
      z ⬝ᵥ z = (x ⬝ᵥ x) * (y ⬝ᵥ y))
    (hpG : ((Gᵀ * G) * (Gᵀ * G)).trace = 89)
    (hpH : ((Hᵀ * H) * (Hᵀ * H)).trace = 89) :
    ∃ P Q : Rotation, Pᵀ * P = 1 ∧ P.det = 1 ∧ Qᵀ * Q = 1 ∧ Q.det = 1 ∧
      Gᵀ * G = (P ⊗ₖ Q)ᵀ * (Hᵀ * H) * (P ⊗ₖ Q) := by
  obtain ⟨M, φ, hM, hφ, hGread⟩ := ordered_gram_anchored_alternating_pairing G g hg heg hG hpG
  obtain ⟨N, ψ, hN, hψ, hHread⟩ := ordered_gram_anchored_alternating_pairing H h hh heh hH hpH
  let volume := (Pi.basisFun ℝ (Fin 5)).det
  let nφ : Coord := fun i => (-1 : ℝ) ^ (i : ℕ) *
    φ (fun j => (Pi.basisFun ℝ (Fin 5)) (i.succAbove j))
  let nψ : Coord := fun i => (-1 : ℝ) ^ (i : ℕ) *
    ψ (fun j => (Pi.basisFun ℝ (Fin 5)) (i.succAbove j))
  obtain ⟨R, hR, hdetR, hRn⟩ := exists_det_one_orthogonal_mulVec
    nφ nψ ((show nφ ⬝ᵥ nφ = 4 from hφ).trans (show nψ ⬝ᵥ nψ = 4 from hψ).symm)
  have pullForm (v : Fin 4 → Coord) : ψ (fun i => R *ᵥ v i) = φ v := by
    have hφ' : φ = volume.curryLeft nφ :=
      alternating_eq_determinant_contraction φ
    have hψ' : ψ = volume.curryLeft nψ :=
      alternating_eq_determinant_contraction ψ
    rw [hψ', hφ', ← hRn]
    change ((Pi.basisFun ℝ (Fin 5)).det.curryLeft (R *ᵥ nφ)) (fun i => R *ᵥ v i) = _
    rw [determinant_contraction_pullback, hdetR, one_mul]
  let P := N * R * Mᵀ
  let K := P ⊗ₖ R
  have hMt : M * Mᵀ = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin 5))).mp hM
  have hP : Pᵀ * P = 1 := by
    dsimp only [P]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Nᵀ N, hN, Matrix.one_mul,
      ← Matrix.mul_assoc Rᵀ R, hR, Matrix.one_mul, hMt]
  have leftAlign (x : Coord) : M *ᵥ (Mᵀ *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec, hMt, Matrix.one_mulVec]
  have rightAlign (x y : Coord) :
      K *ᵥ productVector x y = productVector (N *ᵥ (R *ᵥ (Mᵀ *ᵥ x))) (R *ᵥ y) := by
    dsimp only [K]
    rw [kronecker_productVector]
    simp only [P, ← Matrix.mulVec_mulVec]
  have readout (a b c d : Coord) :
      productVector a b ⬝ᵥ ((Gᵀ * G) *ᵥ productVector c d) =
        (K *ᵥ productVector a b) ⬝ᵥ ((Hᵀ * H) *ᵥ (K *ᵥ productVector c d)) := by
    have compare := hGread (Mᵀ *ᵥ a) b (Mᵀ *ᵥ c) d
    have rotate := hHread (R *ᵥ (Mᵀ *ᵥ a)) (R *ᵥ b) (R *ᵥ (Mᵀ *ᵥ c)) (R *ᵥ d)
    have formApp : ψ ![R *ᵥ (Mᵀ *ᵥ a), R *ᵥ b, R *ᵥ (Mᵀ *ᵥ c), R *ᵥ d] =
        φ ![Mᵀ *ᵥ a, b, Mᵀ *ᵥ c, d] := by
      convert pullForm ![Mᵀ *ᵥ a, b, Mᵀ *ᵥ c, d] using 2
      funext i
      fin_cases i <;> rfl
    rw [leftAlign, leftAlign] at compare
    simp only [dot_mulVec_mulVec R, hR, Matrix.one_mulVec, formApp] at rotate
    rw [rightAlign, rightAlign]
    exact compare.trans rotate.symm
  have gramEq : Gᵀ * G = Kᵀ * (Hᵀ * H) * K := by
    ext ⟨i, j⟩ ⟨k, l⟩
    have e := readout (Pi.single i 1) (Pi.single j 1) (Pi.single k 1) (Pi.single l 1)
    rw [productVector_single, productVector_single] at e
    rw [dotProduct_comm (K *ᵥ Pi.single (i, j) 1),
      ← Matrix.dotProduct_transpose_mulVec K, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec] at e
    simpa only [single_dotProduct, one_mul, Matrix.mulVec_single_one, Matrix.col_apply] using e
  have detSquare : P.det * P.det = 1 := by
    simpa only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using congrArg Matrix.det hP
  have detSign : P.det = 1 ∨ P.det = -1 := by
    have zeroProduct : (P.det - 1) * (P.det + 1) = 0 := by nlinarith only [detSquare]
    rcases mul_eq_zero.mp zeroProduct with zero | zero
    · exact Or.inl (by linarith only [zero])
    · exact Or.inr (by linarith only [zero])
  rcases detSign with hd | hd
  · exact ⟨P, R, hP, hd, hR, hdetR, gramEq⟩
  · have negK : (-P) ⊗ₖ R = -K := by
      ext ⟨i,j⟩ ⟨k,l⟩
      simp [K]
    refine ⟨-P, R, ?_, ?_, hR, hdetR, ?_⟩
    · simpa only [Matrix.transpose_neg, neg_mul, mul_neg, neg_neg] using hP
    · norm_num [Matrix.det_neg, hd]
    · rw [negK]
      simpa only [Matrix.transpose_neg, neg_mul, mul_neg, neg_neg] using gramEq

/-- The real flat-product purity maximizers lie in a single orbit under independent
orientation-preserving orthogonal transformations of the two five-dimensional factors. -/
theorem maximal_flat_purity_same_special_orthogonal_orbit
    (B C : Matrix (Fin 5 × Fin 5) (Fin 5 × Fin 5) ℝ)
    (hB : B.PosSemidef) (hC : C.PosSemidef)
    (hflatB : ∀ x y, productVector x y ⬝ᵥ (B *ᵥ productVector x y) =
      (25 : ℝ)⁻¹ * ((x ⬝ᵥ x) * (y ⬝ᵥ y)))
    (hflatC : ∀ x y, productVector x y ⬝ᵥ (C *ᵥ productVector x y) =
      (25 : ℝ)⁻¹ * ((x ⬝ᵥ x) * (y ⬝ᵥ y)))
    (hmaxB : (B ^ 2).trace = (89 : ℝ) / 625)
    (hmaxC : (C ^ 2).trace = (89 : ℝ) / 625) :
    ∃ P Q : Matrix (Fin 5) (Fin 5) ℝ, Pᵀ * P = 1 ∧ P.det = 1 ∧ Qᵀ * Q = 1 ∧ Q.det = 1 ∧
      B = (P ⊗ₖ Q)ᵀ * C * (P ⊗ₖ Q) := by
  obtain ⟨G, hGG, hG, hpG, g, hg, heg⟩ :=
    exists_anchored_factor_of_maximal_flat_purity B hB hflatB hmaxB
  obtain ⟨H, hHH, hH, hpH, h, hh, heh⟩ :=
    exists_anchored_factor_of_maximal_flat_purity C hC hflatC hmaxC
  obtain ⟨P, Q, hP, hdP, hQ, hdQ, he⟩ := transport_gram G H g h hg hh heg heh hG hH hpG hpH
  refine ⟨P, Q, hP, hdP, hQ, hdQ, ?_⟩
  rw [hGG, hHH, Matrix.mul_smul, Matrix.smul_mul] at he
  ext i j
  have entry := congrFun (congrFun he i) j
  change (25 : ℝ) * B i j = 25 * ((P ⊗ₖ Q)ᵀ * C * (P ⊗ₖ Q)) i j at entry
  linarith only [entry]

end D5.S3.Quantum.Information.GramGeometry.FiveByFiveMaximizerOrbit
