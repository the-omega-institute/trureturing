/- GID: D5/S3/Quantum/Algebra/AffineWalsh/DenseComplexExtension
   generality: I
   mirror-B: D5/B/S3/Quantum/Algebra/AffineWalsh/DenseComplexExtension
   mirror-E: none(waiver:exact-complex-group-generation)
   anchors: []
   utility: none
   digest: Gaussian-rational dense complex generation in the affine computational basis. -/

import D5.S3.Quantum.Algebra.AffineWalsh.DenseRealExtension
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Basic.Complex.BigOperators
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Topology.Instances.Matrix

/-! The complex closure is recovered from the real special orthogonal subgroup and
opposite diagonal phase circles. The orthogonal–diagonal–orthogonal factorization
is obtained by simultaneous diagonalization of the real and imaginary parts of
the symmetric unitary matrix `Vᵀ * V`. -/

namespace D5.S3.Quantum.Algebra.AffineWalsh

open Matrix
open scoped Matrix BigOperators

set_option maxHeartbeats 1000000 in
-- The orthonormal eigenbasis comparison elaborates in joint eigenspaces.
private theorem joint_diagonalization {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℝ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : Commute A B) :
    ∃ O : Matrix n n ℝ, Oᵀ * O = 1 ∧ O * Oᵀ = 1 ∧
      ∃ a b : n → ℝ, A * O = O * diagonal a ∧ B * O = O * diagonal b := by
  classical
  let L := A.toEuclideanLin
  let M := B.toEuclideanLin
  have hL : L.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hM : M.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hB
  have hLM : Commute L M := by
    change Commute ((Matrix.toLpLinAlgEquiv 2) A) ((Matrix.toLpLinAlgEquiv 2) B)
    exact hAB.map (Matrix.toLpLinAlgEquiv 2)
  let joint (i : ℝ × ℝ) := Module.End.eigenspace L i.2 ⊓ Module.End.eigenspace M i.1
  let J := {i : ℝ × ℝ // joint i ≠ ⊥}
  let intoEigenvalues (i : J) : Module.End.Eigenvalues L × Module.End.Eigenvalues M :=
    (⟨i.1.2, fun hz => i.2 (bot_unique (inf_le_left.trans hz.le))⟩,
     ⟨i.1.1, fun hz => i.2 (bot_unique (inf_le_right.trans hz.le))⟩)
  have : Finite J := Finite.of_injective intoEigenvalues (by
    intro i j hij
    exact Subtype.ext (Prod.ext
      (congrArg (fun p : Module.End.Eigenvalues L × Module.End.Eigenvalues M => (p.2 : ℝ)) hij)
      (congrArg (fun p : Module.End.Eigenvalues L × Module.End.Eigenvalues M => (p.1 : ℝ)) hij)))
  let : Fintype J := Fintype.ofFinite J
  let ho := (hL.orthogonalFamily_eigenspace_inf_eigenspace hM).comp
    (f := (Subtype.val : J → ℝ × ℝ)) Subtype.val_injective
  have hspan : (⨆ i : J, joint i) = ⊤ := by
    rw [iSup_ne_bot_subtype]
    simp only [joint, iSup_prod]
    rw [iSup_comm]
    exact hL.iSup_iSup_eigenspace_inf_eigenspace_eq_top_of_commute hM hLM
  let hd : DirectSum.IsInternal (fun i : J => joint i) :=
    ho.isInternal_iff.mpr (by rw [hspan, Submodule.top_orthogonal_eq_bot])
  let e : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm
  let E := (hd.subordinateOrthonormalBasis finrank_euclideanSpace ho).reindex e
  let f (j : n) := hd.subordinateOrthonormalBasisIndex finrank_euclideanSpace (e.symm j) ho
  have hmem (j : n) : E j ∈ Module.End.eigenspace L (f j).1.2 ⊓ Module.End.eigenspace M (f j).1.1 := by
    simpa only [E, OrthonormalBasis.reindex_apply, f] using
      hd.subordinateOrthonormalBasis_subordinate finrank_euclideanSpace (e.symm j) ho
  let O := (EuclideanSpace.basisFun n ℝ).toBasis.toMatrix E
  have orth : Oᵀ * O = 1 := by
    simpa only [O, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (EuclideanSpace.basisFun n ℝ).toMatrix_orthonormalBasis_conjTranspose_mul_self E
  have orth' : O * Oᵀ = 1 := by
    simpa only [O, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (EuclideanSpace.basisFun n ℝ).toMatrix_orthonormalBasis_self_mul_conjTranspose E
  refine ⟨O, orth, orth', fun j => (f j).1.2, fun j => (f j).1.1, ?_, ?_⟩
  · ext i j
    have h := congrArg (fun v : EuclideanSpace ℝ n => v i)
      (Module.End.mem_eigenspace_iff.mp (hmem j).1)
    change (∑ k, A i k * E j k) = (f j).1.2 * E j i at h
    rw [Matrix.mul_diagonal]
    change (∑ k, A i k * E j k) = E j i * (f j).1.2
    exact h.trans (mul_comm _ _)
  · ext i j
    have h := congrArg (fun v : EuclideanSpace ℝ n => v i)
      (Module.End.mem_eigenspace_iff.mp (hmem j).2)
    change (∑ k, B i k * E j k) = (f j).1.1 * E j i at h
    rw [Matrix.mul_diagonal]
    change (∑ k, B i k * E j k) = E j i * (f j).1.1
    exact h.trans (mul_comm _ _)

private theorem symmetric_unitary_parts {n : Type*} [Fintype n] [DecidableEq n] (S : Matrix n n ℂ)
    (hS : Sᵀ = S) (hU : Sᴴ * S = 1) :
    (S.map Complex.re).IsHermitian ∧ (S.map Complex.im).IsHermitian ∧
    Commute (S.map Complex.re) (S.map Complex.im) := by
  have hs (i j : n) : S j i = S i j := congrFun (congrFun hS i) j
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    change (S j i).re = (S i j).re
    exact congrArg Complex.re (hs i j)
  · ext i j
    change (S j i).im = (S i j).im
    exact congrArg Complex.im (hs i j)
  · show S.map Complex.re * S.map Complex.im = S.map Complex.im * S.map Complex.re
    ext i j
    have hzero := congrArg (fun A : Matrix n n ℂ => (A i j).im) hU
    change (∑ k, (star (S k i)) * S k j).im = (if i = j then (1 : ℂ) else 0).im at hzero
    simp only [Complex.im_sum, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      neg_mul, ← sub_eq_add_neg, apply_ite Complex.im, Complex.one_im, Complex.zero_im,
      ite_self, hs i, Finset.sum_sub_distrib] at hzero
    simpa only [Matrix.mul_apply, Matrix.map_apply] using sub_eq_zero.mp hzero

private theorem diagonal_unitary_square_root {n : Type*} [Fintype n] [DecidableEq n] (d : n → ℂ)
    (hd : diagonal d ∈ unitaryGroup n ℂ) :
    ∃ z : n → ℂ, diagonal z ∈ unitaryGroup n ℂ ∧ diagonal z * diagonal z = diagonal d := by
  classical
  have hroots (i : n) : ∃ z : ℂ, z * z = d i := by
    simpa only [pow_two] using IsAlgClosed.exists_pow_nat_eq (d i) (n := 2) (by decide)
  choose z hz using hroots
  refine ⟨z, ?_, ?_⟩
  · have hunit := Matrix.mem_unitaryGroup_iff'.mp hd
    change (diagonal d)ᴴ * diagonal d = 1 at hunit
    rw [diagonal_conjTranspose, diagonal_mul_diagonal] at hunit
    rw [Matrix.mem_unitaryGroup_iff']
    change (diagonal z)ᴴ * diagonal z = 1
    rw [diagonal_conjTranspose, diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst j
      have hdi : star (d i) * d i = 1 := by simpa using congrFun (congrFun hunit i) i
      have hdsq : Complex.normSq (d i) = 1 := by
        have h := congrArg Complex.re hdi
        rwa [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.one_re] at h
      have hproduct : Complex.normSq (z i) * Complex.normSq (z i) = 1 := by
        rw [← Complex.normSq_mul, hz i, hdsq]
      have hnorm : Complex.normSq (z i) = 1 := by nlinarith [Complex.normSq_nonneg (z i)]
      simp [← Complex.normSq_eq_conj_mul_self, hnorm]
    · simp [hij]
  · rw [diagonal_mul_diagonal]
    congr
    funext i
    exact hz i

private theorem recover_real_factor {n : Type*} [Fintype n] [DecidableEq n] (V O D : Matrix n n ℂ)
    (hV : Vᴴ * V = 1) (hO : Oᴴ * O = 1) (hOr : Oᴴ = Oᵀ)
    (hD : Dᴴ * D = 1) (hDs : Dᵀ = D)
    (hdiag : Oᵀ * (Vᵀ * V) * O = D * D) :
    ∃ W : Matrix n n ℝ, Wᵀ * W = 1 ∧ V = W.map Complex.ofReal * D * Oᵀ := by
  let X := V * O * Dᴴ
  have hD' : D * Dᴴ = 1 := (mul_eq_one_comm).mp hD
  have hO' : O * Oᵀ = 1 := by rw [← hOr]; exact (mul_eq_one_comm).mp hO
  have hDs' : (Dᴴ)ᵀ = Dᴴ := by
    ext i j
    exact congrArg star (congrFun (congrFun hDs i) j).symm
  have hXh : Xᴴ * X = 1 := by
    calc
      Xᴴ * X = D * Oᴴ * (Vᴴ * V) * O * Dᴴ := by
        simp only [X, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = D * (Oᴴ * O) * Dᴴ := by rw [hV]; simp only [mul_one, Matrix.mul_assoc]
      _ = 1 := by rw [hO, mul_one, hD']
  have hXt : Xᵀ * X = 1 := by
    calc
      Xᵀ * X = Dᴴ * (Oᵀ * (Vᵀ * V) * O) * Dᴴ := by
        simp only [X, Matrix.transpose_mul, hDs', Matrix.mul_assoc]
      _ = (Dᴴ * D) * (D * Dᴴ) := by rw [hdiag]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hD, hD', one_mul]
  have hXsame : Xᵀ = Xᴴ := by
    calc
      Xᵀ = Xᵀ * (X * Xᴴ) := by rw [(mul_eq_one_comm).mp hXh, mul_one]
      _ = (Xᵀ * X) * Xᴴ := (Matrix.mul_assoc _ _ _).symm
      _ = Xᴴ := by rw [hXt, one_mul]
  let W := X.map Complex.re
  have hW : W.map Complex.ofReal = X := by
    ext i j
    apply Complex.conj_eq_iff_re.mp
    exact (congrFun (congrFun hXsame j) i).symm
  refine ⟨W, ?_, ?_⟩
  · apply Matrix.map_injective Complex.ofReal_injective
    change (Wᵀ * W).map Complex.ofRealHom = (1 : Matrix n n ℝ).map Complex.ofRealHom
    rw [Matrix.map_mul, Matrix.map_one Complex.ofRealHom (map_zero _) (map_one _)]
    change (W.map Complex.ofReal)ᵀ * W.map Complex.ofReal = (1 : Matrix n n ℂ)
    rwa [hW]
  · rw [hW]
    change V = V * O * Dᴴ * D * Oᵀ
    rw [Matrix.mul_assoc (V * O) Dᴴ D, hD, mul_one, Matrix.mul_assoc, hO', mul_one]

set_option maxHeartbeats 1800000 in
-- The matrix-valued real and complex coercions enlarge the factorization proof.
private theorem orthogonal_diagonal_orthogonal {n : Type*} [Fintype n] [DecidableEq n] (V : unitaryGroup n ℂ) :
    ∃ W O : Matrix n n ℝ, Wᵀ * W = 1 ∧ Oᵀ * O = 1 ∧
      ∃ d : n → ℂ, diagonal d ∈ unitaryGroup n ℂ ∧
        (V : Matrix n n ℂ) = W.map Complex.ofReal * diagonal d * (Oᵀ).map Complex.ofReal := by
  let S := (V : Matrix n n ℂ)ᵀ * V
  have hS : Sᵀ = S := by simp only [S, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hSu : S ∈ unitaryGroup n ℂ :=
    mul_mem (Matrix.transpose_mem_unitaryGroup_iff.mpr V.property) V.property
  let A := S.map Complex.re
  let B := S.map Complex.im
  obtain ⟨hA, hB, hAB⟩ := symmetric_unitary_parts S hS (Matrix.mem_unitaryGroup_iff'.mp hSu)
  obtain ⟨O, hO, hO', a, b, ha, hb⟩ := joint_diagonalization A B hA hB hAB
  let Q := O.map Complex.ofRealHom
  have hQo : Qᴴ = Qᵀ := by
    ext i j
    exact Complex.conj_ofReal _
  have hQu : Q ∈ unitaryGroup n ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    change Qᴴ * Q = 1
    rw [hQo]
    change (Oᵀ).map Complex.ofRealHom * O.map Complex.ofRealHom = 1
    have h := congrArg (fun T : Matrix n n ℝ => T.map Complex.ofRealHom) hO
    simpa only [Matrix.map_mul, Matrix.map_one Complex.ofRealHom (map_zero _) (map_one _)] using h
  have hSparts : S = A.map Complex.ofRealHom + Complex.I • B.map Complex.ofRealHom := by
    ext i j
    change S i j = ((S i j).re : ℂ) + Complex.I * ((S i j).im : ℂ)
    rw [mul_comm, Complex.re_add_im]
  let d (i : n) : ℂ := (a i : ℂ) + Complex.I * (b i : ℂ)
  have ha' : A.map Complex.ofRealHom * Q = Q * diagonal (fun i => (a i : ℂ)) := by
    have h := congrArg (fun T : Matrix n n ℝ => T.map Complex.ofRealHom) ha
    simpa only [Q, Matrix.map_mul, Matrix.diagonal_map (map_zero Complex.ofRealHom), Complex.ofRealHom_eq_coe] using h
  have hb' : B.map Complex.ofRealHom * Q = Q * diagonal (fun i => (b i : ℂ)) := by
    have h := congrArg (fun T : Matrix n n ℝ => T.map Complex.ofRealHom) hb
    simpa only [Q, Matrix.map_mul, Matrix.diagonal_map (map_zero Complex.ofRealHom), Complex.ofRealHom_eq_coe] using h
  have hSQ : S * Q = Q * diagonal d := by
    rw [hSparts, add_mul, smul_mul_assoc, ha', hb', ← mul_smul_comm, ← mul_add,
      ← Matrix.diagonal_smul, ← Matrix.diagonal_add]
    rfl
  have hQone : Qᴴ * Q = 1 := Matrix.mem_unitaryGroup_iff'.mp hQu
  have hdiag : Qᵀ * S * Q = diagonal d := by
    rw [← hQo, Matrix.mul_assoc, hSQ, ← Matrix.mul_assoc, hQone, one_mul]
  have hdu : diagonal d ∈ unitaryGroup n ℂ := by
    rw [← hdiag]
    exact mul_mem (mul_mem (Matrix.transpose_mem_unitaryGroup_iff.mpr hQu) hSu) hQu
  obtain ⟨z, hzu, hzz⟩ := diagonal_unitary_square_root d hdu
  have hzT : (diagonal z)ᵀ = diagonal z := diagonal_transpose z
  have hzU : (diagonal z)ᴴ * diagonal z = 1 := Matrix.mem_unitaryGroup_iff'.mp hzu
  have hVone : (V : Matrix n n ℂ)ᴴ * (V : Matrix n n ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp V.property
  have hQz : Qᵀ * ((V : Matrix n n ℂ)ᵀ * (V : Matrix n n ℂ)) * Q = diagonal z * diagonal z :=
    hdiag.trans hzz.symm
  have recovered : ∃ W : Matrix n n ℝ, Wᵀ * W = 1 ∧
      (V : Matrix n n ℂ) = W.map Complex.ofReal * diagonal z * Qᵀ :=
    @recover_real_factor n _ _ (V : Matrix n n ℂ) Q (diagonal z) hVone hQone hQo hzU hzT hQz
  obtain ⟨W, hW, hfactor⟩ := recovered
  change (V : Matrix n n ℂ) = W.map Complex.ofReal * diagonal z * (Oᵀ).map Complex.ofReal at hfactor
  exact ⟨W, O, hW, hO, z, hzu, hfactor⟩

private def complexOfRealSO {n : Type*} [Fintype n] [DecidableEq n] :
    specialOrthogonalGroup n ℝ →* specialUnitaryGroup n ℂ where
  toFun Q := ⟨Q.1.map Complex.ofRealHom, Matrix.mem_specialUnitaryGroup_iff.mpr (by
    have ho : Q.1ᵀ * Q.1 = 1 := Q.property.1.1
    have hd : Q.1.det = 1 := Q.property.2
    refine ⟨Matrix.mem_unitaryGroup_iff'.mpr ?_, ?_⟩
    · have hs : (Q.1.map Complex.ofRealHom)ᴴ = (Q.1ᵀ).map Complex.ofRealHom := by
        ext i j
        exact Complex.conj_ofReal _
      change (Q.1.map Complex.ofRealHom)ᴴ * (Q.1.map Complex.ofRealHom) = 1
      rw [hs, ← Matrix.map_mul, ho,
        Matrix.map_one Complex.ofRealHom (map_zero _) (map_one _)]
    · have hmap := RingHom.map_det Complex.ofRealHom Q.1
      change Complex.ofRealHom Q.1.det = (Q.1.map Complex.ofRealHom).det at hmap
      rw [← hmap, hd, map_one])⟩
  map_one' := Subtype.ext (Matrix.map_one Complex.ofRealHom (map_zero _) (map_one _))
  map_mul' A B := Subtype.ext (Matrix.map_mul)

private theorem determinant_square_of_orthogonal {n : Type*} [Fintype n] [DecidableEq n]
    {O : Matrix n n ℝ} (hO : Oᵀ * O = 1) : O.det * O.det = 1 := by
  have h := congrArg Matrix.det hO
  simpa only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using h

private theorem normalize_orthogonal_factor {n : Type*} [Fintype n] [DecidableEq n] (p : n) (O : Matrix n n ℝ)
    (hO : Oᵀ * O = 1) :
    ∃ s : n → ℝ, (∀ i, s i * s i = 1) ∧
      diagonal s * diagonal s = 1 ∧ O * diagonal s ∈ specialOrthogonalGroup n ℝ := by
  let s := Function.update (fun _ : n => (1 : ℝ)) p O.det
  have hOdet := determinant_square_of_orthogonal hO
  have hs (i : n) : s i * s i = 1 := by
    by_cases hi : i = p
    · subst i
      simpa [s] using hOdet
    · simp [s, Function.update_of_ne hi]
  have hss : diagonal s * diagonal s = 1 := by
    rw [diagonal_mul_diagonal]
    simp [hs]
  have hd : (diagonal s).det = O.det := by
    rw [Matrix.det_diagonal]
    simp [s, Finset.prod_update_of_mem]
  refine ⟨s, hs, hss, Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨?_, ?_⟩⟩
  · change (O * diagonal s)ᵀ * (O * diagonal s) = 1 ∧ _
    have hy : (O * diagonal s)ᵀ * (O * diagonal s) = 1 := by
      calc
        (O * diagonal s)ᵀ * (O * diagonal s) = diagonal s * (Oᵀ * O) * diagonal s := by
          simp only [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
        _ = 1 := by rw [hO, mul_one, hss]
    exact ⟨hy, mul_eq_one_comm.mp hy⟩
  · rw [Matrix.det_mul, hd, hOdet]

set_option maxHeartbeats 2000000 in
-- The determinant-one factorization uses nested subtypes and matrix products.
private theorem special_odo {n : Type*} [Fintype n] [DecidableEq n] (p : n)
    (V : specialUnitaryGroup n ℂ) :
    ∃ L R : specialOrthogonalGroup n ℝ, ∃ d : n → ℂ,
      diagonal d ∈ specialUnitaryGroup n ℂ ∧
      (V : Matrix n n ℂ) = (complexOfRealSO L).1 * diagonal d * (complexOfRealSO R).1 := by
  let Vu : unitaryGroup n ℂ := ⟨V.1, V.property.1⟩
  obtain ⟨W, O, hW, hO, d, _, hf⟩ := orthogonal_diagonal_orthogonal Vu
  have hV : V.1 = W.map Complex.ofReal * diagonal d * (Oᵀ).map Complex.ofReal := hf
  obtain ⟨a, _, haa, ha⟩ := normalize_orthogonal_factor p W hW
  obtain ⟨b, _, hbb, hb⟩ := normalize_orthogonal_factor p O hO
  let L : specialOrthogonalGroup n ℝ := ⟨W * diagonal a, ha⟩
  let R : specialOrthogonalGroup n ℝ := ⟨(O * diagonal b)ᵀ, by
    obtain ⟨ho, hd⟩ := Matrix.mem_specialOrthogonalGroup_iff.mp hb
    refine Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨?_, Matrix.det_transpose _ |>.trans hd⟩
    change (O * diagonal b) * (O * diagonal b)ᵀ = 1 ∧
      (O * diagonal b)ᵀ * (O * diagonal b) = 1
    exact ⟨ho.2, ho.1⟩⟩
  let z (i : n) : ℂ := (a i : ℂ) * d i * (b i : ℂ)
  let A := (diagonal a).map Complex.ofRealHom
  let B := (diagonal b).map Complex.ofRealHom
  have hA : A * A = 1 := by
    have h := congrArg (fun T : Matrix n n ℝ => T.map Complex.ofRealHom) haa
    simpa only [A, Matrix.map_mul, Matrix.map_one Complex.ofRealHom (map_zero _) (map_one _)] using h
  have hB : B * B = 1 := by
    have h := congrArg (fun T : Matrix n n ℝ => T.map Complex.ofRealHom) hbb
    simpa only [B, Matrix.map_mul, Matrix.map_one Complex.ofRealHom (map_zero _) (map_one _)] using h
  have hZ : diagonal z = A * diagonal d * B := by
    change diagonal z = (diagonal a).map Complex.ofRealHom * diagonal d * (diagonal b).map Complex.ofRealHom
    rw [Matrix.diagonal_map (map_zero Complex.ofRealHom),
      Matrix.diagonal_map (map_zero Complex.ofRealHom), Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    rfl
  have hL : (complexOfRealSO L).1 = W.map Complex.ofReal * A := by
    change (W * diagonal a).map Complex.ofRealHom = _
    exact Matrix.map_mul
  have hR : (complexOfRealSO R).1 = B * (Oᵀ).map Complex.ofReal := by
    change ((O * diagonal b)ᵀ).map Complex.ofRealHom = _
    rw [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.map_mul]
    rfl
  have hfactor : V.1 = (complexOfRealSO L).1 * diagonal z * (complexOfRealSO R).1 := by
    rw [hL, hR, hZ, hV]
    calc
      _ = W.map Complex.ofReal * diagonal d * (Oᵀ).map Complex.ofReal := rfl
      _ = W.map Complex.ofReal * (A * A) * diagonal d * (B * B) * (Oᵀ).map Complex.ofReal := by
        rw [hA, hB, mul_one, mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  refine ⟨L, R, z, ?_, hfactor⟩
  let Y := complexOfRealSO L
  let Z := complexOfRealSO R
  have hmiddle : (Y⁻¹ * V * Z⁻¹ : specialUnitaryGroup n ℂ).1 = diagonal z := by
    change (Y⁻¹).1 * V.1 * (Z⁻¹).1 = diagonal z
    rw [hfactor]
    have hy : (Y⁻¹).1 * Y.1 = 1 := congrArg Subtype.val (inv_mul_cancel Y)
    have hz : Z.1 * (Z⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel Z)
    calc
      _ = ((Y⁻¹).1 * Y.1) * diagonal z * (Z.1 * (Z⁻¹).1) := by
        change (Y⁻¹).1 * (Y.1 * diagonal z * Z.1) * (Z⁻¹).1 = _
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hy, hz, one_mul, mul_one]
  exact hmiddle ▸ (Y⁻¹ * V * Z⁻¹).property

noncomputable section

private theorem opposite_phase_product {n K : Type*} [Fintype n] [DecidableEq n] [CommGroup K]
    (p : n) (f : n → K) (hf : ∏ i, f i = 1) :
    (∏ i ∈ Finset.univ.erase p, (Pi.mulSingle i (f i) * Pi.mulSingle p (f i)⁻¹)) = f := by
  let g (i : n) : n → K := Pi.mulSingle i (f i) * Pi.mulSingle p (f i)⁻¹
  funext j
  change (∏ i ∈ Finset.univ.erase p, g i) j = f j
  rw [Finset.prod_apply]
  by_cases hj : j = p
  · subst j
    have hprod : (∏ i ∈ Finset.univ.erase p, f i) * f p = 1 := by
      rw [Finset.prod_erase_mul _ _ (Finset.mem_univ p), hf]
    have hstep (i : n) (hi : i ∈ Finset.univ.erase p) :
        g i p = (f i)⁻¹ := by
      simp [g, (Finset.mem_erase.mp hi).1.symm]
    rw [Finset.prod_congr rfl hstep, Finset.prod_inv_distrib]
    calc
      (∏ i ∈ Finset.univ.erase p, f i)⁻¹ = (∏ i ∈ Finset.univ.erase p, f i)⁻¹ * 1 := (mul_one _).symm
      _ = f p := by rw [← hprod, ← mul_assoc, inv_mul_cancel, one_mul]
  · rw [Finset.prod_eq_single j]
    · simp [g, hj]
    · intro i _ hij
      simp [g, hij.symm, hj]
    · simp [hj]

private def phaseProduct {n : Type*} [Fintype n] : (n → Circle) →* Circle where
  toFun f := ∏ i, f i
  map_one' := Finset.prod_const_one
  map_mul' _ _ := Finset.prod_mul_distrib

private abbrev PhaseTorus (n : Type*) [Fintype n] := (phaseProduct (n := n)).ker

private def circleDiagonal {n : Type*} [Fintype n] [DecidableEq n] :
    PhaseTorus n →* specialUnitaryGroup n ℂ where
  toFun q := ⟨diagonal (fun i => (q.1 i : ℂ)), Matrix.mem_specialUnitaryGroup_iff.mpr (by
    refine ⟨Matrix.mem_unitaryGroup_iff'.mpr ?_, ?_⟩
    · change (diagonal (fun i => (q.1 i : ℂ)))ᴴ * diagonal (fun i => (q.1 i : ℂ)) = 1
      rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
      have h (i : n) : star (q.1 i : ℂ) * (q.1 i : ℂ) = 1 := by
        rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Circle.normSq_coe, Complex.ofReal_one]
      ext i j
      by_cases hi : i = j
      · subst j
        simpa using h i
      · simp [hi]
    · rw [Matrix.det_diagonal]
      have h := congrArg (fun z : Circle => (z : ℂ)) q.property
      change Circle.coeHom (∏ i, q.1 i) = 1 at h
      rwa [map_prod] at h)⟩
  map_one' := Subtype.ext (by simp [Matrix.diagonal_one])
  map_mul' q r := Subtype.ext (by
    change diagonal (fun i => ((q.1 i * r.1 i : Circle) : ℂ)) =
      diagonal (fun i => (q.1 i : ℂ)) * diagonal (fun i => (r.1 i : ℂ))
    rw [Matrix.diagonal_mul_diagonal]
    rfl)

private def oppositeCircles {n : Type*} [Fintype n] [DecidableEq n] (i p : n) (z : Circle) :
    PhaseTorus n := ⟨Pi.mulSingle i z * Pi.mulSingle p z⁻¹, by
  change (∏ j, (Pi.mulSingle i z : n → Circle) j * (Pi.mulSingle p (z⁻¹) : n → Circle) j) = 1
  have hSingle (k : n) (w : Circle) : (∏ j, Pi.mulSingle k w j) = w := by
    rw [Finset.prod_eq_single k]
    · simp
    · intro j _ hj
      simp [hj.symm]
    · simp
  rw [Finset.prod_mul_distrib, hSingle, hSingle, mul_inv_cancel]⟩

private theorem diagonals_mem_of_opposite_phases {n : Type*} [Fintype n] [DecidableEq n] (p : n)
    (H : Subgroup (specialUnitaryGroup n ℂ))
    (h : ∀ i : n, i ≠ p → ∀ z : Circle, circleDiagonal (oppositeCircles i p z) ∈ H)
    (U : specialUnitaryGroup n ℂ) (d : n → ℂ) (hU : U.1 = diagonal d) : U ∈ H := by
  have hdiag := U.property
  rw [hU] at hdiag
  obtain ⟨hu, hd⟩ := Matrix.mem_specialUnitaryGroup_iff.mp hdiag
  have hunit := Matrix.mem_unitaryGroup_iff'.mp hu
  change (diagonal d)ᴴ * diagonal d = 1 at hunit
  rw [diagonal_conjTranspose, diagonal_mul_diagonal] at hunit
  have hNorm (i : n) : ‖d i‖ = 1 := by
    have hdi : star (d i) * d i = 1 := by simpa using congrFun (congrFun hunit i) i
    have h := congrArg Complex.re hdi
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.one_re,
      Complex.normSq_eq_norm_sq] at h
    nlinarith [norm_nonneg (d i)]
  let f (i : n) : Circle := ⟨d i, mem_sphere_zero_iff_norm.mpr (hNorm i)⟩
  have hf : ∏ i, f i = 1 := by
    apply Circle.coe_injective
    change Circle.coeHom (∏ i, f i) = 1
    rw [map_prod, Matrix.det_diagonal] at *
    exact hd
  let t : PhaseTorus n := ⟨f, hf⟩
  have hprod : (∏ i ∈ Finset.univ.erase p, oppositeCircles i p (f i)) = t := by
    apply Subtype.ext
    let forget : PhaseTorus n →* (n → Circle) := (phaseProduct (n := n)).ker.subtype
    change forget (∏ i ∈ Finset.univ.erase p, oppositeCircles i p (f i)) = f
    rw [map_prod]
    exact opposite_phase_product p f hf
  let K := H.comap (circleDiagonal : PhaseTorus n →* specialUnitaryGroup n ℂ)
  have hk : t ∈ K := by
    rw [← hprod]
    exact K.prod_mem fun i hi => h i (Finset.mem_erase.mp hi).1 (f i)
  have ht : circleDiagonal t = U := Subtype.ext hU.symm
  exact ht ▸ hk

private theorem subgroup_eq_top_of_real_and_phases {n : Type*} [Fintype n] [DecidableEq n] (p : n)
    (H : Subgroup (specialUnitaryGroup n ℂ))
    (hreal : ∀ U : specialOrthogonalGroup n ℝ, complexOfRealSO U ∈ H)
    (hphase : ∀ i : n, i ≠ p → ∀ z : Circle, circleDiagonal (oppositeCircles i p z) ∈ H) :
    H = ⊤ := by
  apply top_unique
  intro V _
  obtain ⟨L, R, d, hd, hv⟩ := special_odo p V
  let Z : specialUnitaryGroup n ℂ := ⟨diagonal d, hd⟩
  have hz : Z ∈ H := diagonals_mem_of_opposite_phases p H hphase Z d rfl
  have hV : V = complexOfRealSO L * Z * complexOfRealSO R := Subtype.ext hv
  rw [hV]
  exact H.mul_mem (H.mul_mem (hreal L) hz) (hreal R)

private theorem dense_circle_power (z : Circle) (h : DenseRange (fun k : ℤ => z ^ k)) (m : ℕ) (hm : m ≠ 0) :
    DenseRange (fun k : ℤ => (z ^ m) ^ k) := by
  have hs : Function.Surjective (fun a : Circle => a ^ m) := by
    intro a
    obtain ⟨t, rfl⟩ := Circle.exp_surjective a
    refine ⟨Circle.exp (t / (m : ℝ)), ?_⟩
    change Circle.exp (t / (m : ℝ)) ^ m = Circle.exp t
    rw [← Circle.exp_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm)]
  have hd := hs.denseRange.comp h (continuous_pow m)
  convert hd using 1
  funext k
  change (z ^ m) ^ k = (z ^ k) ^ m
  rw [← zpow_natCast z m, ← zpow_natCast (z ^ k) m, ← _root_.zpow_mul, ← _root_.zpow_mul, mul_comm]

private theorem circle_mem_of_power {G : Type*} [Group G] [TopologicalSpace G]
    (H : Subgroup G) (hH : IsClosed (H : Set G)) (f : Circle →* G) (hf : Continuous f)
    (z : Circle) (hz : DenseRange (fun k : ℤ => z ^ k)) (m : ℕ) (hm : m ≠ 0)
    (hseed : f (z ^ m) ∈ H) (a : Circle) : f a ∈ H := by
  have hpre : IsClosed (f ⁻¹' (H : Set G)) := hH.preimage hf
  have hall : Set.range (fun k : ℤ => (z ^ m) ^ k) ⊆ f ⁻¹' (H : Set G) := by
    rintro _ ⟨k, rfl⟩
    change f ((z ^ m) ^ k) ∈ H
    rw [map_zpow]
    exact H.zpow_mem hseed k
  exact closure_minimal hall hpre (dense_circle_power z hz m hm a)

private theorem matrix_commutes_diagonal {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (M : Matrix n n R) (d : n → R) (hs : ∀ i j, M i j ≠ 0 → d i = d j) :
    Commute M (diagonal d) := by
  change M * diagonal d = diagonal d * M
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : M i j = 0
  · simp [h]
  · rw [hs i j h, mul_comm]

local instance {n : Type*} [Fintype n] [DecidableEq n] :
    IsTopologicalGroup (specialUnitaryGroup n ℂ) where
  continuous_mul := (continuous_subtype_val.fst'.mul continuous_subtype_val.snd').subtype_mk _
  continuous_inv := continuous_subtype_val.matrix_conjTranspose.subtype_mk _

private theorem continuous_complexOfRealSO {n : Type*} [Fintype n] [DecidableEq n] :
    Continuous (complexOfRealSO (n := n)) :=
  (continuous_subtype_val.matrix_map Complex.continuous_ofReal).subtype_mk _

private abbrev phaseLeft : Cell := (0, 0, 1)
private abbrev phaseRight : Cell := (0, 0, 2)

private def quarterPhase : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.mpr (by simp)⟩

private theorem quarterPhase_fourth : quarterPhase ^ 4 = 1 := by
  apply Circle.coe_injective
  rw [Circle.coe_pow, Circle.coe_one]
  change Complex.I ^ 4 = 1
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Complex.I_sq, neg_one_sq]

private theorem opposite_phase_entry {n : Type*} [Fintype n] [DecidableEq n]
    (i p : n) (hip : i ≠ p) (z : Circle) (k : n) :
    ((oppositeCircles i p z).1 k : ℂ) =
      if k = i then (z : ℂ) else if k = p then ((z⁻¹ : Circle) : ℂ) else 1 := by
  change (((Pi.mulSingle i z : n → Circle) k *
    (Pi.mulSingle p (z⁻¹) : n → Circle) k : Circle) : ℂ) = _
  by_cases hi : k = i
  · subst k
    simp [hip]
  · by_cases hp : k = p
    · subst k
      simp [hi]
    · simp [hi, hp]

private abbrev complexRotation : specialUnitaryGroup Cell ℂ :=
  complexOfRealSO (liftSO rationalSeed)

private abbrev complexPhase : specialUnitaryGroup Cell ℂ :=
  circleDiagonal (oppositeCircles phaseLeft phaseRight quarterPhase)

private def complexSeed : specialUnitaryGroup Cell ℂ := complexRotation * complexPhase

private theorem complexPhase_fourth : complexPhase ^ 4 = 1 := by
  have hp : oppositeCircles phaseLeft phaseRight quarterPhase ^ 4 = 1 := by
    apply Subtype.ext
    funext k
    change ((Pi.mulSingle phaseLeft quarterPhase : Cell → Circle) k *
      (Pi.mulSingle phaseRight (quarterPhase⁻¹) : Cell → Circle) k) ^ 4 = 1
    rw [mul_pow]
    by_cases hl : k = phaseLeft <;> by_cases hr : k = phaseRight <;>
      simp [Pi.mulSingle_apply, hl, hr, inv_pow, quarterPhase_fourth]
  rw [← map_pow, hp, map_one]

private theorem rotation_commutes_phase : Commute complexRotation complexPhase := by
  let d (k : Cell) : ℂ := ((oppositeCircles phaseLeft phaseRight quarterPhase).1 k : ℂ)
  have hdiff : phaseLeft ≠ phaseRight := by decide
  have hzero : d cellZero = 1 := by
    dsimp only [d]
    rw [opposite_phase_entry _ _ hdiff]
    simp [show cellZero ≠ phaseLeft by decide, show cellZero ≠ phaseRight by decide]
  have hone : d cellOne = 1 := by
    dsimp only [d]
    rw [opposite_phase_entry _ _ hdiff]
    simp [show cellOne ≠ phaseLeft by decide, show cellOne ≠ phaseRight by decide]
  apply Subtype.ext
  change Commute complexRotation.1 (diagonal d)
  apply matrix_commutes_diagonal
  intro i j hM
  by_cases hij : i = j
  · rw [hij]
  change (Complex.ofReal ((Rat.castHom ℝ)
    (planeMatrix cellZero cellOne cellZero_ne_cellOne (3 / 5 : ℚ) (4 / 5) i j))) ≠ 0 at hM
  rw [planeMatrix_apply] at hM
  split_ifs at hM <;> simp_all

private theorem complexSeed_fourth : complexSeed ^ 4 = complexRotation ^ 4 := by
  rw [complexSeed, rotation_commutes_phase.mul_pow, complexPhase_fourth, mul_one]

private def complexAffineGenerators : Set (specialUnitaryGroup Cell ℂ) :=
  Set.range fun ab : {p : Cell × Cell // FullSupport p.1} =>
    complexOfRealSO (affineSO ab.1.1 ab.1.2 ab.2)

/-- The invertible affine maps and one special unitary matrix are dense in the
entrywise complex topology in the original computational basis. -/
def DenseComplexAffineExtension (U : specialUnitaryGroup Cell ℂ) : Prop :=
  Dense (Subgroup.closure (insert U complexAffineGenerators) : Set (specialUnitaryGroup Cell ℂ))

private theorem recover_real_and_phase (H : Subgroup (specialUnitaryGroup Cell ℂ))
    (hClosed : IsClosed (H : Set (specialUnitaryGroup Cell ℂ)))
    (hSeed : complexSeed ∈ H) (hAffine : complexAffineGenerators ⊆ H) :
    complexPhase ∈ H ∧ ∀ A : specialOrthogonalGroup Cell ℝ, complexOfRealSO A ∈ H := by
  let f := complexOfRealSO.comp (planeCircle cellZero cellOne cellZero_ne_cellOne)
  have hf : Continuous f := continuous_complexOfRealSO.comp
    (planeCircle_continuous cellZero cellOne cellZero_ne_cellOne)
  have hR : f (Circle.exp seedAngle) = complexRotation := by
    change complexOfRealSO (planeCircle _ _ _ _) = complexOfRealSO (liftSO rationalSeed)
    rw [lift_seed_eq]
  have hFourth : f (Circle.exp seedAngle ^ 4) ∈ H := by
    rw [map_pow, hR, ← complexSeed_fourth]
    exact H.pow_mem hSeed 4
  have hRotation : complexRotation ∈ H := by
    rw [← hR]
    exact circle_mem_of_power H hClosed f hf _ (circle_pow_dense seed_cos) 4 (by decide)
      hFourth (Circle.exp seedAngle)
  constructor
  · have hm := H.mul_mem (H.inv_mem hRotation) hSeed
    rwa [complexSeed, ← mul_assoc, inv_mul_cancel, one_mul] at hm
  · have hsub : affineExtensionGenerators rationalSeed ⊆ H.comap complexOfRealSO := by
      rintro _ (rfl | ⟨ab, rfl⟩)
      · exact hRotation
      · exact hAffine ⟨ab, rfl⟩
    have incl := ((Subgroup.closure_le (H.comap complexOfRealSO)).mpr hsub :
      Subgroup.closure (affineExtensionGenerators rationalSeed) ≤ H.comap complexOfRealSO)
    intro A
    exact closure_minimal incl (hClosed.preimage continuous_complexOfRealSO) (rational_seed_dense A)


private theorem permutation_sends_pair {n : Type*}
    {r s a b : n} (hrs : r ≠ s) (hab : a ≠ b) :
    ∃ σ : Equiv.Perm n, σ r = a ∧ σ s = b := by
  classical
  let τ := Equiv.swap r a
  have hr : τ r = a := Equiv.swap_apply_left _ _
  have hs : τ s ≠ a := fun h => hrs (τ.injective (hr.trans h.symm))
  refine ⟨τ.trans (Equiv.swap (τ s) b), ?_, Equiv.swap_apply_left _ _⟩
  change Equiv.swap (τ s) b (τ r) = a
  rw [hr, Equiv.swap_apply_of_ne_of_ne hs.symm hab]

private theorem normalized_permutation_conjugates_diagonals {n : Type*}
    [Fintype n] [DecidableEq n] (p : n) (σ : Equiv.Perm n) :
    ∃ Q : specialOrthogonalGroup n ℝ, ∀ d : n → ℂ,
      (complexOfRealSO Q).1 * diagonal d * ((complexOfRealSO Q)⁻¹).1 =
        diagonal (d ∘ σ.symm) := by
  let P := (σ⁻¹).permMatrix ℝ
  have hP : Pᵀ * P = 1 := by
    dsimp only [P]
    rw [transpose_permMatrix, ← permMatrix_mul, inv_inv, inv_mul_cancel, permMatrix_one]
  obtain ⟨e, _, he, hnorm⟩ := normalize_orthogonal_factor p P hP
  let Q : specialOrthogonalGroup n ℝ := ⟨P * diagonal e, hnorm⟩
  let E : Matrix n n ℂ := diagonal (fun i => (e i : ℂ))
  have hE : (diagonal e).map Complex.ofRealHom = E := by
    rw [Matrix.diagonal_map (map_zero Complex.ofRealHom)]
    rfl
  have hEsq : E * E = 1 := by
    have hc := congrArg (fun M : Matrix n n ℝ => M.map Complex.ofRealHom) he
    simpa only [Matrix.map_mul, Matrix.map_one Complex.ofRealHom (map_zero _) (map_one _), hE] using hc
  have hEadj : Eᴴ = E := by
    dsimp only [E]
    rw [diagonal_conjTranspose]
    congr 1
    funext i
    exact Complex.conj_ofReal (e i)
  have hPcast : P.map Complex.ofRealHom = (σ⁻¹).permMatrix ℂ := by
    ext i j
    simp [P, PEquiv.toMatrix_toPEquiv_eq, Matrix.one_apply, apply_ite]
  have hQ : (complexOfRealSO Q).1 = (σ⁻¹).permMatrix ℂ * E := by
    change (P * diagonal e).map Complex.ofRealHom = _
    rw [Matrix.map_mul, hPcast, hE]
  have hQinv : ((complexOfRealSO Q)⁻¹).1 = E * σ.permMatrix ℂ := by
    change (complexOfRealSO Q).1ᴴ = _
    rw [hQ, Matrix.conjTranspose_mul, hEadj, Matrix.conjTranspose_permMatrix, inv_inv]
  refine ⟨Q, fun d => ?_⟩
  calc
    _ = (σ⁻¹).permMatrix ℂ * (E * diagonal d * E) * σ.permMatrix ℂ := by
      simp only [hQ, hQinv, Matrix.mul_assoc]
    _ = (σ⁻¹).permMatrix ℂ * diagonal d * σ.permMatrix ℂ := by
      have hc : Commute E (diagonal d) := Matrix.commute_diagonal _ _
      rw [hc.eq, Matrix.mul_assoc (diagonal d) E E, hEsq, mul_one]
    _ = diagonal (d ∘ σ.symm) := by
      rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
      ext i j
      simp [Matrix.submatrix_apply, Matrix.diagonal_apply]

private theorem transported_phase {n : Type*} [Fintype n] [DecidableEq n]
    (H : Subgroup (specialUnitaryGroup n ℂ))
    (hReal : ∀ Q : specialOrthogonalGroup n ℝ, complexOfRealSO Q ∈ H)
    {r s : n} (hrs : r ≠ s) (z : Circle)
    (hPhase : circleDiagonal (oppositeCircles r s z) ∈ H)
    {a b : n} (hab : a ≠ b) : circleDiagonal (oppositeCircles a b z) ∈ H := by
  obtain ⟨σ, hσr, hσs⟩ := permutation_sends_pair hrs hab
  obtain ⟨Q, hQ⟩ := normalized_permutation_conjugates_diagonals a σ
  have hm := H.mul_mem (H.mul_mem (hReal Q) hPhase) (H.inv_mem (hReal Q))
  have htarget : complexOfRealSO Q * circleDiagonal (oppositeCircles r s z) *
      (complexOfRealSO Q)⁻¹ = circleDiagonal (oppositeCircles a b z) := by
    apply Subtype.ext
    change (complexOfRealSO Q).1 * diagonal (fun k => ((oppositeCircles r s z).1 k : ℂ)) *
      ((complexOfRealSO Q)⁻¹).1 = diagonal (fun k => ((oppositeCircles a b z).1 k : ℂ))
    rw [hQ]
    congr 1
    funext k
    simp only [Function.comp_apply, opposite_phase_entry _ _ hrs, opposite_phase_entry _ _ hab,
      Equiv.symm_apply_eq, hσr, hσs]
  exact htarget ▸ hm

private theorem phase_block_conjugation (c s u : ℂ) (hu : u * u + u * u = 1) :
    (!![u, -u; u, u] : Matrix (Fin 2) (Fin 2) ℂ) *
      ((!![Complex.I, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) *
        !![c, -s; s, c] * !![-Complex.I, 0; 0, 1]) * (!![u, -u; u, u] : Matrix (Fin 2) (Fin 2) ℂ)ᵀ =
      !![c + Complex.I * s, 0; 0, c - Complex.I * s] := by
  have hphase :
      (!![Complex.I, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) * !![c, -s; s, c] *
        !![-Complex.I, 0; 0, 1] = !![c, -(Complex.I * s); -(Complex.I * s), c] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_assoc] <;>
      ring_nf <;> simp [pow_two, Complex.I_mul_I]
  rw [hphase]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination (c + Complex.I * s) * hu
  · ring
  · ring
  · linear_combination (c - Complex.I * s) * hu

private theorem phase_block_conjugation_with_complement {m : Type*} [Fintype m] [DecidableEq m]
    (J : Matrix m m ℂ) (hJ : J * Jᴴ = 1) (c s u : ℂ) (hu : u * u + u * u = 1) :
    let T : Matrix (Fin 2) (Fin 2) ℂ := !![u, -u; u, u]
    let P : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, 1]
    let Q : Matrix (Fin 2) (Fin 2) ℂ := !![-Complex.I, 0; 0, 1]
    let W : Matrix (Fin 2) (Fin 2) ℂ := !![c, -s; s, c]
    Matrix.fromBlocks T 0 0 (1 : Matrix m m ℂ) *
      (Matrix.fromBlocks P 0 0 J * Matrix.fromBlocks W 0 0 1 * Matrix.fromBlocks Q 0 0 Jᴴ) *
      Matrix.fromBlocks Tᵀ 0 0 1 = Matrix.fromBlocks !![c + Complex.I * s, 0; 0, c - Complex.I * s]
        0 0 (1 : Matrix m m ℂ) := by
  dsimp only
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    zero_add, Matrix.mul_one, hJ, phase_block_conjugation c s u hu]

private theorem diagonal_plane_decomposition {n : Type*} [Fintype n] [DecidableEq n]
    (i j : n) (hij : i ≠ j) (d : n → ℂ) :
    let e := planeIndex i j hij
    Matrix.reindexAlgEquiv ℂ ℂ e
      (Matrix.fromBlocks (Matrix.diagonal fun k : Fin 2 => d (e (Sum.inl k))) 0 0
        (Matrix.diagonal fun k : {x : n // ¬ (x = i ∨ x = j)} => d k.1)) =
      Matrix.diagonal d := by
  dsimp only
  let e := planeIndex i j hij
  ext a b
  obtain ⟨a, rfl⟩ := e.surjective a
  obtain ⟨b, rfl⟩ := e.surjective b
  change (Matrix.fromBlocks (Matrix.diagonal fun k : Fin 2 => d (e (Sum.inl k))) 0 0
    (Matrix.diagonal fun k : {x : n // ¬ (x = i ∨ x = j)} => d k.1))
      (e.symm (e a)) (e.symm (e b)) = Matrix.diagonal d (e a) (e b)
  simp only [Equiv.symm_apply_apply, Matrix.diagonal_apply, e.injective.eq_iff]
  cases a <;> cases b <;>
    simp [Matrix.fromBlocks, Matrix.diagonal_apply, e, planeIndex_other]

private theorem complexOfReal_planeCircle {n : Type*} [Fintype n] [DecidableEq n]
    (i j : n) (hij : i ≠ j) (z : Circle) :
    (complexOfRealSO (planeCircle i j hij z)).1 = planeMatrix i j hij
      ((z : ℂ).re : ℂ) ((z : ℂ).im : ℂ) := by
  change (planeMatrix i j hij (z : ℂ).re (z : ℂ).im).map Complex.ofRealHom = _
  ext a b
  simp only [Matrix.map_apply, planeMatrix_apply]
  split_ifs <;> simp

private theorem phase_circle_mem {n : Type*} [Fintype n] [DecidableEq n]
    (H : Subgroup (specialUnitaryGroup n ℂ))
    (hReal : ∀ Q : specialOrthogonalGroup n ℝ, complexOfRealSO Q ∈ H)
    (i j k : n) (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    (hPhase : circleDiagonal (oppositeCircles i k quarterPhase) ∈ H)
    (z : Circle) : circleDiagonal (oppositeCircles i j z) ∈ H := by
  let e := planeIndex i j hij
  let lift := Matrix.reindexAlgEquiv ℂ ℂ e
  let C := {x : n // ¬ (x = i ∨ x = j)}
  let d (l : n) : ℂ := ((oppositeCircles i k quarterPhase).1 l : ℂ)
  let J : Matrix C C ℂ := diagonal (fun l => d l.1)
  let P : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, 1]
  let P' : Matrix (Fin 2) (Fin 2) ℂ := !![-Complex.I, 0; 0, 1]
  let h := Real.sqrt 2 / 2
  let T : Matrix (Fin 2) (Fin 2) ℂ := turnBlock (h : ℂ) (h : ℂ)
  let W : Matrix (Fin 2) (Fin 2) ℂ := turnBlock ((z : ℂ).re : ℂ) ((z : ℂ).im : ℂ)
  let A := complexOfRealSO (planeCircle i j hij z)
  let Q := complexOfRealSO (planeCircle i j hij (Circle.exp (Real.pi / 4)))
  let D := circleDiagonal (oppositeCircles i k quarterPhase)
  have hPos : (z : ℂ) = ((z : ℂ).re : ℂ) + Complex.I * ((z : ℂ).im : ℂ) := by
    rw [mul_comm Complex.I, Complex.re_add_im]
  have hNeg : ((z⁻¹ : Circle) : ℂ) = ((z : ℂ).re : ℂ) - Complex.I * ((z : ℂ).im : ℂ) := by
    rw [Circle.coe_inv_eq_conj]
    apply Complex.ext <;> simp
  have hdLeft : (fun t : Fin 2 => d (e (Sum.inl t))) = ![Complex.I, 1] := by
    funext t
    fin_cases t
    · change d i = Complex.I
      dsimp only [d]
      rw [opposite_phase_entry i k hki.symm quarterPhase i, ite_eq_left rfl]
      rfl
    · change d j = 1
      dsimp only [d]
      simp [opposite_phase_entry _ _ hki.symm, hij.symm, hkj.symm]
  have hdBlock : diagonal ![Complex.I, 1] = P := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [P]
  have hD : D.1 = lift (fromBlocks P 0 0 J) := by
    change diagonal d = lift (fromBlocks P 0 0 J)
    have he := diagonal_plane_decomposition i j hij d
    change lift (fromBlocks (diagonal fun t : Fin 2 => d (e (Sum.inl t))) 0 0 J) = diagonal d at he
    rw [hdLeft, hdBlock] at he
    exact he.symm
  have hP' : Pᴴ = P' := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [P, P', Matrix.conjTranspose_apply]
  have hDinv : (D⁻¹).1 = lift (fromBlocks P' 0 0 Jᴴ) := by
    change D.1ᴴ = _
    rw [hD]
    change (Matrix.reindex e e (fromBlocks P 0 0 J))ᴴ = _
    simp only [Matrix.conjTranspose_reindex, Matrix.fromBlocks_conjTranspose,
      conjTranspose_zero, hP']
    rfl
  have hJ : J * Jᴴ = 1 := by
    dsimp only [J]
    rw [diagonal_conjTranspose, diagonal_mul_diagonal]
    have hd (l : C) : d l.1 * star (d l.1) = 1 := by
      dsimp only [d]
      rw [mul_comm, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
        Circle.normSq_coe, Complex.ofReal_one]
    ext a b
    by_cases hab : a = b
    · subst b
      simpa using hd a
    · simp [hab]
  have hA : A.1 = lift (fromBlocks W 0 0 1) := by
    dsimp only [A]
    rw [complexOfReal_planeCircle]
    rfl
  have hQ : Q.1 = lift (fromBlocks T 0 0 1) := by
    dsimp only [Q]
    rw [complexOfReal_planeCircle]
    have hRe : ((Circle.exp (Real.pi / 4) : Circle) : ℂ).re = h := by
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_four]
    have hIm : ((Circle.exp (Real.pi / 4) : Circle) : ℂ).im = h := by
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_four]
    rw [hRe, hIm]
    rfl
  have hT : Tᴴ = Tᵀ := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [T, turnBlock, Matrix.conjTranspose_apply]
  have hQinv : (Q⁻¹).1 = lift (fromBlocks Tᵀ 0 0 1) := by
    change Q.1ᴴ = _
    rw [hQ]
    change (Matrix.reindex e e (fromBlocks T 0 0 (1 : Matrix C C ℂ)))ᴴ = _
    simp only [Matrix.conjTranspose_reindex, Matrix.fromBlocks_conjTranspose,
      conjTranspose_zero, conjTranspose_one, hT]
    rfl
  let dz (l : n) : ℂ := ((oppositeCircles i j z).1 l : ℂ)
  have hzLeft : (fun t : Fin 2 => dz (e (Sum.inl t))) = ![(z : ℂ), (z⁻¹ : Circle)] := by
    funext t
    fin_cases t
    · change dz i = (z : ℂ)
      simp [dz, opposite_phase_entry _ _ hij]
    · change dz j = ((z⁻¹ : Circle) : ℂ)
      simp [dz, opposite_phase_entry _ _ hij, hij.symm]
  have hzRest : (fun t : C => dz t.1) = fun _ => 1 := by
    funext l
    simp [dz, opposite_phase_entry _ _ hij, (not_or.mp l.2).1, (not_or.mp l.2).2]
  have hzBlock : diagonal ![(z : ℂ), (z⁻¹ : Circle)] =
      !![((z : ℂ).re : ℂ) + Complex.I * ((z : ℂ).im : ℂ), 0;
        0, ((z : ℂ).re : ℂ) - Complex.I * ((z : ℂ).im : ℂ)] := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp <;> assumption
  have hzFactor : (circleDiagonal (oppositeCircles i j z)).1 =
      lift (fromBlocks !![((z : ℂ).re : ℂ) + Complex.I * ((z : ℂ).im : ℂ), 0;
        0, ((z : ℂ).re : ℂ) - Complex.I * ((z : ℂ).im : ℂ)] 0 0 (1 : Matrix C C ℂ)) := by
    change diagonal dz = _
    have he := diagonal_plane_decomposition i j hij dz
    change lift (fromBlocks (diagonal fun t : Fin 2 => dz (e (Sum.inl t))) 0 0
      (diagonal fun l : C => dz l.1)) = diagonal dz at he
    rw [hzLeft, hzBlock, hzRest, diagonal_one] at he
    exact he.symm
  have hhalf : (h : ℂ) * (h : ℂ) + (h : ℂ) * (h : ℂ) = 1 := by
    norm_cast
    dsimp only [h]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have heq : Q * (D * A * D⁻¹) * Q⁻¹ = circleDiagonal (oppositeCircles i j z) := by
    apply Subtype.ext
    change Q.1 * (D.1 * A.1 * (D⁻¹).1) * (Q⁻¹).1 = _
    rw [hQ, hD, hA, hDinv, hQinv, hzFactor]
    simp only [← map_mul]
    apply congrArg lift
    exact phase_block_conjugation_with_complement J hJ _ _ _ hhalf
  have ha : A ∈ H := hReal _
  have hq : Q ∈ H := hReal _
  exact heq ▸ H.mul_mem (H.mul_mem hq (H.mul_mem (H.mul_mem hPhase ha) (H.inv_mem hPhase)))
    (H.inv_mem hq)

private theorem complexSeed_dense : DenseComplexAffineExtension complexSeed := by
  let K := Subgroup.closure (insert complexSeed complexAffineGenerators)
  let H := K.topologicalClosure
  have hSeed : complexSeed ∈ H :=
    Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (Set.mem_insert _ _))
  have hAffine : complexAffineGenerators ⊆ H := by
    intro T ht
    exact Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (Set.mem_insert_of_mem _ ht))
  obtain ⟨hPhase, hReal⟩ := recover_real_and_phase H K.isClosed_topologicalClosure hSeed hAffine
  have hTop : H = ⊤ := by
    apply subgroup_eq_top_of_real_and_phases cellZero H hReal
    intro i hi z
    obtain ⟨a, ha, hb⟩ := Fin.exists_ne_and_ne_of_two_lt i.1 cellZero.1 (by decide)
    let k : Cell := (a, 0, 0)
    have hki : k ≠ i := fun hx => ha (congrArg Prod.fst hx)
    have hkp : k ≠ cellZero := fun hx => hb (congrArg Prod.fst hx)
    have hk := transported_phase H hReal (show phaseLeft ≠ phaseRight by decide)
      quarterPhase hPhase hki.symm
    exact phase_circle_mem H hReal i cellZero k hi hki hkp hk z
  change Dense (K : Set (specialUnitaryGroup Cell ℂ))
  rw [dense_iff_closure_eq, ← Subgroup.topologicalClosure_coe]
  change (H : Set (specialUnitaryGroup Cell ℂ)) = Set.univ
  rw [hTop]
  rfl

/-- Every entry is a rational real part plus a rational multiple of `I`. -/
def GaussianRationalEntries (U : Matrix Cell Cell ℂ) : Prop :=
  ∀ i j, ∃ a b : ℚ, U i j = (a : ℂ) + (b : ℂ) * Complex.I

private theorem complexSeed_gaussian : GaussianRationalEntries complexSeed.1 := by
  intro i j
  let q := rationalSeed.1 i j
  have hEntry : complexSeed.1 i j = (q : ℂ) *
      ((oppositeCircles phaseLeft phaseRight quarterPhase).1 j : ℂ) := by
    change (complexRotation.1 * diagonal (fun k =>
      ((oppositeCircles phaseLeft phaseRight quarterPhase).1 k : ℂ))) i j = _
    rw [Matrix.mul_diagonal]
    rfl
  rw [hEntry, opposite_phase_entry _ _ (by decide : phaseLeft ≠ phaseRight)]
  split_ifs
  · exact ⟨0, q, by simp [quarterPhase]⟩
  · refine ⟨0, -q, ?_⟩
    rw [Circle.coe_inv_eq_conj]
    simp [quarterPhase]
  · exact ⟨q, 0, by simp⟩

private def realEntrySubgroup : Subgroup (specialUnitaryGroup Cell ℂ) where
  carrier := {A | ∀ i j, (A.1 i j).im = 0}
  one_mem' i j := by simp [Matrix.one_apply, apply_ite]
  mul_mem' := by
    intro A B hA hB i j
    change ((A.1 * B.1) i j).im = 0
    simp [Matrix.mul_apply, Complex.im_sum, Complex.mul_im, hA i, fun k => hB k j]
  inv_mem' := by
    intro A hA i j
    change (A.1ᴴ i j).im = 0
    simp [Matrix.conjTranspose_apply, hA j i]

private theorem realEntry_closed : IsClosed (realEntrySubgroup : Set (specialUnitaryGroup Cell ℂ)) := by
  have hset : (realEntrySubgroup : Set (specialUnitaryGroup Cell ℂ)) =
      ⋂ i, ⋂ j, {A | (A.1 i j).im = 0} := by
    ext A
    simp [realEntrySubgroup]
  rw [hset]
  exact isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_eq (Complex.continuous_im.comp (continuous_subtype_val.matrix_elem i j)) continuous_const

private theorem identity_complex_extension_not_dense : ¬ DenseComplexAffineExtension 1 := by
  have hincl : insert 1 complexAffineGenerators ⊆ realEntrySubgroup := by
    rintro _ (rfl | ⟨ab, rfl⟩)
    · exact realEntrySubgroup.one_mem
    · intro i j
      change (Complex.ofReal ((affineSO ab.1.1 ab.1.2 ab.2).1 i j)).im = 0
      simp
  intro h
  have hmem := closure_minimal ((Subgroup.closure_le realEntrySubgroup).mpr hincl)
    realEntry_closed (h complexPhase)
  have him := hmem phaseLeft phaseLeft
  change ((diagonal (fun k => ((oppositeCircles phaseLeft phaseRight quarterPhase).1 k : ℂ)))
    phaseLeft phaseLeft).im = 0 at him
  rw [Matrix.diagonal_apply_eq, opposite_phase_entry _ _ (by decide : phaseLeft ≠ phaseRight),
    ite_eq_left rfl] at him
  simp [quarterPhase] at him

/-- One Gaussian-rational special unitary matrix suffices for dense subgroup
 generation with the original invertible affine operators. With the identity
 addition the closure consists of real matrices and is proper. -/
theorem gaussian_rational_unitary_affine_generates_dense :
    (∃ U : specialUnitaryGroup Cell ℂ,
      GaussianRationalEntries U.1 ∧ DenseComplexAffineExtension U) ∧
      ¬ DenseComplexAffineExtension 1 :=
  ⟨⟨complexSeed, complexSeed_gaussian, complexSeed_dense⟩, identity_complex_extension_not_dense⟩

end

end D5.S3.Quantum.Algebra.AffineWalsh
