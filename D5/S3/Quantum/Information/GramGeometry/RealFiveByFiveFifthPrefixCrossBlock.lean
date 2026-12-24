/- GID: D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveFifthPrefixCrossBlock
   generality: I
   mirror-B: D5/B/S3/Quantum/Information/GramGeometry/RealFiveByFiveFifthPrefixCrossBlock
   mirror-E: none(waiver:kernel-checked-matrix-proof)
   anchors: []
   utility: none
   digest: The raw fifth spectral prefix of a real flat product Gram from its 2+3 cross-block singular-value budget. -/

import D5.S3.Quantum.Foundation.FlatRealCompositionGram
import Mathlib.Analysis.InnerProductSpace.SingularValues

set_option autoImplicit false
set_option maxHeartbeats 600000

open Matrix WithLp
open scoped BigOperators RealInnerProductSpace
noncomputable section

namespace D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveFifthPrefixCrossBlock

private def correction (u : ℝ) : ℝ := (Real.sqrt (1 + 4*u) - 1)/2

private theorem correction_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ correction u := by
  have h := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + 4*u by linarith)
  rw [Real.sqrt_one] at h
  unfold correction
  linarith

private theorem correction_eq {u : ℝ} (hu : 0 ≤ u) :
    correction u * (1 + correction u) = u := by
  have h := Real.sq_sqrt (show 0 ≤ 1 + 4*u by linarith)
  unfold correction
  nlinarith only [h]

private theorem correction_sum_le_four (q : Fin 5 → ℝ) (hq : ∀ i, 0 ≤ q i)
    (h : ∑ i, q i ≤ 36/5) : ∑ i, correction (q i) ≤ 4 := by
  have hi (i : Fin 5) : correction (q i) ≤ 4/5 + (5/13) * (q i - 36/25) := by
    have hh := correction_eq (hq i)
    nlinarith only [hh, sq_nonneg (correction (q i) - 4/5)]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  linarith only [h, hsum]

private theorem block_rayleigh {L R : Type} [Fintype L] [Fintype R]
    (A : Matrix L L ℝ) (B : Matrix R R ℝ) (X : Matrix L R ℝ)
    (hA : ∀ u, u ⬝ᵥ (A *ᵥ u) ≤ 2 * (u ⬝ᵥ u))
    (hB : ∀ v, v ⬝ᵥ (B *ᵥ v) ≤ 3 * (v ⬝ᵥ v))
    (z : L ⊕ R → ℝ) (q : ℝ) (hq : 0 ≤ q)
    (hX : let u := z ∘ Sum.inl
          (Xᵀ *ᵥ u) ⬝ᵥ (Xᵀ *ᵥ u) ≤ q * (u ⬝ᵥ u)) :
    z ⬝ᵥ (fromBlocks A X Xᵀ B *ᵥ z) ≤ (3 + correction q) * (z ⬝ᵥ z) := by
  let u := z ∘ Sum.inl
  let v := z ∘ Sum.inr
  have hsplit : z ⬝ᵥ (fromBlocks A X Xᵀ B *ᵥ z) =
      u ⬝ᵥ (A *ᵥ u) + v ⬝ᵥ (B *ᵥ v) + 2 * (v ⬝ᵥ (Xᵀ *ᵥ u)) := by
    rw [Matrix.dotProduct_block, Matrix.fromBlocks_mulVec]
    change u ⬝ᵥ (A *ᵥ u + X *ᵥ v) + v ⬝ᵥ (Xᵀ *ᵥ u + B *ᵥ v) = _
    rw [dotProduct_add, dotProduct_add, Matrix.dotProduct_transpose_mulVec]
    ring
  let d := correction q
  have hd : 0 ≤ d := correction_nonneg hq
  have hprod : q = d * (1 + d) := (correction_eq hq).symm
  have hnorm {ι : Type} [Fintype ι] (w : ι → ℝ) : 0 ≤ w ⬝ᵥ w :=
    Finset.sum_nonneg (fun i _ => mul_self_nonneg (w i))
  have hcs : (v ⬝ᵥ (Xᵀ *ᵥ u))^2 ≤ (v ⬝ᵥ v) * ((Xᵀ *ᵥ u) ⬝ᵥ (Xᵀ *ᵥ u)) := by
    simpa only [dotProduct, pow_two] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v (Xᵀ *ᵥ u)
  have hcs' := hcs.trans (mul_le_mul_of_nonneg_left hX (hnorm v))
  have hsum : 0 ≤ (1+d) * (u ⬝ᵥ u) + d * (v ⬝ᵥ v) :=
    add_nonneg (mul_nonneg (by linarith) (hnorm u)) (mul_nonneg hd (hnorm v))
  have hcross : 2 * (v ⬝ᵥ (Xᵀ *ᵥ u)) ≤ (1+d) * (u ⬝ᵥ u) + d * (v ⬝ᵥ v) := by
    by_cases hneg : v ⬝ᵥ (Xᵀ *ᵥ u) ≤ 0
    · linarith
    · apply (sq_le_sq₀ (by linarith : 0 ≤ 2 * (v ⬝ᵥ (Xᵀ *ᵥ u))) hsum).mp
      rw [hprod] at hcs'
      nlinarith only [hcs', sq_nonneg ((1+d) * (u ⬝ᵥ u) - d * (v ⬝ᵥ v))]
  rw [hsplit, Matrix.dotProduct_block z z]
  change _ ≤ (3+d) * ((u ⬝ᵥ u) + (v ⬝ᵥ v))
  nlinarith only [hA u, hB v, hcross]

private def eigCoords {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    (ι → ℝ) ≃ₗ[ℝ] (Fin (Fintype.card ι) → ℝ) :=
  ((WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.trans
    ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis
      finrank_euclideanSpace).repr.toLinearEquiv).trans
        (WithLp.linearEquiv 2 ℝ (Fin (Fintype.card ι) → ℝ))

private theorem gram_coords {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (z : ι → ℝ) :
    z ⬝ᵥ (A *ᵥ z) = ∑ i, hA.eigenvalues₀ i * eigCoords hA z i ^ 2 := by
  let b := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis finrank_euclideanSpace
  have hh := b.repr.inner_map_map (toLp 2 z) (A.toEuclideanLin (toLp 2 z))
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct] at hh
  simp only [star_trivial] at hh
  change (b.repr (A.toEuclideanLin (toLp 2 z))).ofLp ⬝ᵥ (b.repr (toLp 2 z)).ofLp =
    (A *ᵥ z) ⬝ᵥ z at hh
  rw [dotProduct_comm z, ← hh, dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  have hj := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis_apply_self_apply
    finrank_euclideanSpace (toLp 2 z) i
  change (b.repr (A.toEuclideanLin (toLp 2 z))).ofLp i =
    hA.eigenvalues₀ i * (b.repr (toLp 2 z)).ofLp i at hj
  change _ = hA.eigenvalues₀ i * ((b.repr (toLp 2 z)).ofLp i)^2
  rw [hj]
  ring

private theorem norm_coords {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (z : ι → ℝ) :
    z ⬝ᵥ z = ∑ i, eigCoords hA z i ^ 2 := by
  let b := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis finrank_euclideanSpace
  have h := congrArg (fun t : ℝ => t^2) (b.repr.norm_map (toLp 2 z))
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at h
  change (∑ i, ((b.repr (toLp 2 z)).ofLp i)^2) = ∑ i, z i ^ 2 at h
  change z ⬝ᵥ z = ∑ i, ((b.repr (toLp 2 z)).ofLp i)^2
  simpa only [dotProduct, pow_two] using h.symm



private theorem nonzero_kernel {m n : ℕ} (h : n < m)
    (T : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)) :
    ∃ c, c ≠ 0 ∧ T c = 0 := by
  by_contra! hn
  have hi : Function.Injective T := by
    intro a b hab
    apply sub_eq_zero.mp
    by_contra hz
    exact hn _ hz (by rw [map_sub, hab, sub_self])
  have hdim := LinearMap.finrank_le_finrank_of_injective hi
  simpa using (not_le_of_gt h) (by simpa using hdim)

private def prefixExtend {m k : ℕ} : (Fin k → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
  LinearMap.pi fun i => if hi : i.val < k then LinearMap.proj ⟨i.val, hi⟩ else 0

private def restrictPrefix {m k : ℕ} (h : k ≤ m) : (Fin m → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
  LinearMap.pi fun i => LinearMap.proj (Fin.castLE h i)

private theorem block_eigenvalue_le {L R : Type} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R]
    (A : Matrix L L ℝ) (B : Matrix R R ℝ) (X : Matrix L R ℝ)
    (hC : (fromBlocks A X Xᵀ B).IsHermitian)
    (hA : ∀ u, u ⬝ᵥ (A *ᵥ u) ≤ 2 * (u ⬝ᵥ u))
    (hB : ∀ v, v ⬝ᵥ (B *ᵥ v) ≤ 3 * (v ⬝ᵥ v))
    (i : Fin (Fintype.card L)) (hi : i.val < Fintype.card (L ⊕ R)) :
    let q := (isHermitian_mul_conjTranspose_self X).eigenvalues₀ i
    hC.eigenvalues₀ ⟨i.val, hi⟩ ≤ 3 + correction q := by
  let hQ := isHermitian_mul_conjTranspose_self X
  let q := hQ.eigenvalues₀ i
  let j : Fin (Fintype.card (L ⊕ R)) := ⟨i.val, hi⟩
  let E : (Fin (i.val + 1) → ℝ) →ₗ[ℝ] (Fin (Fintype.card (L ⊕ R)) → ℝ) :=
    prefixExtend
  let left : (L ⊕ R → ℝ) →ₗ[ℝ] (L → ℝ) := LinearMap.pi fun l => LinearMap.proj (Sum.inl l)
  let R₀ := restrictPrefix (m := Fintype.card L) (k := i.val) i.isLt.le
  let T := R₀.comp ((eigCoords hQ).toLinearMap.comp
    (left.comp ((eigCoords hC).symm.toLinearMap.comp E)))
  obtain ⟨c, hc, hcT⟩ := nonzero_kernel (Nat.lt_succ_self i.val) T
  let z := (eigCoords hC).symm (E c)
  let u := z ∘ Sum.inl
  have hzC : eigCoords hC z = E c := (eigCoords hC).apply_symm_apply _
  have hz : z ≠ 0 := by
    intro h
    have hE : E c = 0 := by rw [← hzC, h, map_zero]
    apply hc
    funext k
    have hk : k.val < Fintype.card (L ⊕ R) := lt_of_lt_of_le k.isLt (Nat.succ_le_of_lt hi)
    have hh := congrFun hE ⟨k.val, hk⟩
    have hki : k.val ≤ i.val := by omega
    simpa [E, prefixExtend, hki] using hh
  have high (k : Fin (Fintype.card (L ⊕ R))) (hk : j < k) : eigCoords hC z k = 0 := by
    rw [hzC]
    have h : ¬k.val ≤ i.val := by exact not_le_of_gt hk
    simp [E, prefixExtend, h]
  have low (k : Fin (Fintype.card L)) (hk : k < i) : eigCoords hQ u k = 0 := by
    have hh := congrFun hcT ⟨k.val, hk⟩
    change eigCoords hQ u ⟨k.val, _⟩ = 0 at hh
    exact hh
  have hq0 : 0 ≤ q := by
    let e : Fin (Fintype.card L) ≃ L := Fintype.equivOfCardEq (Fintype.card_fin _)
    have hh := (posSemidef_self_mul_conjTranspose X).eigenvalues_nonneg (e i)
    simpa [q, hQ, IsHermitian.eigenvalues, e] using hh
  have hcLo : hC.eigenvalues₀ j * (z ⬝ᵥ z) ≤ z ⬝ᵥ (fromBlocks A X Xᵀ B *ᵥ z) := by
    rw [norm_coords hC, gram_coords hC, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    by_cases hk : j < k
    · simp [high k hk]
    · exact mul_le_mul_of_nonneg_right (hC.eigenvalues₀_antitone (le_of_not_gt hk)) (sq_nonneg _)
  have hqUp : u ⬝ᵥ ((X * Xᴴ) *ᵥ u) ≤ q * (u ⬝ᵥ u) := by
    rw [norm_coords hQ, gram_coords hQ, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    by_cases hk : k < i
    · rw [low k hk]
      simp
    · exact mul_le_mul_of_nonneg_right (hQ.eigenvalues₀_antitone (le_of_not_gt hk)) (sq_nonneg _)
  have hXu : (Xᵀ *ᵥ u) ⬝ᵥ (Xᵀ *ᵥ u) ≤ q * (u ⬝ᵥ u) := by
    rw [← Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, Matrix.transpose_transpose]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hqUp
  have hzpos : 0 < z ⬝ᵥ z := by
    let v : EuclideanSpace ℝ (L ⊕ R) := toLp 2 z
    have hv : v ≠ 0 := fun h => hz (congrArg WithLp.ofLp h)
    have hh := EuclideanSpace.real_norm_sq_eq v
    rw [dotProduct]
    simp_rw [← pow_two]
    exact hh ▸ sq_pos_of_pos (norm_pos_iff.mpr hv)
  exact le_of_mul_le_mul_right (hcLo.trans (block_rayleigh A B X hA hB z q hq0 hXu)) hzpos

/-- A one-wing 2+3 split gives 10-by-15 blocks. The five values used in the premise
are the five largest eigenvalues of the row Gram of the actual cross block. -/
private theorem prefix_five_le_nineteen_of_cross_gram
    (A : Matrix (Fin 2 × Fin 5) (Fin 2 × Fin 5) ℝ)
    (B : Matrix (Fin 3 × Fin 5) (Fin 3 × Fin 5) ℝ)
    (X : Matrix (Fin 2 × Fin 5) (Fin 3 × Fin 5) ℝ)
    (hC : (fromBlocks A X Xᵀ B).IsHermitian)
    (hA : ∀ u, u ⬝ᵥ (A *ᵥ u) ≤ 2 * (u ⬝ᵥ u))
    (hB : ∀ v, v ⬝ᵥ (B *ᵥ v) ≤ 3 * (v ⬝ᵥ v))
    (hX : (∑ i : Fin 5, (isHermitian_mul_conjTranspose_self X).eigenvalues₀
      (Fin.castLE (by decide) i)) ≤ 36/5) :
    (∑ i : Fin 5, hC.eigenvalues₀ (Fin.castLE (by decide) i)) ≤ 19 := by
  let q (i : Fin 5) := (isHermitian_mul_conjTranspose_self X).eigenvalues₀
      (Fin.castLE (by decide) i)
  have hq (i : Fin 5) : 0 ≤ q i := by
    let e : Fin (Fintype.card (Fin 2 × Fin 5)) ≃ Fin 2 × Fin 5 :=
      Fintype.equivOfCardEq (Fintype.card_fin _)
    have hh := (posSemidef_self_mul_conjTranspose X).eigenvalues_nonneg (e (Fin.castLE (by decide) i))
    simpa [q, IsHermitian.eigenvalues, e] using hh
  have hh := correction_sum_le_four q hq hX
  calc
    _ ≤ ∑ i : Fin 5, (3 + correction (q i)) := Finset.sum_le_sum fun i _ =>
      block_eigenvalue_le A B X hC hA hB (Fin.castLE (by decide) i) (by simpa using i.isLt.trans_le (by decide : 5 ≤ 25))
    _ = 15 + ∑ i : Fin 5, correction (q i) := by norm_num [Finset.sum_add_distrib]
    _ ≤ 19 := by linarith



private theorem square_singular_value_eq_row_gram {L R : Type}
    [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (X : Matrix L R ℝ) (i : Fin (Fintype.card L)) :
    Xᵀ.toEuclideanLin.singularValues i.val ^ 2 =
      (isHermitian_mul_conjTranspose_self X).eigenvalues₀ i := by
  let T := Xᵀ.toEuclideanLin
  have hT : LinearMap.adjoint T ∘ₗ T = (X * Xᴴ).toEuclideanLin := by
    have ha : LinearMap.adjoint T = X.toEuclideanLin := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
      simp [Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [ha, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.toLpLin_mul_same 2 X Xᵀ).symm
  rw [T.sq_singularValues_fin finrank_euclideanSpace i]
  unfold Matrix.IsHermitian.eigenvalues₀
  have transport {M N : EuclideanSpace ℝ L →ₗ[ℝ] EuclideanSpace ℝ L}
      (hM : M.IsSymmetric) (hN : N.IsSymmetric) (h : M = N) :
      hM.eigenvalues finrank_euclideanSpace i = hN.eigenvalues finrank_euclideanSpace i := by
    subst N
    rfl
  exact transport _ _ hT

/-- Singular values are taken from the transpose of the 10-by-15 coupling, so
their squares use the descending 10-by-10 row Gram without a padding argument. -/
private theorem prefix_five_le_nineteen_of_coupling_singular_values
    (A : Matrix (Fin 2 × Fin 5) (Fin 2 × Fin 5) ℝ)
    (B : Matrix (Fin 3 × Fin 5) (Fin 3 × Fin 5) ℝ)
    (X : Matrix (Fin 2 × Fin 5) (Fin 3 × Fin 5) ℝ)
    (hC : (fromBlocks A X Xᵀ B).IsHermitian)
    (hA : ∀ u, u ⬝ᵥ (A *ᵥ u) ≤ 2 * (u ⬝ᵥ u))
    (hB : ∀ v, v ⬝ᵥ (B *ᵥ v) ≤ 3 * (v ⬝ᵥ v))
    (hX : (∑ i : Fin 5, Xᵀ.toEuclideanLin.singularValues i.val ^ 2) ≤ 36/5) :
    (∑ i : Fin 5, hC.eigenvalues₀ (Fin.castLE (by decide) i)) ≤ 19 := by
  apply prefix_five_le_nineteen_of_cross_gram A B X hC hA hB
  simpa only [← square_singular_value_eq_row_gram, Fin.val_castLE] using hX



open D5.S3.Quantum.Foundation.FlatRealCompositionGram (productVector)

private theorem rectangle_row_cap {I J O : Type} [Fintype I] [Fintype J] [Fintype O]
    [DecidableEq I] (F : Matrix O (I × J) ℝ)
    (h : ∀ i (y : J → ℝ),
      (F *ᵥ productVector (Pi.single i 1) y) ⬝ᵥ (F *ᵥ productVector (Pi.single i 1) y) =
        y ⬝ᵥ y)
    (z : I × J → ℝ) :
    z ⬝ᵥ ((Fᵀ * F) *ᵥ z) ≤ Fintype.card I * (z ⬝ᵥ z) := by
  let w (i : I) : O → ℝ := F *ᵥ productVector (Pi.single i 1) (fun j => z (i,j))
  have hFw : F *ᵥ z = ∑ i, w i := by
    have hz : z = ∑ i : I, productVector (Pi.single i 1) (fun j : J => z (i,j)) := by
      funext ⟨i,j⟩
      simp only [Finset.sum_apply, productVector, Pi.single_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hb
        simp [hb.symm]
      · simp
    conv_lhs => rw [hz]
    exact (map_sum F.mulVecLin _ _)
  have henergy (x : EuclideanSpace ℝ O) : ‖x‖^2 = x.ofLp ⬝ᵥ x.ofLp := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [dotProduct, pow_two]
  let v (i : I) : EuclideanSpace ℝ O := toLp 2 (w i)
  have hnorm : ‖toLp 2 (F *ᵥ z)‖ ≤ ∑ i, ‖v i‖ := by
    rw [hFw]
    have hsum : (toLp 2 (∑ i, w i) : EuclideanSpace ℝ O) = ∑ i, v i :=
      map_sum (WithLp.linearEquiv 2 ℝ (O → ℝ)).symm _ _
    rw [hsum]
    exact norm_sum_le _ _
  have hrow (i : I) : ‖v i‖^2 = ∑ j, z (i,j)^2 := by
    rw [henergy]
    change w i ⬝ᵥ w i = _
    simpa only [dotProduct, pow_two] using h i (fun j => z (i,j))
  have hcs : (∑ i, ‖v i‖)^2 ≤ Fintype.card I * (∑ i, ‖v i‖^2) := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : I => (1 : ℝ)) (fun i => ‖v i‖)
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec]
  have hh := ((sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun i _ => norm_nonneg (v i))).mpr hnorm).trans hcs
  rw [henergy] at hh
  simp_rw [hrow] at hh
  simpa only [dotProduct, ← pow_two, Fintype.sum_prod_type] using hh

private abbrev Left := Fin 2 × Fin 5
private abbrev Right := Fin 3 × Fin 5

/-- Product coordinates in the orthogonal 2+3 split of the first wing. -/
def splitProduct (x : Fin 2 ⊕ Fin 3 → ℝ) (y : Fin 5 → ℝ) : Left ⊕ Right → ℝ :=
  Sum.elim (productVector (x ∘ Sum.inl) y) (productVector (x ∘ Sum.inr) y)

/-- A real flat norm-composition factor already written in the one-wing split
has a fifth prefix at most 19 when its coupling passes the squared budget. -/
private theorem flat_factor_prefix_five_le_nineteen {O : Type} [Fintype O]
    (F : Matrix O (Left ⊕ Right) ℝ)
    (hflat : ∀ x y, (F *ᵥ splitProduct x y) ⬝ᵥ (F *ᵥ splitProduct x y) =
      (x ⬝ᵥ x) * (y ⬝ᵥ y))
    (hbudget : let X := (Fᵀ * F).submatrix Sum.inl Sum.inr
      (∑ i : Fin 5, Xᵀ.toEuclideanLin.singularValues i.val ^ 2) ≤ 36/5) :
    (∑ i : Fin 5, (isHermitian_conjTranspose_mul_self F).eigenvalues₀
      (Fin.castLE (by decide) i)) ≤ 19 := by
  let C := Fᵀ * F
  have hC : C.IsHermitian := by
    simpa only [C, Matrix.conjTranspose_eq_transpose_of_trivial] using
      isHermitian_conjTranspose_mul_self F
  let L := F.submatrix id Sum.inl
  let R := F.submatrix id Sum.inr
  let X := C.submatrix Sum.inl Sum.inr
  have hblocks : C = fromBlocks (Lᵀ * L) X Xᵀ (Rᵀ * R) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · rfl
    · rfl
    · simpa only [C, X, Matrix.transpose_apply, Matrix.fromBlocks_apply₂₁, Matrix.submatrix_apply,
        star_trivial] using (hC.apply (Sum.inr i) (Sum.inl j)).symm
    · rfl
  have hL (i : Fin 2) (y : Fin 5 → ℝ) :
      (L *ᵥ productVector (Pi.single i 1) y) ⬝ᵥ (L *ᵥ productVector (Pi.single i 1) y) = y ⬝ᵥ y := by
    have hh := hflat (Pi.single (Sum.inl i) 1) y
    have hx : (Pi.single (Sum.inl i) 1 : Fin 2 ⊕ Fin 3 → ℝ) ⬝ᵥ Pi.single (Sum.inl i) 1 = 1 := by simp
    rw [hx, one_mul] at hh
    have hs : F *ᵥ splitProduct (Pi.single (Sum.inl i) 1) y = L *ᵥ productVector (Pi.single i 1) y := by
      ext o
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, splitProduct, productVector,
        Function.comp_def, Pi.single_apply, L]
    rwa [hs] at hh
  have hR (i : Fin 3) (y : Fin 5 → ℝ) :
      (R *ᵥ productVector (Pi.single i 1) y) ⬝ᵥ (R *ᵥ productVector (Pi.single i 1) y) = y ⬝ᵥ y := by
    have hh := hflat (Pi.single (Sum.inr i) 1) y
    have hx : (Pi.single (Sum.inr i) 1 : Fin 2 ⊕ Fin 3 → ℝ) ⬝ᵥ Pi.single (Sum.inr i) 1 = 1 := by simp
    rw [hx, one_mul] at hh
    have hs : F *ᵥ splitProduct (Pi.single (Sum.inr i) 1) y = R *ᵥ productVector (Pi.single i 1) y := by
      ext o
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, splitProduct, productVector,
        Function.comp_def, Pi.single_apply, R]
    rwa [hs] at hh
  have hA : ∀ u, u ⬝ᵥ ((Lᵀ * L) *ᵥ u) ≤ 2 * (u ⬝ᵥ u) := by
    intro u
    simpa using rectangle_row_cap L hL u
  have hB : ∀ v, v ⬝ᵥ ((Rᵀ * R) *ᵥ v) ≤ 3 * (v ⬝ᵥ v) := by
    intro v
    simpa using rectangle_row_cap R hR v
  change (∑ i : Fin 5, hC.eigenvalues₀ (Fin.castLE (by decide) i)) ≤ 19
  generalize_proofs h5
  revert hC
  rw [hblocks]
  intro hC
  exact prefix_five_le_nineteen_of_coupling_singular_values _ _ X hC hA hB hbudget



open scoped MatrixOrder in
/-- The cross-block certificate for a real PSD exact product-flat Gram in
the basis of the one-wing split. -/
theorem flat_psd_prefix_five_le_nineteen_of_coupling
    (C : Matrix ((Fin 2 × Fin 5) ⊕ (Fin 3 × Fin 5))
      ((Fin 2 × Fin 5) ⊕ (Fin 3 × Fin 5)) ℝ) (hC : C.PosSemidef)
    (hflat : ∀ x y, splitProduct x y ⬝ᵥ (C *ᵥ splitProduct x y) =
      (x ⬝ᵥ x) * (y ⬝ᵥ y))
    (hbudget : let X := C.submatrix Sum.inl Sum.inr
      (∑ i : Fin 5, Xᵀ.toEuclideanLin.singularValues i.val ^ 2) ≤ 36/5) :
    (∑ i : Fin 5, hC.isHermitian.eigenvalues₀ (Fin.castLE (by decide) i)) ≤ 19 := by
  let F := CFC.sqrt C
  have hF : F.PosSemidef := (CFC.sqrt_nonneg C).posSemidef
  have ht : Fᵀ = F := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hF.isHermitian.eq
  have hFF : F * F = C := by
    simpa only [F, pow_two] using CFC.sq_sqrt C hC.nonneg
  have hcol : Fᵀ * F = C := by rw [ht, hFF]
  have hFflat (x : Fin 2 ⊕ Fin 3 → ℝ) (y : Fin 5 → ℝ) :
      (F *ᵥ splitProduct x y) ⬝ᵥ (F *ᵥ splitProduct x y) = (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
    rw [← Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, hcol, hflat]
  have hb : (∑ i : Fin 5, ((Fᵀ * F).submatrix Sum.inl Sum.inr)ᵀ.toEuclideanLin.singularValues i.val ^ 2) ≤ 36/5 := by
    rw [hcol]
    exact hbudget
  have h := flat_factor_prefix_five_le_nineteen F hFflat hb
  have hg : (Fᴴ * F).IsHermitian := isHermitian_conjTranspose_mul_self F
  have hgram : Fᴴ * F = C := by rwa [Matrix.conjTranspose_eq_transpose_of_trivial]
  change (∑ i : Fin 5, hg.eigenvalues₀ (Fin.castLE (by decide) i)) ≤ 19 at h
  revert hg h
  rw [hgram]
  exact fun _ h => h


end D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveFifthPrefixCrossBlock
