/- GID: D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveTailSpectrum
   generality: G
   mirror-B: D5/B/S3/Quantum/Information/GramGeometry/RealFiveByFiveTailSpectrum
   mirror-E: none(waiver:kernel-checked-matrix-proof)
   anchors: []
   utility: none
   digest: Hopf–Stiefel product zeros bound the sixth and seventh covariance prefix sums of real five-by-five norm composition. -/

import D5.S3.Quantum.Foundation.FlatRealCompositionGram
import D5.S3.Topology.Antipodal.HopfStiefelLowDimensions
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.LinearAlgebra.BilinearMap

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix NormedSpace
open scoped BigOperators InnerProductSpace RealInnerProductSpace

namespace D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveTailSpectrum

open D5.S3.Quantum.Foundation.FlatRealCompositionGram (productVector normalized_gram_density_iff)
open D5.S3.Topology.Antipodal.HopfStiefelLowDimensions
  (ProductZeroObstruction product_zero_obstruction_3_5_6 product_zero_obstruction_4_5_7)

private abbrev RealCoordinates (n : ℕ) := EuclideanSpace ℝ (Fin n)

section

variable {ι κ α : Type*} [Fintype ι] [Fintype κ] [Fintype α] [DecidableEq ι]

/-- Every orthonormal input on which a real matrix has unit output norm
contributes at least one unit to the squared Frobenius norm. -/
private theorem card_le_trace_mul_transpose_of_unit_outputs
    (M : Matrix κ ι ℝ) (v : α → EuclideanSpace ℝ ι)
    (hv : Orthonormal ℝ v) (hnorm : ∀ i, ‖M.toEuclideanLin (v i)‖ = 1) :
    (Fintype.card α : ℝ) ≤ (M * Mᵀ).trace := by
  have hrow (i : α) (j : κ) :
      (M.toEuclideanLin (v i)) j = ⟪v i, WithLp.toLp 2 (M j)⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rfl
  calc
    (Fintype.card α : ℝ) = ∑ i, ‖M.toEuclideanLin (v i)‖ ^ 2 := by simp [hnorm]
    _ = ∑ j : κ, ∑ i, ‖⟪v i, WithLp.toLp 2 (M j)⟫_ℝ‖ ^ 2 := by
      simp only [EuclideanSpace.real_norm_sq_eq, hrow, Real.norm_eq_abs, sq_abs]
      exact Finset.sum_comm
    _ ≤ ∑ j : κ, ‖WithLp.toLp 2 (M j)‖ ^ 2 :=
      Finset.sum_le_sum fun j _ => hv.sum_inner_products_le _
    _ = (M * Mᵀ).trace := by
      simp only [EuclideanSpace.real_norm_sq_eq]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]

variable [DecidableEq κ]

/-- An orthogonal output projection that annihilates the images of unit-norm
orthonormal inputs forces that many units of trace into the complementary Gram. -/
private theorem card_le_tail_gram_trace
    (G : Matrix κ ι ℝ) (P : Matrix κ κ ℝ) (hPt : Pᵀ = P) (hPP : P * P = P)
    (v : α → EuclideanSpace ℝ ι) (hv : Orthonormal ℝ v)
    (hunit : ∀ i, ‖G.toEuclideanLin (v i)‖ = 1)
    (hzero : ∀ i, (P * G).toEuclideanLin (v i) = 0) :
    (Fintype.card α : ℝ) ≤ (((1 : Matrix κ κ ℝ) - P) * (G * Gᵀ)).trace := by
  let Q : Matrix κ κ ℝ := 1 - P
  have hQt : Qᵀ = Q := by simp [Q, hPt]
  have hQQ : Q * Q = Q := by
    simp only [Q, sub_mul, mul_sub, one_mul, mul_one, hPP]
    abel
  have hnorm (i : α) : ‖(Q * G).toEuclideanLin (v i)‖ = 1 := by
    have heq : (Q * G).toEuclideanLin (v i) = G.toEuclideanLin (v i) := by
      apply WithLp.ofLp_injective
      have hz : (P * G) *ᵥ (v i).ofLp = 0 := congrArg WithLp.ofLp (hzero i)
      change ((1 - P) * G) *ᵥ (v i).ofLp = G *ᵥ (v i).ofLp
      rw [← Matrix.mulVec_mulVec] at hz
      rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, hz, sub_zero]
    rw [heq, hunit]
  have h := card_le_trace_mul_transpose_of_unit_outputs (Q * G) v hv hnorm
  have htrace : ((Q * G) * (Q * G)ᵀ).trace = (Q * (G * Gᵀ)).trace := by
    rw [Matrix.transpose_mul, hQt, ← Matrix.mul_assoc, Matrix.mul_assoc Q G Gᵀ,
      Matrix.trace_mul_cycle, hQQ]
  exact h.trans_eq htrace

end

section

variable {m n κ α : Type*} [Fintype m] [Fintype n] [Fintype κ] [Fintype α]
  [DecidableEq m] [DecidableEq n] [DecidableEq κ]

private def productInput (u : EuclideanSpace ℝ m) (v : EuclideanSpace ℝ n) :
    EuclideanSpace ℝ (m × n) := WithLp.toLp 2 (productVector u.ofLp v.ofLp)

omit [DecidableEq m] [DecidableEq n] in
private theorem productInput_inner (u u' : EuclideanSpace ℝ m)
    (v v' : EuclideanSpace ℝ n) :
    ⟪productInput u v, productInput u' v'⟫_ℝ = ⟪u,u'⟫_ℝ * ⟪v,v'⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, productInput]
  simp only [dotProduct, Fintype.sum_prod_type, productVector]
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

private theorem dot_self_eq_norm_sq {s : Type*} [Fintype s] (x : EuclideanSpace ℝ s) :
    x.ofLp ⬝ᵥ x.ofLp = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [dotProduct, sq]

/-- The projection tail of a norm-composing Gram contains one unit of energy
for each killed unit product with orthonormal first factors. -/
private theorem card_le_tail_trace_of_product_zeros
    (G : Matrix κ (m × n) ℝ) (P : Matrix κ κ ℝ) (hPt : Pᵀ = P) (hPP : P * P = P)
    (hcomp : ∀ x y, (G *ᵥ productVector x y) ⬝ᵥ (G *ᵥ productVector x y) =
      (x ⬝ᵥ x) * (y ⬝ᵥ y))
    (u : α → EuclideanSpace ℝ m) (v : α → EuclideanSpace ℝ n)
    (hu : Orthonormal ℝ u) (hv : ∀ i, ‖v i‖ = 1)
    (hzero : ∀ i, (P * G) *ᵥ productVector (u i).ofLp (v i).ofLp = 0) :
    (Fintype.card α : ℝ) ≤ (((1 : Matrix κ κ ℝ) - P) * (G * Gᵀ)).trace := by
  let w (i : α) := productInput (u i) (v i)
  have hw : Orthonormal ℝ w := by
    refine ⟨?_, ?_⟩
    · intro i
      have h : ‖w i‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq]
        change ⟪productInput (u i) (v i), productInput (u i) (v i)⟫_ℝ = 1
        rw [productInput_inner,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu.norm_eq_one i, hv i]
        norm_num
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using h)
    · intro i j hij
      change ⟪productInput (u i) (v i), productInput (u j) (v j)⟫_ℝ = 0
      rw [productInput_inner, hu.inner_eq_zero hij, zero_mul]
  refine card_le_tail_gram_trace G P hPt hPP w hw ?_ ?_
  · intro i
    have h : ‖G.toEuclideanLin (w i)‖ ^ 2 = 1 := by
      rw [← dot_self_eq_norm_sq]
      change (G *ᵥ productVector (u i).ofLp (v i).ofLp) ⬝ᵥ
        (G *ᵥ productVector (u i).ofLp (v i).ofLp) = _
      rw [hcomp, dot_self_eq_norm_sq, dot_self_eq_norm_sq, hu.norm_eq_one i, hv i]
      norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using h)
  · intro i
    apply WithLp.ofLp_injective
    exact hzero i

end

/-- Iterating the product-zero obstruction inside the successive orthogonal
first-factor complements produces a family of killed unit products. -/
private theorem exists_orthonormal_product_zeros {a b k m r : ℕ}
    (hobs : ProductZeroObstruction a b k) (hlen : a + r ≤ m + 1)
    (B : RealCoordinates m →ₗ[ℝ] RealCoordinates b →ₗ[ℝ] RealCoordinates k) :
    ∃ u : Fin r → RealCoordinates m, ∃ v : Fin r → RealCoordinates b,
      Orthonormal ℝ u ∧ (∀ i, ‖v i‖ = 1) ∧ (∀ i, B (u i) (v i) = 0) := by
  induction r with
  | zero =>
    exact ⟨Fin.elim0, Fin.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩,
      fun i => i.elim0, fun i => i.elim0⟩
  | succ r ih =>
    obtain ⟨u, v, hu, hv, hzero⟩ := ih (by omega)
    let K := Submodule.span ℝ (Set.range u)
    have hrank : Module.finrank ℝ K = r := by
      simpa [K] using finrank_span_eq_card hu.linearIndependent
    have hc := Submodule.finrank_add_finrank_orthogonal K
    rw [hrank, finrank_euclideanSpace_fin] at hc
    have hsmall : Module.finrank ℝ (RealCoordinates a) ≤ Module.finrank ℝ Kᗮ := by
      rw [finrank_euclideanSpace_fin]
      omega
    obtain ⟨f, hf⟩ := finrank_le_iff_exists_linearMap.mp hsmall
    let j : RealCoordinates a →ₗ[ℝ] RealCoordinates m := Kᗮ.subtype.comp f
    have hj : Function.Injective j := Subtype.val_injective.comp hf
    obtain ⟨x, y, hx, hy, hxy⟩ := hobs (B.comp j)
    have hkill : B (j x) y = 0 := hxy
    have hnonzero : j x ≠ 0 := fun h => hx (hj (h.trans j.map_zero.symm))
    let newU := normalize (j x)
    let newV := normalize y
    have hnU : ‖newU‖ = 1 := norm_normalize hnonzero
    have hnV : ‖newV‖ = 1 := norm_normalize hy
    have hnK : newU ∈ Kᗮ := Kᗮ.smul_mem _ (f x).property
    have hnzero : B newU newV = 0 := by
      simp [newU, newV, NormedSpace.normalize, hkill]
    have horth (i : Fin r) : ⟪u i, newU⟫ = 0 :=
      (Submodule.mem_orthogonal _ _).mp hnK (u i) (Submodule.subset_span (Set.mem_range_self i))
    refine ⟨Fin.snoc u newU, Fin.snoc v newV, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using hnU
      · simpa using hu.norm_eq_one j
    · intro i j
      refine Fin.lastCases ?_ (fun i => ?_) i
      · refine Fin.lastCases ?_ (fun j => ?_) j
        · simp
        · intro _
          simpa [real_inner_comm] using horth j
      · refine Fin.lastCases ?_ (fun j => ?_) j
        · intro _
          simpa using horth i
        · intro hij
          have hij' : i ≠ j := fun h => hij (congrArg Fin.castSucc h)
          simpa using hu.inner_eq_zero hij'
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using hnV
      · simpa using hv j
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using hnzero
      · simpa using hzero j

section

private noncomputable def productBilinear {k : ℕ} (A : Matrix (Fin k) (Fin 5 × Fin 5) ℝ) :
    RealCoordinates 5 →ₗ[ℝ] RealCoordinates 5 →ₗ[ℝ] RealCoordinates k :=
  LinearMap.mk₂' ℝ ℝ (fun x y => A.toEuclideanLin (WithLp.toLp 2 (productVector x.ofLp y.ofLp)))
    (by
      intro x x' y
      rw [← map_add]
      congr 1
      apply WithLp.ofLp_injective
      funext i
      exact add_mul ..)
    (by
      intro c x y
      rw [← map_smul]
      congr 1
      apply WithLp.ofLp_injective
      funext i
      exact mul_assoc ..)
    (by
      intro x y y'
      rw [← map_add]
      congr 1
      apply WithLp.ofLp_injective
      funext i
      exact mul_add ..)
    (by
      intro c x y
      rw [← map_smul]
      congr 1
      apply WithLp.ofLp_injective
      funext i
      exact mul_left_comm ..)

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- A product-zero obstruction on a smaller first factor forces complementary
trace after keeping the leading k covariance eigenvectors. -/
private theorem covariance_prefix_le_of_product_obstruction
    (G : Matrix κ (Fin 5 × Fin 5) ℝ) (hC : (G * Gᵀ).IsHermitian)
    (hflat : ∀ x y, (G *ᵥ productVector x y) ⬝ᵥ (G *ᵥ productVector x y) =
      (x ⬝ᵥ x) * (y ⬝ᵥ y))
    {a k r : ℕ} (hk : k ≤ Fintype.card κ) (hlen : a + r ≤ 6)
    (hobs : ProductZeroObstruction a 5 k) :
    (∑ i : Fin k, hC.eigenvalues₀ (Fin.castLE hk i)) ≤ 25 - (r : ℝ) := by
  classical
  let U : Matrix.orthogonalGroup κ ℝ := hC.eigenvectorUnitary
  let A := U.valᵀ * G
  let e : Fin (Fintype.card κ) ≃ κ := Fintype.equivOfCardEq (Fintype.card_fin _)
  let j (i : Fin k) : κ := e (Fin.castLE hk i)
  let d (p : κ) : ℝ := if (e.symm p).val < k then 1 else 0
  let P := diagonal d
  have hU : U.val * U.valᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp U.property
  have hflatA (x y : Fin 5 → ℝ) :
      (A *ᵥ productVector x y) ⬝ᵥ (A *ᵥ productVector x y) = (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
    dsimp only [A]
    rw [← Matrix.mulVec_mulVec,
      ← Matrix.dotProduct_transpose_mulVec U.valᵀ (G *ᵥ productVector x y),
      Matrix.mulVec_mulVec, Matrix.transpose_transpose, hU, Matrix.one_mulVec, hflat]
  have hCov : A * Aᵀ = diagonal hC.eigenvalues := by
    have hSpectral := hC.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] at hSpectral
    dsimp only [A]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    simpa [Matrix.mul_assoc] using hSpectral
  have htotal : (A * Aᵀ).trace = 25 := by
    have h := ((normalized_gram_density_iff A).mpr hflatA).2.1
    rw [Matrix.trace_smul, smul_eq_mul] at h
    norm_num at h
    rw [Matrix.trace_mul_comm]
    linarith
  have hPt : Pᵀ = P := Matrix.diagonal_transpose d
  have hPP : P * P = P := by
    dsimp only [P]
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext p
    simp only [d]
    split <;> norm_num
  let B := productBilinear (A.submatrix j id)
  obtain ⟨u, v, hu, hv, hzero⟩ := exists_orthonormal_product_zeros (r := r) hobs hlen B
  have hzeroP (i : Fin r) : (P * A) *ᵥ productVector (u i).ofLp (v i).ofLp = 0 := by
    dsimp only [P]
    rw [← Matrix.mulVec_mulVec]
    funext p
    rw [Matrix.mulVec_diagonal]
    change d p * (A *ᵥ productVector (u i).ofLp (v i).ofLp) p = 0
    by_cases hp : (e.symm p).val < k
    · let s : Fin k := ⟨(e.symm p).val, hp⟩
      have hsp : j s = p := e.apply_symm_apply p
      have h := congrArg (fun z : RealCoordinates k => z.ofLp s) (hzero i)
      change (A *ᵥ productVector (u i).ofLp (v i).ofLp) (j s) = 0 at h
      simp [hsp] at h
      rw [h, mul_zero]
    · simp [d, hp]
  have htail := card_le_tail_trace_of_product_zeros A P hPt hPP hflatA u v hu hv hzeroP
  dsimp only [P] at htail
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, htotal, hCov,
    Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal] at htail
  have hhead :
      (∑ p, d p * hC.eigenvalues p) = ∑ i : Fin k, hC.eigenvalues₀ (Fin.castLE hk i) := by
    simp only [d, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
    refine Finset.sum_bij (fun p hp => (⟨(e.symm p).val, (Finset.mem_filter.mp hp).2⟩ : Fin k))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro p hp q hq he
      apply e.symm.injective
      exact Fin.ext (congrArg (fun i : Fin k => i.val) he)
    · intro i _
      refine ⟨j i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · simpa only [j, Equiv.symm_apply_apply, Fin.val_castLE] using i.isLt
      · simp only [j, Equiv.symm_apply_apply]
        rfl
    · intro p _
      rfl
  rw [hhead] at htail
  simp only [Fintype.card_fin] at htail
  linarith

/-- The two projective product obstructions force the sixth and seventh
covariance prefix sums to be at most 22 and 23 respectively. -/
theorem five_by_five_tail_prefix_bounds
    (G : Matrix κ (Fin 5 × Fin 5) ℝ) (hC : (G * Gᵀ).IsHermitian)
    (hflat : ∀ x y, (G *ᵥ productVector x y) ⬝ᵥ (G *ᵥ productVector x y) =
      (x ⬝ᵥ x) * (y ⬝ᵥ y))
    (hk : 7 ≤ Fintype.card κ) :
    (∑ i : Fin 6, hC.eigenvalues₀ (Fin.castLE (show 6 ≤ Fintype.card κ by omega) i)) ≤ 22 ∧
    (∑ i : Fin 7, hC.eigenvalues₀ (Fin.castLE hk i)) ≤ 23 := by
  constructor
  · have h := covariance_prefix_le_of_product_obstruction G hC hflat
      (r := 3) (show 6 ≤ Fintype.card κ by omega) (by decide) product_zero_obstruction_3_5_6
    norm_num at h
    exact h
  · have h := covariance_prefix_le_of_product_obstruction G hC hflat
      (r := 2) hk (by decide) product_zero_obstruction_4_5_7
    norm_num at h
    exact h

end

end D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveTailSpectrum
