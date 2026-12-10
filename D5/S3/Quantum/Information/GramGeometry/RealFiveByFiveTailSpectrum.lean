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
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Tactic.Linarith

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

set_option autoImplicit false

open Matrix NormedSpace
open scoped BigOperators InnerProductSpace RealInnerProductSpace

namespace P6PrefixRoute

private abbrev Coord (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Four antipodal representatives suffice because negating a sum preserves its norm. -/
private theorem exists_large_signed_sum {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (d : Fin 3 → E) (hd : ∀ i, 1 ≤ ‖d i‖) :
    ∃ a b : ℝ, a ^ 2 = 1 ∧ b ^ 2 = 1 ∧
      3 ≤ ‖d 0 + a • d 1 + b • d 2‖ ^ 2 := by
  have hpair (x y : E) : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    rw [norm_add_sq_real, norm_sub_sq_real]
    ring
  have hn (i : Fin 3) : 1 ≤ ‖d i‖ ^ 2 := by nlinarith [sq_nonneg (‖d i‖ - 1), hd i]
  by_cases h₁ : 3 ≤ ‖d 0 + d 1 + d 2‖ ^ 2
  · exact ⟨1, 1, by norm_num, by norm_num, by simpa using h₁⟩
  by_cases h₂ : 3 ≤ ‖d 0 + d 1 - d 2‖ ^ 2
  · exact ⟨1, -1, by norm_num, by norm_num, by simpa [sub_eq_add_neg] using h₂⟩
  by_cases h₃ : 3 ≤ ‖d 0 - d 1 + d 2‖ ^ 2
  · exact ⟨-1, 1, by norm_num, by norm_num, by simpa [sub_eq_add_neg] using h₃⟩
  refine ⟨-1, -1, by norm_num, by norm_num, ?_⟩
  simp only [neg_smul, one_smul, ← sub_eq_add_neg]
  linarith only [hpair (d 0 + d 1) (d 2), hpair (d 0 - d 1) (d 2),
    hpair (d 0) (d 1), hn 0, hn 1, hn 2, lt_of_not_ge h₁, lt_of_not_ge h₂, lt_of_not_ge h₃]

/-- Riesz representatives of the dual basis prescribe the three signed inner products. -/
private theorem exists_normalized_sign {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (v : Fin 3 → E)
    (hv : ∀ i, ‖v i‖ = 1) (hli : LinearIndependent ℝ v) :
    ∃ w ∈ Submodule.span ℝ (Set.range v),
      ‖w‖ = 1 ∧ ∀ i, ⟪w, v i⟫_ℝ ^ 2 ≤ 1 / 3 := by
  let V := Submodule.span ℝ (Set.range v)
  let b := Module.Basis.span hli
  let d (i : Fin 3) : V := (InnerProductSpace.toDual ℝ V).symm
    (LinearMap.toContinuousLinearMap (b.coord i))
  have hd (i j : Fin 3) : ⟪d i, b j⟫_ℝ = if i = j then 1 else 0 := by
    rw [InnerProductSpace.toDual_symm_apply]
    simp [Finsupp.single_apply, eq_comm]
  have hcoe (i : Fin 3) : (b i : E) = v i := congrArg Subtype.val (Module.Basis.span_apply hli i)
  have hb (i : Fin 3) : ‖b i‖ = 1 := by
    change ‖(b i : E)‖ = 1
    rw [hcoe, hv]
  have hdNorm (i : Fin 3) : 1 ≤ ‖d i‖ := by
    simpa [hd, hb] using abs_real_inner_le_norm (d i) (b i)
  obtain ⟨a, c, ha, hc, hs⟩ := exists_large_signed_sum d hdNorm
  let s : V := d 0 + a • d 1 + c • d 2
  have hs' : 3 ≤ ‖s‖ ^ 2 := hs
  have hs₀ : s ≠ 0 := by
    intro h
    norm_num [h] at hs'
  refine ⟨(normalize s : V), (normalize s).property, by exact (norm_normalize hs₀ : ‖normalize s‖ = 1), ?_⟩
  intro i
  rw [← hcoe i, ← Submodule.coe_inner V]
  rw [NormedSpace.normalize, real_inner_smul_left, mul_pow, inv_pow]
  have hsign : ⟪s, b i⟫_ℝ ^ 2 = 1 := by
    fin_cases i <;>
      norm_num only [s, inner_add_left, real_inner_smul_left, hd, Fin.reduceFinMk,
        Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_zero, mul_one, zero_add, add_zero, ha, hc, one_pow]
  rw [hsign, mul_one, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) hs'

/-- Find a three-plane in which unit vectors have small overlap with all three inputs. -/
private theorem right_subspace (v : Fin 3 → Coord 5) (hv : ∀ i, ‖v i‖ = 1) :
    ∃ T : Submodule ℝ (Coord 5), 3 ≤ Module.finrank ℝ T ∧
      ∀ y ∈ T, ‖y‖ = 1 → ∀ i, ⟪y, v i⟫_ℝ ^ 2 ≤ 1 / 3 := by
  classical
  let V := Submodule.span ℝ (Set.range v)
  have hmem (i : Fin 3) : v i ∈ V := Submodule.subset_span (Set.mem_range_self i)
  have hdim := Submodule.finrank_add_finrank_orthogonal V
  rw [finrank_euclideanSpace_fin] at hdim
  by_cases hsmall : Module.finrank ℝ V ≤ 2
  · refine ⟨Vᗮ, by omega, fun y hy _ i => ?_⟩
    rw [real_inner_comm, (Submodule.mem_orthogonal _ _).mp hy _ (hmem i)]
    norm_num
  have hli : LinearIndependent ℝ v := by
    apply (linearIndependent_iff_card_eq_finrank_span).mpr
    have hcap : Module.finrank ℝ V ≤ 3 := by
      change (Set.range v).finrank ℝ ≤ 3
      simpa using finrank_range_le_card (R := ℝ) v
    change 3 = Module.finrank ℝ V
    omega
  obtain ⟨w, hwV, hw, hinner⟩ := exists_normalized_sign v hv hli
  let W := ℝ ∙ w
  have hw₀ : w ≠ 0 := by
    intro h
    simp [h] at hw
  have hW : W ≤ V := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hwV)
  have h₁ : Module.finrank ℝ W = 1 := finrank_span_singleton hw₀
  have h₂ : Module.finrank ℝ V = 3 := by simpa [V] using finrank_span_eq_card hli
  let S := Wᗮ ⊓ V
  have hS : Module.finrank ℝ S = 2 := by
    have h := Submodule.finrank_add_inf_finrank_orthogonal hW
    change _ + Module.finrank ℝ S = _ at h
    omega
  have hT : 3 ≤ Module.finrank ℝ Sᗮ := by
    have h := Submodule.finrank_add_finrank_orthogonal S
    rw [finrank_euclideanSpace_fin] at h
    omega
  refine ⟨Sᗮ, hT, ?_⟩
  intro y hy hyn i
  let r := y - ⟪w, y⟫_ℝ • w
  have hr : r ∈ Wᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [r, inner_sub_right, inner_smul_right, hw]
  have hww : w ∈ Sᗮ := by
    apply (Submodule.mem_orthogonal _ _).mpr
    intro x hx
    rw [real_inner_comm]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp hx.1
  have hrS : r ∈ Sᗮ := Sᗮ.sub_mem hy (Sᗮ.smul_mem _ hww)
  have hjoin : Wᗮ ⊓ Sᗮ = Vᗮ := by
    have hsup : W ⊔ S = V := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hW
    rw [Submodule.inf_orthogonal, hsup]
  have hrv : r ∈ Vᗮ := by rw [← hjoin]; exact ⟨hr, hrS⟩
  have hg : ⟪r, v i⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).mp hrv _ (hmem i)
  have he : ⟪y, v i⟫_ℝ = ⟪w, y⟫_ℝ * ⟪w, v i⟫_ℝ := by
    simpa [r, inner_sub_left, real_inner_smul_left, sub_eq_zero] using hg
  rw [he, mul_pow]
  have hc : ⟪w, y⟫_ℝ ^ 2 ≤ 1 := by
    have h : |⟪w, y⟫_ℝ| ≤ |(1 : ℝ)| := by
      simpa [hw, hyn] using abs_real_inner_le_norm w y
    simpa using sq_le_sq.mpr h
  exact (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans (by simpa using hinner i)

#print axioms right_subspace


private theorem row_energy_ge {ι κ α : Type*} [Fintype ι] [Fintype κ] [Fintype α]
    [DecidableEq ι] (M : Matrix κ ι ℝ) (e : α → EuclideanSpace ℝ ι)
    (he : Orthonormal ℝ e) :
    (∑ i, ‖M.toEuclideanLin (e i)‖ ^ 2) ≤ (M * Mᵀ).trace := by
  have hrow (i : α) (j : κ) :
      (M.toEuclideanLin (e i)) j = ⟪e i, WithLp.toLp 2 (M j)⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rfl
  simp only [EuclideanSpace.real_norm_sq_eq, hrow]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ j : κ, ‖WithLp.toLp 2 (M j)‖ ^ 2 := by
      refine Finset.sum_le_sum fun j _ => ?_
      simpa only [Real.norm_eq_abs, sq_abs] using he.sum_inner_products_le
        (s := Finset.univ) (WithLp.toLp 2 (M j))
    _ = _ := by
      rw [Matrix.trace]
      apply Finset.sum_congr rfl
      intro j _
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [Matrix.diag_apply, Matrix.mul_apply,
        Matrix.transpose_apply, sq]

open scoped Matrix.Norms.L2Operator in
/-- The residual direction can use only the trace left after the three unit outputs. -/
private theorem trace_compression {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (M : Matrix κ ι ℝ) (e : Fin 3 → EuclideanSpace ℝ ι)
    (he : Orthonormal ℝ e) (heM : ∀ i, ‖M.toEuclideanLin (e i)‖ = 1)
    (z : EuclideanSpace ℝ ι) (hz : ‖z‖ = 1) (hzM : ‖M.toEuclideanLin z‖ = 1)
    (ε : ℝ) (htr : (M * Mᵀ).trace ≤ 3 + ε)
    (hop : ‖M‖ ^ 2 ≤ 1 + ε) :
    let q := ∑ i, ⟪e i, z⟫_ℝ ^ 2
    1 ≤ Real.sqrt ((1 + ε) * q) + Real.sqrt (ε * (1 - q)) := by
  let a (i : Fin 3) := ⟪e i, z⟫_ℝ
  let q := ∑ i, a i ^ 2
  change 1 ≤ Real.sqrt ((1 + ε) * q) + Real.sqrt (ε * (1 - q))
  let p := ∑ i, a i • e i
  let f := z - p
  have hep (i : Fin 3) : ⟪e i, p⟫_ℝ = a i := he.inner_right_fintype a i
  have hef (i : Fin 3) : ⟪e i, f⟫_ℝ = 0 := by
    rw [show f = z - p by rfl, inner_sub_right, hep, sub_self]
  have hp : ‖p‖ ^ 2 = q := by
    rw [← real_inner_self_eq_norm_sq]
    simpa only [p, q, starRingEnd_apply, star_trivial, pow_two] using he.inner_sum a a Finset.univ
  have hpf : ⟪p, f⟫_ℝ = 0 := by
    simp only [p, sum_inner, real_inner_smul_left, hef, mul_zero, Finset.sum_const_zero]
  have hzpf : p + f = z := by simp [f]
  have hf : ‖f‖ ^ 2 = 1 - q := by
    have h := norm_add_sq_real p f
    rw [hzpf, hz, hp, hpf] at h
    linarith
  have hpM : ‖M.toEuclideanLin p‖ ≤ Real.sqrt ((1 + ε) * q) := by
    apply Real.le_sqrt_of_sq_le
    have h : ‖M.toEuclideanLin p‖ ≤ ‖M‖ * ‖p‖ := M.l2_opNorm_mulVec p
    calc
      _ ≤ (‖M‖ * ‖p‖) ^ 2 := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr h
      _ = ‖M‖ ^ 2 * q := by rw [mul_pow, hp]
      _ ≤ _ := mul_le_mul_of_nonneg_right hop (hp ▸ sq_nonneg _)
  have hfM : ‖M.toEuclideanLin f‖ ≤ Real.sqrt (ε * (1 - q)) := by
    by_cases hf₀ : f = 0
    · simp [hf₀]
    let g := NormedSpace.normalize f
    have hg : ‖g‖ = 1 := norm_normalize hf₀
    have heg (i : Fin 3) : ⟪e i, g⟫_ℝ = 0 := by
      simp [g, NormedSpace.normalize, inner_smul_right, hef]
    let b : Fin 3 ⊕ Unit → EuclideanSpace ℝ ι := Sum.elim e (fun _ => g)
    have hb : Orthonormal ℝ b := by
      refine ⟨fun i => ?_, fun i j hij => ?_⟩
      · cases i with
        | inl i => exact he.norm_eq_one i
        | inr _ => exact hg
      · cases i with
        | inl i =>
          cases j with
          | inl j => exact he.inner_eq_zero (fun h => hij (congrArg Sum.inl h))
          | inr _ => exact heg i
        | inr i =>
          cases j with
          | inl j => rw [real_inner_comm]; exact heg j
          | inr j => exact (hij (congrArg Sum.inr (Subsingleton.elim i j))).elim
    have hB := (row_energy_ge M b hb).trans htr
    rw [Fintype.sum_sum_type] at hB
    simp [b, heM] at hB
    have hG : ‖M.toEuclideanLin g‖ ^ 2 ≤ ε := by linarith only [hB]
    have hfg : ‖f‖ • g = f := by
      rw [show g = ‖f‖⁻¹ • f by rfl, smul_smul,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr hf₀), one_smul]
    apply Real.le_sqrt_of_sq_le
    calc
      ‖M.toEuclideanLin f‖ ^ 2 = ‖f‖ ^ 2 * ‖M.toEuclideanLin g‖ ^ 2 := by
        nth_rw 1 [← hfg]
        rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), mul_pow]
      _ ≤ ‖f‖ ^ 2 * ε := mul_le_mul_of_nonneg_left hG (sq_nonneg _)
      _ = _ := by rw [hf, mul_comm]
  calc
    1 = ‖M.toEuclideanLin z‖ := hzM.symm
    _ = ‖M.toEuclideanLin p + M.toEuclideanLin f‖ := by nth_rw 1 [← hzpf]; rw [map_add]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add hpM hfM)

#print axioms trace_compression

end P6PrefixRoute

namespace D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveTailSpectrum

open D5.S3.Quantum.Foundation.FlatRealCompositionGram (productVector normalized_gram_density_iff)
open D5.S3.Topology.Antipodal.HopfStiefelLowDimensions (product_zero_obstruction_3_5_6)
open scoped Matrix.Norms.L2Operator

/-- Apply the same obstruction with the factors exchanged and the first input restricted. -/
private theorem fourth_product_zero (B : RealCoordinates 5 →ₗ[ℝ] RealCoordinates 5 →ₗ[ℝ]
    RealCoordinates 6) (u v : Fin 3 → RealCoordinates 5) (hu : Orthonormal ℝ u)
    (hv : ∀ i, ‖v i‖ = 1) :
    ∃ x y, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ B x y = 0 ∧
      (∑ i, ⟪productInput (u i) (v i), productInput x y⟫_ℝ ^ 2) ≤ 1 / 3 := by
  obtain ⟨T, hT, hTb⟩ := P6PrefixRoute.right_subspace v hv
  obtain ⟨f, hf⟩ := finrank_le_iff_exists_linearMap.mp
    (show Module.finrank ℝ (RealCoordinates 3) ≤ Module.finrank ℝ T by
      rw [finrank_euclideanSpace_fin]; exact hT)
  let j : RealCoordinates 3 →ₗ[ℝ] RealCoordinates 5 := T.subtype.comp f
  have hj : Function.Injective j := Subtype.val_injective.comp hf
  obtain ⟨y, x, hy, hx, hzero⟩ := product_zero_obstruction_3_5_6 (B.flip.comp j)
  have hkill : B x (j y) = 0 := hzero
  have hny : j y ≠ 0 := fun h => hy (hj (h.trans j.map_zero.symm))
  let a := NormedSpace.normalize x
  let b := NormedSpace.normalize (j y)
  have ha : ‖a‖ = 1 := norm_normalize hx
  have hb : ‖b‖ = 1 := norm_normalize hny
  have hbT : b ∈ T := T.smul_mem _ (f y).property
  refine ⟨a, b, ha, hb, by simp [a, b, NormedSpace.normalize, hkill], ?_⟩
  calc
    _ = ∑ i, ⟪u i, a⟫_ℝ ^ 2 * ⟪v i, b⟫_ℝ ^ 2 := by
      simp only [productInput_inner, mul_pow]
    _ ≤ ∑ i, ⟪u i, a⟫_ℝ ^ 2 * (1 / 3) := by
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      simpa only [real_inner_comm b (v i)] using hTb b hbT hb i
    _ ≤ 1 / 3 := by
      rw [← Finset.sum_mul]
      have h : (∑ i, ⟪u i, a⟫_ℝ ^ 2) ≤ 1 := by
        simpa only [Real.norm_eq_abs, sq_abs, ha, one_pow] using
          hu.sum_inner_products_le (s := Finset.univ) a
      nlinarith only [h]

private theorem product_input_unit (x y : RealCoordinates 5)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : ‖productInput x y‖ = 1 := by
  have h : ‖productInput x y‖ ^ 2 = (1 : ℝ) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, productInput_inner, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, hx, hy]
    norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp h

private theorem norm_sq_le_of_diagonal_covariance {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (M : Matrix κ ι ℝ) (d : κ → ℝ) (t : ℝ)
    (hM : M * Mᵀ = diagonal d) (ht : 0 ≤ t) (hd : ∀ i, |d i| ≤ t) :
    ‖M‖ ^ 2 ≤ t := by
  have hsq := Matrix.l2_opNorm_conjTranspose_mul_self Mᴴ
  rw [Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, hM, Matrix.l2_opNorm_diagonal] at hsq
  rw [pow_two, ← hsq]
  exact (pi_norm_le_iff_of_nonneg ht).mpr (by simpa only [Real.norm_eq_abs] using hd)


private theorem compressed_covariance_estimate {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix κ (Fin 5 × Fin 5) ℝ)
    (hflat : ∀ x y, (A *ᵥ productVector x y) ⬝ᵥ (A *ᵥ productVector x y) =
      (x ⬝ᵥ x) * (y ⬝ᵥ y))
    (e : Fin (Fintype.card κ) ≃ κ) (hk : 7 ≤ Fintype.card κ)
    (d : κ → ℝ) (hCov : A * Aᵀ = diagonal d)
    (ε : ℝ) (hε : 0 ≤ ε)
    (htr : (∑ i : κ, if (e.symm i).val < 6 then 0 else d i) ≤ 3 + ε)
    (hd : ∀ i, 6 ≤ (e.symm i).val → |d i| ≤ 1 + ε) :
    ∃ q : ℝ, 0 ≤ q ∧ q ≤ 1 / 3 ∧
      1 ≤ Real.sqrt ((1 + ε) * q) + Real.sqrt (ε * (1 - q)) := by
  let j (i : Fin 6) : κ := e (Fin.castLE (by omega) i)
  let B := productBilinear (A.submatrix j id)
  let mask (i : κ) : ℝ := if (e.symm i).val < 6 then 0 else 1
  let M := diagonal mask * A
  have hdiag : M * Mᵀ = diagonal (fun i => if (e.symm i).val < 6 then 0 else d i) := by
    dsimp only [M]
    rw [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc _ A,
      ← Matrix.mul_assoc A Aᵀ, hCov, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases h : (e.symm i).val < 6 <;> simp [mask, h]
  have htrace : (M * Mᵀ).trace ≤ 3 + ε := by
    rwa [hdiag, Matrix.trace_diagonal]
  have hop : ‖M‖ ^ 2 ≤ 1 + ε := by
    apply norm_sq_le_of_diagonal_covariance M _ _ hdiag (by linarith)
    intro i
    split
    · simp; linarith
    · exact hd i (by omega)
  have hunit (x y : RealCoordinates 5) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
      (hB : B x y = 0) : ‖M.toEuclideanLin (productInput x y)‖ = 1 := by
    have hM : M.toEuclideanLin (productInput x y) = A.toEuclideanLin (productInput x y) := by
      apply WithLp.ofLp_injective
      change (diagonal mask * A) *ᵥ productVector x.ofLp y.ofLp
        = A *ᵥ productVector x.ofLp y.ofLp
      rw [← Matrix.mulVec_mulVec]
      funext i
      rw [Matrix.mulVec_diagonal]
      change mask i * (A *ᵥ productVector x.ofLp y.ofLp) i =
        (A *ᵥ productVector x.ofLp y.ofLp) i
      by_cases hi : (e.symm i).val < 6
      · let k : Fin 6 := ⟨(e.symm i).val, hi⟩
        have hj : j k = i := e.apply_symm_apply i
        have hz := congrArg (fun w : RealCoordinates 6 => w.ofLp k) hB
        change (A *ᵥ productVector x.ofLp y.ofLp) (j k) = 0 at hz
        rw [hj] at hz
        rw [hz, mul_zero]
      · simp [mask, hi]
    rw [hM]
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [← dot_self_eq_norm_sq]
    change (A *ᵥ productVector x.ofLp y.ofLp) ⬝ᵥ
      (A *ᵥ productVector x.ofLp y.ofLp) = (1 : ℝ) ^ 2
    rw [hflat, dot_self_eq_norm_sq, dot_self_eq_norm_sq, hx, hy]
    norm_num
  obtain ⟨u, v, hu, hv, hB⟩ := exists_orthonormal_product_zeros (r := 3)
    product_zero_obstruction_3_5_6 (by decide) B
  obtain ⟨x, y, hx, hy, hBxy, hq⟩ := fourth_product_zero B u v hu hv
  let w (i : Fin 3) := productInput (u i) (v i)
  let z := productInput x y
  have hw : Orthonormal ℝ w := by
    refine ⟨fun i => product_input_unit _ _ (hu.norm_eq_one i) (hv i), ?_⟩
    intro i j hij
    change ⟪productInput (u i) (v i), productInput (u j) (v j)⟫_ℝ = 0
    rw [productInput_inner, hu.inner_eq_zero hij, zero_mul]
  exact ⟨_, Finset.sum_nonneg (fun _ _ => sq_nonneg _), hq,
    P6PrefixRoute.trace_compression M w hw
      (fun i => hunit _ _ (hu.norm_eq_one i) (hv i) (hB i)) z
      (product_input_unit x y hx hy) (hunit x y hx hy hBxy) ε htrace hop⟩

/-- The two existing prefix caps bound the Frobenius and operator norms of the tail. -/
private theorem five_by_five_prefix_six_compression {κ : Type*} [Fintype κ] [DecidableEq κ]
    (G : Matrix κ (Fin 5 × Fin 5) ℝ) (hC : (G * Gᵀ).IsHermitian)
    (hflat : ∀ x y, (G *ᵥ productVector x y) ⬝ᵥ (G *ᵥ productVector x y) =
      (x ⬝ᵥ x) * (y ⬝ᵥ y)) (hk : 7 ≤ Fintype.card κ) :
    let p₆ := ∑ i : Fin 6, hC.eigenvalues₀ (Fin.castLE (by omega) i)
    let ε := 22 - p₆
    0 ≤ ε ∧ ∃ q : ℝ, 0 ≤ q ∧ q ≤ 1 / 3 ∧
      1 ≤ Real.sqrt ((1 + ε) * q) + Real.sqrt (ε * (1 - q)) := by
  classical
  dsimp only
  let e : Fin (Fintype.card κ) ≃ κ := Fintype.equivOfCardEq (Fintype.card_fin _)
  let p₆ := ∑ i : Fin 6, hC.eigenvalues₀ (Fin.castLE (by omega) i)
  let ε := 22 - p₆
  change 0 ≤ ε ∧ _
  obtain ⟨h6, h7⟩ := five_by_five_tail_prefix_bounds G hC hflat hk
  have hε : 0 ≤ ε := sub_nonneg.mpr h6
  refine ⟨hε, ?_⟩
  let U : Matrix.orthogonalGroup κ ℝ := hC.eigenvectorUnitary
  let A := U.valᵀ * G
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
  have hfrom7 : hC.eigenvalues₀ (Fin.castLE hk (Fin.last 6)) ≤ 1 + ε := by
    rw [Fin.sum_univ_castSucc] at h7
    change p₆ + hC.eigenvalues₀ (Fin.castLE hk (Fin.last 6)) ≤ _ at h7
    dsimp only [ε]
    linarith only [h7]
  have hPSD : (G * Gᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose G
  apply compressed_covariance_estimate A hflatA e hk _ hCov ε hε
  · let s := Finset.univ.filter (fun i : κ => (e.symm i).val < 6)
    have hhead : (∑ i ∈ s, hC.eigenvalues i) = p₆ := by
      refine Finset.sum_bij (fun i hi => (⟨(e.symm i).val, (Finset.mem_filter.mp hi).2⟩ : Fin 6))
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro i hi j hj hij
        apply e.symm.injective
        exact Fin.ext (congrArg (fun k : Fin 6 => k.val) hij)
      · intro j _
        refine ⟨e (Fin.castLE (by omega) j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · simpa only [Equiv.symm_apply_apply, Fin.val_castLE] using j.isLt
        · simp
      · intro i _
        rfl
    rw [hCov, Matrix.trace_diagonal] at htotal
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : κ => (e.symm i).val < 6) hC.eigenvalues
    change (∑ i ∈ s, hC.eigenvalues i) + _ = _ at hsplit
    rw [hhead, htotal] at hsplit
    dsimp only [ε]
    linarith only [hsplit]
  · intro i hi
    rw [abs_of_nonneg (hPSD.eigenvalues_nonneg i)]
    change hC.eigenvalues₀ (e.symm i) ≤ _
    exact (hC.eigenvalues₀_antitone (show Fin.castLE hk (Fin.last 6) ≤ e.symm i from hi)).trans hfrom7



/-- Compare the squared inequality at q and at its upper endpoint. -/
private theorem deficit_le_of_compression (ε q : ℝ) (hε : 0 ≤ ε) (hq : 0 ≤ q)
    (hq₁ : q ≤ 1 / 3)
    (h : 1 ≤ Real.sqrt ((1 + ε) * q) + Real.sqrt (ε * (1 - q))) :
    10 - 4 * Real.sqrt 6 ≤ ε := by
  by_cases hs : ε ≤ 1 / 3
  · let u := Real.sqrt ((1 + ε) * q)
    let v := Real.sqrt (ε * (1 - q))
    have hu : 0 ≤ u := Real.sqrt_nonneg _
    have hv : 0 ≤ v := Real.sqrt_nonneg _
    have hu₂ : u ^ 2 = (1 + ε) * q := Real.sq_sqrt (mul_nonneg (by linarith) hq)
    have hv₂ : v ^ 2 = ε * (1 - q) := Real.sq_sqrt (mul_nonneg hε (by linarith))
    have hu₁ : u ≤ 1 := by
      apply (sq_le_sq₀ hu zero_le_one).mp
      rw [hu₂]
      calc
        _ ≤ (1 + ε) * (1 / 3) := mul_le_mul_of_nonneg_left hq₁ (by linarith)
        _ ≤ _ := by linarith
    change 1 ≤ u + v at h
    have hdiff := (sq_le_sq₀ (sub_nonneg.mpr hu₁) hv).mpr (show 1 - u ≤ v by linarith)
    have hsq : 1 - ε + (1 + 2 * ε) * q ≤ 2 * u := by
      nlinarith only [hdiff, hu₂, hv₂]
    have hnon : 0 ≤ 1 - ε + (1 + 2 * ε) * q :=
      add_nonneg (by linarith) (mul_nonneg (by linarith) hq)
    have hpoly : (1 - ε + (1 + 2 * ε) * q) ^ 2 - 4 * (1 + ε) * q ≤ 0 := by
      have h' := (sq_le_sq₀ hnon (mul_nonneg (by norm_num) hu)).mpr hsq
      nlinarith only [h', hu₂]
    have hfactor :
        (1 + 2 * ε) * (2 * (1 - ε) + (1 + 2 * ε) * (q + 1 / 3)) -
          4 * (1 + ε) ≤ 0 := by
      have hcoef : 0 ≤ 1 + 2 * ε := by linarith
      have hmono := mul_nonneg (sq_nonneg (1 + 2 * ε)) (sub_nonneg.mpr hq₁)
      nlinarith only [hmono, hs, sq_nonneg ε]
    have hcompare := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hq₁) hfactor
    have hδ : (10 - ε) ^ 2 ≤ (4 * Real.sqrt 6) ^ 2 := by
      nlinarith only [hcompare, hpoly, Real.sq_sqrt (by norm_num : 0 ≤ (6 : ℝ))]
    have hroot := (sq_le_sq₀ (show 0 ≤ 10 - ε by linarith)
      (mul_nonneg (by norm_num) (Real.sqrt_nonneg 6))).mp hδ
    linarith only [hroot]
  · have hroot : (29 / 12 : ℝ) ≤ Real.sqrt 6 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith only [hroot, lt_of_not_ge hs]

private theorem five_by_five_tail_prefix_six_improved {κ : Type*} [Fintype κ] [DecidableEq κ]
    (G : Matrix κ (Fin 5 × Fin 5) ℝ) (hC : (G * Gᵀ).IsHermitian)
    (hflat : ∀ x y, (G *ᵥ productVector x y) ⬝ᵥ (G *ᵥ productVector x y) =
      (x ⬝ᵥ x) * (y ⬝ᵥ y)) (hk : 7 ≤ Fintype.card κ) :
    (∑ i : Fin 6, hC.eigenvalues₀ (Fin.castLE (by omega) i)) ≤ 12 + 4 * Real.sqrt 6 := by
  obtain ⟨hε, q, hq, hq₁, h⟩ := five_by_five_prefix_six_compression G hC hflat hk
  have hδ := deficit_le_of_compression _ q hε hq hq₁ h
  linarith only [hδ]

open scoped MatrixOrder in
/-- The improved sixth descending eigenvalue prefix for the raw real Gram. -/
theorem raw_flat_five_by_five_prefix_six_improved
    (C : Matrix (Fin 5 × Fin 5) (Fin 5 × Fin 5) ℝ) (hC : C.PosSemidef)
    (hflat : ∀ x y, productVector x y ⬝ᵥ (C *ᵥ productVector x y) =
      (x ⬝ᵥ x) * (y ⬝ᵥ y)) :
    (∑ i : Fin 6, hC.isHermitian.eigenvalues₀ (Fin.castLE (by decide) i)) ≤
      12 + 4 * Real.sqrt 6 ∧
      12 + 4 * Real.sqrt 6 < 22 := by
  let G := CFC.sqrt C
  have hG : G.PosSemidef := (CFC.sqrt_nonneg C).posSemidef
  have ht : Gᵀ = G := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hG.isHermitian.eq
  have hs : G * G = C := by simpa only [G, pow_two] using CFC.sq_sqrt C hC.nonneg
  have hrow : G * Gᵀ = C := by rw [ht, hs]
  have hcol : Gᵀ * G = C := by rw [ht, hs]
  have hGflat (x y : Fin 5 → ℝ) :
      (G *ᵥ productVector x y) ⬝ᵥ (G *ᵥ productVector x y) = (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
    rw [← Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, hcol, hflat]
  constructor
  · have hHerm : (G * Gᵀ).IsHermitian := hrow.symm ▸ hC.isHermitian
    have h := five_by_five_tail_prefix_six_improved G hHerm hGflat (by decide)
    revert h
    generalize (G * Gᵀ) = A at hHerm hrow
    subst A
    exact id
  · have hroot : Real.sqrt 6 < (5 / 2 : ℝ) := (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
    linarith only [hroot]


end D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveTailSpectrum

set_option autoImplicit false

namespace P7PrefixRoute

private theorem contradiction_of_energy_bounds (q a b : ℝ)
    (hThree : a ^ 2 ≤ 3 / 4) (hOp : a ^ 2 ≤ (4 / 3) * q)
    (hResidual : b ^ 2 ≤ (1 - q) / 25) (hUnit : 1 ≤ a + b) : False := by
  have hWeighted :
      (15 / 13 : ℝ) * a ^ 2 + (15 / 2 : ℝ) * b ^ 2 ≤ 2073 / 2080 := by
    by_cases hq : q ≤ 9 / 16
    · linarith only [hOp, hResidual, hq]
    · have hq' : 9 / 16 ≤ q := le_of_lt (lt_of_not_ge hq)
      linarith only [hThree, hResidual, hq']
  have hUnitSq : 1 ≤ (a + b) ^ 2 :=
    by simpa using (sq_le_sq₀ zero_le_one (zero_le_one.trans hUnit)).mpr hUnit
  nlinarith only [hWeighted, hUnitSq, sq_nonneg (2 * a - 13 * b)]

private theorem high_overlap_energy_bound (a c t : ℝ)
    (ha : a ^ 2 ≤ 1) (hc : c ^ 2 ≤ 1 - t ^ 2) (ht : 1 / 2 ≤ t) :
    (a * c) ^ 2 ≤ 3 / 4 := by
  have htSq : (1 / 2 : ℝ) ^ 2 ≤ t ^ 2 :=
    (sq_le_sq₀ (by norm_num) ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans ht)).mpr ht
  have hmul := mul_le_mul_of_nonneg_right ha (sq_nonneg c)
  rw [mul_pow]
  nlinarith only [hmul, hc, htSq]

private theorem low_overlap_energy_bound
    (a c₁ c₂ t k X Y : ℝ) (ha : a ^ 2 ≤ 1 / 2)
    (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) (hk0 : 0 ≤ k) (hk : k ≤ 1 / 3)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hBessel : X + Y ≤ 1)
    (hPlus : (c₁ + c₂) ^ 2 = 2 * (1 + t) * X)
    (hMinus : (c₁ - c₂) ^ 2 = 2 * (1 - t) * Y) :
    a ^ 2 * (c₁ ^ 2 + c₂ ^ 2 - 2 * k * c₁ * c₂) ≤ 3 / 4 := by
  have hPlusWeight : (1 - k) * (1 + t) ≤ 3 / 2 := by
    nlinarith only [ht, hk0, mul_nonneg hk0 ht0]
  have hMinusWeight : (1 + k) * (1 - t) ≤ 3 / 2 := by
    nlinarith only [hk, ht0, mul_nonneg hk0 ht0]
  have hPlusBound := mul_le_mul_of_nonneg_right hPlusWeight hX
  have hMinusBound := mul_le_mul_of_nonneg_right hMinusWeight hY
  have hForm : c₁ ^ 2 + c₂ ^ 2 - 2 * k * c₁ * c₂ ≤ 3 / 2 := by
    have hEq : c₁ ^ 2 + c₂ ^ 2 - 2 * k * c₁ * c₂ =
        (1 - k) * (1 + t) * X + (1 + k) * (1 - t) * Y := by
      calc
        _ = ((1 - k) * (c₁ + c₂) ^ 2 + (1 + k) * (c₁ - c₂) ^ 2) / 2 := by ring
        _ = _ := by rw [hPlus, hMinus]; ring
    linarith only [hEq, hPlusBound, hMinusBound, hBessel]
  calc
    _ ≤ a ^ 2 * (3 / 2) := mul_le_mul_of_nonneg_left hForm (sq_nonneg a)
    _ ≤ _ := by linarith only [ha]


end P7PrefixRoute

-- Appended after the pinned RealFiveByFiveTailSpectrum source and P7Rational.
namespace D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveTailSpectrum

open D5.S3.Topology.Antipodal.HopfStiefelLowDimensions
  (product_zero_obstruction_4_5_7)
open scoped Matrix.Norms.L2Operator

private abbrev V5 := RealCoordinates 5
private abbrev V7 := RealCoordinates 7
private abbrev V25 := EuclideanSpace ℝ (Fin 5 × Fin 5)

private theorem product_zero_in_kernel (B : V5 →ₗ[ℝ] V5 →ₗ[ℝ] V7)
    (f : V5 →ₗ[ℝ] ℝ) :
    ∃ x y, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ f x = 0 ∧ B x y = 0 := by
  have hr := f.finrank_range_add_finrank_ker
  rw [finrank_euclideanSpace_fin] at hr
  have hle := LinearMap.finrank_le_finrank_of_injective
    (f := f.range.subtype) Subtype.val_injective
  rw [Module.finrank_self] at hle
  obtain ⟨g, hg⟩ := finrank_le_iff_exists_linearMap.mp
    (show Module.finrank ℝ (RealCoordinates 4) ≤ Module.finrank ℝ f.ker by
      rw [finrank_euclideanSpace_fin]
      omega)
  let j := f.ker.subtype.comp g
  have hj : Function.Injective j := Subtype.val_injective.comp hg
  obtain ⟨x, y, hx, hy, hz⟩ := product_zero_obstruction_4_5_7 (B.comp j)
  have hkill : B (j x) y = 0 := hz
  have hfx : f (j x) = 0 := (g x).property
  have hne : j x ≠ 0 := fun h => hx (hj (h.trans j.map_zero.symm))
  refine ⟨normalize (j x), normalize y, norm_normalize hne, norm_normalize hy, ?_, ?_⟩
  · simp [NormedSpace.normalize, hfx]
  · simp [NormedSpace.normalize, hkill]

private theorem inner_sq_le_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u y : E} (hy : ‖y‖ = 1) :
    ⟪u, y⟫_ℝ ^ 2 ≤ ‖u‖ ^ 2 := by
  have h := abs_real_inner_le_norm u y
  rw [hy, mul_one] at h
  simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr h

private theorem orthogonal_inner_sq_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {v₁ v₂ y : E} (hv₁ : ‖v₁‖ = 1)
    (hv₂ : ‖v₂‖ = 1) (hy : ‖y‖ = 1) (hz : ⟪v₁, y⟫_ℝ = 0) :
    ⟪v₂, y⟫_ℝ ^ 2 ≤ 1 - ⟪v₁, v₂⟫_ℝ ^ 2 := by
  let t := ⟪v₁, v₂⟫_ℝ
  let w := v₂ - t • v₁
  have hw : ‖w‖ ^ 2 = 1 - t ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [w, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hv₂, norm_smul, hv₁, mul_one, Real.norm_eq_abs, sq_abs]
    rw [real_inner_comm v₁ v₂]
    change 1 ^ 2 - t * t - (t * t - t ^ 2) = 1 - t ^ 2
    ring
  have h := inner_sq_le_norm_sq (u := w) hy
  rw [hw] at h
  simpa [w, hz, inner_sub_left, real_inner_smul_left] using h

private theorem two_right_coordinates {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {v₁ v₂ y : E} (hv₁ : ‖v₁‖ = 1)
    (hv₂ : ‖v₂‖ = 1) (hy : ‖y‖ = 1) (ht0 : 0 ≤ ⟪v₁, v₂⟫_ℝ)
    (ht : ⟪v₁, v₂⟫_ℝ ≤ 1 / 2) :
    let t := ⟪v₁, v₂⟫_ℝ
    let c₁ := ⟪v₁, y⟫_ℝ
    let c₂ := ⟪v₂, y⟫_ℝ
    ∃ X Y : ℝ, 0 ≤ X ∧ 0 ≤ Y ∧ X + Y ≤ 1 ∧
      (c₁ + c₂) ^ 2 = 2 * (1 + t) * X ∧ (c₁ - c₂) ^ 2 = 2 * (1 - t) * Y := by
  let t := ⟪v₁, v₂⟫_ℝ
  let s := v₁ + v₂
  let d := v₁ - v₂
  have hs : ‖s‖ ^ 2 = 2 * (1 + t) := by
    rw [norm_add_sq_real, hv₁, hv₂]
    ring
  have hd : ‖d‖ ^ 2 = 2 * (1 - t) := by
    rw [norm_sub_sq_real, hv₁, hv₂]
    ring
  have hs₀ : ‖s‖ ≠ 0 := by
    intro h
    rw [h] at hs
    nlinarith only [hs, ht0]
  have hd₀ : ‖d‖ ≠ 0 := by
    intro h
    rw [h] at hd
    nlinarith only [hd, ht]
  have hsd : ⟪s, d⟫_ℝ = 0 := by
    simp [s, d, inner_add_left, inner_sub_right, hv₁, hv₂, real_inner_comm v₂ v₁]
    ring
  let e : Fin 2 → E := ![normalize s, normalize d]
  have he : Orthonormal ℝ e := by
    refine ⟨?_, ?_⟩
    · intro i
      fin_cases i
      · exact norm_normalize (norm_ne_zero_iff.mp hs₀)
      · exact norm_normalize (norm_ne_zero_iff.mp hd₀)
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · simp [e, NormedSpace.normalize, real_inner_smul_left, real_inner_smul_right, hsd]
      · have hds : ⟪d, s⟫_ℝ = 0 := (real_inner_comm s d).trans hsd
        simp [e, NormedSpace.normalize, real_inner_smul_left, real_inner_smul_right, hds]
      · exact (hij rfl).elim
  let X := ⟪normalize s, y⟫_ℝ ^ 2
  let Y := ⟪normalize d, y⟫_ℝ ^ 2
  refine ⟨X, Y, sq_nonneg _, sq_nonneg _, ?_, ?_, ?_⟩
  · simpa only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_two, e, Matrix.cons_val_zero,
      Matrix.cons_val_one, hy, one_pow] using he.sum_inner_products_le (s := Finset.univ) y
  · change (⟪v₁, y⟫_ℝ + ⟪v₂, y⟫_ℝ) ^ 2 = 2 * (1 + t) * X
    rw [← inner_add_left, ← hs]
    change ⟪s, y⟫_ℝ ^ 2 = ‖s‖ ^ 2 * X
    simp only [X, NormedSpace.normalize, real_inner_smul_left]
    field_simp
  · change (⟪v₁, y⟫_ℝ - ⟪v₂, y⟫_ℝ) ^ 2 = 2 * (1 - t) * Y
    rw [← inner_sub_left, ← hd]
    change ⟪d, y⟫_ℝ ^ 2 = ‖d‖ ^ 2 * Y
    simp only [Y, NormedSpace.normalize, real_inner_smul_left]
    field_simp


end D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveTailSpectrum

-- Appended after the pinned source and P7Rational.
namespace P6PrefixRoute

open scoped Matrix.Norms.L2Operator

private theorem two_vector_compression_contradiction {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (M : Matrix κ ι ℝ) (e : Fin 2 → EuclideanSpace ℝ ι)
    (he : Orthonormal ℝ e) (heM : ∀ i, ‖M.toEuclideanLin (e i)‖ = 1)
    (z : EuclideanSpace ℝ ι) (hz : ‖z‖ = 1) (hzM : ‖M.toEuclideanLin z‖ = 1)
    (ε : ℝ) (htr : (M * Mᵀ).trace ≤ 2 + ε)
    (hop : ‖M‖ ^ 2 ≤ 4 / 3)
    (hsmall : ‖M.toEuclideanLin (∑ i, ⟪e i, z⟫_ℝ • e i)‖ ^ 2 ≤ 3 / 4)
    (hε : ε ≤ 1 / 25) : False := by
  let a (i : Fin 2) := ⟪e i, z⟫_ℝ
  let q := ∑ i, a i ^ 2
  let p := ∑ i, a i • e i
  let f := z - p
  have hep (i : Fin 2) : ⟪e i, p⟫_ℝ = a i := he.inner_right_fintype a i
  have hef (i : Fin 2) : ⟪e i, f⟫_ℝ = 0 := by
    rw [show f = z - p by rfl, inner_sub_right, hep, sub_self]
  have hp : ‖p‖ ^ 2 = q := by
    rw [← real_inner_self_eq_norm_sq]
    simpa only [p, q, starRingEnd_apply, star_trivial, pow_two] using he.inner_sum a a Finset.univ
  have hpf : ⟪p, f⟫_ℝ = 0 := by
    simp only [p, sum_inner, real_inner_smul_left, hef, mul_zero, Finset.sum_const_zero]
  have hzpf : p + f = z := by simp [f]
  have hf : ‖f‖ ^ 2 = 1 - q := by
    have h := norm_add_sq_real p f
    rw [hzpf, hz, hp, hpf] at h
    linarith
  have hpM : ‖M.toEuclideanLin p‖ ^ 2 ≤ (4 / 3) * q := by
    have h : ‖M.toEuclideanLin p‖ ≤ ‖M‖ * ‖p‖ := M.l2_opNorm_mulVec p
    calc
      _ ≤ (‖M‖ * ‖p‖) ^ 2 := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr h
      _ = ‖M‖ ^ 2 * q := by rw [mul_pow, hp]
      _ ≤ _ := mul_le_mul_of_nonneg_right hop (hp ▸ sq_nonneg _)
  have hfM : ‖M.toEuclideanLin f‖ ^ 2 ≤ ε * (1 - q) := by
    by_cases hf₀ : f = 0
    · simp [hf₀, ← hf]
    let g := NormedSpace.normalize f
    have hg : ‖g‖ = 1 := norm_normalize hf₀
    have heg (i : Fin 2) : ⟪e i, g⟫_ℝ = 0 := by
      simp [g, NormedSpace.normalize, inner_smul_right, hef]
    let b : Fin 2 ⊕ Unit → EuclideanSpace ℝ ι := Sum.elim e (fun _ => g)
    have hb : Orthonormal ℝ b := by
      refine ⟨fun i => ?_, fun i j hij => ?_⟩
      · cases i with
        | inl i => exact he.norm_eq_one i
        | inr _ => exact hg
      · cases i with
        | inl i =>
          cases j with
          | inl j => exact he.inner_eq_zero (fun h => hij (congrArg Sum.inl h))
          | inr _ => exact heg i
        | inr i =>
          cases j with
          | inl j => rw [real_inner_comm]; exact heg j
          | inr j => exact (hij (congrArg Sum.inr (Subsingleton.elim i j))).elim
    have hB := (row_energy_ge M b hb).trans htr
    rw [Fintype.sum_sum_type] at hB
    simp [b, heM] at hB
    have hG : ‖M.toEuclideanLin g‖ ^ 2 ≤ ε := by linarith only [hB]
    have hfg : ‖f‖ • g = f := by
      rw [show g = ‖f‖⁻¹ • f by rfl, smul_smul,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr hf₀), one_smul]
    calc
      ‖M.toEuclideanLin f‖ ^ 2 = ‖f‖ ^ 2 * ‖M.toEuclideanLin g‖ ^ 2 := by
        nth_rw 1 [← hfg]
        rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), mul_pow]
      _ ≤ ‖f‖ ^ 2 * ε := mul_le_mul_of_nonneg_left hG (sq_nonneg _)
      _ = _ := by rw [hf, mul_comm]
  have hfM' : ‖M.toEuclideanLin f‖ ^ 2 ≤ (1 - q) / 25 := by
    have hq : 0 ≤ 1 - q := hf ▸ sq_nonneg _
    linarith only [hfM, mul_le_mul_of_nonneg_right hε hq]
  have hunit : 1 ≤ ‖M.toEuclideanLin p‖ + ‖M.toEuclideanLin f‖ := by
    have h := norm_add_le (M.toEuclideanLin p) (M.toEuclideanLin f)
    rwa [← map_add, hzpf, hzM] at h
  exact P7PrefixRoute.contradiction_of_energy_bounds q _ _ hsmall hpM hfM' hunit


end P6PrefixRoute

namespace D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveTailSpectrum

open scoped Matrix.Norms.L2Operator

private theorem op_energy_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix κ (Fin 5 × Fin 5) ℝ) (hop : ‖M‖ ^ 2 ≤ 4 / 3) (w : V25) :
    ‖M.toEuclideanLin w‖ ^ 2 ≤ (4 / 3) * ‖w‖ ^ 2 := by
  have h := (sq_le_sq₀ (norm_nonneg (M.toEuclideanLin w))
    (mul_nonneg (norm_nonneg M) (norm_nonneg w))).mpr (M.l2_opNorm_mulVec w)
  rw [mul_pow] at h
  exact h.trans (mul_le_mul_of_nonneg_right hop (sq_nonneg _))

private theorem third_zero_of_oriented_frame {κ : Type*} [Fintype κ] [DecidableEq κ]
    (B : V5 →ₗ[ℝ] V5 →ₗ[ℝ] V7) (M : Matrix κ (Fin 5 × Fin 5) ℝ)
    (hop : ‖M‖ ^ 2 ≤ 4 / 3) (u v : Fin 2 → V5)
    (hu : Orthonormal ℝ u) (hv : ∀ i, ‖v i‖ = 1)
    (ht0 : 0 ≤ ⟪v 0, v 1⟫_ℝ)
    (hunit : ∀ i, ‖M.toEuclideanLin (productInput (u i) (v i))‖ = 1) :
    ∃ x y, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ B x y = 0 ∧
      ‖M.toEuclideanLin (∑ i, ⟪productInput (u i) (v i), productInput x y⟫_ℝ •
        productInput (u i) (v i))‖ ^ 2 ≤ 3 / 4 := by
  let w (i : Fin 2) := productInput (u i) (v i)
  let T := M.toEuclideanLin
  let t := ⟪v 0, v 1⟫_ℝ
  let h := ⟪T (w 0), T (w 1)⟫_ℝ
  have hw (i : Fin 2) : ‖w i‖ = 1 := product_input_unit _ _ (hu.norm_eq_one i) (hv i)
  have hw01 : ⟪w 0, w 1⟫_ℝ = 0 := by
    simp only [w, productInput_inner, hu.inner_eq_zero (show (0 : Fin 2) ≠ 1 by decide), zero_mul]
  have hplus := op_energy_le M hop (w 0 + w 1)
  have hminus := op_energy_le M hop (w 0 - w 1)
  change ‖T (w 0 + w 1)‖ ^ 2 ≤ (4 / 3) * ‖w 0 + w 1‖ ^ 2 at hplus
  change ‖T (w 0 - w 1)‖ ^ 2 ≤ (4 / 3) * ‖w 0 - w 1‖ ^ 2 at hminus
  rw [map_add, norm_add_sq_real, norm_add_sq_real, hw, hw, hunit 0, hunit 1, hw01] at hplus
  rw [map_sub, norm_sub_sq_real, norm_sub_sq_real, hw, hw, hunit 0, hunit 1, hw01] at hminus
  have hh : |h| ≤ 1 / 3 := abs_le.mpr ⟨by linarith only [hminus], by linarith only [hplus]⟩
  have hEnergy (x y : V5) :
      ‖T (∑ i, ⟪w i, productInput x y⟫_ℝ • w i)‖ ^ 2 =
        (⟪u 0, x⟫_ℝ * ⟪v 0, y⟫_ℝ) ^ 2 + (⟪u 1, x⟫_ℝ * ⟪v 1, y⟫_ℝ) ^ 2 +
          2 * (⟪u 0, x⟫_ℝ * ⟪v 0, y⟫_ℝ) * (⟪u 1, x⟫_ℝ * ⟪v 1, y⟫_ℝ) * h := by
    rw [Fin.sum_univ_two, map_add, norm_add_sq_real, map_smul, map_smul]
    have hc (i : Fin 2) : ⟪w i, productInput x y⟫_ℝ =
        ⟪u i, x⟫_ℝ * ⟪v i, y⟫_ℝ := productInput_inner _ _ _ _
    have hT (i : Fin 2) : ‖T (w i)‖ = 1 := hunit i
    simp only [hc, norm_smul, Real.norm_eq_abs, hT, mul_one, sq_abs,
      real_inner_smul_left, real_inner_smul_right]
    change _ = _ + _ + _ * ⟪T (w 0), T (w 1)⟫_ℝ
    ring
  by_cases ht : 1 / 2 ≤ t
  · obtain ⟨y, x, hy, hx, hzero, hB⟩ := product_zero_in_kernel B.flip (innerₗ V5 (v 0))
    change ⟪v 0, y⟫_ℝ = 0 at hzero
    refine ⟨x, y, hx, hy, hB, ?_⟩
    change ‖T (∑ i, ⟪w i, productInput x y⟫_ℝ • w i)‖ ^ 2 ≤ _
    rw [hEnergy, hzero]
    simp only [mul_zero, zero_mul, zero_pow (by decide : 2 ≠ 0), zero_add, add_zero]
    refine P7PrefixRoute.high_overlap_energy_bound _ _ t ?_ ?_ ht
    · simpa only [hu.norm_eq_one 1, one_pow] using inner_sq_le_norm_sq (u := u 1) hx
    · exact orthogonal_inner_sq_le (hv 0) (hv 1) hy hzero
  · let σ : ℝ := if 0 ≤ h then -1 else 1
    have hσ : σ ^ 2 = 1 := by
      dsimp only [σ]
      split <;> norm_num
    have hσh : σ * h = -|h| := by
      dsimp only [σ]
      split
      · simp [abs_of_nonneg, *]
      · simp [abs_of_neg (lt_of_not_ge ‹¬ 0 ≤ h›)]
    obtain ⟨x, y, hx, hy, hzero, hB⟩ := product_zero_in_kernel B
      (innerₗ V5 (u 1) - σ • innerₗ V5 (u 0))
    have hu₁ : ⟪u 1, x⟫_ℝ = σ * ⟪u 0, x⟫_ℝ := by
      change ⟪u 1, x⟫_ℝ - σ * ⟪u 0, x⟫_ℝ = 0 at hzero
      exact sub_eq_zero.mp hzero
    have ha : ⟪u 0, x⟫_ℝ ^ 2 ≤ 1 / 2 := by
      have hb := hu.sum_inner_products_le (s := Finset.univ) x
      rw [Fin.sum_univ_two] at hb
      simp only [Real.norm_eq_abs, sq_abs, hx, one_pow, hu₁, mul_pow, hσ, one_mul] at hb
      linarith only [hb]
    obtain ⟨X, Y, hX, hY, hBessel, hPlus, hMinus⟩ :=
      two_right_coordinates (hv 0) (hv 1) hy ht0 (le_of_not_ge ht)
    have hb := P7PrefixRoute.low_overlap_energy_bound _ _ _ t |h| X Y ha ht0
      (le_of_not_ge ht) (abs_nonneg _) hh hX hY hBessel hPlus hMinus
    refine ⟨x, y, hx, hy, hB, ?_⟩
    change ‖T (∑ i, ⟪w i, productInput x y⟫_ℝ • w i)‖ ^ 2 ≤ _
    rw [hEnergy, hu₁]
    calc
      _ = ⟪u 0, x⟫_ℝ ^ 2 * (⟪v 0, y⟫_ℝ ^ 2 + ⟪v 1, y⟫_ℝ ^ 2 +
          2 * (σ * h) * ⟪v 0, y⟫_ℝ * ⟪v 1, y⟫_ℝ) := by
        rw [mul_pow (σ * ⟪u 0, x⟫_ℝ), mul_pow σ, hσ, one_mul]
        ring
      _ ≤ _ := by rw [hσh]; linarith only [hb]


end D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveTailSpectrum

-- Appended after the pinned source and the p7 geometry and compression.
namespace D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveTailSpectrum

open D5.S3.Quantum.Foundation.FlatRealCompositionGram (productVector normalized_gram_density_iff)
open D5.S3.Topology.Antipodal.HopfStiefelLowDimensions (product_zero_obstruction_4_5_7)
open scoped Matrix.Norms.L2Operator

private theorem tail_gap_of_unit_readouts {κ : Type*} [Fintype κ] [DecidableEq κ]
    (B : V5 →ₗ[ℝ] V5 →ₗ[ℝ] V7) (M : Matrix κ (Fin 5 × Fin 5) ℝ)
    (hunit : ∀ x y, ‖x‖ = 1 → ‖y‖ = 1 → B x y = 0 →
      ‖M.toEuclideanLin (productInput x y)‖ = 1)
    (η : ℝ) (htrace : (M * Mᵀ).trace ≤ 2 + η)
    (hop : ‖M‖ ^ 2 ≤ 4 / 3) (hη : η ≤ 1 / 25) : False := by
  obtain ⟨u, v, hu, hv, hB⟩ := exists_orthonormal_product_zeros (r := 2)
    product_zero_obstruction_4_5_7 (by decide) B
  obtain ⟨v, hv, hB, ht⟩ : ∃ v : Fin 2 → V5,
      (∀ i, ‖v i‖ = 1) ∧ (∀ i, B (u i) (v i) = 0) ∧ 0 ≤ ⟪v 0, v 1⟫_ℝ := by
    by_cases ht : 0 ≤ ⟪v 0, v 1⟫_ℝ
    · exact ⟨v, hv, hB, ht⟩
    let v' : Fin 2 → V5 := ![v 0, -v 1]
    refine ⟨v', ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact hv 0
      · simpa [v'] using hv 1
    · intro i
      fin_cases i
      · exact hB 0
      · simpa [v'] using hB 1
    · simp only [v', Matrix.cons_val_zero, Matrix.cons_val_one, inner_neg_right]
      exact neg_nonneg.mpr (le_of_not_ge ht)
  have hframe (i : Fin 2) : ‖M.toEuclideanLin (productInput (u i) (v i))‖ = 1 :=
    hunit _ _ (hu.norm_eq_one i) (hv i) (hB i)
  obtain ⟨x, y, hx, hy, hBxy, hsmall⟩ := third_zero_of_oriented_frame B M hop u v hu hv ht hframe
  let w (i : Fin 2) := productInput (u i) (v i)
  have hw : Orthonormal ℝ w := by
    refine ⟨fun i => product_input_unit _ _ (hu.norm_eq_one i) (hv i), ?_⟩
    intro i j hij
    change ⟪productInput (u i) (v i), productInput (u j) (v j)⟫_ℝ = 0
    rw [productInput_inner, hu.inner_eq_zero hij, zero_mul]
  exact P6PrefixRoute.two_vector_compression_contradiction M w hw hframe (productInput x y)
    (product_input_unit x y hx hy) (hunit x y hx hy hBxy) η htrace hop hsmall hη

private theorem compressed_covariance_seven {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix κ (Fin 5 × Fin 5) ℝ)
    (hflat : ∀ x y, (A *ᵥ productVector x y) ⬝ᵥ (A *ᵥ productVector x y) =
      (x ⬝ᵥ x) * (y ⬝ᵥ y))
    (e : Fin (Fintype.card κ) ≃ κ) (hk : 7 ≤ Fintype.card κ)
    (d : κ → ℝ) (hCov : A * Aᵀ = diagonal d)
    (ε : ℝ) (hε : ε ≤ 1 / 25)
    (htr : (∑ i : κ, if (e.symm i).val < 7 then 0 else d i) ≤ 2 + ε)
    (hd : ∀ i, 7 ≤ (e.symm i).val → |d i| ≤ 4 / 3) : False := by
  let j (i : Fin 7) : κ := e (Fin.castLE (by omega) i)
  let B := productBilinear (A.submatrix j id)
  let mask (i : κ) : ℝ := if (e.symm i).val < 7 then 0 else 1
  let M := diagonal mask * A
  have hdiag : M * Mᵀ = diagonal (fun i => if (e.symm i).val < 7 then 0 else d i) := by
    dsimp only [M]
    rw [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc _ A,
      ← Matrix.mul_assoc A Aᵀ, hCov, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases h : (e.symm i).val < 7 <;> simp [mask, h]
  have htrace : (M * Mᵀ).trace ≤ 2 + ε := by
    rwa [hdiag, Matrix.trace_diagonal]
  have hop : ‖M‖ ^ 2 ≤ 4 / 3 := by
    apply norm_sq_le_of_diagonal_covariance M _ _ hdiag (by norm_num)
    intro i
    split
    · norm_num
    · exact hd i (by omega)
  have hunit (x y : RealCoordinates 5) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
      (hB : B x y = 0) : ‖M.toEuclideanLin (productInput x y)‖ = 1 := by
    have hM : M.toEuclideanLin (productInput x y) = A.toEuclideanLin (productInput x y) := by
      apply WithLp.ofLp_injective
      change (diagonal mask * A) *ᵥ productVector x.ofLp y.ofLp
        = A *ᵥ productVector x.ofLp y.ofLp
      rw [← Matrix.mulVec_mulVec]
      funext i
      rw [Matrix.mulVec_diagonal]
      change mask i * (A *ᵥ productVector x.ofLp y.ofLp) i =
        (A *ᵥ productVector x.ofLp y.ofLp) i
      by_cases hi : (e.symm i).val < 7
      · let k : Fin 7 := ⟨(e.symm i).val, hi⟩
        have hj : j k = i := e.apply_symm_apply i
        have hz := congrArg (fun w : RealCoordinates 7 => w.ofLp k) hB
        change (A *ᵥ productVector x.ofLp y.ofLp) (j k) = 0 at hz
        rw [hj] at hz
        rw [hz, mul_zero]
      · simp [mask, hi]
    rw [hM]
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [← dot_self_eq_norm_sq]
    change (A *ᵥ productVector x.ofLp y.ofLp) ⬝ᵥ
      (A *ᵥ productVector x.ofLp y.ofLp) = (1 : ℝ) ^ 2
    rw [hflat, dot_self_eq_norm_sq, dot_self_eq_norm_sq, hx, hy]
    norm_num
  exact tail_gap_of_unit_readouts B M hunit ε htrace hop hε

private theorem five_by_five_covariance_prefix_seven_conditional {κ : Type*} [Fintype κ] [DecidableEq κ]
    (G : Matrix κ (Fin 5 × Fin 5) ℝ) (hC : (G * Gᵀ).IsHermitian)
    (hflat : ∀ x y, (G *ᵥ productVector x y) ⬝ᵥ (G *ᵥ productVector x y) =
      (x ⬝ᵥ x) * (y ⬝ᵥ y)) (hk : 7 ≤ Fintype.card κ) :
    let p₆ := ∑ i : Fin 6, hC.eigenvalues₀ (Fin.castLE (by omega) i)
    let p₇ := ∑ i : Fin 7, hC.eigenvalues₀ (Fin.castLE hk i)
    65 / 3 ≤ p₆ → p₇ < 574 / 25 := by
  classical
  let e : Fin (Fintype.card κ) ≃ κ := Fintype.equivOfCardEq (Fintype.card_fin _)
  let p₆ := ∑ i : Fin 6, hC.eigenvalues₀ (Fin.castLE (by omega) i)
  let p₇ := ∑ i : Fin 7, hC.eigenvalues₀ (Fin.castLE hk i)
  change 65 / 3 ≤ p₆ → p₇ < 574 / 25
  intro hp₆
  by_contra! hp₇
  let η := 23 - p₇
  have hη : η ≤ 1 / 25 := by dsimp [η]; linarith only [hp₇]
  obtain ⟨_, h7⟩ := five_by_five_tail_prefix_bounds G hC hflat hk
  let U : Matrix.orthogonalGroup κ ℝ := hC.eigenvectorUnitary
  let A := U.valᵀ * G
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
  have hfrom7 : hC.eigenvalues₀ (Fin.castLE hk (Fin.last 6)) ≤ 4 / 3 := by
    rw [Fin.sum_univ_castSucc] at h7
    change p₆ + hC.eigenvalues₀ (Fin.castLE hk (Fin.last 6)) ≤ _ at h7
    linarith only [h7, hp₆]
  have hPSD : (G * Gᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose G
  apply compressed_covariance_seven A hflatA e hk _ hCov η hη
  · let s := Finset.univ.filter (fun i : κ => (e.symm i).val < 7)
    have hhead : (∑ i ∈ s, hC.eigenvalues i) = p₇ := by
      refine Finset.sum_bij (fun i hi => (⟨(e.symm i).val, (Finset.mem_filter.mp hi).2⟩ : Fin 7))
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro i hi j hj hij
        apply e.symm.injective
        exact Fin.ext (congrArg (fun k : Fin 7 => k.val) hij)
      · intro j _
        refine ⟨e (Fin.castLE (by omega) j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · simpa only [Equiv.symm_apply_apply, Fin.val_castLE] using j.isLt
        · simp
      · intro i _
        rfl
    rw [hCov, Matrix.trace_diagonal] at htotal
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : κ => (e.symm i).val < 7) hC.eigenvalues
    change (∑ i ∈ s, hC.eigenvalues i) + _ = _ at hsplit
    rw [hhead, htotal] at hsplit
    dsimp only [η]
    linarith only [hsplit]
  · intro i hi
    rw [abs_of_nonneg (hPSD.eigenvalues_nonneg i)]
    change hC.eigenvalues₀ (e.symm i) ≤ _
    exact (hC.eigenvalues₀_antitone (show Fin.castLE hk (Fin.last 6) ≤ e.symm i from Nat.le_of_lt hi)).trans hfrom7

open scoped MatrixOrder in
theorem raw_flat_five_by_five_prefix_seven_conditional
    (C : Matrix (Fin 5 × Fin 5) (Fin 5 × Fin 5) ℝ) (hC : C.PosSemidef)
    (hflat : ∀ x y, productVector x y ⬝ᵥ (C *ᵥ productVector x y) =
      (x ⬝ᵥ x) * (y ⬝ᵥ y)) :
    (65 / 3 ≤ ∑ i : Fin 6, hC.isHermitian.eigenvalues₀ (Fin.castLE (by decide) i)) →
      (∑ i : Fin 7, hC.isHermitian.eigenvalues₀ (Fin.castLE (by decide) i)) < 574 / 25 := by
  let G := CFC.sqrt C
  have hG : G.PosSemidef := (CFC.sqrt_nonneg C).posSemidef
  have ht : Gᵀ = G := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hG.isHermitian.eq
  have hs : G * G = C := by simpa only [G, pow_two] using CFC.sq_sqrt C hC.nonneg
  have hrow : G * Gᵀ = C := by rw [ht, hs]
  have hcol : Gᵀ * G = C := by rw [ht, hs]
  have hGflat (x y : Fin 5 → ℝ) :
      (G *ᵥ productVector x y) ⬝ᵥ (G *ᵥ productVector x y) = (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
    rw [← Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, hcol, hflat]
  have hHerm : (G * Gᵀ).IsHermitian := hrow.symm ▸ hC.isHermitian
  have h := five_by_five_covariance_prefix_seven_conditional G hHerm hGflat (by decide)
  revert h
  generalize (G * Gᵀ) = A at hHerm hrow
  subst A
  exact id


end D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveTailSpectrum
