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

namespace P6PrefixRoute

/-- Bessel’s inequality bounds the output energy of an orthonormal family by the Gram trace. -/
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

end P6PrefixRoute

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
  simpa only [hnorm, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one] using P6PrefixRoute.row_energy_ge M v hv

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

def productInput (u : EuclideanSpace ℝ m) (v : EuclideanSpace ℝ n) :
    EuclideanSpace ℝ (m × n) := WithLp.toLp 2 (productVector u.ofLp v.ofLp)

omit [DecidableEq m] [DecidableEq n] in
theorem productInput_inner (u u' : EuclideanSpace ℝ m)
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

theorem dot_self_eq_norm_sq {s : Type*} [Fintype s] (x : EuclideanSpace ℝ s) :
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
theorem exists_orthonormal_product_zeros {a b k m r : ℕ}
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

noncomputable def productBilinear {k : ℕ} (A : Matrix (Fin k) (Fin 5 × Fin 5) ℝ) :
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


/-- An orthogonal residual uses at most the trace left after the unit outputs. -/
theorem _root_.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveTailSpectrum.residual_energy_le {ι κ α : Type*} [Fintype ι] [Fintype κ] [Fintype α]
    [DecidableEq ι] (M : Matrix κ ι ℝ) (e : α → EuclideanSpace ℝ ι)
    (he : Orthonormal ℝ e) (heM : ∀ i, ‖M.toEuclideanLin (e i)‖ = 1)
    (f : EuclideanSpace ℝ ι) (hef : ∀ i, ⟪e i, f⟫_ℝ = 0)
    (ε : ℝ) (htr : (M * Mᵀ).trace ≤ (Fintype.card α : ℝ) + ε) :
    ‖M.toEuclideanLin f‖ ^ 2 ≤ ε * ‖f‖ ^ 2 := by
  by_cases hf₀ : f = 0
  · simp [hf₀]
  let g := NormedSpace.normalize f
  have hg : ‖g‖ = 1 := norm_normalize hf₀
  have heg (i : α) : ⟪e i, g⟫_ℝ = 0 := by
    simp [g, NormedSpace.normalize, inner_smul_right, hef]
  let b : α ⊕ Unit → EuclideanSpace ℝ ι := Sum.elim e (fun _ => g)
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
  have hB := row_energy_ge M b hb
  rw [Fintype.sum_sum_type] at hB
  simp [b, heM] at hB
  have hG : ‖M.toEuclideanLin g‖ ^ 2 ≤ ε := by linarith only [hB, htr]
  have hfg : ‖f‖ • g = f := norm_smul_normalize f
  calc
    ‖M.toEuclideanLin f‖ ^ 2 = ‖f‖ ^ 2 * ‖M.toEuclideanLin g‖ ^ 2 := by
      nth_rw 1 [← hfg]
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), mul_pow]
    _ ≤ ‖f‖ ^ 2 * ε := mul_le_mul_of_nonneg_left hG (sq_nonneg _)
    _ = _ := mul_comm _ _

open D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveTailSpectrum (residual_energy_le) in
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
    apply Real.le_sqrt_of_sq_le
    rw [← hf]
    exact residual_energy_le M e he heM f hef ε (by simpa using htr)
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

theorem product_input_unit (x y : RealCoordinates 5)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : ‖productInput x y‖ = 1 := by
  have h : ‖productInput x y‖ ^ 2 = (1 : ℝ) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, productInput_inner, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, hx, hy]
    norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp h

theorem norm_sq_le_of_diagonal_covariance {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (M : Matrix κ ι ℝ) (d : κ → ℝ) (t : ℝ)
    (hM : M * Mᵀ = diagonal d) (ht : 0 ≤ t) (hd : ∀ i, |d i| ≤ t) :
    ‖M‖ ^ 2 ≤ t := by
  have hsq := Matrix.l2_opNorm_conjTranspose_mul_self Mᴴ
  rw [Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, hM, Matrix.l2_opNorm_diagonal] at hsq
  rw [pow_two, ← hsq]
  exact (pi_norm_le_iff_of_nonneg ht).mpr (by simpa only [Real.norm_eq_abs] using hd)


private theorem compressed_covariance_six_data {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix κ (Fin 5 × Fin 5) ℝ)
    (hflat : ∀ x y, (A *ᵥ productVector x y) ⬝ᵥ (A *ᵥ productVector x y) =
      (x ⬝ᵥ x) * (y ⬝ᵥ y))
    (e : Fin (Fintype.card κ) ≃ κ) (hk : 7 ≤ Fintype.card κ)
    (d : κ → ℝ) (hCov : A * Aᵀ = diagonal d)
    (ε t : ℝ) (ht : 0 ≤ t)
    (htr : (∑ i : κ, if (e.symm i).val < 6 then 0 else d i) ≤ 3 + ε)
    (hd : ∀ i, 6 ≤ (e.symm i).val → |d i| ≤ t) :
    ∃ (M : Matrix κ (Fin 5 × Fin 5) ℝ)
      (w : Fin 3 → EuclideanSpace ℝ (Fin 5 × Fin 5))
      (z : EuclideanSpace ℝ (Fin 5 × Fin 5)),
      Orthonormal ℝ w ∧ ‖z‖ = 1 ∧ (∀ i, ‖M.toEuclideanLin (w i)‖ = 1) ∧
      ‖M.toEuclideanLin z‖ = 1 ∧ (M * Mᵀ).trace ≤ 3 + ε ∧ ‖M‖ ^ 2 ≤ t ∧
      (∑ i, ⟪w i, z⟫_ℝ ^ 2) ≤ 1 / 3 := by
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
  have hop : ‖M‖ ^ 2 ≤ t := by
    apply norm_sq_le_of_diagonal_covariance M _ _ hdiag ht
    intro i
    split
    · simpa using ht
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
  exact ⟨M, w, z, hw, product_input_unit x y hx hy,
    fun i => hunit _ _ (hu.norm_eq_one i) (hv i) (hB i), hunit x y hx hy hBxy,
    htrace, hop, hq⟩

/-- Compress to the spectral tail after six modes using a bound on the seventh eigenvalue. -/
theorem five_by_five_sixth_tail_compression_data {κ : Type*} [Fintype κ] [DecidableEq κ]
    (G : Matrix κ (Fin 5 × Fin 5) ℝ) (hC : (G * Gᵀ).IsHermitian)
    (hflat : ∀ x y, (G *ᵥ productVector x y) ⬝ᵥ (G *ᵥ productVector x y) =
      (x ⬝ᵥ x) * (y ⬝ᵥ y)) (hk : 7 ≤ Fintype.card κ)
    (t : ℝ) (ht : 0 ≤ t) (hfrom7 : hC.eigenvalues₀ (Fin.castLE hk (Fin.last 6)) ≤ t) :
    let p₆ := ∑ i : Fin 6, hC.eigenvalues₀ (Fin.castLE (by omega) i)
    ∃ (M : Matrix κ (Fin 5 × Fin 5) ℝ)
      (w : Fin 3 → EuclideanSpace ℝ (Fin 5 × Fin 5))
      (z : EuclideanSpace ℝ (Fin 5 × Fin 5)),
      Orthonormal ℝ w ∧ ‖z‖ = 1 ∧ (∀ i, ‖M.toEuclideanLin (w i)‖ = 1) ∧
      ‖M.toEuclideanLin z‖ = 1 ∧ (M * Mᵀ).trace ≤ 3 + (22 - p₆) ∧ ‖M‖ ^ 2 ≤ t ∧
      (∑ i, ⟪w i, z⟫_ℝ ^ 2) ≤ 1 / 3 := by
  classical
  dsimp only
  let e : Fin (Fintype.card κ) ≃ κ := Fintype.equivOfCardEq (Fintype.card_fin _)
  let p₆ := ∑ i : Fin 6, hC.eigenvalues₀ (Fin.castLE (by omega) i)
  let ε := 22 - p₆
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
  have hPSD : (G * Gᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose G
  apply compressed_covariance_six_data A hflatA e hk _ hCov ε t ht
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
  let p₆ := ∑ i : Fin 6, hC.eigenvalues₀ (Fin.castLE (by omega) i)
  let ε := 22 - p₆
  change 0 ≤ ε ∧ _
  obtain ⟨h6, h7⟩ := five_by_five_tail_prefix_bounds G hC hflat hk
  have hε : 0 ≤ ε := sub_nonneg.mpr h6
  refine ⟨hε, ?_⟩
  have hfrom7 : hC.eigenvalues₀ (Fin.castLE hk (Fin.last 6)) ≤ 1 + ε := by
    rw [Fin.sum_univ_castSucc] at h7
    change p₆ + hC.eigenvalues₀ (Fin.castLE hk (Fin.last 6)) ≤ _ at h7
    dsimp only [ε]
    linarith only [h7]
  obtain ⟨M, w, z, hw, hz, hwM, hzM, htrace, hop, hq⟩ :=
    five_by_five_sixth_tail_compression_data G hC hflat hk (1 + ε) (by linarith) hfrom7
  exact ⟨_, Finset.sum_nonneg (fun _ _ => sq_nonneg _), hq,
    P6PrefixRoute.trace_compression M w hw hwM z hz hzM ε (by simpa using htrace) hop⟩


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
