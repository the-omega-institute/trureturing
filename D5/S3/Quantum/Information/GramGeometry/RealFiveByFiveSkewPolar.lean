/- GID: D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveSkewPolar
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:kernel-checked-matrix-proof)
   anchors: []
   utility: none
   digest: Commuting directions and trace estimates in the retained skew block. -/

import D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveSkewCanonical
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Orthogonal
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing

namespace D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveSkewPolar

open D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveSkewCanonical

section

open scoped BigOperators InnerProductSpace

/-- Four contractive real coefficient functionals share a Bessel bound on an orthonormal
pair. The sum of their squares at `w` is bounded in terms of their sum at `z`. -/
private theorem scalar_bessel_trace_bound
    {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (z w : E) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (horth : ⟪z, w⟫_ℝ = 0)
    (pairing : Fin 4 → E →ₗ[ℝ] ℝ) (hcap : ∀ i x, |pairing i x| ≤ ‖x‖) :
    (∑ i, (pairing i w) ^ 2) ≤ 4 - (∑ i, pairing i z) ^ 2 / 4 := by
  have hpair (i : Fin 4) : (pairing i z) ^ 2 + (pairing i w) ^ 2 ≤ 1 := by
    let a := pairing i z
    let b := pairing i w
    let x := a • z + b • w
    have happly : pairing i x = a ^ 2 + b ^ 2 := by
      simp only [x, map_add, map_smul, smul_eq_mul, pow_two, a, b]
    have hnorm : ‖x‖ ^ 2 = a ^ 2 + b ^ 2 := by
      simp only [x, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, horth,
        norm_smul, Real.norm_eq_abs, hz, hw, mul_one, mul_zero, add_zero, sq_abs]
    have hle : a ^ 2 + b ^ 2 ≤ ‖x‖ := by
      rw [← happly]
      exact (le_abs_self _).trans (hcap i x)
    have hnonneg : 0 ≤ a ^ 2 + b ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hsq := (sq_le_sq₀ hnonneg (norm_nonneg x)).2 hle
    rw [hnorm] at hsq
    by_contra! h
    nlinarith only [hsq, mul_pos (zero_lt_one.trans h) (sub_pos.mpr h)]
  have hsum : (∑ i, (pairing i z) ^ 2) + (∑ i, (pairing i w) ^ 2) ≤ 4 := by
    rw [← Finset.sum_add_distrib]
    calc
      _ ≤ ∑ _i : Fin 4, (1 : ℝ) := Finset.sum_le_sum fun i _ => hpair i
      _ = 4 := by simp
  have htrace : (∑ i, pairing i z) ^ 2 ≤ 4 * (∑ i, (pairing i z) ^ 2) := by
    simpa using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin 4 => (1 : ℝ))
        (fun i => pairing i z)
  linarith only [hsum, htrace]


end

section

open Matrix
open scoped Matrix RealInnerProductSpace

namespace SkewAnticommutant

abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℝ

/-- The complex structure in the ordered frame `(e₁, e₂, Je₁, Je₂)`. -/
private def standardJ : Mat4 :=
  !![0, 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0]

private theorem standardJ_transpose : standardJᵀ = -standardJ := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [standardJ]

private theorem standardJ_sq : standardJ * standardJ = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [standardJ, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]

private def antiSkew (J : Mat4) : Submodule ℝ Mat4 where
  carrier := {A | Aᵀ = -A ∧ A * J = -(J * A)}
  zero_mem' := by simp
  add_mem' {A B} hA hB := by
    change Aᵀ = -A ∧ A * J = -(J * A) at hA
    change Bᵀ = -B ∧ B * J = -(J * B) at hB
    exact ⟨by rw [transpose_add, hA.1, hB.1, neg_add],
      by rw [add_mul, mul_add, hA.2, hB.2, neg_add]⟩
  smul_mem' c A hA := by
    change Aᵀ = -A ∧ A * J = -(J * A) at hA
    exact ⟨by rw [transpose_smul, hA.1, smul_neg],
      by rw [Matrix.smul_mul, Matrix.mul_smul, hA.2, smul_neg]⟩

private def ofPair (p : ℝ × ℝ) : Mat4 :=
  !![0, p.1, 0, p.2; -p.1, 0, -p.2, 0;
     0, p.2, 0, -p.1; -p.2, 0, p.1, 0]

private theorem ofPair_mem (p : ℝ × ℝ) : ofPair p ∈ antiSkew standardJ := by
  change (ofPair p)ᵀ = -(ofPair p) ∧ ofPair p * standardJ = -(standardJ * ofPair p)
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [ofPair, standardJ, Matrix.mul_apply, Fin.sum_univ_four]

private theorem ofPair_entries {A : Mat4} (hA : A ∈ antiSkew standardJ) :
    ofPair (A 0 1, A 0 3) = A := by
  change Aᵀ = -A ∧ A * standardJ = -(standardJ * A) at hA
  have hs (i j : Fin 4) : A j i = -A i j :=
    congrArg (fun B : Mat4 => B i j) hA.1
  have ha (i j : Fin 4) := congrArg (fun B : Mat4 => B i j) hA.2
  have h02 : A 0 2 = 0 := by
    have h := ha 0 0
    simp [standardJ, Matrix.mul_apply, Fin.sum_univ_four, Matrix.vecMul, dotProduct] at h
    linarith only [h, hs 0 2]
  have h13 : A 1 3 = 0 := by
    have h := ha 1 1
    simp [standardJ, Matrix.mul_apply, Fin.sum_univ_four, Matrix.vecMul, dotProduct] at h
    linarith only [h, hs 1 3]
  have h12 : A 1 2 = -A 0 3 := by
    have h := ha 0 1
    simp [standardJ, Matrix.mul_apply, Fin.sum_univ_four, Matrix.vecMul, dotProduct] at h
    linarith only [h, hs 1 2]
  have h23 : A 2 3 = -A 0 1 := by
    have h := ha 0 3
    simp [standardJ, Matrix.mul_apply, Fin.sum_univ_four, Matrix.vecMul, dotProduct] at h
    linarith only [h]
  have hdiag (i : Fin 4) : A i i = 0 := by linarith only [hs i i]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ofPair, hdiag, h02, h13, h12, h23, hs 0 1, hs 0 2, hs 0 3, hs 1 2, hs 1 3, hs 2 3]

/-- Entries `A 0 1` and `A 0 3` in the standard frame give linear coordinates. -/
private def coordinates : antiSkew standardJ ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun A := (A.1 0 1, A.1 0 3)
  invFun p := ⟨ofPair p, ofPair_mem p⟩
  left_inv A := Subtype.ext (ofPair_entries A.2)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem finrank_antiSkew_standardJ : Module.finrank ℝ (antiSkew standardJ) = 2 := by
  rw [coordinates.finrank_eq, Module.finrank_prod, Module.finrank_self]

/-- Normalization preserves membership of the kernel of a linear map. -/
private theorem exists_unit_kernel_of_finrank_lt
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    (L : E →ₗ[ℝ] F) (h : Module.finrank ℝ F < Module.finrank ℝ E) :
    ∃ w : E, ‖w‖ = 1 ∧ L w = 0 := by
  obtain ⟨x, hx, hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (L.ker_ne_bot_of_finrank_lt h)
  refine ⟨(‖x‖⁻¹ : ℝ) • x, norm_smul_inv_norm hx₀, ?_⟩
  rw [map_smul, LinearMap.mem_ker.mp hx, smul_zero]

section Coefficients

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The skew projection onto the anticommutant, applied to a linear pencil. -/
private noncomputable def antiPart (J : Mat4) (hJt : Jᵀ = -J) (hJ₂ : J * J = -1)
    (K : E →ₗ[ℝ] Mat4) (hKt : ∀ w, (K w)ᵀ = -K w) :
    E →ₗ[ℝ] antiSkew J :=
  LinearMap.codRestrict (antiSkew J)
    ((2 : ℝ)⁻¹ • (K + (LinearMap.mulRight ℝ J).comp ((LinearMap.mulLeft ℝ J).comp K))) (by
    intro w
    change ((2 : ℝ)⁻¹ • (K w + J * K w * J))ᵀ = -((2 : ℝ)⁻¹ • (K w + J * K w * J)) ∧
      ((2 : ℝ)⁻¹ • (K w + J * K w * J)) * J = -(J * ((2 : ℝ)⁻¹ • (K w + J * K w * J)))
    constructor
    · rw [transpose_smul, transpose_add, transpose_mul, transpose_mul, hJt, hKt, ← smul_neg]
      congr 1
      noncomm_ring
    · rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_neg]
      have hright : (K w + J * K w * J) * J = K w * J - J * K w := by
        rw [add_mul, mul_assoc (J * K w), hJ₂, mul_neg, mul_one, sub_eq_add_neg]
      have hleft : J * (K w + J * K w * J) = J * K w - K w * J := by
        rw [mul_add, ← mul_assoc, ← mul_assoc J J, hJ₂, neg_mul, one_mul, neg_mul,
          sub_eq_add_neg]
      rw [hright, hleft, neg_sub])

private theorem antiPart_eq_zero_iff (J : Mat4) (hJt : Jᵀ = -J) (hJ₂ : J * J = -1)
    (K : E →ₗ[ℝ] Mat4) (hKt : ∀ w, (K w)ᵀ = -K w) (w : E) :
    antiPart J hJt hJ₂ K hKt w = 0 ↔ K w * J = J * K w := by
  constructor
  · intro hw
    have h := congrArg Subtype.val hw
    change (2 : ℝ)⁻¹ • (K w + J * K w * J) = 0 at h
    have hsum := (smul_eq_zero.mp h).resolve_left (by norm_num)
    have hright := congrArg (fun A : Mat4 => A * J) hsum
    rw [add_mul, mul_assoc (J * K w), hJ₂, mul_neg, mul_one, zero_mul,
      ← sub_eq_add_neg, sub_eq_zero] at hright
    exact hright
  · intro hw
    apply Subtype.ext
    change (2 : ℝ)⁻¹ • (K w + J * K w * J) = 0
    rw [mul_assoc, hw, ← mul_assoc, hJ₂, neg_mul, one_mul, add_neg_cancel, smul_zero]

end Coefficients

private theorem exists_unit_commuting_in_orthogonal_complement
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hE : 5 ≤ Module.finrank ℝ E) (a z : E)
    (K : E →ₗ[ℝ] Mat4) (hKt : ∀ w, (K w)ᵀ = -K w) :
    ∃ w : E, w ∈ (Submodule.span ℝ ({a, z} : Set E))ᗮ ∧ ‖w‖ = 1 ∧
      K w * standardJ = standardJ * K w ∧ (standardJᵀ * K w).IsSymm := by
  let U := Submodule.span ℝ ({a, z} : Set E)
  have hU : Module.finrank ℝ U ≤ 2 := by
    classical
    refine (finrank_span_le_card (R := ℝ) ({a, z} : Set E)).trans ?_
    simpa [Set.toFinset_insert] using Finset.card_insert_le a {z}
  have hdim : 2 < Module.finrank ℝ Uᗮ := by
    have := U.finrank_add_finrank_orthogonal
    omega
  let P := antiPart standardJ standardJ_transpose standardJ_sq K hKt
  obtain ⟨w, hw, hwker⟩ := exists_unit_kernel_of_finrank_lt
    (P.comp Uᗮ.subtype) (by rwa [finrank_antiSkew_standardJ])
  have hc : K (w : E) * standardJ = standardJ * K (w : E) :=
    (antiPart_eq_zero_iff standardJ standardJ_transpose standardJ_sq K hKt w).mp hwker
  refine ⟨w, w.property, hw, hc, ?_⟩
  change (standardJᵀ * K (w : E))ᵀ = standardJᵀ * K (w : E)
  rw [transpose_mul, transpose_transpose, hKt, standardJ_transpose, neg_mul, neg_mul, hc]

/-- The coefficient space and conclusion used in the five-by-five pencil. -/
private theorem exists_unit_commuting_fin5
    (a z : EuclideanSpace ℝ (Fin 5)) (K : EuclideanSpace ℝ (Fin 5) →ₗ[ℝ] Mat4)
    (hKt : ∀ w, (K w)ᵀ = -K w) :
    ∃ w : EuclideanSpace ℝ (Fin 5), ‖w‖ = 1 ∧ ⟪a, w⟫ = 0 ∧ ⟪z, w⟫ = 0 ∧
      K w * standardJ = standardJ * K w ∧ (standardJᵀ * K w).IsSymm := by
  obtain ⟨w, hw, hnorm, hc, hs⟩ := exists_unit_commuting_in_orthogonal_complement
    (by rw [finrank_euclideanSpace_fin]) a z K hKt
  have horth := ((Submodule.span ℝ ({a, z} : Set _)).mem_orthogonal w).mp hw
  exact ⟨w, hnorm, horth a (Submodule.subset_span (by simp)),
    horth z (Submodule.subset_span (by simp)), hc, hs⟩

end SkewAnticommutant

end

section

open Matrix SkewAnticommutant
open scoped Matrix RealInnerProductSpace Matrix.Norms.Frobenius

namespace PolarCommuting

private theorem symmetric_transpose_mul_of_commute {n : Type*} [Fintype n]
    {J K : Matrix n n ℝ} (hJ : Jᵀ = -J) (hK : Kᵀ = -K) (hc : Commute J K) :
    (Jᵀ * K).IsSymm := by
  change (Jᵀ * K)ᵀ = Jᵀ * K
  rw [transpose_mul, transpose_transpose, hJ, hK, neg_mul, neg_mul, hc.eq]

theorem frobenius_sq_eq_trace {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp [Matrix.trace, Matrix.mul_apply, Real.norm_eq_abs, pow_two]
  exact Finset.sum_comm

private theorem frobenius_sq_eq_sum_eigenvalues_sq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    ‖A‖ ^ 2 = ∑ i, (hA.eigenvalues i) ^ 2 := by
  let U : Matrix n n ℝ := hA.eigenvectorUnitary
  let D : Matrix n n ℝ := diagonal hA.eigenvalues
  have hU : Uᵀ * U = 1 := by
    simpa only [U, ← conjTranspose_eq_transpose_of_trivial, star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hdiag : A = U * D * Uᵀ := by
    simpa [U, D, Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using hA.spectral_theorem
  have hs : Aᵀ = A := hA.isSymm
  rw [frobenius_sq_eq_trace, hs]
  calc
    (A * A).trace = (U * (D * D) * Uᵀ).trace := by
      rw [hdiag]
      simp only [mul_assoc, ← mul_assoc Uᵀ U, hU, one_mul]
    _ = (D * D).trace := by rw [trace_mul_cycle, ← mul_assoc, hU, one_mul]
    _ = ∑ i, (hA.eigenvalues i) ^ 2 := by
      simp [D, diagonal_mul_diagonal, trace_diagonal, pow_two]

private theorem trace_eq_sum_basis_pairings {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) {H : Matrix n n ℝ} (hH : H.IsHermitian) :
    (∑ i, (hH.eigenvectorBasis i).ofLp ⬝ᵥ A *ᵥ (hH.eigenvectorBasis i).ofLp) = A.trace := by
  let U : Matrix n n ℝ := hH.eigenvectorUnitary
  have hU : U * Uᵀ = 1 := by
    simpa only [U, Unitary.coe_star, ← conjTranspose_eq_transpose_of_trivial,
      star_eq_conjTranspose] using Unitary.coe_mul_star_self hH.eigenvectorUnitary
  calc
    _ = (Uᵀ * (A * U)).trace := by
      refine Finset.sum_congr rfl fun i _ => ?_
      change _ = (Uᵀ * (A * U)) i i
      change _ = U.col i ⬝ᵥ (A * U).col i
      rw [col_mul_eq_mulVec_col, IsHermitian.eigenvectorUnitary_col_eq]
    _ = A.trace := by rw [trace_mul_comm, mul_assoc, hU, mul_one]

private def pairing {E : Type*} [AddCommGroup E] [Module ℝ E] (J : Mat4)
    (K : E →ₗ[ℝ] Mat4) (x : EuclideanSpace ℝ (Fin 4)) : E →ₗ[ℝ] ℝ where
  toFun z := (J *ᵥ x.ofLp) ⬝ᵥ (K z *ᵥ x.ofLp)
  map_add' a b := by simp [add_mulVec, dotProduct_add]
  map_smul' c a := by simp [smul_mulVec, dotProduct_smul, smul_eq_mul]

noncomputable def skewPart {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : E →ₗ[ℝ] Mat4) : E →ₗ[ℝ] Mat4 :=
  (1 / 2 : ℝ) • (A - (transposeLinearEquiv (Fin 4) (Fin 4) ℝ ℝ).toLinearMap.comp A)

private theorem skewPart_transpose {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : E →ₗ[ℝ] Mat4) (u : E) : (skewPart A u)ᵀ = -skewPart A u := by
  change ((1 / 2 : ℝ) • (A u - (A u)ᵀ))ᵀ = -((1 / 2 : ℝ) • (A u - (A u)ᵀ))
  rw [transpose_smul, transpose_sub, transpose_transpose, ← smul_neg, neg_sub]

private theorem norm_eq_one_of_dot_self_eq_one (x : EuclideanSpace ℝ (Fin 4)) :
    x.ofLp ⬝ᵥ x.ofLp = 1 → ‖x‖ = 1 := by
  intro h
  have hs : ‖x‖ ^ 2 = 1 := by
    exact (real_inner_self_eq_norm_sq x).symm.trans (by
      simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using h)
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_one] using congrArg Real.sqrt hs

private theorem pairing_cap_of_retained_contraction
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : Mat4) (hJ : Jᵀ * J = 1) (A : E →ₗ[ℝ] Mat4)
    (hcap : ∀ (u : E) (x : EuclideanSpace ℝ (Fin 4)),
      ‖toEuclideanLin (A u) x‖ ≤ ‖u‖ * ‖x‖)
    (x : EuclideanSpace ℝ (Fin 4)) (hx : ‖x‖ = 1) (u : E) :
    |pairing J (skewPart A) x u| ≤ ‖u‖ := by
  let y : EuclideanSpace ℝ (Fin 4) := toEuclideanLin J x
  have hy_dot : y.ofLp ⬝ᵥ y.ofLp = 1 := by
    change (J *ᵥ x.ofLp) ⬝ᵥ (J *ᵥ x.ofLp) = 1
    rw [← dotProduct_transpose_mulVec J x.ofLp (J *ᵥ x.ofLp), mulVec_mulVec, hJ, one_mulVec]
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hx, one_pow] using
      real_inner_self_eq_norm_sq x
  have hy := norm_eq_one_of_dot_self_eq_one y hy_dot
  have hb (p q : EuclideanSpace ℝ (Fin 4)) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
      |p.ofLp ⬝ᵥ (A u *ᵥ q.ofLp)| ≤ ‖u‖ := by
    have h := (abs_real_inner_le_norm (toEuclideanLin (A u) q) p)
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hp, mul_one] at h
    exact h.trans (by simpa only [hq, mul_one] using hcap u q)
  have heq : pairing J (skewPart A) x u =
      (1 / 2 : ℝ) * (y.ofLp ⬝ᵥ (A u *ᵥ x.ofLp) - x.ofLp ⬝ᵥ (A u *ᵥ y.ofLp)) := by
    change y.ofLp ⬝ᵥ (((1 / 2 : ℝ) • (A u - (A u)ᵀ)) *ᵥ x.ofLp) = _
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, sub_mulVec, dotProduct_sub,
      dotProduct_transpose_mulVec]
  rw [heq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have h := (abs_sub (y.ofLp ⬝ᵥ (A u *ᵥ x.ofLp)) (x.ofLp ⬝ᵥ (A u *ᵥ y.ofLp))).trans
    (add_le_add (hb y x hy hx) (hb x y hx hy))
  linarith only [h]

private theorem pairing_apply_transpose {E : Type*} [AddCommGroup E] [Module ℝ E]
    (J : Mat4) (K : E →ₗ[ℝ] Mat4) (x : EuclideanSpace ℝ (Fin 4)) (z : E) :
    pairing J K x z = x.ofLp ⬝ᵥ ((Jᵀ * K z) *ᵥ x.ofLp) := by
  rw [← mulVec_mulVec, dotProduct_transpose_mulVec, dotProduct_comm]
  rfl

private theorem pairing_eq_eigenvalue {E : Type*} [AddCommGroup E] [Module ℝ E]
    (J : Mat4) (K : E →ₗ[ℝ] Mat4) (w : E) (h : (Jᵀ * K w).IsHermitian) (i : Fin 4) :
    pairing J K (h.eigenvectorBasis i) w = h.eigenvalues i := by
  rw [pairing_apply_transpose]
  simpa using (h.eigenvalues_eq i).symm

private theorem frobenius_sq_le_of_commute
    (J : Mat4) (hJ : Jᵀ = -J) (hJJ : J * Jᵀ = 1)
    (K : EuclideanSpace ℝ (Fin 5) →ₗ[ℝ] Mat4) (z w : EuclideanSpace ℝ (Fin 5))
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hzw : ⟪z, w⟫ = 0)
    (hK : (K w)ᵀ = -K w) (hc : Commute J (K w))
    (hcap : ∀ x : EuclideanSpace ℝ (Fin 4), ‖x‖ = 1 →
      ∀ u, |pairing J K x u| ≤ ‖u‖) :
    ‖K w‖ ^ 2 ≤ 4 - (Jᵀ * K z).trace ^ 2 / 4 := by
  have hH := isHermitian_iff_isSymm.mpr (symmetric_transpose_mul_of_commute hJ hK hc)
  let p : Fin 4 → EuclideanSpace ℝ (Fin 5) →ₗ[ℝ] ℝ :=
    fun i => pairing J K (hH.eigenvectorBasis i)
  have hp := scalar_bessel_trace_bound
    z w hz hw hzw p (fun i u => hcap _ (hH.eigenvectorBasis.orthonormal.1 i) u)
  have henergy : ‖K w‖ ^ 2 = ‖Jᵀ * K w‖ ^ 2 := by
    simp only [frobenius_sq_eq_trace, transpose_mul, transpose_transpose, ← mul_assoc]
    rw [mul_assoc (K w)ᵀ J Jᵀ, hJJ, mul_one]
  have htrace : (∑ i, p i z) = (Jᵀ * K z).trace := by
    simpa only [p, pairing_apply_transpose] using
      trace_eq_sum_basis_pairings (Jᵀ * K z) hH
  rw [henergy, frobenius_sq_eq_sum_eigenvalues_sq hH, ← htrace]
  simpa only [p, pairing_eq_eigenvalue J K w hH] using hp

private theorem conjugate_mul (Q A B : Mat4) (hQ : Q * Qᵀ = 1) :
    (Qᵀ * A * Q) * (Qᵀ * B * Q) = Qᵀ * (A * B) * Q := by
  simp only [mul_assoc, ← mul_assoc Q Qᵀ, hQ, one_mul]

private theorem exists_unit_commuting_of_frame (J Q : Mat4)
    (hQt : Q * Qᵀ = 1) (hframe : Qᵀ * J * Q = standardJ)
    (a z : EuclideanSpace ℝ (Fin 5)) (K : EuclideanSpace ℝ (Fin 5) →ₗ[ℝ] Mat4)
    (hK : ∀ u, (K u)ᵀ = -K u) :
    ∃ w : EuclideanSpace ℝ (Fin 5), ‖w‖ = 1 ∧ ⟪a, w⟫ = 0 ∧ ⟪z, w⟫ = 0 ∧
      Commute J (K w) := by
  let K' := (LinearMap.mulRight ℝ Q).comp ((LinearMap.mulLeft ℝ Qᵀ).comp K)
  have hK' (u : EuclideanSpace ℝ (Fin 5)) : (K' u)ᵀ = -K' u := by
    change (Qᵀ * K u * Q)ᵀ = -(Qᵀ * K u * Q)
    rw [transpose_mul, transpose_mul, transpose_transpose, hK, neg_mul, mul_neg, mul_assoc]
  obtain ⟨w, hn, ha, hz, hc, _⟩ := exists_unit_commuting_fin5 a z K' hK'
  change (Qᵀ * K w * Q) * standardJ = standardJ * (Qᵀ * K w * Q) at hc
  rw [← hframe, conjugate_mul Q _ _ hQt, conjugate_mul Q _ _ hQt] at hc
  have heq := congrArg (fun A : Mat4 => Q * A * Qᵀ) hc
  have cancel (A : Mat4) : Q * (Qᵀ * A * Q) * Qᵀ = A := by
    rw [← mul_assoc Q, ← mul_assoc Q, hQt, one_mul, mul_assoc, hQt, mul_one]
  simp only [cancel] at heq
  exact ⟨w, hn, ha, hz, heq.symm⟩

private theorem skew_complex_structure_frame (J : Mat4) (hJ : Jᵀ = -J)
    (hJ₂ : J * J = -1) : ∃ Q : Mat4, Q * Qᵀ = 1 ∧ Qᵀ * J * Q = standardJ := by
  let T : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) := toEuclideanLin J
  have hT (x : EuclideanSpace ℝ (Fin 4)) : (T x).ofLp = J *ᵥ x.ofLp := rfl
  have hT₂ (x : EuclideanSpace ℝ (Fin 4)) : T (T x) = -x := by
    apply WithLp.ofLp_injective
    rw [hT, hT, mulVec_mulVec, hJ₂, neg_mulVec, one_mulVec]
    rfl
  have hskew (x y : EuclideanSpace ℝ (Fin 4)) : ⟪T x, y⟫ = -⟪x, T y⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, hT]
    rw [dotProduct_comm (J *ᵥ y.ofLp) x.ofLp, ← dotProduct_transpose_mulVec J y.ofLp x.ofLp,
      hJ, neg_mulVec, dotProduct_neg, neg_neg]
  have hdiag (x : EuclideanSpace ℝ (Fin 4)) : ⟪x, T x⟫ = 0 := by
    linarith only [hskew x x, real_inner_comm (T x) x]
  have hiso (x y : EuclideanSpace ℝ (Fin 4)) : ⟪T x, T y⟫ = ⟪x, y⟫ := by
    rw [hskew, hT₂, inner_neg_right, neg_neg]
  have hTnorm (x : EuclideanSpace ℝ (Fin 4)) : ‖T x‖ = ‖x‖ := by
    have h := hiso x x
    simp only [real_inner_self_eq_norm_sq] at h
    simpa only [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt h
  let x := EuclideanSpace.basisFun (Fin 4) ℝ 0
  have hx : ‖x‖ = 1 := (EuclideanSpace.basisFun (Fin 4) ℝ).orthonormal.1 0
  let V := Submodule.span ℝ ({x, T x} : Set (EuclideanSpace ℝ (Fin 4)))
  have hV : Module.finrank ℝ V ≤ 2 := by
    classical
    refine (finrank_span_le_card (R := ℝ) ({x, T x} : Set _)).trans ?_
    simpa [Set.toFinset_insert] using Finset.card_insert_le x {T x}
  have hdim : 0 < Module.finrank ℝ Vᗮ := by
    have h := V.finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace_fin] at h
    omega
  obtain ⟨y, hy, _⟩ := exists_unit_kernel_of_finrank_lt
    (0 : Vᗮ →ₗ[ℝ] (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 4)))) (by simpa using hdim)
  let y₀ : EuclideanSpace ℝ (Fin 4) := y
  have hy₀ : ‖y₀‖ = 1 := hy
  have hyx : ⟪x, y₀⟫ = 0 :=
    (V.mem_orthogonal _).mp y.property x (Submodule.subset_span (by simp))
  have hyTx : ⟪T x, y₀⟫ = 0 :=
    (V.mem_orthogonal _).mp y.property (T x) (Submodule.subset_span (by simp))
  have hxTy : ⟪x, T y₀⟫ = 0 := by
    simpa [hyTx] using (hskew x y₀).symm
  let v : Fin 4 → EuclideanSpace ℝ (Fin 4) := ![x, y₀, T x, T y₀]
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [v, hdiag, hiso, hx, hy₀, hyx, hyTx, hxTy, hTnorm,
        show ⟪y₀, x⟫ = 0 by rwa [real_inner_comm],
        show ⟪y₀, T x⟫ = 0 by rwa [real_inner_comm],
        show ⟪T y₀, x⟫ = 0 by rwa [real_inner_comm],
        show ⟪T x, x⟫ = 0 by rw [real_inner_comm, hdiag],
        show ⟪T y₀, y₀⟫ = 0 by rw [real_inner_comm, hdiag]]
  let Q : Mat4 := of fun i j => (v j).ofLp i
  have hQ : Qᵀ * Q = 1 := by
    ext i j
    change (v i).ofLp ⬝ᵥ (v j).ofLp = (1 : Mat4) i j
    rw [one_apply, dotProduct_comm, ← star_trivial (v i).ofLp,
      ← EuclideanSpace.inner_eq_star_dotProduct]
    exact orthonormal_iff_ite.mp hv i j
  have hQt := (mem_orthogonalGroup_iff (Fin 4) ℝ).mp
    ((mem_orthogonalGroup_iff' (Fin 4) ℝ).mpr hQ)
  have hinter : J * Q = Q * standardJ := by
    have hcol (j : Fin 4) : (J * Q).col j = (Q * standardJ).col j := by
      rw [col_mul_eq_mulVec_col]
      change (T (v j)).ofLp = _
      funext i
      change (T (v j)).ofLp i = ∑ k, (v k).ofLp i * standardJ k j
      fin_cases j <;> simp [Fin.sum_univ_four, standardJ, v, hT₂]
    ext i j
    exact congrFun (hcol j) i
  exact ⟨Q, hQt, by rw [mul_assoc, hinter, ← mul_assoc, hQ, one_mul]⟩

private theorem exists_unit_commuting_with_bessel_bound
    (J : Mat4) (hJ : Jᵀ = -J) (hJ₂ : J * J = -1)
    (a z : EuclideanSpace ℝ (Fin 5)) (hz : ‖z‖ = 1)
    (K : EuclideanSpace ℝ (Fin 5) →ₗ[ℝ] Mat4) (hK : ∀ u, (K u)ᵀ = -K u)
    (hcap : ∀ x : EuclideanSpace ℝ (Fin 4), ‖x‖ = 1 →
      ∀ u, |pairing J K x u| ≤ ‖u‖) :
    ∃ w : EuclideanSpace ℝ (Fin 5), ‖w‖ = 1 ∧ ⟪a, w⟫ = 0 ∧ ⟪z, w⟫ = 0 ∧
      Commute J (K w) ∧ (Jᵀ * K w).IsSymm ∧
      ‖K w‖ ^ 2 ≤ 4 - (Jᵀ * K z).trace ^ 2 / 4 := by
  obtain ⟨Q, hQ, hframe⟩ := skew_complex_structure_frame J hJ hJ₂
  obtain ⟨w, hn, ha, hzw, hc⟩ := exists_unit_commuting_of_frame J Q hQ hframe a z K hK
  have hJJ : J * Jᵀ = 1 := by rw [hJ, mul_neg, hJ₂, neg_neg]
  exact ⟨w, hn, ha, hzw, hc, symmetric_transpose_mul_of_commute hJ (hK w) hc,
    frobenius_sq_le_of_commute J hJ hJJ K z w hz hn hzw (hK w) hc hcap⟩

private theorem exists_unit_commuting_with_bessel_bound_of_retained_contraction
    (J : Mat4) (hJ : Jᵀ = -J) (hJ₂ : J * J = -1)
    (a z : EuclideanSpace ℝ (Fin 5)) (hz : ‖z‖ = 1)
    (A : EuclideanSpace ℝ (Fin 5) →ₗ[ℝ] Mat4)
    (hcap : ∀ (u : EuclideanSpace ℝ (Fin 5)) (x : EuclideanSpace ℝ (Fin 4)),
      ‖toEuclideanLin (A u) x‖ ≤ ‖u‖ * ‖x‖) :
    ∃ w : EuclideanSpace ℝ (Fin 5), ‖w‖ = 1 ∧ ⟪a, w⟫ = 0 ∧ ⟪z, w⟫ = 0 ∧
      Commute J (skewPart A w) ∧ (Jᵀ * skewPart A w).IsSymm ∧
      ‖skewPart A w‖ ^ 2 ≤ 4 - (Jᵀ * skewPart A z).trace ^ 2 / 4 := by
  have horth : Jᵀ * J = 1 := by rw [hJ, neg_mul, hJ₂, neg_neg]
  exact exists_unit_commuting_with_bessel_bound J hJ hJ₂ a z hz (skewPart A)
    (skewPart_transpose A) (pairing_cap_of_retained_contraction J horth A hcap)

private theorem retained_contraction_of_sq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (A : E →ₗ[ℝ] Mat4)
    (hcap : ∀ (u : E) (x : Fin 4 → ℝ),
      (A u *ᵥ x) ⬝ᵥ (A u *ᵥ x) ≤ ‖u‖ ^ 2 * (x ⬝ᵥ x))
    (u : E) (x : EuclideanSpace ℝ (Fin 4)) :
    ‖toEuclideanLin (A u) x‖ ≤ ‖u‖ * ‖x‖ := by
  have h (y : EuclideanSpace ℝ (Fin 4)) : ‖y‖ ^ 2 = y.ofLp ⬝ᵥ y.ofLp := by
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using
      (real_inner_self_eq_norm_sq y).symm
  have hs : ‖toEuclideanLin (A u) x‖ ^ 2 ≤ (‖u‖ * ‖x‖) ^ 2 := by
    rw [mul_pow, h, h]
    exact hcap u x.ofLp
  simpa only [Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))] using Real.sqrt_le_sqrt hs

open scoped MatrixOrder in
/-- The orthogonal factor of a nonsingular real skew matrix is a skew complex structure. -/
private theorem exists_skew_polar (B : Mat4) (ht : Bᵀ = -B) (hu : IsUnit B) :
    ∃ J : Mat4, Jᵀ = -J ∧ J * J = -1 ∧ Jᵀ * B = CFC.abs B := by
  have hB : star B = -B := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using ht
  have hnorm : IsStarNormal B := by
    rw [isStarNormal_iff, hB]
    exact (Commute.refl B).neg_left
  have hP : IsUnit (CFC.abs B) := by
    exact (CFC.isUnit_sqrt_iff (star B * B) (star_mul_self_nonneg B)).mpr (hu.star.mul hu)
  obtain ⟨p, hp⟩ := hP
  have hps : star (p : Mat4) = (p : Mat4) := by
    rw [hp]
    exact (isHermitian_iff_isSelfAdjoint.mp
      (nonneg_iff_posSemidef.mp (CFC.abs_nonneg B)).isHermitian).star_eq
  have hpi : star (↑p⁻¹ : Mat4) = (↑p⁻¹ : Mat4) := by
    have h := congrArg star (p.mul_inv)
    rw [star_mul, hps, star_one] at h
    calc
      _ = (star (↑p⁻¹ : Mat4) * (p : Mat4)) * ↑p⁻¹ := by
        rw [mul_assoc, p.mul_inv, mul_one]
      _ = _ := by rw [h, one_mul]
  have hc : Commute B (↑p⁻¹ : Mat4) := by
    apply Commute.units_inv_right
    rw [hp]
    exact (CFC.commute_abs_self B hnorm).symm
  let J : Mat4 := B * ↑p⁻¹
  have hJ : star J = -J := by
    change star (B * (↑p⁻¹ : Mat4)) = -(B * (↑p⁻¹ : Mat4))
    rw [star_mul, hB, hpi, mul_neg, ← hc.eq]
  have hJJ : star J * J = 1 := by
    have hs : star B * B = (p : Mat4) * (p : Mat4) := by
      rw [hp, CFC.abs_mul_abs]
    simp only [J, star_mul, hpi, mul_assoc]
    rw [← mul_assoc (star B), hs, mul_assoc (p : Mat4), p.mul_inv, mul_one, p.inv_mul]
  have hJ₂ : J * J = -1 := by
    rw [hJ, neg_mul] at hJJ
    exact neg_eq_iff_eq_neg.mp hJJ
  have hJp : J * (p : Mat4) = B := by
    change B * (↑p⁻¹ : Mat4) * (p : Mat4) = B
    rw [mul_assoc, p.inv_mul, mul_one]
  have hre : star J * B = CFC.abs B := by
    calc
      star J * B = star J * (J * (p : Mat4)) := congrArg (star J * ·) hJp.symm
      _ = CFC.abs B := by rw [← mul_assoc, hJJ, one_mul, hp]
  exact ⟨J, by simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hJ,
    hJ₂, by simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hre⟩

open scoped MatrixOrder in
theorem exists_polar_unit_commuting_with_bessel_bound
    (a z : EuclideanSpace ℝ (Fin 5)) (hz : ‖z‖ = 1)
    (A : EuclideanSpace ℝ (Fin 5) →ₗ[ℝ] Mat4) (hu : IsUnit (skewPart A z))
    (hcap : ∀ (u : EuclideanSpace ℝ (Fin 5)) (x : EuclideanSpace ℝ (Fin 4)),
      ‖toEuclideanLin (A u) x‖ ≤ ‖u‖ * ‖x‖) :
    ∃ (J : Mat4) (w : EuclideanSpace ℝ (Fin 5)),
      Jᵀ = -J ∧ J * J = -1 ∧ Jᵀ * skewPart A z = CFC.abs (skewPart A z) ∧
      ‖w‖ = 1 ∧ ⟪a, w⟫ = 0 ∧ ⟪z, w⟫ = 0 ∧
      Commute J (skewPart A w) ∧ (Jᵀ * skewPart A w).IsSymm ∧
      ‖skewPart A w‖ ^ 2 ≤ 4 - (CFC.abs (skewPart A z)).trace ^ 2 / 4 := by
  obtain ⟨J, hJ, hJ₂, hpol⟩ := exists_skew_polar (skewPart A z) (skewPart_transpose A z) hu
  obtain ⟨w, hn, ha, hzw, hc, hs, hb⟩ :=
    exists_unit_commuting_with_bessel_bound_of_retained_contraction J hJ hJ₂ a z hz A hcap
  exact ⟨J, w, hJ, hJ₂, hpol, hn, ha, hzw, hc, hs, hpol ▸ hb⟩

end PolarCommuting

end

section

open Matrix
open scoped Matrix MatrixOrder InnerProductSpace RealInnerProductSpace

namespace RetainedSkew

open SkewBlock

private theorem gram_defect_of_contraction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℝ)
    (hK : ∀ x, ‖K.toEuclideanLin x‖ ≤ ‖x‖) : (1 - Kᵀ * K).PosSemidef := by
  refine (posSemidef_iff_dotProduct_mulVec).mpr ⟨(isHermitian_one).sub
    (SkewBlock.gramHermitian K), fun x => ?_⟩
  have hs (y : EuclideanSpace ℝ ι) : y.ofLp ⬝ᵥ y.ofLp = ‖y‖ ^ 2 := by
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using
      real_inner_self_eq_norm_sq y
  let y : EuclideanSpace ℝ ι := WithLp.toLp 2 x
  change 0 ≤ y.ofLp ⬝ᵥ ((1 - Kᵀ * K) *ᵥ y.ofLp)
  rw [sub_mulVec, one_mulVec, dotProduct_sub, ← mulVec_mulVec,
    dotProduct_transpose_mulVec, hs y]
  change 0 ≤ ‖y‖ ^ 2 - (K.toEuclideanLin y).ofLp ⬝ᵥ (K.toEuclideanLin y).ofLp
  rw [hs]
  exact sub_nonneg.mpr ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hK y))

private theorem singularValues_le_one_of_gram_defect {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℝ) (hK : (1 - Kᵀ * K).PosSemidef) (i : Fin (Fintype.card ι)) :
    K.toEuclideanLin.singularValues i ≤ 1 := by
  let T := K.toEuclideanLin
  let hS := T.isSymmetric_adjoint_comp_self
  let x := hS.eigenvectorBasis finrank_euclideanSpace i
  have hx : ‖x‖ = 1 := (hS.eigenvectorBasis finrank_euclideanSpace).norm_eq_one i
  have hgram : (Kᵀ * K).toEuclideanLin = T.adjoint ∘ₗ T := by
    rw [← toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial]
    exact toLpLin_mul_same _ _ _
  have hev : (Kᵀ * K).toEuclideanLin x = T.singularValues i ^ 2 • x := by
    rw [hgram, T.sq_singularValues_fin finrank_euclideanSpace]
    exact hS.apply_eigenvectorBasis finrank_euclideanSpace i
  have h := hK.dotProduct_mulVec_nonneg x.ofLp
  rw [star_trivial, sub_mulVec, one_mulVec, dotProduct_sub] at h
  change 0 ≤ x.ofLp ⬝ᵥ x.ofLp - x.ofLp ⬝ᵥ ((Kᵀ * K).toEuclideanLin x).ofLp at h
  rw [hev] at h
  have hd : x.ofLp ⬝ᵥ x.ofLp = 1 := by
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hx, one_pow] using
      real_inner_self_eq_norm_sq x
  change 0 ≤ x.ofLp ⬝ᵥ x.ofLp - x.ofLp ⬝ᵥ ((T.singularValues i ^ 2) • x.ofLp) at h
  rw [dotProduct_smul, hd, smul_eq_mul, mul_one] at h
  apply (sq_le_sq₀ (T.singularValues_nonneg i) zero_le_one).mp
  linarith

private theorem skew_contraction (X : Matrix (Fin 4) (Fin 4) ℝ)
    (hX : ∀ x, ‖X.toEuclideanLin x‖ ≤ ‖x‖) (x : EuclideanSpace ℝ (Fin 4)) :
    ‖((1 / 2 : ℝ) • (X - Xᵀ)).toEuclideanLin x‖ ≤ ‖x‖ := by
  let T := X.toEuclideanLin.toContinuousLinearMap
  have hT : ‖T‖ ≤ 1 := T.opNorm_le_bound zero_le_one
    (fun y => by rw [one_mul]; exact hX y)
  have ht : ‖Xᵀ.toEuclideanLin x‖ ≤ ‖x‖ := by
    rw [← conjTranspose_eq_transpose_of_trivial, toEuclideanLin_conjTranspose_eq_adjoint]
    change ‖ContinuousLinearMap.adjoint T x‖ ≤ ‖x‖
    calc
      _ ≤ ‖ContinuousLinearMap.adjoint T‖ * ‖x‖ := (ContinuousLinearMap.adjoint T).le_opNorm x
      _ ≤ ‖x‖ := by
        rw [LinearIsometryEquiv.norm_map]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hT (norm_nonneg x)
  rw [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  linarith only [(norm_sub_le _ _).trans (add_le_add (hX x) ht)]

/-- The retained contraction controls both singular-value inputs of the adapted-slice proof. -/
theorem singular_caps_of_adapted_slice
    (a : EuclideanSpace ℝ (Fin 5)) (ha : ‖a‖ = 1)
    (A : EuclideanSpace ℝ (Fin 5) →ₗ[ℝ] Matrix (Fin 4) (Fin 4) ℝ)
    (hcap : ∀ q x, ‖(A q).toEuclideanLin x‖ ≤ ‖q‖ * ‖x‖)
    (e : Four ≃ Fin 4) (U : Matrix (Fin 4) (Fin 4) ℝ) (hU : Uᵀ * U = 1)
    (L R : Matrix (Fin 2) (Fin 2) ℝ) :
    let B : Matrix Four Four ℝ := fromBlocks 0 (-Lᵀ) L R
    PolarCommuting.skewPart A a = U * reindex e e B * Uᵀ →
      B.toEuclideanLin.singularValues 0 ≤ 1 ∧ L.toEuclideanLin.singularValues 0 ≤ 1 := by
  intro B hblock
  let K := PolarCommuting.skewPart A a
  let C := reindex e e B
  have hK : (1 - Kᵀ * K).PosSemidef := by
    apply gram_defect_of_contraction
    intro x
    exact skew_contraction (A a) (fun y => by simpa only [ha, one_mul] using hcap a y) x
  have hC : (1 - Cᵀ * C).PosSemidef := by
    have h := hK.mul_mul_conjTranspose_same Uᵀ
    rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose] at h
    change (Uᵀ * (1 - Kᵀ * K) * U).PosSemidef at h
    change K = U * C * Uᵀ at hblock
    have hconj : Uᵀ * (U * (Cᵀ * C) * Uᵀ) * U = Cᵀ * C := by
      calc
        _ = (Uᵀ * U) * (Cᵀ * C) * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hU, one_mul, mul_one]
    rwa [hblock, SkewBlock.gram_conjugation _ _ hU, mul_sub, sub_mul, mul_one,
      hconj, hU] at h
  have hB : (1 - Bᵀ * B).PosSemidef := by
    let f := reindexAlgEquiv ℝ ℝ e
    have hf : f (1 - Bᵀ * B) = 1 - Cᵀ * C := by
      rw [map_sub, map_one, map_mul]
      rfl
    have h := hC.submatrix e
    change (f.symm (1 - Cᵀ * C)).PosSemidef at h
    rwa [← hf, AlgEquiv.symm_apply_apply] at h
  have hL : (1 - Lᵀ * L).PosSemidef := by
    have h := hB.submatrix (Sum.inl : Fin 2 → Four)
    have hone : (1 : Matrix Four Four ℝ).submatrix Sum.inl Sum.inl = 1 :=
      submatrix_one _ Sum.inl_injective
    change (((1 : Matrix Four Four ℝ).submatrix Sum.inl Sum.inl) -
      (Bᵀ * B).submatrix Sum.inl Sum.inl).PosSemidef at h
    rw [hone] at h
    have hGram : (Bᵀ * B).submatrix Sum.inl Sum.inl = Lᵀ * L := by
      change (Bᵀ * B).toBlocks₁₁ = _
      simp [B, fromBlocks_transpose, fromBlocks_multiply]
    rwa [hGram] at h
  exact ⟨singularValues_le_one_of_gram_defect B hB ⟨0, by decide⟩,
    singularValues_le_one_of_gram_defect L hL ⟨0, by decide⟩⟩

end RetainedSkew

end

end D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveSkewPolar
