/- GID: D5/S3/Quantum/Information/GramGeometry/RealSkewContractionDefect
   generality: G
   mirror-B: D5/B/S3/Quantum/Information/GramGeometry/RealSkewContractionDefect
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The Frobenius defect of a real skew contraction bounds its kernel. -/

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix
open scoped BigOperators

namespace D5.S3.Quantum.Information.GramGeometry.RealSkewContractionDefect

private theorem det_skew_odd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℝ) (hskew : Kᵀ = -K) (hodd : Odd (Fintype.card ι)) :
    K.det = 0 := by
  have h : K.det = -K.det := calc
    K.det = Kᵀ.det := (Matrix.det_transpose K).symm
    _ = (-K).det := congrArg Matrix.det hskew
    _ = -K.det := by rw [Matrix.det_neg, hodd.neg_one_pow, neg_one_mul]
  linarith

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem eigenvalue_le_one {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (hcontract : ((1 : Matrix ι ι ℝ) - A).PosSemidef) (i : ι) :
    hA.eigenvalues i ≤ 1 := by
  let v : ι → ℝ := ⇑(hA.eigenvectorBasis i)
  have hnorm : v ⬝ᵥ v = 1 := by
    have h := hA.eigenvectorBasis.orthonormal.1 i
    have he : inner ℝ (hA.eigenvectorBasis i) (hA.eigenvectorBasis i) = 1 := by
      rw [inner_self_eq_norm_sq_to_K, h]
      norm_num
    simpa only [v, EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using he
  have hv : A *ᵥ v = (hA.eigenvalues i) • v := hA.mulVec_eigenvectorBasis i
  have h := hcontract.dotProduct_mulVec_nonneg v
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub,
    hv, dotProduct_smul, smul_eq_mul, hnorm, mul_one] at h
  linarith

/-- The squared Frobenius norm of a real contraction is bounded by its rank. -/
private theorem frobenius_sq_le_rank (K : Matrix ι ι ℝ)
    (hcontract : ((1 : Matrix ι ι ℝ) - Kᵀ * K).PosSemidef) :
    (Kᵀ * K).trace ≤ K.rank := by
  classical
  let G := Kᵀ * K
  have hG : G.IsHermitian := by
    simpa only [G, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_conjTranspose_mul_self K
  let e := hG.eigenvalues
  have htrace : G.trace = ∑ i, e i := hG.trace_eq_sum_eigenvalues
  have hrank : G.rank = Fintype.card {i // e i ≠ 0} := hG.rank_eq_card_non_zero_eigs
  have hk : G.rank = K.rank := Matrix.rank_transpose_mul_self K
  change G.trace ≤ K.rank
  rw [← hk, htrace, hrank, Fintype.card_subtype]
  calc
    _ ≤ ∑ i : ι, (if e i ≠ 0 then (1 : ℝ) else 0) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases h : e i = 0
      · simp [h]
      · rw [ite_eq_left h]
        exact eigenvalue_le_one hG hcontract i
    _ = _ := by
      rw [← Finset.sum_filter]
      simp

/-- The trace of the Schur defect is at least the kernel dimension. -/
private theorem kernel_dim_le_frobenius_deficit (K : Matrix ι ι ℝ)
    (hcontract : ((1 : Matrix ι ι ℝ) - Kᵀ * K).PosSemidef) :
    (Module.finrank ℝ K.mulVecLin.ker : ℝ) ≤
      ((1 : Matrix ι ι ℝ) - Kᵀ * K).trace := by
  have hN : K.rank + Module.finrank ℝ K.mulVecLin.ker = Fintype.card ι := by
    simpa only [Matrix.rank, Module.finrank_fintype_fun_eq_card] using
      K.mulVecLin.finrank_range_add_finrank_ker
  have hNReal : (K.rank : ℝ) + (Module.finrank ℝ K.mulVecLin.ker : ℝ) =
      Fintype.card ι := by exact_mod_cast hN
  rw [Matrix.trace_sub, Matrix.trace_one]
  linarith [frobenius_sq_le_rank K hcontract]



/-- A singular real skew matrix of even order has kernel dimension at least two.
Delete a coordinate on which a first null vector is nonzero. The odd principal
minor is singular, and its null vector extends to an independent null vector. -/
private theorem two_le_kernel_dim_of_even_singular_skew (K : Matrix ι ι ℝ)
    (hskew : Kᵀ = -K) (heven : Even (Fintype.card ι)) (hsing : K.det = 0) :
    2 ≤ Module.finrank ℝ K.mulVecLin.ker := by
  obtain ⟨v, hv, hvK⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hsing
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  change v i ≠ 0 at hi
  let J := {j : ι // j ≠ i}
  let M : Matrix J J ℝ := K.submatrix Subtype.val Subtype.val
  have hMskew : Mᵀ = -M := by
    dsimp only [M]
    rw [Matrix.transpose_submatrix, hskew]
    rfl
  have hcard : Fintype.card J = Fintype.card ι - 1 := by
    dsimp only [J]
    rw [Fintype.card_subtype_compl (fun j : ι => j = i), Fintype.card_subtype_eq]
  have hod : Odd (Fintype.card J) := by
    have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
    rw [hcard]
    obtain ⟨k, hk⟩ := heven
    exact ⟨k - 1, by omega⟩
  obtain ⟨z, hz, hzM⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr
    (det_skew_odd M hMskew hod)
  let w : ι → ℝ := fun j => if h : j ≠ i then z ⟨j,h⟩ else 0
  have hwi : w i = 0 := by simp [w]
  have hwJ (j : J) : w j = z j := by simp [w, j.property]
  have hw : w ≠ 0 := by
    intro he
    apply hz
    funext j
    rw [← hwJ, he]
    rfl
  have hoff (j : J) : (K *ᵥ w) j = 0 := by
    have hs :
        (∑ a ∈ (Finset.univ : Finset ι).erase i, K j a * w a) =
          ∑ a : J, K j a * w a :=
      Finset.sum_subtype _ (fun a => by simp) _
    have haux : (K *ᵥ w) j = (M *ᵥ z) j := by
      simp only [Matrix.mulVec, dotProduct, M, Matrix.submatrix_apply]
      rw [← Finset.sum_erase_add Finset.univ (fun a => K j a * w a) (Finset.mem_univ i),
        hwi, mul_zero, add_zero, hs]
      simp only [hwJ]
    rw [haux, hzM]
    rfl
  have horth : v ⬝ᵥ (K *ᵥ w) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hskew, Matrix.neg_mulVec,
      hvK, neg_zero, zero_dotProduct]
  have hz_i : (K *ᵥ w) i = 0 := by
    unfold dotProduct at horth
    rw [Fintype.sum_eq_single i (fun j hj => by rw [hoff ⟨j,hj⟩, mul_zero])] at horth
    exact (mul_eq_zero.mp horth).resolve_left hi
  have hwK : K *ᵥ w = 0 := by
    funext j
    by_cases he : j = i
    · simpa [he] using hz_i
    · exact hoff ⟨j,he⟩
  let v₀ : K.mulVecLin.ker := ⟨v,hvK⟩
  let w₀ : K.mulVecLin.ker := ⟨w,hwK⟩
  have hind : LinearIndependent ℝ ![v₀,w₀] := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    have hst : s • v + t • w = 0 := congrArg Subtype.val h
    have hs : s = 0 := by
      have hh := congrFun hst i
      simpa [hwi, hi] using hh
    have ht : t = 0 := by
      rw [hs, zero_smul, zero_add] at hst
      exact (smul_eq_zero.mp hst).resolve_right hw
    exact ⟨hs,ht⟩
  simpa only [Fintype.card_fin] using hind.fintype_card_le_finrank

/-- A real skew contraction loses at least one unit of squared Frobenius
norm in odd dimension and at least two when its even-dimensional matrix is singular. -/
theorem skew_trace_defect_lower (K : Matrix ι ι ℝ)
    (hcontract : ((1 : Matrix ι ι ℝ) - Kᵀ * K).PosSemidef) (hskew : Kᵀ = -K) :
    let readout := fun A : Matrix ι ι ℝ => (Fintype.card ι : ℝ) - (Aᵀ * A).trace
    (Odd (Fintype.card ι) → 1 ≤ readout K) ∧
      (Even (Fintype.card ι) → K.det = 0 → 2 ≤ readout K) := by
  dsimp only
  rw [← Matrix.trace_one (n := ι) (R := ℝ), ← Matrix.trace_sub]
  refine ⟨?_, ?_⟩
  · intro hodd
    obtain ⟨v, hv, hvK⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (det_skew_odd K hskew hodd)
    have hvec : v ∈ K.mulVecLin.ker := by
      exact LinearMap.mem_ker.mpr hvK
    have hk : (0 : ℕ) < Module.finrank ℝ K.mulVecLin.ker := by
      rw [Module.finrank_pos_iff_exists_ne_zero]
      exact ⟨⟨v, hvec⟩, fun h => hv (congrArg Subtype.val h)⟩
    have hr : (1 : ℝ) ≤ (Module.finrank ℝ K.mulVecLin.ker : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt hk)
    exact hr.trans (kernel_dim_le_frobenius_deficit K hcontract)
  · intro heven hsing
    have hdim := two_le_kernel_dim_of_even_singular_skew K hskew heven hsing
    exact (by exact_mod_cast hdim : (2 : ℝ) ≤ (Module.finrank ℝ K.mulVecLin.ker : ℝ)).trans
      (kernel_dim_le_frobenius_deficit K hcontract)

#print axioms skew_trace_defect_lower

end D5.S3.Quantum.Information.GramGeometry.RealSkewContractionDefect
