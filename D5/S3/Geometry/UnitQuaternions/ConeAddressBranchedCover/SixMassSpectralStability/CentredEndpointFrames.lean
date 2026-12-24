/- GID: D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSpectralStability/CentredEndpointFrames
   generality: I
   mirror-B: none(waiver:internal proof dependency of SixMassSpectralStability)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Rank bounds for common normalized row frames at centred overlap equality. -/

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic
import D5.S3.Quantum.Matrix.CartesianVariance
import D5.S3.Weil.ZetaLinear.RankTrace
import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSpectralStability.CentredEndpointRank

open Matrix
open scoped RealInnerProductSpace ComplexOrder

namespace D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSpectralStability.CentredEndpointFrames

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem center_norm (U : Fin 4 → E) :
    ∑ i, ‖U i - (1/4 : ℝ) • (∑ j, U j)‖ ^ 2 =
      (∑ i, ‖U i‖ ^ 2) - (1/4 : ℝ) * ‖∑ i, U i‖ ^ 2 := by
  let Z := ∑ j, U j
  change ∑ i, ‖U i - (1/4 : ℝ) • Z‖ ^ 2 = (∑ i, ‖U i‖ ^ 2) - (1/4 : ℝ) * ‖Z‖ ^ 2
  have cross : (∑ i, ⟪U i, (1/4 : ℝ) • Z⟫) = (1/4 : ℝ) * ‖Z‖ ^ 2 := by
    rw [← sum_inner, real_inner_smul_right, real_inner_self_eq_norm_sq]
  simp_rw [norm_sub_sq_real]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, cross]
  simp [norm_smul]
  ring

private theorem family_diff_sq (S T : Fin 4 → E) (t : ℝ) :
    (∑ i, ‖T i - t • S i‖ ^ 2) =
      (∑ i, ‖T i‖ ^ 2) + t^2 * (∑ i, ‖S i‖ ^ 2) -
        2*t * (∑ i, ⟪S i, T i⟫) := by
  simp_rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  simp_rw [show ∀ i : Fin 4, ⟪T i, S i⟫ = ⟪S i, T i⟫ from fun _ => real_inner_comm _ _]
  simp_rw [← mul_assoc]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-- The four residual squared norms sum to the combination of measured
same-side and cross-side overlaps. -/
private theorem residual_identity (S T : Fin 4 → E) (t α β c γ : ℝ)
    (aUnit : ‖∑ i, S i‖ = 1) (bUnit : ‖∑ i, T i‖ = 1)
    (aSq : (∑ i, ‖S i‖ ^ 2) = α) (bSq : (∑ i, ‖T i‖ ^ 2) = β)
    (dotTotals : ⟪∑ i, S i, ∑ i, T i⟫ = c)
    (dotPairs : (∑ i, ⟪S i, T i⟫) = c*γ) :
    (∑ i, ‖(T i - (1/4 : ℝ) • (∑ j, T j)) -
      t • (S i - (1/4 : ℝ) • (∑ j, S j))‖ ^ 2) =
      β - 1/4 + t^2 * (α - 1/4) - 2*t*c*(γ-1/4) := by
  let A := ∑ i, S i
  let B := ∑ i, T i
  have rewrite (i : Fin 4) : (T i - (1/4 : ℝ) • B) - t • (S i - (1/4 : ℝ) • A) =
      (T i - t • S i) - (1/4 : ℝ) • (B - t • A) := by
    simp only [smul_sub,smul_smul,mul_comm t (1/4)]
    abel
  change (∑ i, ‖(T i - (1/4 : ℝ) • B) - t • (S i - (1/4 : ℝ) • A)‖ ^ 2) = _
  simp_rw [rewrite, ← show (∑ j, (T j - t • S j)) = B - t • A by
    rw [Finset.sum_sub_distrib, ← Finset.smul_sum]]
  rw [center_norm (fun i => T i - t • S i), family_diff_sq, aSq, bSq, dotPairs]
  rw [Finset.sum_sub_distrib, ← Finset.smul_sum]
  change _ - (1/4 : ℝ) * ‖B-t • A‖ ^ 2 = _
  change ⟪A, B⟫ = c at dotTotals
  rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm A B, dotTotals,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [show ‖A‖=1 from aUnit, show ‖B‖=1 from bUnit]
  ring


private theorem share_ge_quarter (S : Fin 4 → E) (unit : ‖∑ i, S i‖ = 1) :
    1/4 ≤ ∑ i, ‖S i‖^2 := by
  have centered := center_norm S
  rw [unit] at centered
  have h := Finset.sum_nonneg (fun (i : Fin 4) (_ : i ∈ Finset.univ) =>
    sq_nonneg ‖S i - (1/4 : ℝ) • (∑ j, S j)‖)
  rw [centered] at h
  linarith

/-- A centred side with minimal diagonal share has four identical components. -/
private theorem constant_of_minimal_share (S : Fin 4 → E)
    (unit : ‖∑ i, S i‖ = 1) (minimal : ∑ i, ‖S i‖ ^ 2 = 1/4) :
    ∀ i, S i = (1/4 : ℝ) • (∑ j, S j) := by
  have residual := center_norm S
  rw [unit, minimal] at residual
  norm_num at residual
  have zeros := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i (_ : i ∈ Finset.univ) => sq_nonneg ‖S i - (1/4 : ℝ) • (∑ j, S j)‖)).mp residual
  intro i
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [zeros i (Finset.mem_univ i)]))

/-- Saturating centred Cauchy–Schwarz forces the exact affine relationship
between the two four-corner families. -/
private theorem interpolation_of_centred_endpoint (S T : Fin 4 → E)
    (common : (∑ i, S i) = ∑ i, T i) (unit : ‖∑ i, S i‖ = 1)
    (α β γ : ℝ) (aSq : ∑ i, ‖S i‖ ^ 2 = α) (bSq : ∑ i, ‖T i‖ ^ 2 = β)
    (dot : ∑ i, ⟪S i, T i⟫ = γ) (aPos : 1/4 < α)
    (endpoint : (γ - 1/4)^2 = (α - 1/4) * (β - 1/4)) :
    let d := (γ - 1/4)/(α - 1/4)
    ∀ i, T i = ((1-d)/4 : ℝ) • (∑ j, S j) + d • S i := by
  let d := (γ - 1/4)/(α - 1/4)
  have nonzero : α - 1/4 ≠ 0 := (sub_pos.mpr aPos).ne'
  have dMul : d * (α - 1/4) = γ - 1/4 := div_mul_cancel₀ _ nonzero
  have dSq : d^2 * (α - 1/4) = β - 1/4 := by
    apply mul_right_cancel₀ nonzero
    calc
      _ = (d * (α - 1/4))^2 := by ring
      _ = _ := by rw [dMul, endpoint, mul_comm]
  have normT : ‖∑ i, T i‖ = 1 := common ▸ unit
  have dotTotals : ⟪∑ i, S i, ∑ i, T i⟫ = 1 := by
    rw [← common, real_inner_self_eq_norm_sq, unit]
    norm_num
  have residual := residual_identity S T d α β 1 γ unit normT aSq bSq dotTotals (by simpa using dot)
  have zeroEnergy : β - 1/4 + d^2 * (α - 1/4) - 2*d*1*(γ-1/4) = 0 := by
    rw [dSq, ← dMul]
    nlinarith [dSq]
  rw [zeroEnergy] at residual
  have zeros := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i (_ : i ∈ Finset.univ) => sq_nonneg
      ‖(T i - (1/4 : ℝ) • (∑ j, T j)) - d • (S i - (1/4 : ℝ) • (∑ j, S j))‖)).mp residual
  change ∀ i : Fin 4, T i = ((1-d)/4 : ℝ) • (∑ j, S j) + d • S i
  intro i
  have equality : (T i - (1/4 : ℝ) • (∑ j, T j)) -
      d • (S i - (1/4 : ℝ) • (∑ j, S j)) = 0 :=
    norm_eq_zero.mp (by nlinarith [zeros i (Finset.mem_univ i)])
  rw [← common, smul_sub] at equality
  change T i = ((1-d)/4 : ℝ) • (∑ j, S j) + d • S i
  convert congrArg (fun x => x + ((1-d)/4 : ℝ) • (∑ j, S j) + d • S i) equality using 1 <;> module

open D5.S3.Quantum.Matrix.CartesianVariance (vectorize vectorize_norm_sq)

private abbrev M := Matrix (Fin 8) (Fin 8) ℂ
private abbrev F := EuclideanSpace ℂ (Fin 8 × Fin 8)

private noncomputable def realVector : M ≃ₗ[ℝ] F := (vectorize 8).restrictScalars ℝ

private theorem vector_norm (A : M) : ‖realVector A‖^2 = RHLinalg.frobSq A :=
  vectorize_norm_sq A

private theorem vector_inner (A B : M) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ⟪realVector A, realVector B⟫ = (A * B).trace.re := by
  have h : ‖realVector A + realVector B‖^2 =
      RHLinalg.frobSq A + 2*(A*B).trace.re + RHLinalg.frobSq B := by
    rw [← map_add, vector_norm]
    exact RHLinalg.frobSq_add_hermitian hA hB
  rw [norm_add_sq_real, vector_norm, vector_norm] at h
  linarith

private theorem real_smul_eq_complex (r : ℝ) (A : M) : r • A = (r : ℂ) • A := by
  ext i j
  simp [Complex.real_smul]

private def outer (u : Fin 8 → ℂ) : M := vecMulVec (star u) u

/-- Saturation at the centred endpoints constrains the rank of the common
positive frame from the two normalized four-corner families. -/
theorem normalized_endpoint_rank_bounds
    (u v : Fin 4 → Fin 8 → ℂ) (α β γ : ℝ)
    (aUnit : RHLinalg.frobSq (∑ i, outer (u i)) = 1)
    (bUnit : RHLinalg.frobSq (∑ i, outer (v i)) = 1)
    (aSq : ∑ i, RHLinalg.frobSq (outer (u i)) = α)
    (bSq : ∑ i, RHLinalg.frobSq (outer (v i)) = β)
    (crossTotals : ((∑ i, outer (u i)) * (∑ i, outer (v i))).trace.re = 1)
    (crossPairs : ∑ i, (outer (u i) * outer (v i)).trace.re = γ)
    (endpoint : (γ-1/4)^2 = (α-1/4)*(β-1/4)) :
    let H := ∑ i, outer (u i)
    H = ∑ i, outer (v i) ∧ H.rank ≤ 4 ∧
      ((min α β = 1/4 ∨ α ≠ β) → H.rank ≤ 1) ∧ (γ < 1/4 → H.rank ≤ 2) := by
  let S (i : Fin 4) := outer (u i)
  let T (i : Fin 4) := outer (v i)
  let H := ∑ i, S i
  let K := ∑ i, T i
  have pS (i : Fin 4) : (S i).PosSemidef := posSemidef_vecMulVec_star_self (u i)
  have pT (i : Fin 4) : (T i).PosSemidef := posSemidef_vecMulVec_star_self (v i)
  have rS (i : Fin 4) : (S i).rank ≤ 1 := Matrix.rank_vecMulVec_le (star (u i)) (u i)
  have rT (i : Fin 4) : (T i).rank ≤ 1 := Matrix.rank_vecMulVec_le (star (v i)) (v i)
  have pH : H.PosSemidef := posSemidef_sum _ fun i _ => pS i
  have pK : K.PosSemidef := posSemidef_sum _ fun i _ => pT i
  have normH : ‖realVector H‖ = 1 := by
    nlinarith [(vector_norm H).trans aUnit, norm_nonneg (realVector H)]
  have normK : ‖realVector K‖ = 1 := by
    nlinarith [(vector_norm K).trans bUnit, norm_nonneg (realVector K)]
  have innerHK : ⟪realVector H, realVector K⟫ = 1 :=
    (vector_inner H K pH.isHermitian pK.isHermitian).trans crossTotals
  have common : H = K := by
    apply realVector.injective
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    have h := norm_sub_sq_real (realVector H) (realVector K)
    rw [normH, normK, innerHK] at h
    nlinarith
  have sumS : ∑ i, realVector (S i) = realVector H := (map_sum realVector _ _).symm
  have sumT : ∑ i, realVector (T i) = realVector K := (map_sum realVector _ _).symm
  have unitS : ‖∑ i, realVector (S i)‖ = 1 := by rw [sumS, normH]
  have unitT : ‖∑ i, realVector (T i)‖ = 1 := by rw [sumT, normK]
  have sharesS : ∑ i, ‖realVector (S i)‖^2 = α := by simpa only [vector_norm] using aSq
  have sharesT : ∑ i, ‖realVector (T i)‖^2 = β := by simpa only [vector_norm] using bSq
  have dots : ∑ i, ⟪realVector (S i),realVector (T i)⟫ = γ := by
    rw [← crossPairs]
    exact Finset.sum_congr rfl fun i _ => vector_inner (S i) (T i) (pS i).isHermitian (pT i).isHermitian
  have rankCap : H.rank ≤ 4 := by
    let U : Matrix (Fin 4) (Fin 8) ℂ := Matrix.of u
    have product : H = Uᴴ * U := by
      ext i j
      simp [H, S, U, outer, Matrix.sum_apply, Matrix.conjTranspose_apply, Matrix.mul_apply,
        Matrix.vecMulVec_apply]
    rw [product, Matrix.rank_conjTranspose_mul_self]
    simpa using Matrix.rank_le_card_height U
  have hae : 1/4 ≤ α := sharesS ▸ share_ge_quarter (fun i => realVector (S i)) unitS
  have hbe : 1/4 ≤ β := sharesT ▸ share_ge_quarter (fun i => realVector (T i)) unitT
  refine ⟨common, rankCap, ?_⟩
  by_cases a0 : α = 1/4
  · have fixed := constant_of_minimal_share (fun i => realVector (S i)) unitS (sharesS.trans a0) 0
    rw [sumS, ← LinearEquiv.map_smul] at fixed
    have eq := realVector.injective fixed
    have rank : H.rank ≤ 1 := by
      have use := rS 0
      rw [eq, real_smul_eq_complex] at use
      have nonzero : (((1/4 : ℝ) : ℂ)) ≠ 0 := by norm_num
      rw [rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero nonzero)] at use
      exact use
    exact ⟨fun _ => rank, fun _ => rank.trans (by decide)⟩
  by_cases b0 : β = 1/4
  · have fixed := constant_of_minimal_share (fun i => realVector (T i)) unitT (sharesT.trans b0) 0
    rw [sumT, ← common, ← LinearEquiv.map_smul] at fixed
    have eq := realVector.injective fixed
    have rank : H.rank ≤ 1 := by
      have use := rT 0
      rw [eq, real_smul_eq_complex] at use
      have nonzero : (((1/4 : ℝ) : ℂ)) ≠ 0 := by norm_num
      rw [rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero nonzero)] at use
      exact use
    exact ⟨fun _ => rank, fun _ => rank.trans (by decide)⟩
  have ha := lt_of_le_of_ne hae (Ne.symm a0)
  have hb := lt_of_le_of_ne hbe (Ne.symm b0)
  have eqVectors : ∑ i, realVector (S i) = ∑ i, realVector (T i) := by rw [sumS, sumT, common]
  have interp := interpolation_of_centred_endpoint (fun i => realVector (S i))
    (fun i => realVector (T i)) eqVectors unitS α β γ sharesS sharesT dots ha endpoint
  have relation (i : Fin 4) :
      T i = (((1 - (γ - 1/4)/(α-1/4))/4 : ℝ) : ℂ) • H +
        (((γ - 1/4)/(α-1/4) : ℝ) : ℂ) • S i := by
    have h := interp i
    rw [sumS, ← LinearEquiv.map_smul, ← LinearEquiv.map_smul, ← LinearEquiv.map_add] at h
    simpa only [real_smul_eq_complex] using realVector.injective h
  obtain ⟨different, negative⟩ := unequal_and_negative_endpoint_bounds H S T pH pS pT
    rfl rS rT (α-1/4) (β-1/4) (γ-1/4) (sub_pos.mpr ha) (sub_pos.mpr hb) endpoint relation
  refine ⟨?_, fun h => negative (sub_neg.mpr h)⟩
  rintro (onBorder | notEqual)
  · exact (ne_of_gt (lt_min ha hb) onBorder).elim
  · exact different (by intro eq; apply notEqual; linarith)

end D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSpectralStability.CentredEndpointFrames
