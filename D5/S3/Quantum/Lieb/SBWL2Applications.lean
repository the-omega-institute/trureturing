/- GID: D5/S3/Quantum/Lieb/SBWL2Applications
   generality: I
   mirror-B: D5/B/S3/Quantum/Lieb/SBWL2Applications
   mirror-E: none(waiver:transient-application)
   anchors: []
   utility: none
   digest: Transient exact applications for the product-marginal discard obligations. -/

import D5.S3.Quantum.Lieb.LiebConcavity
import D5.S3.Quantum.Information.RenyiCMILocalChannelRefutation
import D5.S3.Quantum.NormCompression.UpperBranchReduction
import D5.S3.Quantum.Lieb.SupportPerspectiveTransformer
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

/-!
Transient exact applications for the unchanged product-AE partial-discard target.
The frozen renyiCMI inequality remains open; these checks are not admitted results.
-/

noncomputable section

open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder Topology InnerProductSpace
open Matrix Filter GeneralizedPerspectiveFunction LownerHeinzTheorem LiebAndoTrace

namespace SBWL2Applications

variable {d : Type*} [Fintype d] [DecidableEq d]
local instance : Pow (Matrix d d ℂ) ℝ := ⟨CFC.rpow⟩

-- Exact PSD application; this is temporary reuse evidence, not a retained theorem.
private theorem lieb_psd_exact {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (K : Matrix d d ℂ) :
    JointlyConcaveOn {A : Matrix d d ℂ | A.PosSemidef}
      {B : Matrix d d ℂ | B.PosSemidef}
      (fun A B => (Matrix.trace (A ^ s * Kᴴ * B ^ (1 - s) * K)).re) := by
  classical
  cases isEmpty_or_nonempty d with
  | inl hd =>
    letI := hd
    intro A₁ A₂ B₁ B₂ t _ _ _ _ _ _
    simp [Matrix.trace]
  | inr hd =>
    letI := hd
    let Φ : Matrix d d ℂ ≃⋆ₐ[ℂ]
        (EuclideanSpace ℂ d →L[ℂ] EuclideanSpace ℂ d) := Matrix.toEuclideanCLM
    have hΦpd {M : Matrix d d ℂ} (hM : M.PosDef) :
        Φ M ∈ pdSet (ℋ := EuclideanSpace ℂ d) := by
      have hp : IsStrictlyPositive (Φ M) :=
        (hM.isUnit.map Φ).isStrictlyPositive (map_nonneg Φ hM.posSemidef.nonneg)
      exact ⟨IsSelfAdjoint.of_nonneg hp.nonneg, fun _ hx => hp.spectrum_pos hx⟩
    have hΦpow {M : Matrix d d ℂ} (hM : M.PosSemidef) (q : ℝ) :
        Φ (M ^ q) = (Φ M) ^ q := by
      have hp := map_nonneg Φ hM.nonneg
      rw [CFC.rpow_eq_cfc_real hM.nonneg, CFC.rpow_eq_cfc_real hp]
      exact StarAlgHomClass.map_cfc Φ (fun x : ℝ => x ^ q) M
        (M.finite_real_spectrum.continuousOn _)
        (StarAlgEquiv.isometry (Matrix.toEuclideanCLM (n := d) (𝕜 := ℂ))).continuous
        hM.isHermitian (IsSelfAdjoint.of_nonneg hp)
    have hΦtrace (M : Matrix d d ℂ) :
        traceRe (ℋ := EuclideanSpace ℂ d) (Φ M) = (Matrix.trace M).re := by
      unfold traceRe
      change (LinearMap.trace ℂ (EuclideanSpace ℂ d) (Matrix.toEuclideanLin M)).re = _
      rw [Matrix.toEuclideanLin_eq_toLin, Matrix.trace_toLin_eq]
    have hΦlieb {M N : Matrix d d ℂ} (hM : M.PosSemidef) (hN : N.PosSemidef) :
        liebTraceMap s (Φ K) (Φ M) (Φ N) =
          (Matrix.trace (M ^ s * Kᴴ * N ^ (1 - s) * K)).re := by
      unfold liebTraceMap
      rw [← hΦpow hM, ← hΦpow hN, ← map_star Φ K,
        ← map_mul Φ, ← map_mul Φ, ← map_mul Φ, hΦtrace]
      rfl
    have hpd : JointlyConcaveOn {A : Matrix d d ℂ | A.PosDef}
        {B : Matrix d d ℂ | B.PosDef}
        (fun A B => (Matrix.trace (A ^ s * Kᴴ * B ^ (1 - s) * K)).re) := by
      intro A₁ A₂ B₁ B₂ t hA₁ hA₂ hB₁ hB₂ ht0 ht1
      have hAm : ((1 - t) • A₁ + t • A₂).PosDef := by
        by_cases ht : t = 1
        · simpa [ht] using hA₂
        · exact ((hA₁.isStrictlyPositive.smul (sub_pos.mpr (lt_of_le_of_ne ht1 ht))).add_nonneg
            (smul_nonneg ht0 hA₂.posSemidef.nonneg)).posDef
      have hBm : ((1 - t) • B₁ + t • B₂).PosDef := by
        by_cases ht : t = 1
        · simpa [ht] using hB₂
        · exact ((hB₁.isStrictlyPositive.smul (sub_pos.mpr (lt_of_le_of_ne ht1 ht))).add_nonneg
            (smul_nonneg ht0 hB₂.posSemidef.nonneg)).posDef
      have h := liebTrace_jointlyConcaveOn_pdSet hs0 hs1 (Φ K)
        (hΦpd hA₁) (hΦpd hA₂) (hΦpd hB₁) (hΦpd hB₂) ht0 ht1
      have hmap (M N : Matrix d d ℂ) :
          (1 - t) • Φ M + t • Φ N = Φ ((1 - t) • M + t • N) := by
        simp only [map_add, ← Complex.coe_smul, map_smul]
      rw [hmap, hmap, hΦlieb hAm.posSemidef hBm.posSemidef,
        hΦlieb hA₁.posSemidef hB₁.posSemidef,
        hΦlieb hA₂.posSemidef hB₂.posSemidef] at h
      exact h
    let L := 𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ)
    have hshift (M : Matrix d d ℂ) :
        Tendsto (fun ε : ℝ => M + ε • (1 : Matrix d d ℂ)) L (𝓝 M) := by
      have hc : Continuous (fun ε : ℝ => M + ε • (1 : Matrix d d ℂ)) := by
        fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hpow (M : Matrix d d ℂ) (hM : M.PosSemidef) (q : ℝ) (hq : 0 < q) :
        Tendsto (fun ε : ℝ => (M + ε • (1 : Matrix d d ℂ)) ^ q) L (𝓝 (M ^ q)) := by
      let r : NNReal := ⟨q, hq.le⟩
      have hm : Tendsto (fun ε : ℝ => M + ε • (1 : Matrix d d ℂ)) L (𝓝[Set.Ici 0] M) :=
        tendsto_nhdsWithin_iff.mpr ⟨hshift M, by
          filter_upwards [self_mem_nhdsWithin] with ε hε
          exact add_nonneg hM.nonneg (smul_nonneg hε.le zero_le_one)⟩
      have h := (CFC.continuousOn_nnrpow (A := Matrix d d ℂ) r M hM.nonneg).tendsto.comp hm
      have heq (N : Matrix d d ℂ) : CFC.nnrpow N r = N ^ q :=
        CFC.nnrpow_eq_rpow (a := N) (x := r) (show 0 < r from hq)
      change Tendsto (fun ε : ℝ => CFC.nnrpow (M + ε • (1 : Matrix d d ℂ)) r)
        L (𝓝 (CFC.nnrpow M r)) at h
      rw [heq M] at h
      exact h.congr' (.of_forall fun ε => heq _)
    have hf (M N : Matrix d d ℂ) (hM : M.PosSemidef) (hN : N.PosSemidef) :
        Tendsto (fun ε : ℝ => (Matrix.trace
          ((M + ε • (1 : Matrix d d ℂ)) ^ s * Kᴴ *
            (N + ε • (1 : Matrix d d ℂ)) ^ (1 - s) * K)).re) L
          (𝓝 ((Matrix.trace (M ^ s * Kᴴ * N ^ (1 - s) * K)).re)) := by
      have ht : Continuous (fun M : Matrix d d ℂ => (Matrix.trace M).re) :=
        Complex.continuous_re.comp continuous_id.matrix_trace
      exact ht.continuousAt.tendsto.comp
        ((((hpow M hM s hs0).mul tendsto_const_nhds).mul
          (hpow N hN (1 - s) (sub_pos.mpr hs1))).mul tendsto_const_nhds)
    intro A₁ A₂ B₁ B₂ t hA₁ hA₂ hB₁ hB₂ ht0 ht1
    have hAm : ((1 - t) • A₁ + t • A₂).PosSemidef :=
      (add_nonneg (smul_nonneg (sub_nonneg.mpr ht1) hA₁.nonneg)
        (smul_nonneg ht0 hA₂.nonneg)).posSemidef
    have hBm : ((1 - t) • B₁ + t • B₂).PosSemidef :=
      (add_nonneg (smul_nonneg (sub_nonneg.mpr ht1) hB₁.nonneg)
        (smul_nonneg ht0 hB₂.nonneg)).posSemidef
    have havg (M N : Matrix d d ℂ) (ε : ℝ) :
        (1 - t) • (M + ε • (1 : Matrix d d ℂ)) + t • (N + ε • 1) =
          ((1 - t) • M + t • N) + ε • 1 := by module
    apply le_of_tendsto_of_tendsto
      (((hf A₁ B₁ hA₁ hB₁).const_mul (1 - t)).add ((hf A₂ B₂ hA₂ hB₂).const_mul t))
      (hf _ _ hAm hBm)
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hpos (M : Matrix d d ℂ) (hM : M.PosSemidef) :
        (M + ε • (1 : Matrix d d ℂ)).PosDef :=
      (Matrix.PosDef.one.smul hε).posSemidef_add hM
    have h := hpd (hpos _ hA₁) (hpos _ hA₂) (hpos _ hB₁) (hpos _ hB₂) ht0 ht1
    simpa only [havg, smul_eq_mul] using h

#print axioms lieb_psd_exact

end SBWL2Applications

-- Transient reuse checks only. Neither example is the weighted Petz-power
-- supplier or the frozen renyiCMI inequality. No new theorem is retained.
namespace SBWL2PublishedSupportApplications

open D5.S3.Quantum.Information.PartialTraceMutualInformation
open D5.S3.Quantum.Lieb.SupportPerspectiveTransport
open D5.S3.Quantum.Lieb.SupportPerspectiveTransformer
open D5.S3.Quantum.Recovery.SpectralTransposeRecovery

universe u
variable {D C : Type u} [Fintype D] [DecidableEq D]
  [Fintype C] [DecidableEq C]

private def discardMap :
    Matrix (D × C) (D × C) ℂ →ₚ[ℂ] Matrix C C ℂ :=
  PositiveLinearMap.mk₀
    { toFun := partialTraceLeft
      map_add' := fun X Y => partialTraceLeft_add X Y
      map_smul' := by
        intro z X
        ext c c'
        simp [partialTraceLeft, Finset.mul_sum] }
    (by
      intro X hX
      exact (partialTraceLeft_posSemidef hX.posSemidef).nonneg)

-- This is the actual signed sandwich support after quantum discard.
example (B Z : Matrix (D × C) (D × C) ℂ)
    (hB : B.PosSemidef) (hZ : Z.IsHermitian) :
    spectralSupport (partialTraceLeft B) *
        partialTraceLeft (CFC.sqrt B * Z * CFC.sqrt B) =
      partialTraceLeft (CFC.sqrt B * Z * CFC.sqrt B) ∧
    partialTraceLeft (CFC.sqrt B * Z * CFC.sqrt B) *
        spectralSupport (partialTraceLeft B) =
      partialTraceLeft (CFC.sqrt B * Z * CFC.sqrt B) := by
  exact positive_map_sandwich_support discardMap B hB Z hZ

-- The public power concavity supplier is supplied explicitly to the public
-- transformer. The result retains singular supports and rank-changing discard.
-- It is the geometric supported perspective, not the Petz weighted expression.
example {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (A B : Matrix (D × C) (D × C) ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hker : ∀ x : D × C → ℂ, B *ᵥ x = 0 → A *ᵥ x = 0) :
    partialTraceLeft (supportedPerspective (fun x : ℝ => x ^ α) A B) ≤
      supportedPerspective (fun x : ℝ => x ^ α)
        (partialTraceLeft A) (partialTraceLeft B) := by
  have hconv : OperatorConvexOnAll.{u} (Set.Ici (0 : ℝ))
      (fun x : ℝ => -(x ^ α)) := by
    intro H _ _ _ _
    exact power_Icc_zero_one_operatorConcaveOn_Ici (ℋ := H) α ⟨hα0.le, hα1.le⟩
  have hcont : ContinuousOn (fun x : ℝ => -(x ^ α)) (Set.Ici (0 : ℝ)) :=
    (Real.continuous_rpow_const hα0.le).neg.continuousOn
  have hn {n : Type u} [Fintype n] [DecidableEq n]
      (X Y : Matrix n n ℂ) :
      supportedPerspective (fun x : ℝ => -(x ^ α)) X Y =
        -supportedPerspective (fun x : ℝ => x ^ α) X Y := by
    simp only [supportedPerspective, cfc_neg, Matrix.mul_neg, Matrix.neg_mul]
  have h := supportedPerspective_transformer hconv hcont
    discardMap A B hA hB hker
  simp only [hn, map_neg] at h
  exact neg_le_neg_iff.mp h

#print axioms discardMap
#print axioms supportedPerspective_transformer
#print axioms positive_map_sandwich_support

end SBWL2PublishedSupportApplications

namespace SBWL2TensorOrderApplications

open D5.S3.Quantum.Information.PartialTraceMutualInformation
open D5.S3.Quantum.Information.RenyiCMILocalChannelRefutation

variable {A₀ A₁ B E : Type*}
  [Fintype A₀] [DecidableEq A₀] [Fintype A₁] [DecidableEq A₁]
  [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]

private theorem actual_AE_after_discard
    (ρ : Matrix (((A₀ × A₁) × B) × E) (((A₀ × A₁) × B) × E) ℂ) :
    margAE (partialTraceLeft (ρ.submatrix
      (fun p : A₁ × ((A₀ × B) × E) => (((p.2.1.1, p.1), p.2.1.2), p.2.2))
      (fun p : A₁ × ((A₀ × B) × E) => (((p.2.1.1, p.1), p.2.1.2), p.2.2)))) =
      partialTraceLeft ((margAE ρ).submatrix
        (fun p : A₁ × (A₀ × E) => ((p.2.1, p.1), p.2.2))
        (fun p : A₁ × (A₀ × E) => ((p.2.1, p.1), p.2.2))) := by
  ext ⟨a, e⟩ ⟨a', e'⟩
  simp only [margAE, partialTraceLeft, Matrix.submatrix_apply]
  exact Finset.sum_comm

private theorem actual_E_after_discard
    (ρ : Matrix (((A₀ × A₁) × B) × E) (((A₀ × A₁) × B) × E) ℂ) :
    margE (partialTraceLeft (ρ.submatrix
      (fun p : A₁ × ((A₀ × B) × E) => (((p.2.1.1, p.1), p.2.1.2), p.2.2))
      (fun p : A₁ × ((A₀ × B) × E) => (((p.2.1.1, p.1), p.2.1.2), p.2.2)))) =
      margE ρ := by
  ext e e'
  simp only [margE, partialTraceLeft, Matrix.submatrix_apply, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl (fun a _ => Finset.sum_comm)

private theorem discard_psd
    (ρ : Matrix (((A₀ × A₁) × B) × E) (((A₀ × A₁) × B) × E) ℂ)
    (hρ : ρ.PosSemidef) :
    (partialTraceLeft (ρ.submatrix
      (fun p : A₁ × ((A₀ × B) × E) => (((p.2.1.1, p.1), p.2.1.2), p.2.2))
      (fun p : A₁ × ((A₀ × B) × E) => (((p.2.1.1, p.1), p.2.1.2), p.2.2)))).PosSemidef := by
  exact partialTraceLeft_posSemidef (hρ.submatrix _)

#print axioms actual_AE_after_discard
#print axioms actual_E_after_discard
#print axioms discard_psd

end SBWL2TensorOrderApplications

namespace SBWL2TracePowerApplications

open D5.S3.Quantum.NormCompression.UpperBranchReduction
open D5.S3.Quantum.Information.RenyiCMILocalChannelRefutation

private theorem positive_spectral_sum_mono
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {T R : H →ₗ[ℂ] H}
    (hT : T.IsPositive) (hR : R.IsPositive) (hTR : (R - T).IsPositive)
    {n : ℕ} (hn : Module.finrank ℂ H = n) {q : ℝ} (hq : 1 ≤ q) :
    (∑ i : Fin n, (hT.isSymmetric.eigenvalues hn i) ^ q) ≤
      ∑ i : Fin n, (hR.isSymmetric.eigenvalues hn i) ^ q := by
  let b := hT.isSymmetric.eigenvectorBasis hn
  have hdiag (i : Fin n) :
      hT.isSymmetric.eigenvalues hn i ≤ (⟪b i, R (b i)⟫_ℂ).re := by
    have h := hTR.re_inner_nonneg_right (b i)
    have he : (⟪b i, T (b i)⟫_ℂ).re = hT.isSymmetric.eigenvalues hn i := by
      rw [hT.isSymmetric.apply_eigenvectorBasis hn i]
      simp [inner_smul_right, OrthonormalBasis.norm_eq_one, b]
    change 0 ≤ (⟪b i, R (b i) - T (b i)⟫_ℂ).re at h
    rw [inner_sub_right, Complex.sub_re, he] at h
    exact sub_nonneg.mp h
  exact (Finset.sum_le_sum (fun i _ => Real.rpow_le_rpow
    (hT.nonneg_eigenvalues hn i) (hdiag i) (by linarith : 0 ≤ q))).trans
      (diagonal_power_le_eigenvalue_power hR hn b hq)

variable {d : Type*} [Fintype d] [DecidableEq d]

private theorem matrix_trace_power_mono {A B : Matrix d d ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hAB : A ≤ B)
    {q : ℝ} (hq : 1 ≤ q) :
    (Matrix.trace (mpow A q)).re ≤ (Matrix.trace (mpow B q)).re := by
  have hs (M : Matrix d d ℂ) (hM : M.PosSemidef) :
      (Matrix.trace (mpow M q)).re =
        ∑ i : Fin (Fintype.card d),
          ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hM.isHermitian).eigenvalues
            finrank_euclideanSpace i) ^ q := by
    rw [mpow, hM.isHermitian.cfc_eq]
    simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
    simp only [Matrix.trace_mul_comm, Matrix.mul_assoc, Unitary.coe_star_mul_self,
      Matrix.mul_one, Matrix.trace_diagonal, Complex.re_sum, Function.comp_apply,
      Complex.ofReal_re]
    simpa only [Matrix.IsHermitian.eigenvalues, Matrix.IsHermitian.eigenvalues₀,
      RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re] using
      (Equiv.sum_comp
        (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card d))).symm
        (fun i : Fin (Fintype.card d) =>
          ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hM.isHermitian).eigenvalues
            finrank_euclideanSpace i) ^ q))
  rw [hs A hA, hs B hB]
  apply positive_spectral_sum_mono (Matrix.isPositive_toEuclideanLin_iff.mpr hA)
    (Matrix.isPositive_toEuclideanLin_iff.mpr hB) _ finrank_euclideanSpace hq
  simpa only [map_sub] using
    (Matrix.isPositive_toEuclideanLin_iff.mpr (sub_nonneg.mpr hAB).posSemidef)

#print axioms positive_spectral_sum_mono
#print axioms matrix_trace_power_mono

end SBWL2TracePowerApplications

namespace SBWL2PositiveTestApplications

variable {d : Type*} [Fintype d] [DecidableEq d]

private theorem positive_tests_separate {A B : Matrix d d ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (htest : ∀ Y : Matrix d d ℂ, Y.PosSemidef →
      (Matrix.trace (A * Y)).re ≤ (Matrix.trace (B * Y)).re) : A ≤ B := by
  apply Matrix.le_iff.mpr
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hB.isHermitian.sub hA.isHermitian)
  intro x
  have htrace (M : Matrix d d ℂ) :
      Matrix.trace (M * Matrix.vecMulVec x (star x)) = star x ⬝ᵥ (M *ᵥ x) := by
    rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
  have ht := htest (Matrix.vecMulVec x (star x))
    (Matrix.posSemidef_vecMulVec_self_star x)
  rw [htrace, htrace] at ht
  have ha := (Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg x)).2
  have hb := (Complex.nonneg_iff.mp (hB.dotProduct_mulVec_nonneg x)).2
  have hle : star x ⬝ᵥ (A *ᵥ x) ≤ star x ⬝ᵥ (B *ᵥ x) :=
    Complex.le_def.mpr ⟨ht, by linarith⟩
  simpa only [Matrix.sub_mulVec, dotProduct_sub] using sub_nonneg.mpr hle

#print axioms positive_tests_separate

end SBWL2PositiveTestApplications

namespace SBWL2Applications

variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι]
local instance : Pow (Matrix d d ℂ) ℝ := ⟨CFC.rpow⟩

private theorem lieb_psd_ensemble {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (K : Matrix d d ℂ) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (M N : ι → Matrix d d ℂ) (hM : ∀ i, (M i).PosSemidef)
    (hN : ∀ i, (N i).PosSemidef) :
    (∑ i, w i * (Matrix.trace (M i ^ s * Kᴴ * N i ^ (1 - s) * K)).re) ≤
      (Matrix.trace ((∑ i, w i • M i) ^ s * Kᴴ *
        (∑ i, w i • N i) ^ (1 - s) * K)).re := by
  let f := fun p : Matrix d d ℂ × Matrix d d ℂ =>
    (Matrix.trace (p.1 ^ s * Kᴴ * p.2 ^ (1 - s) * K)).re
  have hc : ConcaveOn ℝ (Set.Ici (0 : Matrix d d ℂ) ×ˢ Set.Ici (0 : Matrix d d ℂ)) f := by
    refine ⟨(convex_Ici _).prod (convex_Ici _), ?_⟩
    intro x hx y hy a b ha hb hab
    have hb1 : b ≤ 1 := by linarith
    have hae : a = 1 - b := by linarith
    change a * (Matrix.trace (x.1 ^ s * Kᴴ * x.2 ^ (1 - s) * K)).re +
        b * (Matrix.trace (y.1 ^ s * Kᴴ * y.2 ^ (1 - s) * K)).re ≤
      (Matrix.trace ((a • x.1 + b • y.1) ^ s * Kᴴ *
        (a • x.2 + b • y.2) ^ (1 - s) * K)).re
    simpa only [hae] using
      (lieb_psd_exact hs0 hs1 K hx.1.posSemidef hy.1.posSemidef
        hx.2.posSemidef hy.2.posSemidef hb hb1)
  have h := hc.le_map_sum (t := Finset.univ) (w := w) (p := fun i => (M i, N i))
    (fun i _ => hw i) hsum (fun i _ => ⟨(hM i).nonneg, (hN i).nonneg⟩)
  simpa [f, Prod.fst_sum, Prod.snd_sum] using h

#print axioms lieb_psd_ensemble

end SBWL2Applications
