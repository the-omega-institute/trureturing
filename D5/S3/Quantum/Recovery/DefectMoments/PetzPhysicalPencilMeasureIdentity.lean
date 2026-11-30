/- GID: D5/S3/Quantum/Recovery/DefectMoments/PetzPhysicalPencilMeasureIdentity
   generality: G
   mirror-B: D5/B/S3/Quantum/Recovery/DefectMoments/PetzPhysicalPencilMeasureIdentity
   mirror-E: none(waiver:finite-matrix-proof)
   anchors: []
   utility: none
   digest: The normalized physical conditional pencil has the compact partial-trace Helstrom measure. -/

import D5.S3.Analytic.Probability.CompactResolventMeasureUniqueness
import D5.S3.Quantum.Divergence.ConditionalPencil.PetzIntegratedConditionalPencil
import D5.S3.Quantum.Divergence.ConditionalPencil.PetzNormalizedConditionalPencil
import D5.S3.Quantum.Recovery.DefectMoments.PetzCompactHelstromLaw
import D5.S3.Quantum.Recovery.DefectMoments.PetzCompactSpectralLaw

/-!
The normalized physical pencil and the partial-trace Helstrom gap give the same
measure on the closed unit interval.
-/

set_option autoImplicit false

noncomputable section

open Matrix MeasureTheory Set
open scoped ComplexOrder Kronecker MatrixOrder Matrix.Norms.L2Operator Topology
open D5.S3.Quantum.Information.PartialTraceMutualInformation
  (partialTraceRight partialTraceRight_add partialTraceRight_posSemidef trace_partialTraceRight)
open D5.S3.Quantum.Divergence.ConditionalHockeyStickOrthogonalReduction (partialTraceRight_smul)
open D5.S3.Quantum.Recovery.DefectMoments.PetzCompactHelstromLaw
  (compactHelstromMeasure isFiniteMeasure_compactHelstromMeasure affineUmegakiLoss
    integral_resolvent_eq_affineUmegakiLoss_of_interior)
open PetzFilledPencilTail (squareIntegrand physical_squareIntegrand)
open PetzNormalizedConditionalPencil
  (retainedReference retainedReference_posDef normalizedOperator normalizedResidual
    physical_normalized_square continuousOn_normalizedOperator continuousOn_normalizedResidual)
open PetzCompactSpectralLaw (moment quadratic exists_compact_spectral_law)

namespace PetzPhysicalPencilMeasureIdentity

variable {a e : Type*} [Fintype a] [DecidableEq a] [Fintype e] [DecidableEq e]

/-- The complex-linear map given by the physical partial trace over `e`. -/
def partialTraceRightLinear (a e : Type*) [Fintype e] :
    Matrix (a × e) (a × e) ℂ →ₗ[ℂ] Matrix a a ℂ where
  toFun := partialTraceRight
  map_add' := partialTraceRight_add
  map_smul' := partialTraceRight_smul

/-- The normalized endpoint operator of the filled conditional pencil. -/
def physicalOperator {X : Matrix (a × e) (a × e) ℂ} (hX : X.PosSemidef)
    (R : Matrix (a × e) (a × e) ℂ) (B v : ℝ) :
    Matrix ((a × e) × (a × e)) ((a × e) × (a × e)) ℂ :=
  let Y := retainedReference hX
  let G := R - X
  let Z := partialTraceRight G ⊗ₖ (1 : Matrix e e ℂ)
  normalizedOperator hX.isHermitian Y G Z B v

/-- The Euclidean amplitude of the same filled conditional pencil. -/
def physicalAmplitude {X : Matrix (a × e) (a × e) ℂ} (hX : X.PosSemidef)
    (R : Matrix (a × e) (a × e) ℂ) (v : ℝ) : EuclideanSpace ℂ ((a × e) × (a × e)) :=
  let Y := retainedReference hX
  let G := R - X
  let Z := partialTraceRight G ⊗ₖ (1 : Matrix e e ℂ)
  WithLp.toLp 2 (normalizedResidual hX.isHermitian Y G Z v)

/-- The measure constructed from the actual pencil is the compact Helstrom
measure of the same endpoint pair and the physical partial trace. If either
factor is empty, the Euclidean amplitude has zero squared norm and the
constructed measure has zero mass. -/
theorem exists_physicalPencilMeasure_eq_compactHelstromMeasure
    {X R : Matrix (a × e) (a × e) ℂ} (hX : X.PosSemidef) (hR : R.PosSemidef)
    {B : ℝ} (hB : 1 ≤ B) (hDom : R ≤ B • X) :
    ∃ μ : Measure unitInterval,
      μ = compactHelstromMeasure (partialTraceRightLinear a e) R X B ∧
      μ univ = ENNReal.ofReal (∫ v in Ioi (0 : ℝ), ‖physicalAmplitude hX R v‖ ^ 2) ∧
      ∀ f : C(unitInterval, ℝ),
        IntegrableOn (moment (physicalOperator hX R B) (physicalAmplitude hX R) f) (Ioi 0) ∧
        (∫ x, f x ∂μ) =
          ∫ v in Ioi (0 : ℝ), moment (physicalOperator hX R B) (physicalAmplitude hX R) f v := by
  let T := partialTraceRightLinear a e
  let Y := retainedReference hX
  let G := R - X
  let Z := partialTraceRight G ⊗ₖ (1 : Matrix e e ℂ)
  let U := physicalOperator hX R B
  let z := physicalAmplitude hX R
  let q := squareIntegrand hX.isHermitian Y G Z
  have hTpos (M : Matrix (a × e) (a × e) ℂ) (hM : M.PosSemidef) : (T M).PosSemidef :=
    partialTraceRight_posSemidef hM
  have hTtr (M : Matrix (a × e) (a × e) ℂ) : (T M).trace = M.trace :=
    trace_partialTraceRight M
  have hSupport (w : a × e → ℂ) (hw : X *ᵥ w = 0) : R *ᵥ w = 0 := by
    have hBw : (B • X) *ᵥ w = 0 := by rw [Matrix.smul_mulVec, hw, smul_zero]
    apply hR.dotProduct_mulVec_zero_iff.mp
    apply le_antisymm _ (hR.dotProduct_mulVec_nonneg w)
    simpa only [Matrix.sub_mulVec, hBw, zero_sub, dotProduct_neg, neg_nonneg] using
      (Matrix.le_iff.mp hDom).dotProduct_mulVec_nonneg w
  have hY : Y.PosDef := retainedReference_posDef hX
  -- The matrix continuity lemmas use CFC square root, inversion on the
  -- positive-definite locus, matrix multiplication and Euclidean vectorization.
  have hU : ContinuousOn U (Ioi 0) := by
    change ContinuousOn (normalizedOperator hX.isHermitian Y G Z B) (Ioi 0)
    exact (continuousOn_normalizedOperator (G := G) (Z := Z) hX hY B).mono Ioi_subset_Ici_self
  have hz : ContinuousOn z (Ioi 0) := by
    change ContinuousOn (fun v => WithLp.toLp 2 (normalizedResidual hX.isHermitian Y G Z v))
      (Ioi 0)
    exact (continuousOn_normalizedResidual (G := G) (Z := Z) hX hY).mono Ioi_subset_Ici_self
  have hSquare (v : ℝ) (hv : v ∈ Ioi (0 : ℝ)) :
      (U v).PosSemidef ∧ U v ≤ 1 ∧ ‖z v‖ ^ 2 = q 0 v ∧
      ∀ t : ℝ, 0 ≤ t → t < 1 →
        q t v = (1 - t)⁻¹ * quadratic (1 + (t * B / (1 - t)) • U v)⁻¹ (z v) := by
    obtain ⟨_, _, hU0, hU1, hnorm, hq⟩ :=
      physical_normalized_square hX hR hB hDom (v := v) (le_of_lt hv)
    have hnonneg : 0 ≤ U v := hU0
    exact ⟨Matrix.nonneg_iff_posSemidef.mp hnonneg, hU1, hnorm, fun t ht ht1 => (hq t ht ht1).2⟩
  have hmass : IntegrableOn (fun v => ‖z v‖ ^ 2) (Ioi (0 : ℝ)) := by
    rcases isEmpty_or_nonempty (a × e) with hEmpty | hNonempty
    · let _ : IsEmpty ((a × e) × (a × e)) := ⟨fun i => @IsEmpty.false _ hEmpty i.1⟩
      have hzero : (fun v => ‖z v‖ ^ 2) = (fun _ : ℝ => (0 : ℝ)) := by
        funext v
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_eq_zero (fun i _ => isEmptyElim i)
      rw [hzero]
      exact integrable_zero ℝ ℝ _
    · obtain ⟨⟨i, j⟩⟩ := hNonempty
      let _ : Nonempty a := ⟨i⟩
      let _ : Nonempty e := ⟨j⟩
      obtain ⟨_, _, _, _, _, _, htail⟩ :=
        physical_squareIntegrand hX hR hSupport (δ := 1) zero_lt_one
      have hq0 : IntegrableOn (q 0) (Ioi (0 : ℝ)) := htail 0 le_rfl (by simp)
      exact hq0.congr_fun (fun v hv => (hSquare v hv).2.2.1.symm) measurableSet_Ioi
  obtain ⟨μ, hμFinite, _, hTests, hMass, hResolvent⟩ :=
    exists_compact_spectral_law U z hU hz
      (fun v hv => (hSquare v hv).1) (fun v hv => (hSquare v hv).2.1) hmass
  let _ : IsFiniteMeasure μ := hμFinite
  let _ : IsFiniteMeasure (compactHelstromMeasure T R X B) :=
    isFiniteMeasure_compactHelstromMeasure T hTpos hTtr hR hX B
  have hLoss (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
      affineUmegakiLoss T R X t / t ^ 2 = ∫ v in Ioi (0 : ℝ), q t v := by
    have hMix : (1 - t) • X + t • R = X + (t : ℂ) • (R - X) := by
      rw [Complex.coe_smul]
      module
    rw [affineUmegakiLoss, hMix]
    exact (PetzIntegratedConditionalPencil.partialTraceRight_loss_div_sq_eq_integral
      hX hR hSupport ht ht1).2
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  have hInterior (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
      (∫ x : unitInterval, (1 + (t * B / (1 - t)) * (x : ℝ))⁻¹ ∂μ) =
        ∫ x : unitInterval, (1 + (t * B / (1 - t)) * (x : ℝ))⁻¹
          ∂compactHelstromMeasure T R X B := by
    have hremain : 0 < 1 - t := sub_pos.mpr ht1
    have hs : 0 ≤ t * B / (1 - t) := div_nonneg (mul_nonneg ht.le hBpos.le) hremain.le
    calc
      _ = ∫ v in Ioi (0 : ℝ), quadratic (1 + (t * B / (1 - t)) • U v)⁻¹ (z v) :=
        (hResolvent _ hs).2
      _ = ∫ v in Ioi (0 : ℝ), (1 - t) * q t v := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro v hv
        change quadratic (1 + (t * B / (1 - t)) • U v)⁻¹ (z v) = (1 - t) * q t v
        rw [(hSquare v hv).2.2.2 t ht.le ht1, mul_inv_cancel_left₀ hremain.ne']
      _ = (1 - t) * (affineUmegakiLoss T R X t / t ^ 2) := by
        rw [integral_const_mul, hLoss t ht ht1]
      _ = _ := (integral_resolvent_eq_affineUmegakiLoss_of_interior T hTpos hTtr
        hR hX hB hDom ht ht1).symm
  refine ⟨μ, ?_, hMass, hTests⟩
  apply CompactResolventMeasureUniqueness.eq_of_unitInterval_resolvent_integrals
    μ (compactHelstromMeasure T R X B) (ε := 1) zero_lt_one
  intro s hs
  have hspos : 0 < s := hs.1
  let t := s / (B + s)
  have hsum : 0 < B + s := add_pos hBpos hspos
  have ht : 0 < t := div_pos hspos hsum
  have ht1 : t < 1 := (div_lt_one₀ hsum).2 (lt_add_of_pos_left s hBpos)
  have hremain : 1 - t = B / (B + s) := by
    dsimp only [t]
    field_simp [hsum.ne'] <;> ring
  have hparam : t * B / (1 - t) = s := by
    rw [hremain]
    dsimp only [t]
    field_simp [hsum.ne', hBpos.ne'] <;> ring
  simpa only [hparam] using hInterior t ht ht1

end PetzPhysicalPencilMeasureIdentity
