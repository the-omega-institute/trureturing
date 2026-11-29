/- GID: D5/S3/Quantum/Recovery/DefectMoments/PetzPhysicalHelstromDensity
   generality: G
   mirror-B: D5/B/S3/Quantum/Recovery/DefectMoments/PetzPhysicalHelstromDensity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Identify the trace-norm density of entropy loss and prove a sharp lower-tail bound. -/

import D5.S3.Quantum.Divergence.ForwardHockeyStickIntegral
import D5.S3.Quantum.Divergence.FaithfulConditionalGap
import D5.S3.Quantum.Foundation.FiniteTraceDistance
import OmegaBuild.Commands

/-!
# The physical Helstrom density of Umegaki entropy loss

For finite PSD matrices and a positive trace-preserving complex-linear map,
the entropy loss is the Lebesgue integral of the Helstrom gap divided by
the threshold. The input and output references are positive definite.
For trace-one PSD inputs the density is bounded by one, with a sharp lower-tail coefficient.
-/

compile_only_with_mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Matrix MeasureTheory RHLinalg Set
open scoped CStarAlgebra ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open D5.S3.Quantum.Divergence.FaithfulConditionalGap (positive_trace_contraction)
open D5.S3.Quantum.Divergence.ForwardHockeyStickIntegral
  (forwardProfile integral_forwardProfile_eq_umegaki)
open D5.S3.Quantum.Foundation.FiniteTraceDistance
  (traceNorm traceNorm_add_le traceNorm_neg traceNorm_of_posSemidef trace_norm_jordan_mass
    traceNorm_sub_orthogonal)

namespace D5.S3.Quantum.Recovery.DefectMoments.PetzPhysicalHelstromDensity

variable {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- The difference in positive-part masses, expressed by the two trace norms. -/
def helstromGap (T : Matrix a a ℂ →ₗ[ℂ] Matrix b b ℂ)
    (ρ σ : Matrix a a ℂ) (u : ℝ) : ℝ :=
  (traceNorm (ρ - u • σ) - traceNorm (T ρ - u • T σ)) / 2

/-- The physical gap density at positive thresholds. -/
def helstromGapDensity (T : Matrix a a ℂ →ₗ[ℂ] Matrix b b ℂ)
    (ρ σ : Matrix a a ℂ) (u : ℝ) : ℝ :=
  (traceNorm (ρ - u • σ) - traceNorm (T ρ - u • T σ)) / (2 * u)

omit [DecidableEq a] [DecidableEq b] in
private theorem density_eq_gap_div (T : Matrix a a ℂ →ₗ[ℂ] Matrix b b ℂ)
    (ρ σ : Matrix a a ℂ) (u : ℝ) :
    helstromGapDensity T ρ σ u = helstromGap T ρ σ u / u := by
  unfold helstromGapDensity helstromGap
  rw [div_div]

omit [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] in
private theorem map_pencil (T : Matrix a a ℂ →ₗ[ℂ] Matrix b b ℂ)
    (A B : Matrix a a ℂ) (u : ℝ) :
    T (A - u • B) = T A - u • T B := by
  exact ((T.restrictScalars ℝ).map_sub A (u • B)).trans
    (congrArg (fun X => T A - X) ((T.restrictScalars ℝ).map_smul u B))

omit [DecidableEq a] in
private theorem trace_pencil (A B : Matrix a a ℂ) (u : ℝ) :
    rtrace (A - u • B) = rtrace A - u * rtrace B := by
  rw [rtrace_sub]
  simp only [rtrace, Matrix.trace_smul, RCLike.smul_re]

omit [DecidableEq a] [DecidableEq b] in
private theorem map_trace_pencil (T : Matrix a a ℂ →ₗ[ℂ] Matrix b b ℂ)
    (htrace : ∀ X, (T X).trace = X.trace) (A B : Matrix a a ℂ) (u : ℝ) :
    rtrace (T A - u • T B) = rtrace (A - u • B) := by
  rw [← map_pencil T A B u]
  exact congrArg Complex.re (htrace (A - u • B))

private theorem jordan_trace_masses (X : Matrix a a ℂ) (hX : X.IsHermitian) :
    2 * rtrace X⁺ = traceNorm X + rtrace X ∧
      2 * rtrace X⁻ = traceNorm X - rtrace X := by
  have hdiff := congrArg (fun Y : Matrix a a ℂ => rtrace Y)
    (CFC.posPart_sub_negPart X hX)
  rw [rtrace_sub] at hdiff
  have hsum := trace_norm_jordan_mass X hX
  change traceNorm X = rtrace X⁺ + rtrace X⁻ at hsum
  constructor <;> linarith

private theorem forwardProfile_eq_posPart_trace {A B : Matrix a a ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (u : ℝ) :
    forwardProfile hA hB u = rtrace (A - u • B)⁺ := by
  have hX := hA.sub (hB.smul (IsSelfAdjoint.all u))
  have hpart : hermPosPart hX = (A - u • B)⁺ := by
    rw [CFC.posPart_def, cfcₙ_eq_cfc (hf0 := by simp), hX.cfc_eq]
    rfl
  exact congrArg (fun X : Matrix a a ℂ => rtrace X) hpart

/-- Trace preservation cancels the trace correction in the positive-part profile. -/
theorem helstromGap_eq_forwardProfile_sub (T : Matrix a a ℂ →ₗ[ℂ] Matrix b b ℂ)
    (htrace : ∀ X, (T X).trace = X.trace) {ρ σ : Matrix a a ℂ}
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (hTρ : (T ρ).IsHermitian) (hTσ : (T σ).IsHermitian) (u : ℝ) :
    helstromGap T ρ σ u = forwardProfile hρ hσ u - forwardProfile hTρ hTσ u := by
  rw [forwardProfile_eq_posPart_trace hρ hσ, forwardProfile_eq_posPart_trace hTρ hTσ]
  have hin := (jordan_trace_masses _ (hρ.sub (hσ.smul (IsSelfAdjoint.all u)))).1
  have hout := (jordan_trace_masses _ (hTρ.sub (hTσ.smul (IsSelfAdjoint.all u)))).1
  rw [map_trace_pencil T htrace ρ σ u] at hout
  unfold helstromGap
  linarith

omit [DecidableEq a] [DecidableEq b] in
private theorem helstromGap_nonneg (T : Matrix a a ℂ →ₗ[ℂ] Matrix b b ℂ)
    (hpos : ∀ X, 0 ≤ X → 0 ≤ T X) (htrace : ∀ X, (T X).trace = X.trace)
    {ρ σ : Matrix a a ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (u : ℝ) :
    0 ≤ helstromGap T ρ σ u := by
  classical
  have h := positive_trace_contraction T hpos htrace (ρ - u • σ)
    (hρ.sub (hσ.smul (IsSelfAdjoint.all u)))
  rw [map_pencil T ρ σ u] at h
  exact div_nonneg (sub_nonneg.mpr h) (by norm_num)

omit [DecidableEq a] in
private theorem traceNorm_eq_rtrace {X : Matrix a a ℂ} (hX : X.PosSemidef) :
    traceNorm X = rtrace X := by
  have h := congrArg Complex.re (traceNorm_of_posSemidef hX)
  change traceNorm X = rtrace X at h
  exact h

omit [DecidableEq a] [DecidableEq b] in
private theorem helstromGap_le (T : Matrix a a ℂ →ₗ[ℂ] Matrix b b ℂ)
    (hpos : ∀ X, 0 ≤ X → 0 ≤ T X) (htrace : ∀ X, (T X).trace = X.trace)
    {ρ σ : Matrix a a ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hρtr : ρ.trace = 1) (hσtr : σ.trace = 1) {u : ℝ} (hu : 0 ≤ u) :
    helstromGap T ρ σ u ≤ u := by
  classical
  have hρmass : rtrace ρ = 1 := by simp only [rtrace, hρtr, RCLike.one_re]
  have hσmass : rtrace σ = 1 := by simp only [rtrace, hσtr, RCLike.one_re]
  have hinput : traceNorm (ρ - u • σ) ≤ 1 + u := calc
    traceNorm (ρ - u • σ) ≤ traceNorm ρ + traceNorm (u • σ) := by
      simpa only [sub_eq_add_neg, traceNorm_neg] using traceNorm_add_le ρ (-(u • σ))
    _ = 1 + u := by
      rw [traceNorm_eq_rtrace hρ, traceNorm_eq_rtrace (hσ.smul hu), hρmass]
      simp only [rtrace, Matrix.trace_smul, hσtr, RCLike.smul_re, RCLike.one_re, mul_one]
  have hTout : (T ρ - u • T σ).IsHermitian :=
    (hpos ρ hρ.nonneg).posSemidef.isHermitian.sub
      ((hpos σ hσ.nonneg).posSemidef.isHermitian.smul (IsSelfAdjoint.all u))
  have hj := (jordan_trace_masses _ hTout).2
  rw [map_trace_pencil T htrace ρ σ u, trace_pencil, hρmass, hσmass, mul_one] at hj
  have hnegative : 0 ≤ rtrace (T ρ - u • T σ)⁻ :=
    (Complex.nonneg_iff.mp
      (CFC.negPart_nonneg (T ρ - u • T σ)).posSemidef.trace_nonneg).1
  unfold helstromGap
  linarith

omit [DecidableEq a] [DecidableEq b] in
/-- The density lies in the unit interval at every positive threshold. -/
theorem helstromGapDensity_nonneg_le_one (T : Matrix a a ℂ →ₗ[ℂ] Matrix b b ℂ)
    (hpos : ∀ X, 0 ≤ X → 0 ≤ T X) (htrace : ∀ X, (T X).trace = X.trace)
    {ρ σ : Matrix a a ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hρtr : ρ.trace = 1) (hσtr : σ.trace = 1) {u : ℝ} (hu : 0 < u) :
    0 ≤ helstromGapDensity T ρ σ u ∧ helstromGapDensity T ρ σ u ≤ 1 := by
  rw [density_eq_gap_div]
  exact ⟨div_nonneg (helstromGap_nonneg T hpos htrace hρ.isHermitian hσ.isHermitian u) hu.le,
    (div_le_one hu).mpr (helstromGap_le T hpos htrace hρ hσ hρtr hσtr hu.le)⟩

/-- The Helstrom density integrates to the Umegaki entropy loss. The source
and its image may be singular, and the trace masses need not be normalized. -/
theorem relativeEntropyLoss_eq_integral_helstromGapDensity
    (T : Matrix a a ℂ →ₗ[ℂ] Matrix b b ℂ)
    (hpos : ∀ X, 0 ≤ X → 0 ≤ T X) (htrace : ∀ X, (T X).trace = X.trace)
    {ρ σ : Matrix a a ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosDef) (hTσ : (T σ).PosDef) :
    IntegrableOn (helstromGapDensity T ρ σ) (Ioi 0) ∧
      (ρ * (CFC.log ρ - CFC.log σ)).trace.re -
        (T ρ * (CFC.log (T ρ) - CFC.log (T σ))).trace.re =
        ∫ u in Ioi (0 : ℝ), helstromGapDensity T ρ σ u := by
  have hTρ : (T ρ).PosSemidef := (hpos ρ hρ.nonneg).posSemidef
  obtain ⟨hleftIn, hrightIn, hIn⟩ := integral_forwardProfile_eq_umegaki hρ hσ
  obtain ⟨hleftOut, hrightOut, hOut⟩ := integral_forwardProfile_eq_umegaki hTρ hTσ
  let E := forwardProfile hρ.isHermitian hσ.isHermitian
  let F := forwardProfile hTρ.isHermitian hTσ.isHermitian
  let leftIn (u : ℝ) := (E u - rtrace (ρ - u • σ)) / u
  let leftOut (u : ℝ) := (F u - rtrace (T ρ - u • T σ)) / u
  let rightIn (u : ℝ) := E u / u
  let rightOut (u : ℝ) := F u / u
  let g := helstromGapDensity T ρ σ
  change IntegrableOn leftIn (Ioo 0 1) at hleftIn
  change IntegrableOn leftOut (Ioo 0 1) at hleftOut
  change IntegrableOn rightIn (Ioi 1) at hrightIn
  change IntegrableOn rightOut (Ioi 1) at hrightOut
  change (ρ * (CFC.log ρ - CFC.log σ)).trace.re =
    (∫ u in Ioo (0 : ℝ) 1, leftIn u) + (∫ u in Ioi (1 : ℝ), rightIn u) +
      rtrace (ρ - σ) at hIn
  change (T ρ * (CFC.log (T ρ) - CFC.log (T σ))).trace.re =
    (∫ u in Ioo (0 : ℝ) 1, leftOut u) + (∫ u in Ioi (1 : ℝ), rightOut u) +
      rtrace (T ρ - T σ) at hOut
  have hgap (u : ℝ) : helstromGap T ρ σ u = E u - F u :=
    helstromGap_eq_forwardProfile_sub T htrace hρ.isHermitian hσ.isHermitian
      hTρ.isHermitian hTσ.isHermitian u
  have hleft : (fun u => leftIn u - leftOut u) = g := by
    funext u
    unfold leftIn leftOut g
    rw [map_trace_pencil T htrace ρ σ u, ← sub_div, density_eq_gap_div, hgap u]
    ring
  have hright : (fun u => rightIn u - rightOut u) = g := by
    funext u
    unfold rightIn rightOut g
    rw [← sub_div, density_eq_gap_div, hgap u]
  have hLi : IntegrableOn g (Ioo 0 1) := hleft ▸ hleftIn.sub hleftOut
  have hRi : IntegrableOn g (Ioi 1) := hright ▸ hrightIn.sub hrightOut
  have hL'i : IntegrableOn g (Ioc 0 1) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    exact hLi
  have hcover : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := Ioc_union_Ioi_eq_Ioi zero_le_one
  have hsplit : (∫ u in Ioi (0 : ℝ), g u) =
      (∫ u in Ioo (0 : ℝ) 1, g u) + ∫ u in Ioi (1 : ℝ), g u := by
    rw [← hcover, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hL'i hRi,
      integral_Ioc_eq_integral_Ioo]
  have hIL : (∫ u in Ioo (0 : ℝ) 1, g u) =
      (∫ u in Ioo (0 : ℝ) 1, leftIn u) - ∫ u in Ioo (0 : ℝ) 1, leftOut u := by
    rw [← hleft, integral_sub hleftIn hleftOut]
  have hIR : (∫ u in Ioi (1 : ℝ), g u) =
      (∫ u in Ioi (1 : ℝ), rightIn u) - ∫ u in Ioi (1 : ℝ), rightOut u := by
    rw [← hright, integral_sub hrightIn hrightOut]
  have hcorrection : rtrace (T ρ - T σ) = rtrace (ρ - σ) := by
    simpa only [one_smul] using map_trace_pencil T htrace ρ σ 1
  refine ⟨?_, ?_⟩
  · change IntegrableOn g (Ioi 0)
    rw [← hcover]
    exact hL'i.union hRi
  · change _ = ∫ u in Ioi (0 : ℝ), g u
    rw [hsplit, hIL, hIR, hIn, hOut, hcorrection]
    ring

omit [DecidableEq a] [DecidableEq b] in
/-- The physical entropy loss on a lower interval has a dimension-free upper bound. -/
theorem integral_helstromGapDensity_Ioc_le (T : Matrix a a ℂ →ₗ[ℂ] Matrix b b ℂ)
    (hpos : ∀ X, 0 ≤ X → 0 ≤ T X) (htrace : ∀ X, (T X).trace = X.trace)
    {ρ σ : Matrix a a ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosDef) (hTσ : (T σ).PosDef)
    (hρtr : ρ.trace = 1) (hσtr : σ.trace = 1) {δ : ℝ} (hδ : 0 ≤ δ) :
    (∫ u in Ioc (0 : ℝ) δ, helstromGapDensity T ρ σ u) ≤ δ := by
  classical
  have hi := (relativeEntropyLoss_eq_integral_helstromGapDensity T hpos htrace hρ hσ hTσ).1.mono_set
    (show Ioc (0 : ℝ) δ ⊆ Ioi 0 from fun _ hu => hu.1)
  have hconst : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc 0 δ) :=
    integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  calc
    _ ≤ ∫ _ in Ioc (0 : ℝ) δ, (1 : ℝ) :=
      setIntegral_mono_on hi hconst measurableSet_Ioc fun _ hu =>
        (helstromGapDensity_nonneg_le_one T hpos htrace hρ hσ.posSemidef hρtr hσtr hu.1).2
    _ = δ := by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le hδ, sub_zero, smul_eq_mul, mul_one]

/-- A diagonal two-state experiment with scalar output approaches the coefficient one. -/
theorem helstromGap_sharp_example {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ (T : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 1) (Fin 1) ℂ)
      (ρ σ : Matrix (Fin 2) (Fin 2) ℂ),
      (∀ X, 0 ≤ X → 0 ≤ T X) ∧ (∀ X, (T X).trace = X.trace) ∧
      ρ.PosSemidef ∧ σ.PosDef ∧ (T σ).PosDef ∧ ρ.trace = 1 ∧ σ.trace = 1 ∧
      (∀ u ∈ Icc (0 : ℝ) 1, helstromGap T ρ σ u = (1 - ε) * u) ∧
      (∀ δ ∈ Icc (0 : ℝ) 1,
        (∫ u in Ioc (0 : ℝ) δ, helstromGapDensity T ρ σ u) = (1 - ε) * δ) := by
  let diag (x y : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(x : ℂ), (y : ℂ)]
  have hdiag_trace (x y : ℝ) : (diag x y).trace = (x : ℂ) + (y : ℂ) := by
    simp [diag, Fin.sum_univ_two]
  have hdiag_psd (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : (diag x y).PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    fin_cases i
    · exact Complex.zero_le_real.mpr hx
    · exact Complex.zero_le_real.mpr hy
  let ρ := diag 0 1
  let σ := diag (1 - ε) ε
  let T : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 1) (Fin 1) ℂ :=
    (LinearMap.toSpanSingleton ℂ _ (1 : Matrix (Fin 1) (Fin 1) ℂ)).comp
      (Matrix.traceLinearMap (Fin 2) ℂ ℂ)
  have hpos (X : Matrix (Fin 2) (Fin 2) ℂ) (hX : 0 ≤ X) : 0 ≤ T X := by
    change 0 ≤ X.trace • (1 : Matrix (Fin 1) (Fin 1) ℂ)
    exact (Matrix.PosSemidef.one.smul hX.posSemidef.trace_nonneg).nonneg
  have htrace (X : Matrix (Fin 2) (Fin 2) ℂ) : (T X).trace = X.trace := by
    change (X.trace • (1 : Matrix (Fin 1) (Fin 1) ℂ)).trace = X.trace
    simp [Matrix.trace_smul, Matrix.trace_one]
  have hρ : ρ.PosSemidef := hdiag_psd 0 1 le_rfl zero_le_one
  have hσ : σ.PosDef := by
    apply Matrix.posDef_diagonal_iff.mpr
    intro i
    fin_cases i
    · exact Complex.zero_lt_real.mpr (sub_pos.mpr hε1)
    · exact Complex.zero_lt_real.mpr hε
  have hρtr : ρ.trace = 1 := by
    change (diag 0 1).trace = 1
    simp only [hdiag_trace, Complex.ofReal_zero, Complex.ofReal_one, zero_add]
  have hσtr : σ.trace = 1 := by
    change (diag (1 - ε) ε).trace = 1
    rw [hdiag_trace, Complex.ofReal_sub, Complex.ofReal_one, sub_add_cancel]
  have hTρ : T ρ = 1 := by
    change ρ.trace • (1 : Matrix (Fin 1) (Fin 1) ℂ) = 1
    rw [hρtr, one_smul]
  have hTσ : T σ = 1 := by
    change σ.trace • (1 : Matrix (Fin 1) (Fin 1) ℂ) = 1
    rw [hσtr, one_smul]
  have hTσpd : (T σ).PosDef := hTσ.symm ▸ Matrix.PosDef.one
  have gap_eq (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : helstromGap T ρ σ u = (1 - ε) * u := by
    let P := diag 0 (1 - u * ε)
    let N := diag (u * (1 - ε)) 0
    have hP : P.PosSemidef := hdiag_psd 0 _ le_rfl
      (sub_nonneg.mpr ((mul_le_of_le_one_left hε.le hu.2).trans hε1.le))
    have hN : N.PosSemidef := hdiag_psd _ 0
      (mul_nonneg hu.1 (sub_nonneg.mpr hε1.le)) le_rfl
    have horth : P * N = 0 := by
      unfold P N diag
      rw [Matrix.diagonal_mul_diagonal]
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;> simp
    have hpencil : ρ - u • σ = P - N := by
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [ρ, σ, P, N, diag, Matrix.smul_apply, Matrix.sub_apply,
          Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_mul]
    have houtput :
        traceNorm ((1 : Matrix (Fin 1) (Fin 1) ℂ) - u • 1) = 1 - u := by
      have he : (1 : Matrix (Fin 1) (Fin 1) ℂ) - u • 1 = (1 - u) • 1 := by
        rw [sub_smul, one_smul]
      have hpsd : ((1 - u) • (1 : Matrix (Fin 1) (Fin 1) ℂ)).PosSemidef :=
        Matrix.PosSemidef.one.smul (sub_nonneg.mpr hu.2)
      rw [he, traceNorm_eq_rtrace hpsd]
      simp [rtrace, Matrix.trace_smul, Matrix.trace_one]
    unfold helstromGap
    rw [hpencil, traceNorm_sub_orthogonal P N hP hN horth, hTρ, hTσ, houtput]
    simp only [P, N, hdiag_trace, Complex.add_re, Complex.ofReal_re]
    ring
  refine ⟨T, ρ, σ, hpos, htrace, hρ, hσ, hTσpd, hρtr, hσtr, gap_eq, ?_⟩
  intro δ hδ
  calc
    _ = ∫ _ in Ioc (0 : ℝ) δ, (1 - ε) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
      rw [density_eq_gap_div, gap_eq u ⟨hu.1.le, hu.2.trans hδ.2⟩]
      exact mul_div_cancel_right₀ _ hu.1.ne'
    _ = _ := by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le hδ.1, sub_zero, smul_eq_mul]
      exact mul_comm δ (1 - ε)

end D5.S3.Quantum.Recovery.DefectMoments.PetzPhysicalHelstromDensity
