/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/SignedVolume
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/SignedVolume
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Uniform first variation of one signed cutoff volume. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.ChartMass
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.ClippingRadius
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.ChartWindow
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchJointGeometry
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.FaceMinimumChartVolume
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.ChartRates
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.VolumeReduction
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.PolarShell
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchActiveRate
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FixedReference
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.BandRate
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.ReferenceChart
import Mathlib.Tactic

set_option maxHeartbeats 3000000
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.SignedVolume

noncomputable section

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.ChartWindow

open Filter Set
open scoped Topology ENNReal ContDiff
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap QuarticDepthInfima WeightedCappedLimit
open MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile
open MovingCapWeakGap.ContactBranchJointGeometry MovingCapWeakGap.ContactBranchDisagreementVolume
open MovingCapWeakGap.ContactBranchDisagreementCoefficient MovingCapWeakGap.ContactRegularity MovingCapWeakGap.ContactSublevelVolume
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open MovingCapWeakGap.ContactSignedDensity
open Set Filter Topology
open MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile MovingCapWeakGap.ContactSublevelVolume
open MovingCapWeakGap.ContactDeficit MovingCapWeakGap.CenteredRate.ReferenceRates
open MovingCapWeakGap.ContactFace.UpperFaceMinimum MovingCapWeakGap.ContactBranchDisagreementVolume
open Set MeasureTheory Filter Real Topology
open FixedCapAnchorRadial FixedCapWeakGap QuarticDepthInfima WeightedCappedLimit JointDirectionReduction
open MovingCapWeakGap.ContactBranchDisagreementVolume MovingCapWeakGap.ContactBranchDisagreementCoefficient
open MovingCapWeakGap.ContactSignedDensity MovingCapWeakGap.ContactBranchJointGeometry MovingCapWeakGap.ContactBranchVariableGeometry
open MovingCapWeakGap.ContactOptimizerInvariantLaw
open scoped symmDiff
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.ChartRates
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.VolumeReduction
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.PolarShell
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchActiveRate

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.BandRate
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FixedReference

open MovingCapWeakGap.ContactBranchActiveRateGeometry



open Asymptotics
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.SmoothData D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.ChartMass D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.ClippingRadius

private theorem first_variation_comp_differentiable
    {I P Y Z : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {l : Filter I} {Δ : I → P} {y : I → Y} {y₀ : Y} {g : Y → Z}
    {B : P →L[ℝ] Y} {A : Y →L[ℝ] Z}
    (hy : Tendsto y l (𝓝 y₀))
    (hB : (fun i => y i-y₀-B (Δ i)) =o[l] Δ) (hA : HasFDerivAt g A y₀) :
    (fun i => g (y i)-g y₀-(A.comp B) (Δ i)) =o[l] Δ := by
  have hO' : (fun i => y i-y₀-B (Δ i)+B (Δ i)) =O[l] Δ :=
    hB.isBigO.add (B.isBigO_comp Δ l)
  have hO : (fun i => y i-y₀) =O[l] Δ := by simpa only [sub_add_cancel] using hO'
  have hTaylor : (fun i => g (y i)-g y₀-A (y i-y₀)) =o[l] Δ :=
    (hA.isLittleO.comp_tendsto hy).trans_isBigO hO
  have hLinear : (fun i => A (y i-y₀-B (Δ i))) =o[l] Δ :=
    (A.isBigO_comp (fun i => y i-y₀-B (Δ i)) l).trans_isLittleO hB
  apply (hTaylor.add hLinear).congr' ?_ EventuallyEq.rfl
  apply Eventually.of_forall
  intro i
  change g (y i)-g y₀-A (y i-y₀)+A (y i-y₀-B (Δ i)) =
    g (y i)-g y₀-A (B (Δ i))
  simp only [map_sub]
  abel


private theorem two_parameter_cutoff_variation
    {I : Type*} {l : Filter I} {p : I → ℝ × ℝ} {p₀ : ℝ × ℝ}
    {b y : I → ℝ} {b₀ C J : ℝ}
    {m : (ℝ × ℝ) × ℝ → ℝ} {L : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ}
    {B : (ℝ × ℝ) →L[ℝ] ℝ} {t d e : I → ℝ}
    (hp : Tendsto p l (𝓝 p₀)) (hb : Tendsto b l (𝓝 b₀))
    (hB : (fun i => b i-b₀-B (p i-p₀)) =o[l] fun i => p i-p₀)
    (hL : HasFDerivAt m L (p₀,b₀))
    (he : Tendsto e l (𝓝 0))
    (hBound : ∀ᶠ i in l, 0 ≤ t i ∧ 0 ≤ d i ∧ t i ≤ e i ∧ d i ≤ e i ∧
      |y i-m (p i,b i)| ≤ C*(t i)^3+J*(d i)^2*(t i)^2)
    (hComparable : e =O[l] fun i => p i-p₀) :
    let N := L.comp ((ContinuousLinearMap.id ℝ (ℝ × ℝ)).prod B)
    (fun i => y i-m (p₀,b₀)-N (p i-p₀)) =o[l] fun i => p i-p₀ := by
  intro N
  have hPair : (fun i => (p i,b i)-(p₀,b₀)-
      ((ContinuousLinearMap.id ℝ (ℝ × ℝ)).prod B) (p i-p₀)) =o[l] fun i => p i-p₀ := by
    have hz : (fun _ : I => (0 : ℝ × ℝ)) =o[l] fun i => p i-p₀ := isLittleO_zero _ _
    convert hz.prod_left hB using 1
    ext i <;> simp
  have hM := first_variation_comp_differentiable (hp.prodMk_nhds hb) hPair hL
  have hTube : (fun i => y i-m (p i,b i)) =O[l] fun i => (e i)^3 := by
    apply IsBigO.of_bound (|C|+|J|) _
    filter_upwards [hBound,he.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with i hb he
    obtain ⟨ht,hd,htE,hdE,hy⟩ := hb
    have hN : 0 ≤ e i := ht.trans htE
    have ht3 := pow_le_pow_left₀ ht htE 3
    have hdt : (d i)^2*(t i)^2 ≤ (e i)^3 := by
      calc
        _ ≤ (e i)^2*(e i)^2 := mul_le_mul (pow_le_pow_left₀ hd hdE _) (pow_le_pow_left₀ ht htE _)
          (sq_nonneg _) (sq_nonneg _)
        _ = (e i)^3*e i := by ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity) he.le
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hN _)]
    refine hy.trans ?_
    calc
      _ ≤ |C| *(t i)^3 + |J| *((d i)^2*(t i)^2) := by
        rw [mul_assoc J]
        exact add_le_add (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
          (mul_le_mul_of_nonneg_right (le_abs_self J) (by positivity))
      _ ≤ |C| *(e i)^3+|J| *(e i)^3 := add_le_add
        (mul_le_mul_of_nonneg_left ht3 (abs_nonneg _)) (mul_le_mul_of_nonneg_left hdt (abs_nonneg _))
      _ = _ := by ring
  have hSmall : (fun i => (e i)^3) =o[l] e := by
    have hz : Tendsto (fun i => (e i)^2) l (𝓝 0) := by simpa using he.pow 2
    apply ((isLittleO_one_iff ℝ).mpr hz).mul_isBigO (isBigO_refl e l) |>.congr
    · intro i
      simp [pow_succ]
    · intro i
      simp
  have hLift := (hTube.trans_isLittleO hSmall).trans_isBigO hComparable
  apply (hLift.add hM).congr' ?_ EventuallyEq.rfl
  apply Eventually.of_forall
  intro i
  change y i-m (p i,b i)+(m (p i,b i)-m (p₀,b₀)-N (p i-p₀)) =
    y i-m (p₀,b₀)-N (p i-p₀)
  ring


open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.ReferenceChart

theorem moving_cap_fixed_reference_first_variation :
    let readH (input : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ)) :=
      let (cap, weight, depth, direction) := input
      lineHessian (normalizeCost 1 0 weight cap) depth direction
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    let k := (3 * leadingGap rho 1 / (2 * anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
    let H := 5 * anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let a := H*D/(H+D)
    let G := jointSeparation rho (0,k,k)
    let energy (p : ℝ × ℝ) (y : (ℝ × ℝ) × (ℝ × ℝ)) :=
      readH (capAt rho p, p.1^5, y.1, y.2)
    let Q (p : ℝ × ℝ) := sInf (energy p '' cappedUnitDirections)
    ∃ (W : ℝ → ℝ) (R T : ℝ), W 0 = k ∧ ContDiffAt ℝ 2 W 0 ∧ 0 < R ∧ 0 < T ∧
      (∀ t w : ℝ, 0 < t → t < T → |w - k| < T →
        (∃ y ∈ cappedUnitDirections, energy (t, w) y = Q (t, w) ∧
          ∀ z ∈ cappedUnitDirections, energy (t, w) z = Q (t, w) →
            z.1 = y.1 ∧ (z.1.2 = 1 ↔ w ≤ W t)) ∧
        ∀ y ∈ cappedUnitDirections, energy (t, w) y = Q (t, w) → W t < w →
          let E (r : ℝ) := normalizedReferenceExcess rho w (t, scaledDepth t y.1, (r, r))
          ∃ m ∈ Ioo (k - R) (k + R), IsMinOn E (Icc (k - R) (k + R)) m ∧
            ∀ r ∈ Icc (k - R) (k + R), E r = E m → r = m) ∧
      ∃ (Wₛ : ℝ → ℝ) (x : ℝ × ℝ → ℝ × ℝ) (τ : ℝ × ℝ → ℝ),
        Wₛ 0 = k ∧ ContDiffAt ℝ 2 Wₛ 0 ∧ W =ᶠ[𝓝[>] 0] Wₛ ∧
        x (0,k) = (k,k) ∧ ContDiffAt ℝ 2 x (0,k) ∧
        (∀ᶠ p in 𝓝 (0,k), movingGradient rho (p,x p) = 0) ∧
        τ (0,k) = 1 ∧ ContDiffAt ℝ 1 τ (0,k) ∧
        (∀ᶠ p in 𝓝 (0,k), p.2 ≠ Wₛ p.1 →
          ((x p).2-(x p).1)/(p.2-Wₛ p.1) = τ p) ∧
        let face (z : (ℝ × ℝ) × ℝ) :=
          energyAverage rho ((z.1.1,z.1.2,x z.1),z.1.2-Wₛ z.1.1,(z.2,z.2-τ z.1))
        let Bf := (fderiv ℝ face ((0,k),D/(H+D))).comp
          (ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ)
        let M := actualPolarMass rho (√a+1) Wₛ x
        let A := (fderiv ℝ M ((0,k),a)).comp ((ContinuousLinearMap.id ℝ (ℝ × ℝ)).prod Bf)
        ∀ L ε : ℝ, 0 < L → 0 < ε → ∃ δ > 0, δ ≤ T ∧
          ∀ t w : ℝ, 0 < t → t < δ → |w-k| < δ → W t < w →
          ∀ y ∈ cappedUnitDirections, energy (t,w) y = Q (t,w) →
            let x := scaledDepth t y.1
            let d := w-W t
            let E (r : ℝ) := normalizedReferenceExcess rho w (t,x,(r,r))
            ∀ m ∈ Icc (k-R) (k+R), IsMinOn E (Icc (k-R) (k+R)) m →
              ∀ ell ∈ Icc (-L) L,
                let gate := contactSamples (energy (t,w)) y.2 (Q (t,w)+t^2*E m+t^4*d^2*ell)
                let P := branchGate t (fun β => arcsin (t*β)) gate
                let N := branchGate t (fun β => π-arcsin (t*β)) gate
                let V := volume.real (P ∆ N)
                |V/(t*d^3)-32*k*(√a)^3/(3*G*√H)-A (1,0)*t-A (0,1)*(w-k)| ≤ ε*(t+|w-k|) := by
  intro readH rho hRoot k H D a G energy Q
  obtain ⟨hRho, _, _, _, hk, _⟩ := moving_stationary_branch hRoot (k := k) rfl
  obtain ⟨W, R, K, hW₀, hW, hR, hK, hRef⟩ := actual_cutoff_reference_window hRoot
  obtain ⟨T, hT, hWindow⟩ := Metric.eventually_nhds_iff_ball.mp hRef
  refine ⟨W, R, T, hW₀, hW, hR, hT, ?_, ?_⟩
  · intro t w ht htT hw
    have hp : (t, w) ∈ Metric.ball ((0, k) : ℝ × ℝ) T := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, abs_of_pos ht]
      exact ⟨htT, hw⟩
    refine ⟨(hWindow (t, w) hp ht).1, ?_⟩
    intro y hy hQ hAbove E
    obtain ⟨_, _, _, m, hm, hMin, hUnique, _⟩ := (hWindow (t, w) hp ht).2 y hy hQ hAbove
    exact ⟨m, hm, hMin, hUnique⟩
  obtain ⟨_, hScale, _, hD, _, hBalance, _, _, branch, hBranch₀, hBranch, hStationary, hUniqueBranch, hZero⟩ :=
    moving_stationary_branch hRoot (k := k) rfl
  obtain ⟨W', hW'₀,hW',hRootW,hOpt⟩ :=
    moving_contact_curve hRoot hk hScale hBalance rfl hBranch₀ hBranch hStationary hUniqueBranch hZero
  let gap (p : ℝ × ℝ) := (branch p).2-(branch p).1
  have hGapDiff : ContDiffAt ℝ 2 gap (0,k) := hBranch.snd.sub hBranch.fst
  have hGapRoot : ∀ᶠ t in 𝓝 0, gap (t,W' t) = 0 :=
    hRootW.mono fun _ h => sub_eq_zero.mpr h
  obtain ⟨τ,hτ,hτValue,hQuot⟩ := contact_gap_ratio_smooth_extension
    hGapDiff (hW'.of_le (by norm_num)) hW'₀ hGapRoot
  let wLine (w : ℝ) : ℝ × ℝ := (0,w)
  have hWLine : HasDerivAt wLine (0,1) k :=
    (hasDerivAt_const k (0 : ℝ)).prodMk (hasDerivAt_id k)
  have hGapSlope : fderiv ℝ gap (0,k) (0,1) = 1 :=
    ((hGapDiff.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq k hWLine rfl).unique
      (((hasDerivAt_id (𝕜 := ℝ) k).sub_const k).congr_of_eventuallyEq
        (hZero.mono fun w h => by simp [gap,wLine,h]))
  have hτ₀ : τ (0,k) = 1 := hτValue.trans hGapSlope
  have hCuts : ∀ᶠ p in 𝓝 ((0,k) : ℝ × ℝ), 0 < p.1 → (p.2 ≤ W p.1 ↔ p.2 ≤ W' p.1) := by
    filter_upwards [hRef,hOpt] with p hRef hOpt ht
    obtain ⟨v, dir, hv, hvQ, hAct, hAll⟩ := hOpt ht
    obtain ⟨y, hy, hyQ, hAllRef⟩ := (hRef ht).1
    exact (hAllRef (v,dir) hv hvQ).2.symm.trans hAct
  have hWRight : Tendsto W (𝓝[>] 0) (𝓝 k) := by
    rw [← show W 0 = k from hW₀]
    exact hW.continuousAt.continuousWithinAt
  have hW'Right : Tendsto W' (𝓝[>] 0) (𝓝 k) := hW'₀ ▸ hW'.continuousAt.continuousWithinAt
  have hWMatch := nearby_lower_cuts_eq hWRight hW'Right hCuts
  let face (v : (ℝ × ℝ) × ℝ) : ℝ :=
    energyAverage rho ((v.1.1,v.1.2,branch v.1),v.1.2-W' v.1.1,(v.2,v.2-τ v.1))
  let B := (fderiv ℝ face ((0,k),D/(H+D))).comp
    (ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ)
  let S₀ := √a+1
  let M := actualPolarMass rho S₀ W' branch
  let A₀ := fderiv ℝ M (((0,k),a) : LevelParameter)
  let A := A₀.comp ((ContinuousLinearMap.id ℝ (ℝ × ℝ)).prod B)
  have hMass := actual_fixed_interval_polar_mass_hasFDerivAt hRoot (k := k) rfl
    hW'₀ (hW'.of_le (by norm_num)) hBranch₀ (hBranch.of_le (by norm_num))
    (S := S₀) (by dsimp [S₀]; linarith)
  have hMass₀ : M ((0,k),a) = 32*k*(√a)^3/(3*G*√H) := hMass.2.2.2.1
  have hDeriv : HasFDerivAt M A₀ ((0,k),a) := hMass.2.2.2.2.differentiableAt.hasFDerivAt
  refine ⟨W',branch,τ,hW'₀,hW',hWMatch,hBranch₀,hBranch,hStationary,hτ₀,hτ,hQuot,?_⟩
  change ∀ L ε : ℝ, 0 < L → 0 < ε → _
  let Y := (ℝ × ℝ) × (ℝ × ℝ)
  intro L ε hL hε
  let I := (ℝ × ℝ) × Y × ℝ × ℝ
  let p (i : I) := i.1
  let t (i : I) := (p i).1
  let w (i : I) := (p i).2
  let y (i : I) := i.2.1
  let m (i : I) := i.2.2.1
  let l (i : I) := i.2.2.2
  let x (i : I) := scaledDepth (t i) (y i).1
  let d (i : I) := w i - W (t i)
  let e (i : I) := t i + d i + |w i - k|
  let Interval := Icc (k - R) (k + R)
  let E (i : I) (r : ℝ) := normalizedReferenceExcess rho (w i) (t i, x i, (r, r))
  let attains (i : I) := y i ∈ cappedUnitDirections ∧ contactHessian rho (p i) (y i) = contactInfimum rho (p i)
  let S : Set I := {i | 0 < t i ∧ 0 < d i ∧ attains i ∧ m i ∈ Interval ∧ IsMinOn (E i) Interval (m i) ∧
    l i ∈ Icc (-L) L}
  let F := comap p (𝓝 ((0, k) : ℝ × ℝ)) ⊓ 𝓟 S
  let _ : F.IsCountablyGenerated := by dsimp [F]; infer_instance
  have hp : Tendsto p F (𝓝 (0, k)) := tendsto_comap.mono_left inf_le_left
  have hS : ∀ᶠ i in F, i ∈ S :=
    (show ∀ᶠ i in 𝓟 S, i ∈ S from mem_principal_self _).filter_mono inf_le_right
  let b (ell : ℝ) (i : I) := E i (m i)/(d i)^2+(t i)^2*ell
  let dir (i : I) := movingJointDirection rho (capAt rho (t i,w i)) (w i) (t i,x i)
  let V (ell : ℝ) (i : I) :=
    volume.real (branchDisagreementEvent rho (w i) ((d i)^2*b ell i) (dir i) (t i))
  obtain ⟨ht,hw,hd,he,hClose,hCapRatio,hBound,hLocal,hBand,hNear,hAgree,S₁,hS₁,C,hC,J,hJ,hModel⟩ :=
    actual_cutoff_data_on_filter hRoot (k := k) rfl hK hL hW₀ hW.continuousAt
      (m := m) (y := y) (l := l) hp hRef hS
  change (∀ᶠ i in F, ∀ ell, V ell i = _) at hAgree
  have htRight : Tendsto t F (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨ht,hS.mono fun _ h => h.1⟩
  have hSameW : ∀ᶠ i in F, W (t i) = W' (t i) := htRight.eventually hWMatch
  have hSameX : ∀ᶠ i in F, x i = branch (p i) := by
    filter_upwards [(hp.prodMk_nhds hClose).eventually hUniqueBranch,hLocal] with i h hl
    exact (h.mp hl.2.2.1).symm
  have hPar (i : I) : ‖p i-(0,k)‖ = max |t i| |w i-k| := by
    simp [p,t,w,Prod.norm_def,Prod.sub_def]
  have hT' : t =O[F] fun i => p i-(0,k) := by
    apply IsBigO.of_bound 1 _
    exact .of_forall fun i => by rw [one_mul,Real.norm_eq_abs,hPar]; exact le_max_left ..
  have hW'Rate : (fun i => W (t i)-k) =O[F] t := by
    have hh := (hW.differentiableAt (by norm_num)).hasFDerivAt.isBigO_sub.comp_tendsto ht
    change (fun i => W (t i)-W 0) =O[F] (fun i => t i-0) at hh
    simpa only [show W 0 = k from hW₀,sub_zero] using hh
  have hwRate : (fun i => w i-k) =O[F] fun i => p i-(0,k) := by
    apply IsBigO.of_bound 1 _
    exact .of_forall fun i => by rw [one_mul,Real.norm_eq_abs,hPar]; exact le_max_right ..
  have hdRate : d =O[F] fun i => p i-(0,k) := by
    apply (hwRate.sub (hW'Rate.trans hT')).congr_left
    intro i
    dsimp [d]
    ring
  have heRate : e =O[F] fun i => p i-(0,k) := hT'.add hdRate |>.add hwRate.abs_left
  have haDiff : 0 < H+D := add_pos (mul_pos (by norm_num) hScale) hD
  have hu : Tendsto (fun i => (m i-(x i).1)/d i) F (𝓝 (D/(H+D))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hProd : Tendsto (fun i => K*(t i+|w i-k|)+|D/(H+D)| *
        |((x i).2-(x i).1)/d i-1|) F (𝓝 0) := by
      have hD := ((hCapRatio.sub_const 1).abs.const_mul |D/(H+D)|)
      simpa using hBound.add hD
    apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) _ hProd
    filter_upwards [hLocal,hS] with i hi hs
    let mid := (H*(x i).1+D*(x i).2)/(H+D)
    have hd₀ : 0 < d i := hs.2.1
    have hLin : (m i-(x i).1)/d i-D/(H+D) =
        (m i-mid)/d i + (D/(H+D))*(((x i).2-(x i).1)/d i-1) := by
      dsimp [mid]
      field_simp [haDiff.ne',hd₀.ne']
      ring
    rw [Real.norm_eq_abs,hLin]
    refine (abs_add_le ..).trans ?_
    rw [abs_div,abs_of_pos hd₀,abs_mul]
    exact add_le_add ((div_le_iff₀ hd₀).mpr hi.2.2.2.2.2.2) le_rfl
  have hFace := actual_scaled_face_mass_level_first_order
    (l := F) (p := p) (m := m) hRoot (k := k) rfl hR
    hW'₀ (hW'.of_le (by norm_num)) hBranch₀ (hBranch.of_le (by norm_num))
    hτ₀ hτ hp (by
      filter_upwards [hSameW,hSameX,hLocal,hS,hp.eventually hQuot] with i hW hX hl hs hQuot
      have hh : (p i).2-W' (p i).1 = d i := by simp [d,t,w,hW]
      refine ⟨by rw [hh]; exact hs.2.1.ne',hX ▸ hl.2.2.1,?_,?_⟩
      · exact hQuot (sub_ne_zero.mp (by rw [hh]; exact hs.2.1.ne'))
      · simpa only [← hX] using hs.2.2.2.2.1) (by
      apply hu.congr'
      filter_upwards [hSameW,hSameX] with i hW hX
      simp [d,t,w,hW,hX])
  have hFace' : (fun i => E i (m i)/d i^2-a-B (p i-(0,k))) =o[F] fun i => p i-(0,k) := by
    apply hFace.congr' ?_ EventuallyEq.rfl
    filter_upwards [hSameW,hSameX] with i hW hX
    simp [E,d,t,w,face,B,hW,hX,a,H,D]
  have hSq : (fun i => (t i)^2) =o[F] t := by
    have hh := ((isLittleO_one_iff ℝ).mpr ht).mul_isBigO (isBigO_refl t F)
    simpa [pow_two] using hh
  have hEll' : l =O[F] (fun _ => (1:ℝ)) := by
    apply IsBigO.of_bound L _
    exact hS.mono fun i h => by simpa using abs_le.mpr h.2.2.2.2.2
  have hEllSmall : (fun i => (t i)^2*l i) =o[F] fun i => p i-(0,k) := by
    have hh := hSq.mul_isBigO hEll'
    exact (by simpa only [mul_one] using hh : (fun i => (t i)^2*l i) =o[F] t).trans_isBigO hT'
  have hB' : (fun i => b (l i) i-a-B (p i-(0,k))) =o[F] fun i => p i-(0,k) := by
    apply (hFace'.add hEllSmall).congr' ?_ EventuallyEq.rfl
    exact .of_forall fun _ => by dsimp [b]; ring
  have hbVol : Tendsto (fun i => b (l i) i) F (𝓝 a) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      (hBand.mono fun _ h => by simpa only [Real.norm_eq_abs] using h.1)
      (by simpa using he.const_mul (K+L))
  have hJoint := hp.prodMk_nhds hbVol
  have hPolar :=
    (actual_fixed_interval_polar_mass_hasFDerivAt hRoot (k := k) rfl
      hW'₀ (hW'.of_le (by norm_num)) hBranch₀ (hBranch.of_le (by norm_num)) hS₁).2.2.1
  have hRadiusMatch := actual_polar_mass_radius_independent hRoot (k := k) rfl
    hW'₀ (hW'.of_le (by norm_num)) hBranch₀ (hBranch.of_le (by norm_num))
    hS₁ (show √a < S₀ by dsimp [S₀]; linarith)
  let result (i : I) := V (l i) i/(t i * (d i)^3)
  have hTransfer : ∀ᶠ i in F, 0 ≤ t i ∧ 0 ≤ d i ∧ t i ≤ e i ∧ d i ≤ e i ∧
      |result i-M (p i,b (l i) i)| ≤ C*(t i)^3+J*(d i)^2*(t i)^2 := by
    filter_upwards [hModel,hSameW,hSameX,hNear,hJoint.eventually hPolar,hJoint.eventually hRadiusMatch]
      with i hMod hW hX hN hPol hRad
    obtain ⟨ht,hd,hte,hde,_,_,hStat⟩ := hN
    have hd' : (w i-W' (t i)) = d i := by simp [d,hW]
    have hPoly := hPol (by change w i-W' (t i) ≠ 0; rw [hd']; exact hd.ne')
      (by simpa only [← hX] using hStat)
    refine ⟨ht.le,hd.le,hte,hde,?_⟩
    have hM' := hMod.2
    dsimp only at hPoly hM' hRad
    change (p i).2-W' (p i).1 = d i at hd'
    rw [hd',← hX] at hPoly
    unfold M
    rw [← hRad,← hPoly]
    exact hM'
  have hFirst := two_parameter_cutoff_variation hp hbVol hB' hDeriv he hTransfer heRate
  have hLin (i : I) : A (p i-(0,k)) = A (1,0)*t i+A (0,1)*(w i-k) := by
    change A (t i-0,w i-k) = _
    rw [sub_zero]
    have hEq : (t i,w i-k) = t i • ((1,0) : ℝ × ℝ)+(w i-k) • ((0,1) : ℝ × ℝ) := by
      simp [Prod.add_def]
    calc
      _ = A (t i • ((1,0) : ℝ × ℝ)+(w i-k) • ((0,1) : ℝ × ℝ)) := congrArg A hEq
      _ = _ := by rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]; ring
  have hPred : ∀ᶠ i in F, |result i-32*k*(√a)^3/(3*G*√H)-
      A (1,0)*t i-A (0,1)*(w i-k)| ≤ ε*(t i+|w i-k|) := by
    filter_upwards [hFirst.def hε,hS] with i h hs
    change ‖result i-M ((0,k),a)-A (p i-(0,k))‖ ≤ ε*‖p i-(0,k)‖ at h
    rw [hMass₀,hLin,Real.norm_eq_abs,hPar,abs_of_pos hs.1] at h
    have h' : |result i-32*k*(√a)^3/(3*G*√H)-A (1,0)*t i-A (0,1)*(w i-k)|
        ≤ ε*max (t i) |w i-k| := by convert h using 2 <;> ring
    exact h'.trans
      (mul_le_mul_of_nonneg_left (max_le (le_add_of_nonneg_right (abs_nonneg _))
        (le_add_of_nonneg_left hs.1.le)) hε.le)
  have hPredicate := Filter.eventually_comap.mp (Filter.eventually_inf_principal.mp (hPred.and hAgree))
  obtain ⟨r,hr,hBall⟩ := Metric.eventually_nhds_iff_ball.mp hPredicate
  refine ⟨min T r,lt_min hT hr,min_le_left ..,?_⟩
  intro t₀ w₀ ht₀ htt hw₀ hAbove y₀ hy₀ hyQ x₀ d₀ E₀ m₀ hm₀ hMin ell hEll
  have hp₀ : (t₀, w₀) ∈ Metric.ball ((0, k) : ℝ × ℝ) r := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, abs_of_pos ht₀]
    exact ⟨htt.trans_le (min_le_right ..), hw₀.trans_le (min_le_right ..)⟩
  let i : I := ((t₀,w₀),y₀,m₀,ell)
  have hi : i ∈ S := ⟨ht₀,sub_pos.mpr hAbove,⟨hy₀,hyQ⟩,hm₀,hMin,hEll⟩
  obtain ⟨hLimit,hEq⟩ := hBall (t₀,w₀) hp₀ i rfl hi
  dsimp only [result] at hLimit
  rw [hEq (l i)] at hLimit
  exact hLimit

end
end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.SignedVolume
