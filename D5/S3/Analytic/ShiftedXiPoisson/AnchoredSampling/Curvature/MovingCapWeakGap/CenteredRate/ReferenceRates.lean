/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/CenteredRate/ReferenceRates
   generality: I
   mirror-B: none(waiver:shared-proof-helper-documented-by-its-consumers)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Quantitative displacement and complementarity at the capped attainer. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactCapCurvature

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.CenteredRate.ReferenceRates

noncomputable section

open Set Filter Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open FixedCapWeakGap FixedCapAnchorRadial SignedDirectionGain WeightedCappedLimit QuarticDepthInfima
open JointDirectionReduction MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactCapCurvature
open MovingCapWeakGap.ContactDeficit MovingCapWeakGap.ContactProfile

set_option maxHeartbeats 1500000 in
/-- Quantitative displacement and complementarity at every actual capped attainer. -/
theorem centered_reference_rates {rho k : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hkDef : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)) :
    let H (p : ℝ × ℝ) (y : (ℝ × ℝ) × (ℝ × ℝ)) :=
      lineHessian (normalizeCost 1 0 (p.1^5) (capAt rho p)) y.1 y.2
    let Q (p : ℝ × ℝ) := sInf (H p '' cappedUnitDirections)
    let A := anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    ∃ (W : ℝ → ℝ) (C : ℝ), W 0 = k ∧ ContDiffAt ℝ 2 W 0 ∧ 0 ≤ C ∧
      ∀ᶠ p in 𝓝 (0,k), 0 < p.1 →
        ∃ y ∈ cappedUnitDirections, H p y = Q p ∧
          ∀ z ∈ cappedUnitDirections, H p z = Q p →
            let x := scaledDepth p.1 z.1
            let g := movingGradient rho (p,x)
            let d := max 0 (W p.1-p.2)
            z.1 = y.1 ∧ (z.1.2 = 1 ↔ p.2 ≤ W p.1) ∧
              ‖x-(k,k)‖ ≤ C*(p.1+|p.2-k|) ∧ g.1+g.2 = 0 ∧ g.2*(x.2-x.1) = 0 ∧
              |g.2-10*A*D/(5*A+D)*d| ≤ C*(p.1+|p.2-k|)*d := by
  intro H Q A D
  obtain ⟨s,a,W,hs₀,hs,ha₀,ha,hW₀,hW,hStat,hActive,_,hCommon,hOpt⟩ :=
    contact_branch_values hRoot hkDef
  obtain ⟨U,_,C,δ,hU₀,hU,hC,hδ,hUOpt,hURate⟩ := active_reference_setup hRoot hkDef
  have hCut : ∀ᶠ p in 𝓝 ((0,k) : ℝ × ℝ), 0 < p.1 → (p.2 ≤ W p.1 ↔ p.2 ≤ U p.1) := by
    filter_upwards [hOpt,hUOpt] with p hW hU
    intro ht
    obtain ⟨y,hy,hyQ,hRef⟩ := hW ht
    obtain ⟨_,_,_,hAlt⟩ := hU ht
    exact (hRef y hy hyQ).1.symm.trans (hAlt y hy hyQ)
  have hWlim : Tendsto W (𝓝 0) (𝓝 k) := hW₀ ▸ hW.continuousAt.tendsto
  have hUlim : Tendsto U (𝓝[>] 0) (𝓝 k) :=
    hU₀ ▸ hU.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hEq := eventually_nhdsWithin_iff.mp
    (nearby_lower_cuts_eq (hWlim.mono_left nhdsWithin_le_nhds) hUlim hCut)
  let b (p : ℝ × ℝ) := (a p,a p)
  have hb₀ : b (0,k) = (k,k) := by simp [b,ha₀]
  have hb : ContDiffAt ℝ 2 b (0,k) := ha.prodMk ha
  obtain ⟨B,hB,hBound⟩ := (hb.differentiableAt (by norm_num)).isBigO_sub.exists_nonneg
  obtain ⟨S,hS,hSBound⟩ := (hs.differentiableAt (by norm_num)).isBigO_sub.exists_nonneg
  obtain ⟨M,hM,hWBound⟩ := (hW.differentiableAt (by norm_num)).isBigO_sub.exists_nonneg
  have ht : Tendsto Prod.fst (𝓝 ((0,k) : ℝ × ℝ)) (𝓝 0) :=
    continuous_fst.continuousAt.tendsto
  have hw : Tendsto Prod.snd (𝓝 ((0,k) : ℝ × ℝ)) (𝓝 k) :=
    continuous_snd.continuousAt.tendsto
  have hSmall := ((hWlim.comp ht).sub hw).eventually
    (Iio_mem_nhds (show k-k < δ by simpa using hδ))
  let K := B+S+C*(1+M)
  refine ⟨W,K,hW₀,hW,by dsimp [K]; positivity,?_⟩
  filter_upwards [hOpt,hStat,hActive,ht.eventually hEq,ht.eventually hCommon,
    hBound.bound,hSBound.bound,ht.eventually hWBound.bound,
    hSmall,ht.eventually (Iio_mem_nhds hδ)] with
    p hOpt hStat hAct hEq hCommon hBnd hSBnd hWBnd hSm hTime
  intro ht'
  obtain ⟨y,hy,hyQ,hRef⟩ := hOpt ht'
  refine ⟨y,hy,hyQ,?_⟩
  intro z hz hzQ x g d
  obtain ⟨hCut,hDepth,_⟩ := hRef z hz hzQ
  have hSame : z.1 = y.1 := by
    have hY := (hRef y hy hyQ).2.1
    rw [← scaledDepth_inverse ht'.ne' z.1, ← scaledDepth_inverse ht'.ne' y.1, hDepth, hY]
  have hNorm : ‖p-((0,k) : ℝ × ℝ)‖ ≤ p.1+|p.2-k| := by
    change ‖(p.1-0,p.2-k)‖ ≤ _
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,sub_zero,abs_of_pos ht']
    exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left ht'.le)
  have hR : 0 ≤ p.1+|p.2-k| := by positivity
  have hK₁ : B ≤ K := by dsimp [K]; linarith only [hS,show 0 ≤ C*(1+M) by positivity]
  have hK₂ : S ≤ K := by dsimp [K]; linarith only [hB,show 0 ≤ C*(1+M) by positivity]
  have hK₃ : C*(1+M) ≤ K := by dsimp [K]; linarith only [hB,hS]
  refine ⟨hSame,hCut,?_⟩
  by_cases hle : p.2 ≤ W p.1
  · rw [ite_eq_left hle] at hDepth
    have hx : x = b p := hDepth
    have hg : g.1+g.2 = 0 := by
      change (movingGradient rho (p,x)).1+(movingGradient rho (p,x)).2 = 0
      rw [hx]
      exact hAct
    refine ⟨?_,hg,?_,?_⟩
    · rw [hx,← hb₀]
      exact hBnd.trans ((mul_le_mul_of_nonneg_left hNorm hB).trans
        (mul_le_mul_of_nonneg_right hK₁ hR))
    · rw [show x.2=x.1 by rw [hx], sub_self, mul_zero]
    rcases eq_or_lt_of_le hle with he | hl
    · have hd : d = 0 := by simp [d,he]
      have hPair : (p.1,W p.1) = p := Prod.ext rfl he.symm
      have hx' : x = s p := hx.trans (by simpa only [hPair,b] using hCommon.symm)
      have hg' : g = 0 := by change movingGradient rho (p,x) = _; rw [hx']; exact hStat
      simp [hd,hg']
    · let Δ := W p.1-p.2
      have hΔ : 0 < Δ := sub_pos.mpr hl
      have hd : d = Δ := max_eq_right hΔ.le
      have hP : U p.1-Δ = p.2 := by rw [← hEq ht']; dsimp [Δ]; ring
      have hRate := (hURate p.1 Δ ht' hTime hΔ hSm).2
      rw [hP] at hRate
      have hμ := (hRate z hz hzQ).2.2.2
      change |g.2/Δ-10*A*D/(5*A+D)| ≤ C*(p.1+Δ) at hμ
      have hTravel : |W p.1-k| ≤ M*p.1 := by
        simpa only [Real.norm_eq_abs,hW₀,sub_zero,abs_of_pos ht'] using hWBnd
      have hΔle : p.1+Δ ≤ (1+M)*(p.1+|p.2-k|) := by
        dsimp [Δ]
        nlinarith only [le_abs_self (W p.1-k),neg_le_abs (p.2-k),
          mul_nonneg hM (abs_nonneg (p.2-k)),hTravel]
      rw [hd]
      calc
        _ = |g.2/Δ-10*A*D/(5*A+D)| * Δ := by
          rw [← show |(g.2/Δ-10*A*D/(5*A+D))*Δ| =
            |g.2/Δ-10*A*D/(5*A+D)| * Δ by rw [abs_mul,abs_of_pos hΔ]]
          congr 1
          field_simp [hΔ.ne']
        _ ≤ (C*(p.1+Δ))*Δ := mul_le_mul_of_nonneg_right hμ hΔ.le
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ hΔ.le
          calc
            _ ≤ C*((1+M)*(p.1+|p.2-k|)) := mul_le_mul_of_nonneg_left hΔle hC
            _ = (C*(1+M))*(p.1+|p.2-k|) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right hK₃ hR
  · rw [ite_eq_right hle] at hDepth
    have hx : x = s p := hDepth
    have hg : g = 0 := by change movingGradient rho (p,x) = _; rw [hx]; exact hStat
    have hd : d = 0 := max_eq_left (sub_nonpos.mpr (le_of_not_ge hle))
    refine ⟨?_,by simp [hg],by simp [hg],by simp [hg,hd]⟩
    rw [hx,← hs₀]
    exact hSBnd.trans ((mul_le_mul_of_nonneg_left hNorm hS).trans
      (mul_le_mul_of_nonneg_right hK₂ hR))

end

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.CenteredRate.ReferenceRates
