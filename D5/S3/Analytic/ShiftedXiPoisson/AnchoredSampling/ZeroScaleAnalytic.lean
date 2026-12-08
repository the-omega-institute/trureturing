/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/ZeroScaleAnalytic
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/ZeroScaleAnalytic
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Calculus.ImplicitContDiff]
   utility: none
   digest: Both optimal ratios and the attained gap coefficient extend analytically at zero. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingZeroGap
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingOptimizerPaths
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Omega original.

The two endpoint stationarity equations have nonzero radial derivatives. Their analytic
implicit branches agree with the actual optimizers at sufficiently small positive scales.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.ZeroScaleAnalytic

open AnchoredSamplingUniqueness (normalizedCost normalizedCost_strictConvex normalize_minimizer)
open AnchoredSamplingEndpointQuotient (quadraticGapQuotient scale_gap_quotient_unique)
open AnchoredSamplingZeroGap
  (optimizer_limits_at_zero cost_zero_sub_two_thirds gap_zero_sub_value)
open AnchoredSamplingOptimizerPaths
  (costPair cost_differentiableAt gapStationaryEquation hasDerivAt_gap_of_off_diagonal)

private abbrev a₀ : ℝ := 2 / 3
private abbrev s : ℝ := Real.sqrt 3
private abbrev b₀ : ℝ := 1 / s
private abbrev k₀ : ℝ := 81 / 2 + 27 * s

private theorem a₀_mem : a₀ ∈ Ioo 0 1 := by norm_num [a₀]
private theorem s_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
private theorem s_sq : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
private theorem b₀_eq : b₀ = s / 3 := by
  apply (div_eq_iff s_pos.ne').2
  nlinarith only [s_sq]
private theorem b₀_lt_a₀ : b₀ < a₀ := by
  have hs : s < 2 := by nlinarith only [s_pos, s_sq]
  rw [b₀_eq]
  unfold a₀
  linarith only [hs]
private theorem b₀_mem : b₀ ∈ Ioo 0 1 :=
  ⟨one_div_pos.mpr s_pos, b₀_lt_a₀.trans a₀_mem.2⟩

private theorem costPair_analytic {p : ℝ × ℝ} (hr : p.2 ∈ Ioo 0 1)
    (hp : 0 < 1 - p.1 * p.2) : ContDiffAt ℝ ω costPair p := by
  have hr₀ := hr.1.ne'
  have hr₁ := (sub_pos.mpr hr.2).ne'
  have hd := mul_ne_zero (pow_ne_zero 2 hr₀) hr₁
  have hd' := mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) hr₀
  have hs : ContDiffAt ℝ ω (fun q : ℝ × ℝ => Real.sqrt (1 - q.1 * q.2)) p := by
    simp only [Real.sqrt_eq_rpow]
    have hinner : ContDiffAt ℝ ω (fun q : ℝ × ℝ => 1 - q.1 * q.2) p := by fun_prop
    have hpow : ContDiffAt ℝ ω (fun x : ℝ => x ^ (1 / 2 : ℝ)) (1 - p.1 * p.2) :=
      Real.contDiffAt_rpow_const_of_ne hp.ne'
    exact hpow.comp p hinner
  unfold costPair normalizedCost
  fun_prop

private def costStationary (p : ℝ × ℝ) : ℝ := deriv (normalizedCost p.1) p.2

private theorem costStationary_analytic {p : ℝ × ℝ} (hr : p.2 ∈ Ioo 0 1)
    (hp : 0 < 1 - p.1 * p.2) : ContDiffAt ℝ ω costStationary p := by
  have hc := (costPair_analytic hr hp).fderiv_right (m := ω) (by simp)
  have he : (fun q : ℝ × ℝ => fderiv ℝ costPair q (0, 1)) =ᶠ[𝓝 p]
      costStationary := by
    have hr' : ∀ᶠ q in 𝓝 p, q.2 ∈ Ioo (0 : ℝ) 1 :=
      continuousAt_snd (isOpen_Ioo.mem_nhds hr)
    have hp' : ∀ᶠ q : ℝ × ℝ in 𝓝 p, 0 < 1 - q.1 * q.2 :=
      (show ContinuousAt (fun q : ℝ × ℝ => 1 - q.1 * q.2) p by fun_prop) (Ioi_mem_nhds hp)
    filter_upwards [hr', hp'] with q hqr hqp
    rcases q with ⟨t, r⟩
    have hf := ((costPair_analytic (p := (t, r)) hqr hqp).differentiableAt (by simp)).hasFDerivAt
    have hcomp : HasFDerivAt (normalizedCost t)
        (fderiv ℝ costPair (t, r) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) r :=
      hf.comp r (hasFDerivAt_prodMk_right t r)
    exact hcomp.hasDerivAt.deriv.symm
  exact (hc.clm_apply contDiffAt_const).congr_of_eventuallyEq he.symm

private theorem scalar_map_invertible {L : ℝ →L[ℝ] ℝ} (h : L 1 ≠ 0) :
    L.IsInvertible := by
  have he (x : ℝ) : L x = x * L 1 := by
    simpa only [smul_eq_mul, mul_one] using L.map_smul x (1 : ℝ)
  let M := ContinuousLinearMap.toSpanSingleton ℝ (L 1)⁻¹
  apply ContinuousLinearMap.IsInvertible.of_inverse (g := M)
  · apply ContinuousLinearMap.ext
    intro x
    change L (x * (L 1)⁻¹) = x
    rw [he]
    field_simp [h]
  · apply ContinuousLinearMap.ext
    intro x
    change L x * (L 1)⁻¹ = x
    rw [he]
    field_simp [h]

private theorem analytic_branch_matches {equation : ℝ × ℝ → ℝ}
    {x y d : ℝ} {l : Filter ℝ} {u : ℝ → ℝ}
    (hsmooth : ContDiffAt ℝ ω equation (x, y)) (hz : equation (x, y) = 0)
    (hd : HasDerivAt (fun r => equation (x, r)) d y) (hd0 : d ≠ 0)
    (ht : Tendsto id l (𝓝 x)) (hu : Tendsto u l (𝓝 y))
    (hstat : ∀ᶠ t in l, equation (t, u t) = 0) :
    ∃ branch : ℝ → ℝ, branch x = y ∧ ContDiffAt ℝ ω branch x ∧ branch =ᶠ[l] u := by
  let L := fderiv ℝ equation (x, y) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ
  have hf := (hsmooth.differentiableAt (by simp)).hasFDerivAt
  have hL : HasFDerivAt (fun r => equation (x, r)) L y :=
    hf.comp y (hasFDerivAt_prodMk_right x y)
  have hL1 : L 1 = d := by rw [← hL.hasDerivAt.deriv, hd.deriv]
  have hinv : L.IsInvertible := scalar_map_invertible (hL1 ▸ hd0)
  have hn : (ω : ℕ∞ω) ≠ 0 := by simp
  refine ⟨hsmooth.implicitFunction hn hinv, hsmooth.implicitFunction_apply_self hn hinv,
    hsmooth.contDiffAt_implicitFunction hn hinv, ?_⟩
  have hgraph := (ht.prodMk_nhds hu).eventually
    (hsmooth.eventually_apply_eq_iff_implicitFunction hn hinv)
  filter_upwards [hgraph, hstat] with t ht' hz'
  exact ht'.mp (hz'.trans hz.symm)

/-- A smooth quadratic factor gives both the critical point and its curvature. -/
private theorem curvature_of_square_factor {f R : ℝ → ℝ} {x c : ℝ}
    (hR : ContDiffAt ℝ 2 R x)
    (he : f =ᶠ[𝓝 x] fun r => c + (r - x) ^ 2 * R r) :
    deriv f x = 0 ∧ HasDerivAt (deriv f) (2 * R x) x := by
  have hR' := hR.eventually (by norm_num)
  have hd : deriv f =ᶠ[𝓝 x]
      fun r => (2 * (r - x)) * R r + (r - x) ^ 2 * deriv R r := by
    filter_upwards [he.deriv, hR'] with r he' hr
    rw [he']
    have h := (((((hasDerivAt_id r).sub_const x).pow 2).fun_mul
      ((hr.differentiableAt (by norm_num)).hasDerivAt)).const_add c).deriv
    simpa only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using h
  refine ⟨by simpa using hd.eq_of_nhds, ?_⟩
  have hD : DifferentiableAt ℝ (deriv R) x :=
    (hR.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hlin := ((((hasDerivAt_id x).sub_const x).const_mul (2 : ℝ)).fun_mul
    (hR.differentiableAt (by norm_num)).hasDerivAt)
  have hquad := ((((hasDerivAt_id x).sub_const x).pow 2).fun_mul hD.hasDerivAt)
  have hsum := (hlin.fun_add hquad).congr_of_eventuallyEq hd
  simpa using hsum

private def costFactor (r : ℝ) : ℝ :=
  9 * (3 * r + 1) / (2 * (r ^ 2 * (1 - r)))

private theorem cost_curvature :
    costStationary (0, a₀) = 0 ∧
      HasDerivAt (fun r => costStationary (0, r)) (729 / 4) a₀ := by
  have hden : 2 * (a₀ ^ 2 * (1 - a₀)) ≠ 0 := by norm_num [a₀]
  have hR : ContDiffAt ℝ 2 costFactor a₀ := by
    unfold costFactor
    fun_prop
  have he : normalizedCost 0 =ᶠ[𝓝 a₀]
      fun r => normalizedCost 0 a₀ + (r - a₀) ^ 2 * costFactor r := by
    filter_upwards [isOpen_Ioo.mem_nhds a₀_mem] with r hr
    have h := cost_zero_sub_two_thirds hr
    have hm : 3 * r - 2 = 3 * (r - a₀) := by unfold a₀; ring
    rw [hm, mul_pow] at h
    unfold costFactor
    linear_combination h
  have h := curvature_of_square_factor hR he
  have hval : 2 * costFactor a₀ = 729 / 4 := by norm_num [costFactor, a₀]
  rw [hval] at h
  exact h

private def zeroGap : ℝ → ℝ := quadraticGapQuotient (normalizedCost 0) a₀

private def gapFactor (r : ℝ) : ℝ :=
  3 * ((27 + 18 * s) * r + 9) / (2 * (r ^ 2 * (1 - r)))

private theorem gap_factorization {r : ℝ} (hr : r ∈ Ioo 0 1) (hne : r ≠ a₀) :
    zeroGap r = k₀ + (r - b₀) ^ 2 * gapFactor r := by
  have h := gap_zero_sub_value hr hne
  change zeroGap r - k₀ =
    (s * r - 1) ^ 2 * ((27 + 18 * s) * r + 9) / (2 * (r ^ 2 * (1 - r))) at h
  have hs : s * b₀ = 1 := by
    change s * (1 / s) = 1
    field_simp [s_pos.ne']
  have hm : s * r - 1 = s * (r - b₀) := by linear_combination hs
  rw [hm, mul_pow, s_sq] at h
  unfold gapFactor
  linear_combination h

private theorem gap_curvature :
    deriv zeroGap b₀ = 0 ∧ HasDerivAt (deriv zeroGap) (243 * (2 + s)) b₀ := by
  have hden : 2 * (b₀ ^ 2 * (1 - b₀)) ≠ 0 :=
    mul_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero 2 b₀_mem.1.ne')
      (sub_pos.mpr b₀_mem.2).ne')
  have hR : ContDiffAt ℝ 2 gapFactor b₀ := by
    unfold gapFactor
    fun_prop
  have he : zeroGap =ᶠ[𝓝 b₀] fun r => k₀ + (r - b₀) ^ 2 * gapFactor r := by
    filter_upwards [isOpen_Ioo.mem_nhds b₀_mem, isOpen_ne.mem_nhds b₀_lt_a₀.ne]
      with r hr hne
    exact gap_factorization hr hne
  have h := curvature_of_square_factor hR he
  have hval : 2 * gapFactor b₀ = 243 * (2 + s) := by
    unfold gapFactor
    rw [← mul_div_assoc]
    apply (div_eq_iff hden).2
    rw [b₀_eq]
    linear_combination (18 * s ^ 2 - 18 * s - 18) * s_sq
  rw [hval] at h
  exact h

private theorem gapStationary_analytic {A : ℝ → ℝ}
    (hA : A 0 = a₀) (hAs : ContDiffAt ℝ ω A 0) :
    ContDiffAt ℝ ω (gapStationaryEquation A) (0, b₀) := by
  have hd := costStationary_analytic (p := (0, b₀)) b₀_mem (by simp)
  have hcost := costPair_analytic (p := (0, b₀)) b₀_mem (by simp)
  have hp : ContDiffAt ℝ ω (fun p : ℝ × ℝ => (p.1, A p.1)) (0, b₀) :=
    contDiffAt_fst.prodMk (hAs.comp (0, b₀) contDiffAt_fst)
  have hcostA : ContDiffAt ℝ ω (fun p : ℝ × ℝ => normalizedCost p.1 (A p.1)) (0, b₀) := by
    change ContDiffAt ℝ ω (costPair ∘ fun p : ℝ × ℝ => (p.1, A p.1)) (0, b₀)
    exact (costPair_analytic (p := (0, A 0)) (hA.symm ▸ a₀_mem) (by simp)).comp (0, b₀) hp
  unfold gapStationaryEquation
  change ContDiffAt ℝ ω (fun p : ℝ × ℝ => costStationary p * (p.2 - A p.1) -
    2 * (costPair p - normalizedCost p.1 (A p.1))) (0, b₀)
  have hcomp : ContDiffAt ℝ ω (fun p : ℝ × ℝ => A p.1) (0, b₀) :=
    hAs.comp (0, b₀) contDiffAt_fst
  fun_prop

private theorem gapStationary_curvature {A : ℝ → ℝ} (hA : A 0 = a₀) :
    gapStationaryEquation A (0, b₀) = 0 ∧
      HasDerivAt (fun r => gapStationaryEquation A (0, r))
        ((b₀ - a₀) ^ 3 * (243 * (2 + s))) b₀ := by
  obtain ⟨hz, hd⟩ := gap_curvature
  have he : (fun r => gapStationaryEquation A (0, r)) =ᶠ[𝓝 b₀]
      fun r => deriv zeroGap r * (r - a₀) ^ 3 := by
    filter_upwards [isOpen_Ioo.mem_nhds b₀_mem, isOpen_ne.mem_nhds b₀_lt_a₀.ne]
      with r hr hne
    have h := hasDerivAt_gap_of_off_diagonal hne (cost_differentiableAt (t := 0) hr (by simp))
    change gapStationaryEquation A (0, r) = deriv zeroGap r * (r - a₀) ^ 3
    rw [show deriv zeroGap r = _ from h.deriv,
      div_mul_cancel₀ _ (pow_ne_zero 3 (sub_ne_zero.mpr hne))]
    simp only [gapStationaryEquation, hA]
  refine ⟨by simpa only [hz, zero_mul] using he.eq_of_nhds, ?_⟩
  have h := (hd.fun_mul (((hasDerivAt_id b₀).sub_const a₀).pow 3)).congr_of_eventuallyEq he
  simpa only [Pi.pow_apply, id_eq, hz, zero_mul, add_zero, mul_comm] using h

private theorem cost_along_analytic {U : ℝ → ℝ}
    (hU : ContDiffAt ℝ ω U 0) (hm : U 0 ∈ Ioo 0 1) :
    ContDiffAt ℝ ω (fun t => normalizedCost t (U t)) 0 := by
  change ContDiffAt ℝ ω (costPair ∘ fun t => (t, U t)) 0
  exact (costPair_analytic (p := (0, U 0)) hm (by simp)).comp 0 (contDiffAt_id.prodMk hU)

private theorem optimizer_branches_at_zero :
    let profile := normalizedCost
    ∀ a b : ℝ → ℝ,
      (∀ t ∈ Ioc (0 : ℝ) 1, a t ∈ Ioo 0 1 ∧ IsMinOn (profile t) (Ioo 0 1) (a t)) →
      (∀ t ∈ Ioc (0 : ℝ) 1, b t ∈ Ioo 0 1 ∧
        IsMinOn (quadraticGapQuotient (profile t) (a t)) (Ioo 0 1) (b t)) →
      ∃ A B K : ℝ → ℝ,
        AnalyticAt ℝ A 0 ∧ AnalyticAt ℝ B 0 ∧ AnalyticAt ℝ K 0 ∧
        A 0 = 2 / 3 ∧ B 0 = 1 / Real.sqrt 3 ∧ K 0 = 81 / 2 + 27 * Real.sqrt 3 ∧
        A =ᶠ[𝓝[Ioc 0 1] 0] a ∧ B =ᶠ[𝓝[Ioc 0 1] 0] b ∧
        K =ᶠ[𝓝[Ioc 0 1] 0] (fun t => quadraticGapQuotient (profile t) (a t) (b t)) := by
  dsimp only
  intro a b ha hb
  let l := 𝓝[Ioc (0 : ℝ) 1] 0
  have ht : Tendsto id l (𝓝 0) := nhdsWithin_le_nhds
  obtain ⟨haLim, hbLim, _⟩ := optimizer_limits_at_zero a b ha hb
  have hsep : ∀ᶠ t in l, b t < a t := hbLim.eventually_lt haLim b₀_lt_a₀
  have htMem : ∀ᶠ t in l, t ∈ Ioc (0 : ℝ) 1 := self_mem_nhdsWithin
  have haStat : ∀ᶠ t in l, costStationary (t, a t) = 0 := by
    filter_upwards [htMem] with t ht'
    exact ((ha t ht').2.isLocalMin (isOpen_Ioo.mem_nhds (ha t ht').1)).deriv_eq_zero
  obtain ⟨A, hA, hAs, hAe⟩ := analytic_branch_matches
    (costStationary_analytic (p := (0, a₀)) a₀_mem (by simp)) cost_curvature.1
    cost_curvature.2 (by norm_num) ht haLim haStat
  have hbStat : ∀ᶠ t in l, gapStationaryEquation A (t, b t) = 0 := by
    filter_upwards [htMem, hsep, hAe] with t ht' hlt he
    obtain ⟨hm, hmin⟩ := hb t ht'
    have hp : 0 < 1 - t * b t :=
      sub_pos.mpr ((mul_le_of_le_one_left hm.1.le ht'.2).trans_lt hm.2)
    have hd := hasDerivAt_gap_of_off_diagonal hlt.ne (cost_differentiableAt hm hp)
    have hz := (hmin.isLocalMin (isOpen_Ioo.mem_nhds hm)).deriv_eq_zero
    rw [hd.deriv, div_eq_zero_iff] at hz
    have hnum := hz.resolve_right (pow_ne_zero 3 (sub_ne_zero.mpr hlt.ne))
    simpa only [gapStationaryEquation, he] using hnum
  obtain ⟨hz, hd⟩ := gapStationary_curvature hA
  have hne : (b₀ - a₀) ^ 3 * (243 * (2 + s)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 3 (sub_ne_zero.mpr b₀_lt_a₀.ne))
      (mul_ne_zero (by norm_num) (add_pos (by norm_num) s_pos).ne')
  obtain ⟨B, hB, hBs, hBe⟩ :=
    analytic_branch_matches (gapStationary_analytic hA hAs) hz hd hne ht hbLim hbStat
  let K (t : ℝ) := (normalizedCost t (B t) - normalizedCost t (A t)) / (B t - A t) ^ 2
  have hKa := cost_along_analytic hAs (hA.symm ▸ a₀_mem)
  have hKb := cost_along_analytic hBs (hB.symm ▸ b₀_mem)
  have hden : (B 0 - A 0) ^ 2 ≠ 0 := by
    rw [hA, hB]
    exact pow_ne_zero 2 (sub_ne_zero.mpr b₀_lt_a₀.ne)
  have hKs : ContDiffAt ℝ ω K 0 := by
    unfold K
    fun_prop
  have hK : K 0 = k₀ := by
    have h := gap_factorization b₀_mem b₀_lt_a₀.ne
    simp only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, add_zero] at h
    dsimp only [K]
    rw [hA, hB]
    simpa only [zeroGap, quadraticGapQuotient, ite_eq_right b₀_lt_a₀.ne] using h
  refine ⟨A, B, K, hAs.analyticAt, hBs.analyticAt, hKs.analyticAt, hA, hB, hK, hAe, hBe, ?_⟩
  filter_upwards [hAe, hBe, hsep] with t ha' hb' hlt
  simp only [K, ha', hb', quadraticGapQuotient, ite_eq_right hlt.ne]

/-- The minimizing anchor follows from the finite minimum of the extended quotient. -/
private theorem cost_minimum_of_gap_minimum {t a b : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    (ha : a ∈ Ioo (0 : ℝ) 1)
    (hb : IsMinOn (quadraticGapQuotient (normalizedCost t) a) (Ioo 0 1) b) :
    IsMinOn (normalizedCost t) (Ioo 0 1) a := by
  let k := quadraticGapQuotient (normalizedCost t) a b
  let residual (r : ℝ) := normalizedCost t r - k * (r - a) ^ 2
  have hmin : IsMinOn residual (Ioo 0 1) a := by
    intro r hr
    by_cases h : r = a
    · subst r
      change residual a ≤ residual a
      exact le_rfl
    have hbound := hb hr
    change k ≤ quadraticGapQuotient (normalizedCost t) a r at hbound
    rw [quadraticGapQuotient, ite_eq_right h] at hbound
    have hquad := (le_div_iff₀ (sq_pos_of_ne_zero (sub_ne_zero.mpr h))).mp hbound
    change residual a ≤ residual r
    simp only [residual, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, sub_zero]
    linarith
  have hs : 0 < 1 - t * a :=
    sub_pos.mpr ((mul_le_of_le_one_left ha.1.le ht.2).trans_lt ha.2)
  have hd := (cost_differentiableAt ha hs).hasDerivAt
  have hquad : HasDerivAt (fun r : ℝ => k * (r - a) ^ 2) 0 a := by
    simpa using (((hasDerivAt_id a).sub_const a).pow 2).const_mul k
  have hres : HasDerivAt residual (deriv (normalizedCost t) a) a := by
    simpa only [sub_zero] using hd.fun_sub hquad
  have hstat := (hmin.isLocalMin (isOpen_Ioo.mem_nhds ha)).deriv_eq_zero
  rw [hres.deriv] at hstat
  apply (normalizedCost_strictConvex ht).convexOn.isMinOn_of_rightDeriv_eq_zero
  · simpa only [interior_Ioo] using ha
  · exact (hstat ▸ hd).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi _)

/-- One analytic triple describes the unique optimal ratios at small positive scales. -/
theorem optimizer_analytic_at_zero :
    let profile := normalizedCost
    ∃ A B K : ℝ → ℝ,
      AnalyticAt ℝ A 0 ∧ AnalyticAt ℝ B 0 ∧ AnalyticAt ℝ K 0 ∧
      A 0 = 2 / 3 ∧ B 0 = 1 / Real.sqrt 3 ∧ K 0 = 81 / 2 + 27 * Real.sqrt 3 ∧
      ∀ᶠ t in 𝓝[Ioc 0 1] 0,
        (A t ∈ Ioo 0 1 ∧ B t ∈ Ioo 0 1 ∧
          IsMinOn (quadraticGapQuotient (profile t) (A t)) (Ioo 0 1) (B t)) ∧
        (∀ a b : ℝ, a ∈ Ioo 0 1 → b ∈ Ioo 0 1 →
          IsMinOn (quadraticGapQuotient (profile t) a) (Ioo 0 1) b →
          A t = a ∧ B t = b) ∧
        K t = quadraticGapQuotient (profile t) (A t) (B t) := by
  dsimp only
  have hchoices (t : ℝ) : ∃ a b : ℝ, t ∈ Ioc 0 1 →
      (a ∈ Ioo 0 1 ∧ IsMinOn (normalizedCost t) (Ioo 0 1) a) ∧
      (b ∈ Ioo 0 1 ∧ IsMinOn (quadraticGapQuotient (normalizedCost t) a) (Ioo 0 1) b) := by
    by_cases ht : t ∈ Ioc (0 : ℝ) 1
    · obtain ⟨a, ha, hdesign, _, b, hb, _⟩ := scale_gap_quotient_unique ht
      have ha' : a ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ha.1], ha.2⟩
      exact ⟨a, b, fun _ => ⟨⟨ha', normalize_minimizer ht ha' ((hdesign (a, 1)).2 rfl).2⟩, hb⟩⟩
    · exact ⟨0, 0, fun h => (ht h).elim⟩
  choose a b hmin using hchoices
  obtain ⟨A, B, K, hA, hB, hK, hA0, hB0, hK0, hAe, hBe, hKe⟩ :=
    optimizer_branches_at_zero a b (fun t ht => (hmin t ht).1) (fun t ht => (hmin t ht).2)
  refine ⟨A, B, K, hA, hB, hK, hA0, hB0, hK0, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hAe, hBe, hKe] with t ht hAt hBt hKt
  obtain ⟨⟨ha, ham⟩, hb, hbm⟩ := hmin t ht
  rw [hAt, hBt]
  refine ⟨⟨ha, hb, hbm⟩, ?_, hKt⟩
  intro x y hx hy hym
  have he : a t = x :=
    (normalizedCost_strictConvex ht).eq_of_isMinOn ham
      (cost_minimum_of_gap_minimum ht hx hym) ha hx
  refine ⟨he, ?_⟩
  obtain ⟨z, hz, hdesign, hQ, _⟩ := scale_gap_quotient_unique ht
  have hz' : z ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hz.1], hz.2⟩
  have haz : a t = z := (normalizedCost_strictConvex ht).eq_of_isMinOn ham
    (normalize_minimizer ht hz' ((hdesign (z, 1)).2 rfl).2) ha hz'
  rw [← he, haz] at hym
  rw [haz] at hbm
  exact hQ.eq_of_isMinOn hbm hym hb hy

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.ZeroScaleAnalytic
