/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Taylor/TruncatedTaylor
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Taylor remainders with coefficients in multivariate formal power series. -/

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.MvPowerSeries.Trunc
import Mathlib.Tactic.IntervalCases
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Polynomial

open Asymptotics Filter Polynomial
open scoped Topology

theorem low_degree_coefficients_vanish_of_littleO
    {p : ℝ[X]} {n : ℕ} (h : (fun t : ℝ => p.eval t) =o[𝓝 0] (fun t => t^n)) :
    ∀ k ≤ n, p.coeff k = 0 := by
  by_cases hp : p = 0
  · simp [hp]
  have hn : n < p.natTrailingDegree := by
    by_contra hNot
    let j := p.natTrailingDegree
    have hj : j ≤ n := Nat.le_of_not_gt hNot
    have hDiv : X^j ∣ p :=
      X_pow_dvd_iff.mpr (fun _ hDegree => coeff_eq_zero_of_lt_natTrailingDegree hDegree)
    obtain ⟨q,hq⟩ := hDiv
    have hcoeff : q.coeff 0 ≠ 0 := by
      have hc := coeff_natTrailingDegree_ne_zero.mpr hp
      change p.coeff j ≠ 0 at hc
      rw [hq] at hc
      have hShift : (X^j*q).coeff j = q.coeff 0 := by
        simpa only [zero_add] using coeff_X_pow_mul q j 0
      exact fun h0 => hc (hShift.trans h0)
    have hOrder : (fun t : ℝ => t^n) =O[𝓝 0] (fun t => t^j) := by
      refine isBigO_iff.mpr ⟨1,?_⟩
      have hNear : ∀ᶠ t : ℝ in 𝓝 0, ‖t‖ < 1 := by
        have hb : Metric.ball (0:ℝ) 1 ∈ 𝓝 0 := Metric.ball_mem_nhds 0 zero_lt_one
        filter_upwards [hb] with t ht
        simpa [Metric.mem_ball,dist_zero_right] using ht
      filter_upwards [hNear] with t ht
      simpa only [norm_pow,one_mul] using
        pow_le_pow_of_le_one (norm_nonneg t) ht.le hj
    have hRatio := (h.trans_isBigO hOrder).tendsto_div_nhds_zero.mono_left
      (nhdsWithin_le_nhds : 𝓝[≠] (0:ℝ) ≤ 𝓝 0)
    have hEqual : (fun t : ℝ => p.eval t/t^j) =ᶠ[𝓝[≠] 0] fun t => q.eval t := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht₀ : t ≠ 0 := ht
      rw [hq,eval_mul,eval_pow,eval_X,mul_div_cancel_left₀ _ (pow_ne_zero _ ht₀)]
    have hqZero : Tendsto (fun t : ℝ => q.eval t) (𝓝[≠] 0) (𝓝 0) := hRatio.congr' hEqual
    have hqCont : Tendsto (fun t : ℝ => q.eval t) (𝓝[≠] 0) (𝓝 (q.eval 0)) :=
      q.continuous.continuousAt.continuousWithinAt
    have hValue : q.eval 0 = 0 := tendsto_nhds_unique hqCont hqZero
    exact hcoeff (by simpa only [coeff_zero_eq_eval_zero] using hValue)
  exact fun k hk => coeff_eq_zero_of_lt_natTrailingDegree (lt_of_le_of_lt hk hn)

theorem polynomial_coefficients_match
    {p q : ℝ[X]} {n : ℕ}
    (h : (fun t : ℝ => p.eval t-q.eval t) =o[𝓝 0] (fun t => t^n)) :
    ∀ k ≤ n, p.coeff k = q.coeff k := by
  have h' : (fun t : ℝ => (p-q).eval t) =o[𝓝 0] (fun t => t^n) := by
    simpa only [eval_sub] using h
  intro k hk
  have hEqual := low_degree_coefficients_vanish_of_littleO h' k hk
  rwa [coeff_sub,sub_eq_zero] at hEqual


open scoped ContDiff Nat

noncomputable def polynomialTaylor (f : ℝ → ℝ) (n : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (n + 1), monomial k ((k ! : ℝ)⁻¹ * iteratedDeriv k f 0)

private theorem eval_polynomialTaylor {f : ℝ → ℝ} {n : ℕ}
    {s : Set ℝ} (hu : UniqueDiffOn ℝ s) (hz : 0 ∈ s)
    (hf : ContDiffAt ℝ n f 0) (t : ℝ) :
    (polynomialTaylor f n).eval t = taylorWithinEval f n s 0 t := by
  rw [polynomialTaylor, eval_finsetSum, taylor_within_apply]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := by simpa using hk
  have hfk : ContDiffAt ℝ k f 0 := hf.of_le (by exact_mod_cast hk')
  rw [iteratedDerivWithin_eq_iteratedDeriv hu hfk hz]
  simp only [eval_monomial, sub_zero, smul_eq_mul]
  ring

theorem polynomialTaylor_remainder {f : ℝ → ℝ} {n : ℕ} (hf : ContDiffAt ℝ n f 0) :
    (fun t => f t - (polynomialTaylor f n).eval t) =o[𝓝 0] (fun t => t ^ n) := by
  obtain ⟨s, hs, hfs⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.mp hs
  have hBall := Metric.ball_mem_nhds (0 : ℝ) hr
  have hConvex := convex_ball (0 : ℝ) r
  have hZero : (0 : ℝ) ∈ Metric.ball 0 r := Metric.mem_ball_self hr
  have h := taylor_isLittleO hConvex hZero (hfs.mono hrs)
  rw [nhdsWithin_eq_nhds.2 hBall] at h
  simpa only [sub_zero, eval_polynomialTaylor ((Metric.isOpen_ball : IsOpen (Metric.ball (0 : ℝ) r)).uniqueDiffOn) hZero hf] using h

theorem coeff_eq_iteratedDeriv_of_remainder {f : ℝ → ℝ} {p : ℝ[X]} {k n : ℕ}
    (hf : ContDiffAt ℝ n f 0) (hk : k ≤ n)
    (hp : (fun t => f t - p.eval t) =o[𝓝 0] (fun t => t ^ n)) :
    p.coeff k = (k ! : ℝ)⁻¹ * iteratedDeriv k f 0 := by
  have hDiff := (polynomialTaylor_remainder hf).sub hp
  have hEq (t : ℝ) : (f t - (polynomialTaylor f n).eval t) - (f t - p.eval t) =
      p.eval t - (polynomialTaylor f n).eval t := by ring
  have hm := polynomial_coefficients_match (hDiff.congr_left hEq) k hk
  rw [hm, polynomialTaylor, finsetSum_coeff, Finset.sum_eq_single k]
  · simp
  · intro i _ hi
    simp [coeff_monomial, hi]
  · exact fun hn => (hn (Finset.mem_range_succ_iff.mpr hk)).elim


private theorem iteratedDeriv_ray_at_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {n : ℕ} (hf : ContDiffAt ℝ n f 0) (v : E) :
    iteratedDeriv n (fun t : ℝ => f (t • v)) 0 =
      iteratedFDeriv ℝ n f 0 (fun _ => v) := by
  let A := ContinuousLinearMap.toSpanSingleton ℝ v
  have hA₀ : A 0 = 0 := A.map_zero
  have hComp : ContDiffAt ℝ n (f ∘ A) 0 :=
    (hA₀.symm ▸ hf).comp 0 A.contDiff.contDiffAt
  obtain ⟨s, hs, hfs⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨u, hus, hu, hzu⟩ := mem_nhds_iff.mp hs
  have hzpre : (0 : ℝ) ∈ A ⁻¹' u := by simpa [Set.mem_preimage] using hzu
  have hpre := hu.preimage A.continuous
  have hfsA := A.iteratedFDerivWithin_comp_right (hfs.mono hus)
    hu.uniqueDiffOn hpre.uniqueDiffOn (show A 0 ∈ u from hzpre) (i := n) le_rfl
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hpre.uniqueDiffOn hComp hzpre,
    hA₀, iteratedFDerivWithin_eq_iteratedFDeriv hu.uniqueDiffOn hf hzu] at hfsA
  have hEval := congrArg (fun M : ℝ [×n]→L[ℝ] ℝ => M (fun _ => 1)) hfsA
  simpa only [iteratedDeriv, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    A, ContinuousLinearMap.toSpanSingleton_apply, one_smul, Function.comp_def] using hEval

theorem iteratedFDeriv_zero_of_isLittleO
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {n k : ℕ} (hf : AnalyticAt ℝ f 0)
    (h : f =o[𝓝 0] (fun x => ‖x‖ ^ n)) (hk : k ≤ n) :
    iteratedFDeriv ℝ k f 0 = 0 := by
  have hf' : ContDiffAt ℝ k f 0 := hf.contDiffAt
  let M := iteratedFDeriv ℝ k f 0
  have hDiag (v : E) : M (fun _ => v) = 0 := by
    have hCont : Continuous (fun t : ℝ => t • v) := by fun_prop
    have hT : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) := by
      simpa using (hCont.continuousAt (x := (0 : ℝ))).tendsto
    have hO : (fun t : ℝ => ‖t • v‖ ^ n) =O[𝓝 0] (fun t => t ^ n) := by
      refine isBigO_iff.2 ⟨‖v‖ ^ n, .of_forall fun t => ?_⟩
      rw [norm_pow, norm_smul, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
        mul_pow, norm_pow, mul_comm]
    have hRay : (fun t : ℝ => f (t • v)) =o[𝓝 0] (fun t => t ^ n) :=
      (h.comp_tendsto hT).trans_isBigO hO
    have hSmooth : ContDiffAt ℝ n (fun t : ℝ => f (t • v)) 0 := by
      have hLine : ContDiffAt ℝ n (fun t : ℝ => t • v) 0 := by fun_prop
      exact (show ContDiffAt ℝ n f ((0 : ℝ) • v) by simpa using hf.contDiffAt (n := n)).comp 0 hLine
    have hCoeff := coeff_eq_iteratedDeriv_of_remainder (p := 0) hSmooth hk (by simpa using hRay)
    rw [coeff_zero, iteratedDeriv_ray_at_zero hf' v] at hCoeff
    exact (mul_eq_zero.mp hCoeff.symm).resolve_left
      (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)))
  ext w
  let g (v : E) := M (fun _ => v)
  have hg : g = 0 := funext hDiag
  have hPerm (σ : Equiv.Perm (Fin k)) : M (fun i => w (σ i)) = M w :=
    hf.contDiffAt.iteratedFDeriv_comp_perm w σ
  have hIdentity := M.iteratedFDeriv_comp_diagonal 0 w
  change iteratedFDeriv ℝ k g 0 w = _ at hIdentity
  rw [hg] at hIdentity
  simp only [iteratedFDeriv_zero] at hIdentity
  simp only [hPerm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hIdentity
  exact (mul_eq_zero.mp hIdentity.symm).resolve_left (by exact_mod_cast Fintype.card_ne_zero)
 

private theorem analytic_isBigO_of_zero_iteratedFDeriv
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : E → F} {n : ℕ} (hf : AnalyticAt ℝ f 0)
    (h : ∀ k < n, iteratedFDeriv ℝ k f 0 = 0) :
    f =O[𝓝 0] fun x => ‖x‖ ^ n := by
  obtain ⟨p, r, hp⟩ := hf
  have hZero (x : E) : p.partialSum n x = 0 := by
    unfold FormalMultilinearSeries.partialSum
    refine Finset.sum_eq_zero fun k hk => ?_
    have hCoeff := hp.factorial_smul x k
    rw [h k (Finset.mem_range.mp hk)] at hCoeff
    have hs : (k ! : ℝ) • p k (fun _ => x) = 0 := by
      rwa [Nat.cast_smul_eq_nsmul]
    exact (smul_eq_zero.mp hs).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  simpa only [zero_add, hZero, sub_zero] using hp.hasFPowerSeriesAt.isBigO_sub_partialSum_pow n

theorem fderiv_isLittleO_of_analytic_remainder
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {n : ℕ} (hf : AnalyticAt ℝ f 0)
    (h : f =o[𝓝 0] (fun x => ‖x‖ ^ (n + 1))) :
    fderiv ℝ f =o[𝓝 0] fun x => ‖x‖ ^ n := by
  refine (analytic_isBigO_of_zero_iteratedFDeriv (n := n + 1) hf.fderiv ?_).trans_isLittleO
    (isLittleO_norm_pow_norm_pow (Nat.lt_succ_self n))
  intro k hk
  apply norm_eq_zero.mp
  rw [norm_iteratedFDeriv_fderiv, iteratedFDeriv_zero_of_isLittleO hf h (by omega), norm_zero]


open Asymptotics Filter
open scoped Topology

private theorem eval_monomial_isBigO {ι : Type*} [Fintype ι] (a : ι →₀ ℕ) (c : ℝ) :
    (fun x : ι → ℝ => (MvPolynomial.monomial a c).eval x) =O[𝓝 0] fun x => ‖x‖ ^ a.degree := by
  classical
  refine isBigO_iff.mpr ⟨‖c‖, .of_forall fun x => ?_⟩
  rw [MvPolynomial.eval_monomial, norm_mul, Finsupp.prod, norm_prod]
  simp only [norm_pow, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x)]
  exact mul_le_mul_of_nonneg_left (by
    change (∏ i ∈ a.support, |x i| ^ a i) ≤ ‖x‖ ^ ∑ i ∈ a.support, a i
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod₀ (fun i _ => pow_nonneg (abs_nonneg _) _)
      (fun i _ => pow_le_pow_left₀ (abs_nonneg _) (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i) _))
    (norm_nonneg c)

/-- Polynomial terms of total degree above `n` contribute a little-o remainder at zero. -/
theorem eval_isLittleO_of_mem_pow_idealOfVars {ι : Type*} [Fintype ι]
    {p : MvPolynomial ι ℝ} {n : ℕ}
    (hp : p ∈ MvPolynomial.idealOfVars ι ℝ ^ (n + 1)) :
    (fun x : ι → ℝ => p.eval x) =o[𝓝 0] fun x => ‖x‖ ^ n := by
  classical
  have hDegree := (MvPolynomial.mem_pow_idealOfVars_iff' ..).mp hp
  have hEval (x : ι → ℝ) :
      p.eval x = ∑ a ∈ p.support, (MvPolynomial.monomial a (p.coeff a)).eval x :=
    congrArg (MvPolynomial.eval x) p.as_sum |>.trans (map_sum (MvPolynomial.eval x) _ _)
  simp only [hEval]
  refine IsLittleO.fun_sum fun a ha => ?_
  have ha' : n < a.degree := by
    by_contra! hle
    exact (MvPolynomial.mem_support_iff.mp ha) (hDegree a (Nat.lt_succ_of_le hle))
  exact (eval_monomial_isBigO a (p.coeff a)).trans_isLittleO (isLittleO_norm_pow_norm_pow ha')

theorem eval_truncTotal_mul_remainder {ι : Type*} [Fintype ι] (n : ℕ) (p q : MvPowerSeries ι ℝ) :
    (fun x : ι → ℝ => ((p * q).truncTotal (n + 1)).eval x -
      (p.truncTotal (n + 1)).eval x * (q.truncTotal (n + 1)).eval x) =o[𝓝 0]
      fun x => ‖x‖ ^ n := by
  simpa using eval_isLittleO_of_mem_pow_idealOfVars
    (MvPowerSeries.truncTotal_mul_sub_mul_truncTotal_mem_pow_idealOfVars (n := n + 1) p q)


private theorem eval_truncTotal_subst_remainder {ι κ : Type*} [Fintype ι] [Fintype κ]
    (n : ℕ) (p : MvPowerSeries ι ℝ) (q : ι → MvPowerSeries κ ℝ)
    (hq : ∀ i, (q i).constantCoeff = 0) :
    (fun x : κ → ℝ => ((p.subst q).truncTotal (n + 1)).eval x -
      (p.truncTotal (n + 1)).eval (fun i => ((q i).truncTotal (n + 1)).eval x)) =o[𝓝 0]
      fun x => ‖x‖ ^ n := by
  let r : MvPolynomial κ ℝ :=
    MvPolynomial.aeval (fun i => (q i).truncTotal (n + 1)) (p.truncTotal (n + 1))
  have hSubst : (p.subst q).truncTotal (n + 1) = r.toMvPowerSeries.truncTotal (n + 1) := by
    rw [MvPowerSeries.truncTotal_subst hq, MvPowerSeries.subst_coe]
    congr 1
    simpa only [MvPolynomial.coeToMvPowerSeries.algHom_apply, Algebra.algebraMap_self,
      MvPowerSeries.map_id, RingHom.id_apply] using
      (MvPolynomial.comp_aeval_apply (f := fun i => (q i).truncTotal (n + 1))
        (MvPolynomial.coeToMvPowerSeries.algHom ℝ) (p.truncTotal (n + 1))).symm
  have hEval (x : κ → ℝ) :
      r.eval x = (p.truncTotal (n + 1)).eval (fun i => ((q i).truncTotal (n + 1)).eval x) := by
    unfold r
    exact MvPolynomial.comp_aeval_apply (f := fun i => (q i).truncTotal (n + 1))
      (MvPolynomial.aeval x) (p.truncTotal (n + 1))
  have hMem : r.toMvPowerSeries.truncTotal (n + 1) - r ∈ MvPolynomial.idealOfVars κ ℝ ^ (n + 1) := by
    refine (MvPolynomial.mem_pow_idealOfVars_iff' ..).2 fun a ha => ?_
    rw [MvPolynomial.coeff_sub, MvPowerSeries.coeff_truncTotal _ ha, MvPolynomial.coeff_coe, sub_self]
  simpa only [hSubst, hEval, map_sub] using eval_isLittleO_of_mem_pow_idealOfVars hMem

def HasTruncatedTaylor {ι : Type*} [Fintype ι] (n : ℕ)
    (f : (ι → ℝ) → ℝ) (p : MvPowerSeries ι ℝ) : Prop :=
  (fun x => f x - (p.truncTotal (n + 1)).eval x) =o[𝓝 0] fun x => ‖x‖ ^ n

theorem HasTruncatedTaylor.comp {ι κ : Type*} [Fintype ι] [Fintype κ] {n : ℕ}
    {f : (ι → ℝ) → ℝ} {p : MvPowerSeries ι ℝ}
    {g : (κ → ℝ) → ι → ℝ} {q : ι → MvPowerSeries κ ℝ}
    (hf : HasTruncatedTaylor n f p) (hg : ∀ i, HasTruncatedTaylor n (fun x => g x i) (q i))
    (hg₀ : Tendsto g (𝓝 0) (𝓝 0)) (hgO : g =O[𝓝 0] (id : (κ → ℝ) → κ → ℝ))
    (hq : ∀ i, (q i).constantCoeff = 0) :
    HasTruncatedTaylor n (f ∘ g) (p.subst q) := by
  let P (y : ι → ℝ) := (p.truncTotal (n + 1)).eval y
  let Q (x : κ → ℝ) (i : ι) := ((q i).truncTotal (n + 1)).eval x
  have hQ₀ : Tendsto Q (𝓝 0) (𝓝 0) := by
    refine tendsto_pi_nhds.2 fun i => ?_
    have h : Continuous (Q · i) := MvPolynomial.continuous_eval _
    have h0 : Q 0 i = 0 := by
      simp [Q, MvPolynomial.eval_zero, MvPowerSeries.constantCoeff_truncTotal_eq_ite, hq]
    simpa only [h0, Pi.zero_apply] using (h.continuousAt (x := 0)).tendsto
  have hFirst : (fun x => f (g x) - P (g x)) =o[𝓝 0] fun x => ‖x‖ ^ n :=
    (hf.comp_tendsto hg₀).trans_isBigO (hgO.norm_norm.pow n)
  have hSecond : (fun x => P (g x) - P (Q x)) =o[𝓝 0] fun x => ‖x‖ ^ n := by
    have hAnalytic : AnalyticAt ℝ P 0 :=
      AnalyticOnNhd.eval_continuousLinearMap (ContinuousLinearMap.id ℝ (ι → ℝ))
        (p.truncTotal (n + 1)) 0 (Set.mem_univ _)
    exact (hAnalytic.hasStrictFDerivAt.isBigO_sub.comp_tendsto (hg₀.prodMk_nhds hQ₀))
      |>.trans_isLittleO (isLittleO_pi.2 hg)
  have hThird := (eval_truncTotal_subst_remainder n p q hq).neg_left
  have hSum := (hFirst.add hSecond).add hThird
  refine hSum.congr_left fun x => ?_
  change f (g x) - P (g x) + (P (g x) - P (Q x)) +
    (-(((p.subst q).truncTotal (n + 1)).eval x - P (Q x))) =
    f (g x) - ((p.subst q).truncTotal (n + 1)).eval x
  ring

private theorem fderiv_eval_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : MvPolynomial ι ℝ) (i : ι) (x : ι → ℝ) :
    fderiv ℝ (fun y => p.eval y) x (Pi.single i 1) = (p.pderiv i).eval x := by
  let e : ι → ℝ := Pi.single i 1
  let path (t : ℝ) := x + t • e
  have hPath : HasDerivAt path e 0 := by
    simpa [path] using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
  have hBase : path 0 = x := by simp [path]
  have hAnalytic : AnalyticAt ℝ (fun y => p.eval y) x :=
    AnalyticOnNhd.eval_continuousLinearMap (ContinuousLinearMap.id ℝ (ι → ℝ)) p x (Set.mem_univ _)
  have hCoordinate : HasDerivAt (fun t => p.eval (path t)) ((p.pderiv i).eval x) 0 := by
    clear hAnalytic
    induction p using MvPolynomial.induction_on with
    | C a =>
      simpa [MvPolynomial.pderiv_C] using hasDerivAt_const 0 a
    | add p q hp hq =>
      simpa only [map_add] using hp.fun_add hq
    | mul_X p j hp =>
      have hX : HasDerivAt (fun t => (path t) j) (e j) 0 := by
        simpa [path] using ((hasDerivAt_id (0 : ℝ)).mul_const (e j)).const_add (x j)
      have hEvalX : (MvPolynomial.pderiv i (MvPolynomial.X j)).eval x = e j := by
        by_cases h : j = i
        · subst h; simp [e]
        · simp [MvPolynomial.pderiv_X_of_ne h, Pi.single_eq_of_ne h, e]
      rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, hEvalX, MvPolynomial.eval_X]
      simpa only [hBase, map_mul, MvPolynomial.eval_X, mul_comm, add_comm] using hp.fun_mul hX
  have hChain := ((hBase.symm ▸ hAnalytic).differentiableAt.hasFDerivAt).comp_hasDerivAt
    0 hPath
  simpa only [hBase, e] using hChain.unique hCoordinate

private theorem pderiv_truncTotal {ι : Type*} [Fintype ι] (n : ℕ)
    (p : MvPowerSeries ι ℝ) (i : ι) :
    (p.truncTotal (n + 1)).pderiv i = (MvPowerSeries.pderiv i p).truncTotal n := by
  ext d
  simp only [MvPolynomial.coeff_pderiv, MvPowerSeries.coeff_truncTotal_eq_ite,
    MvPowerSeries.coeff_pderiv, map_add, Finsupp.degree_single, Nat.add_lt_add_iff_right]
  split_ifs <;> simp

theorem HasTruncatedTaylor.pderiv {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    {f : (ι → ℝ) → ℝ} {p : MvPowerSeries ι ℝ}
    (hf : AnalyticAt ℝ f 0) (hp : HasTruncatedTaylor (n + 1) f p) (i : ι) :
    HasTruncatedTaylor n (fun x => fderiv ℝ f x (Pi.single i 1)) (MvPowerSeries.pderiv i p) := by
  let P (x : ι → ℝ) := (p.truncTotal (n + 1 + 1)).eval x
  have hP (x : ι → ℝ) : AnalyticAt ℝ P x :=
    AnalyticOnNhd.eval_continuousLinearMap (ContinuousLinearMap.id ℝ (ι → ℝ))
      (p.truncTotal (n + 1 + 1)) x (Set.mem_univ _)
  let e : ι → ℝ := Pi.single i 1
  let A := ContinuousLinearMap.apply ℝ ℝ e
  have h := A.isBigO_comp (l := 𝓝 0) (f := fderiv ℝ (f - P))
  refine (h.trans_isLittleO (fderiv_isLittleO_of_analytic_remainder (hf.sub (hP 0)) hp)).congr' ?_ .rfl
  filter_upwards [hf.eventually_analyticAt] with x hx
  simp only [A, ContinuousLinearMap.apply_apply, fderiv_sub hx.differentiableAt
    (hP x).differentiableAt, sub_apply]
  change fderiv ℝ f x e - fderiv ℝ (fun y => (p.truncTotal (n + 1 + 1)).eval y) x e = _
  rw [fderiv_eval_single, pderiv_truncTotal]


noncomputable def binomialFormalSeries (a : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk (Ring.choose a)

private theorem eval_uniqueAlgEquiv (x : Unit → ℝ) (p : MvPolynomial Unit ℝ) :
    (MvPolynomial.uniqueAlgEquiv ℝ Unit p).eval (x ()) = p.eval x := by
  change ((Polynomial.aeval (x ())).comp (MvPolynomial.uniqueAlgEquiv ℝ Unit).toAlgHom) p =
    MvPolynomial.aeval x p
  congr 1
  ext i
  cases i
  simp [MvPolynomial.uniqueAlgEquiv_apply]

theorem one_add_rpow_hasTruncatedTaylor (n : ℕ) (a : ℝ) :
    HasTruncatedTaylor n (fun x : Unit → ℝ => (1 + x ()) ^ a) (binomialFormalSeries a) := by
  let P := binomialFormalSeries a
  have hTrunc :
      MvPolynomial.uniqueAlgEquiv ℝ Unit (MvPowerSeries.truncTotal (n + 1) P) =
      PowerSeries.trunc (n + 1) P := by
    apply Polynomial.ext
    intro j
    rw [MvPolynomial.coeff_uniqueAlgEquiv, PowerSeries.coeff_trunc,
      MvPowerSeries.coeff_truncTotal_eq_ite, Finsupp.degree_single]
    rfl
  have hEval (t : Unit → ℝ) :
      (MvPowerSeries.truncTotal (n + 1) P).eval t =
        (binomialSeries ℝ a).partialSum (n + 1) (t ()) := by
    rw [← eval_uniqueAlgEquiv, hTrunc]
    unfold FormalMultilinearSeries.partialSum
    change (PowerSeries.trunc (n + 1) P).eval₂ (RingHom.id _) (t ()) = _
    rw [PowerSeries.eval₂_trunc_eq_sum_range]
    simp [P, binomialFormalSeries, binomialSeries, smul_eq_mul, mul_comm]
  have h := (Real.one_add_rpow_hasFPowerSeriesAt_zero (a := a)).isBigO_sub_partialSum_pow (n + 1)
  have hA : Tendsto (fun t : Unit → ℝ => t ()) (𝓝 0) (𝓝 0) := (continuous_apply ()).continuousAt
  have hNorm (t : Unit → ℝ) : ‖t ()‖ = ‖t‖ := by simp [Pi.norm_def]
  have hLittle := h.trans_isLittleO (isLittleO_norm_pow_norm_pow (Nat.lt_succ_self n))
  unfold HasTruncatedTaylor
  change (fun t => (1 + t ()) ^ a - (MvPowerSeries.truncTotal (n + 1) P).eval t) =o[𝓝 0] _
  simpa only [Function.comp_def, zero_add, hNorm, hEval] using hLittle.comp_tendsto hA


theorem HasTruncatedTaylor.const {ι : Type*} [Fintype ι] (n : ℕ) (c : ℝ) :
    HasTruncatedTaylor n (fun _ : ι → ℝ => c) (MvPowerSeries.C c) := by
  have h : (MvPowerSeries.C c).truncTotal (σ := ι) (n + 1) = MvPolynomial.C c := by
    rw [← MvPolynomial.coe_C, MvPowerSeries.truncTotal_coe_eq_self_iff _ (by simp)]
    simp
  simp [HasTruncatedTaylor, h]

theorem HasTruncatedTaylor.coord {ι : Type*} [Fintype ι] (n : ℕ) (hn : 0 < n) (i : ι) :
    HasTruncatedTaylor n (fun x : ι → ℝ => x i) (MvPowerSeries.X i) := by
  have h : (MvPowerSeries.X i : MvPowerSeries ι ℝ).truncTotal (n + 1) = MvPolynomial.X i := by
    rw [← MvPolynomial.coe_X, MvPowerSeries.truncTotal_coe_eq_self_iff _ (by simp)]
    simpa
  simp [HasTruncatedTaylor, h]

theorem HasTruncatedTaylor.add {ι : Type*} [Fintype ι] {n : ℕ}
    {f g : (ι → ℝ) → ℝ} {p q : MvPowerSeries ι ℝ}
    (hf : HasTruncatedTaylor n f p) (hg : HasTruncatedTaylor n g q) :
    HasTruncatedTaylor n (fun x => f x + g x) (p + q) := by
  refine (Asymptotics.IsLittleO.add hf hg).congr_left fun x => ?_
  simp only [map_add]
  ring

theorem HasTruncatedTaylor.sub {ι : Type*} [Fintype ι] {n : ℕ}
    {f g : (ι → ℝ) → ℝ} {p q : MvPowerSeries ι ℝ}
    (hf : HasTruncatedTaylor n f p) (hg : HasTruncatedTaylor n g q) :
    HasTruncatedTaylor n (fun x => f x - g x) (p - q) := by
  refine (Asymptotics.IsLittleO.sub hf hg).congr_left fun x => ?_
  simp only [map_sub]
  ring

theorem HasTruncatedTaylor.mul {ι : Type*} [Fintype ι] {n : ℕ}
    {f g : (ι → ℝ) → ℝ} {p q : MvPowerSeries ι ℝ}
    (hf : HasTruncatedTaylor n f p) (hg : HasTruncatedTaylor n g q)
    (hfg : ContinuousAt f 0) :
    HasTruncatedTaylor n (fun x => f x * g x) (p * q) := by
  let P (x : ι → ℝ) := (p.truncTotal (n + 1)).eval x
  let Q (x : ι → ℝ) := (q.truncTotal (n + 1)).eval x
  have hF := isBigO_const_of_tendsto hfg.tendsto (one_ne_zero : (1 : ℝ) ≠ 0)
  have hQ : Continuous Q := MvPolynomial.continuous_eval _
  have hQO := isBigO_const_of_tendsto (hQ.continuousAt (x := 0)).tendsto
    (one_ne_zero : (1 : ℝ) ≠ 0)
  have hFirst : (fun x => f x * (g x - Q x)) =o[𝓝 0] fun x => ‖x‖ ^ n := by
    simpa using hF.mul_isLittleO hg
  have hSecond : (fun x => (f x - P x) * Q x) =o[𝓝 0] fun x => ‖x‖ ^ n := by
    simpa using Asymptotics.IsLittleO.mul_isBigO hf hQO
  have hThird := (eval_truncTotal_mul_remainder n p q).neg_left
  refine ((hFirst.add hSecond).add hThird).congr_left fun x => ?_
  change f x * (g x - Q x) + (f x - P x) * Q x +
    (-(((p * q).truncTotal (n + 1)).eval x - P x * Q x)) =
    f x * g x - ((p * q).truncTotal (n + 1)).eval x
  ring

theorem HasTruncatedTaylor.pow {ι : Type*} [Fintype ι] {n : ℕ}
    {f : (ι → ℝ) → ℝ} {p : MvPowerSeries ι ℝ}
    (hf : HasTruncatedTaylor n f p) (hfc : ContinuousAt f 0) (k : ℕ) :
    HasTruncatedTaylor n (fun x => f x ^ k) (p ^ k) := by
  induction k with
  | zero => simpa using (HasTruncatedTaylor.const (ι := ι) n 1)
  | succ k hk => simpa only [pow_succ'] using hf.mul hk hfc


theorem HasTruncatedTaylor.congr {ι : Type*} [Fintype ι] {n : ℕ}
    {f g : (ι → ℝ) → ℝ} {p : MvPowerSeries ι ℝ}
    (hf : HasTruncatedTaylor n f p) (hfg : f =ᶠ[𝓝 0] g) :
    HasTruncatedTaylor n g p := by
  unfold HasTruncatedTaylor at hf ⊢
  exact hf.congr' (hfg.mono fun _ h => congrArg (· - _) h) .rfl

theorem HasTruncatedTaylor.constantCoeff_eq {ι : Type*} [Fintype ι] {n : ℕ}
    {f : (ι → ℝ) → ℝ} {p : MvPowerSeries ι ℝ}
    (hf : HasTruncatedTaylor n f p) (hn : 0 < n) : p.constantCoeff = f 0 := by
  unfold HasTruncatedTaylor at hf
  have h := (hf.def (c := 1) zero_lt_one).self_of_nhds
  have h0 : ‖f 0 - (p.truncTotal (n + 1)).eval 0‖ ≤ 0 := by
    simpa [zero_pow hn.ne'] using h
  have heq := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _)))
  simpa [MvPolynomial.eval_zero, MvPowerSeries.constantCoeff_truncTotal_eq_ite] using heq.symm

noncomputable def normalizedBinomial {ι : Type*} (c a : ℝ) (p : MvPowerSeries ι ℝ) :=
  MvPowerSeries.subst (fun _ : Unit => (p - MvPowerSeries.C c) * MvPowerSeries.C c⁻¹)
    (binomialFormalSeries a)

private theorem HasTruncatedTaylor.normalized {ι : Type*} [Fintype ι] {n : ℕ}
    {f : (ι → ℝ) → ℝ} {p : MvPowerSeries ι ℝ}
    (hf : HasTruncatedTaylor n f p) (hDiff : DifferentiableAt ℝ f 0) (hn : 0 < n)
    (a : ℝ) :
    HasTruncatedTaylor n (fun x => (1 + (f x - f 0) * (f 0)⁻¹) ^ a)
      (normalizedBinomial (f 0) a p) := by
  let g (x : ι → ℝ) (_ : Unit) := (f x - f 0) * (f 0)⁻¹
  let q := (p - MvPowerSeries.C (f 0)) * MvPowerSeries.C (f 0)⁻¹
  have hg (i : Unit) : HasTruncatedTaylor n (fun x => g x i) q :=
    (hf.sub (.const n (f 0))).mul (.const n (f 0)⁻¹) (hDiff.continuousAt.sub continuousAt_const)
  have hgD : DifferentiableAt ℝ g 0 :=
    differentiableAt_pi.2 fun _ => (hDiff.sub_const _).mul_const _
  have hg₀ : g 0 = 0 := by ext i; simp [g]
  have hgT : Tendsto g (𝓝 0) (𝓝 0) := by rw [← hg₀]; exact hgD.continuousAt
  have hgO : g =O[𝓝 0] (id : (ι → ℝ) → ι → ℝ) := by
    simpa only [hg₀, sub_zero, id_def] using! hgD.isBigO_sub
  have hq : q.constantCoeff = 0 := by
    simp [q, hf.constantCoeff_eq hn, MvPowerSeries.constantCoeff_C]
  exact (one_add_rpow_hasTruncatedTaylor n a).comp hg hgT hgO (fun _ => hq)

theorem HasTruncatedTaylor.inv {ι : Type*} [Fintype ι] {n : ℕ}
    {f : (ι → ℝ) → ℝ} {p : MvPowerSeries ι ℝ}
    (hf : HasTruncatedTaylor n f p) (hDiff : DifferentiableAt ℝ f 0) (hn : 0 < n)
    (hc : f 0 ≠ 0) :
    HasTruncatedTaylor n (fun x => (f x)⁻¹)
      (MvPowerSeries.C (f 0)⁻¹ * normalizedBinomial (f 0) (-1) p) := by
  refine ((HasTruncatedTaylor.const n (f 0)⁻¹).mul (hf.normalized hDiff hn (-1))
    continuousAt_const).congr (.of_forall fun x => ?_)
  have hNorm : 1 + (f x - f 0) * (f 0)⁻¹ = f x * (f 0)⁻¹ := by
    field_simp
    ring
  dsimp only
  rw [hNorm, Real.rpow_neg_one, mul_inv_rev, inv_inv, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

theorem HasTruncatedTaylor.sqrt {ι : Type*} [Fintype ι] {n : ℕ}
    {f : (ι → ℝ) → ℝ} {p : MvPowerSeries ι ℝ}
    (hf : HasTruncatedTaylor n f p) (hDiff : DifferentiableAt ℝ f 0) (hn : 0 < n)
    (hc : 0 < f 0) :
    HasTruncatedTaylor n (fun x => √(f x))
      (MvPowerSeries.C (√(f 0)) * normalizedBinomial (f 0) (1/2) p) := by
  refine ((HasTruncatedTaylor.const n (√(f 0))).mul (hf.normalized hDiff hn (1/2))
    continuousAt_const).congr ?_
  filter_upwards [hDiff.continuousAt.eventually_const_lt hc] with x hx
  have hNorm : (f 0) * (1 + (f x - f 0) * (f 0)⁻¹) = f x := by
    field_simp
    ring
  have hPos : 0 ≤ 1 + (f x - f 0) * (f 0)⁻¹ := by
    exact (mul_nonneg_iff_of_pos_left hc).mp (by rw [hNorm]; exact hx.le)
  change √(f 0) * (1 + (f x - f 0) * (f 0)⁻¹) ^ (1/2 : ℝ) = √(f x)
  rw [Real.sqrt_eq_rpow (f 0), ← Real.mul_rpow hc.le hPos, hNorm, ← Real.sqrt_eq_rpow]


theorem AnalyticAt.sqrt_positive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hf : AnalyticAt ℝ f x) (hPos : 0 < f x) :
    AnalyticAt ℝ (fun y => √(f y)) x := by
  let g (y : E) := (f y - f x) * (f x)⁻¹
  have hG : AnalyticAt ℝ g x := (hf.sub analyticAt_const).mul analyticAt_const
  have hg₀ : g x = 0 := by simp [g]
  have hPower := (Real.one_add_rpow_hasFPowerSeriesAt_zero (a := (1/2 : ℝ))).analyticAt
  have hComp : AnalyticAt ℝ (fun y => (1 + g y) ^ (1/2 : ℝ)) x :=
    hPower.comp_of_eq hG hg₀
  have hScaled : AnalyticAt ℝ (fun y => √(f x) * (1 + g y) ^ (1/2 : ℝ)) x :=
    analyticAt_const.mul hComp
  refine hScaled.congr ?_
  filter_upwards [hf.continuousAt.eventually_const_lt hPos] with y hy
  have hFact : f x * (1 + g y) = f y := by
    dsimp [g]
    field_simp
    ring
  have hg' : 0 ≤ 1 + g y := (mul_nonneg_iff_of_pos_left hPos).mp (hFact ▸ hy.le)
  change √(f x) * (1 + g y) ^ (1/2 : ℝ) = √(f y)
  rw [Real.sqrt_eq_rpow (f x), ← Real.mul_rpow hPos.le hg', hFact, ← Real.sqrt_eq_rpow]

inductive TaylorExpression (ι : Type*)
  | const (c : ℝ)
  | coord (i : ι)
  | add (left right : TaylorExpression ι)
  | sub (left right : TaylorExpression ι)
  | mul (left right : TaylorExpression ι)
  | inv (inner : TaylorExpression ι)
  | sqrt (inner : TaylorExpression ι)

namespace TaylorExpression

variable {ι : Type*}

noncomputable def eval (x : ι → ℝ) : TaylorExpression ι → ℝ
  | .const c => c
  | .coord i => x i
  | .add a b => eval x a + eval x b
  | .sub a b => eval x a - eval x b
  | .mul a b => eval x a * eval x b
  | .inv a => (eval x a)⁻¹
  | .sqrt a => √(eval x a)

noncomputable def series : TaylorExpression ι → MvPowerSeries ι ℝ
  | .const c => MvPowerSeries.C c
  | .coord i => MvPowerSeries.X i
  | .add a b => series a + series b
  | .sub a b => series a - series b
  | .mul a b => series a * series b
  | .inv a => MvPowerSeries.C (eval 0 a)⁻¹ * normalizedBinomial (eval 0 a) (-1) (series a)
  | .sqrt a => MvPowerSeries.C (√(eval 0 a)) * normalizedBinomial (eval 0 a) (1/2) (series a)

def DefinedAtZero : TaylorExpression ι → Prop
  | .const _ | .coord _ => True
  | .add a b | .sub a b | .mul a b => DefinedAtZero a ∧ DefinedAtZero b
  | .inv a => DefinedAtZero a ∧ eval 0 a ≠ 0
  | .sqrt a => DefinedAtZero a ∧ 0 < eval 0 a

theorem checkedTaylor [Fintype ι] (e : TaylorExpression ι) (he : e.DefinedAtZero)
    (n : ℕ) (hn : 0 < n) :
    AnalyticAt ℝ (fun x => eval x e) 0 ∧ HasTruncatedTaylor n (fun x => eval x e) e.series := by
  induction e with
  | const c => exact ⟨analyticAt_const, .const n c⟩
  | coord i =>
    refine ⟨?_, .coord n hn i⟩
    let projection : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
    exact projection.analyticAt 0
  | add a b ha hb =>
    obtain ⟨aa, ta⟩ := ha he.1
    obtain ⟨ab, tb⟩ := hb he.2
    exact ⟨aa.add ab, ta.add tb⟩
  | sub a b ha hb =>
    obtain ⟨aa, ta⟩ := ha he.1
    obtain ⟨ab, tb⟩ := hb he.2
    exact ⟨aa.sub ab, ta.sub tb⟩
  | mul a b ha hb =>
    obtain ⟨aa, ta⟩ := ha he.1
    obtain ⟨ab, tb⟩ := hb he.2
    exact ⟨aa.mul ab, ta.mul tb aa.continuousAt⟩
  | inv a ha =>
    obtain ⟨aa, ta⟩ := ha he.1
    exact ⟨aa.inv he.2, ta.inv aa.differentiableAt hn he.2⟩
  | sqrt a ha =>
    obtain ⟨aa, ta⟩ := ha he.1
    exact ⟨aa.sqrt_positive he.2, ta.sqrt aa.differentiableAt hn he.2⟩

end TaylorExpression


theorem HasTruncatedTaylor.lower {ι : Type*} [Fintype ι] {m n : ℕ}
    {f : (ι → ℝ) → ℝ} {p : MvPowerSeries ι ℝ}
    (h : HasTruncatedTaylor n f p) (hmn : m ≤ n) :
    HasTruncatedTaylor m f p := by
  rcases hmn.eq_or_lt with hEq | hlt
  · subst m; exact h
  unfold HasTruncatedTaylor at h ⊢
  have hLow := h.isBigO.trans_isLittleO (isLittleO_norm_pow_norm_pow hlt)
  have hTrunc := eval_isLittleO_of_mem_pow_idealOfVars
    (MvPowerSeries.truncTotal_sub_truncTotal_mem_pow_idealOfVars
      (Nat.succ_le_succ hlt.le) (le_refl (m+1)) p)
  refine (hLow.add hTrunc).congr_left fun x => ?_
  rw [map_sub]
  ring
