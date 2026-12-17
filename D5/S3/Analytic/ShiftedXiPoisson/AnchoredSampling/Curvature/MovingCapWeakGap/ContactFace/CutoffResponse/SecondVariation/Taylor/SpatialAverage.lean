/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Taylor/SpatialAverage
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Taylor coefficients of a spatial average with an affine weight. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Taylor.TruncatedTaylor

open Filter Asymptotics
open scoped Topology ContDiff Nat Interval
open Finsupp MvPowerSeries
open scoped Interval

private theorem uniform_littleO_at_linear_scale
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {e : F → ℝ} {X : E → ℝ → F} {C : ℝ} {n : ℕ}
    (h : e =o[𝓝 0] (fun x => ‖x‖ ^ n)) (hC : 0 < C)
    (hX : ∀ᶠ x : E in 𝓝 0, ∀ u ∈ Set.Icc (0:ℝ) 1, ‖X x u‖ ≤ C * ‖x‖) :
    ∀ ε > (0:ℝ), ∀ᶠ x : E in 𝓝 0,
      ∀ u ∈ Set.Icc (0:ℝ) 1, ‖e (X x u)‖ ≤ ε * ‖x‖ ^ n := by
  intro ε hε
  have hPow : 0 < C ^ n := pow_pos hC _
  obtain ⟨r, hr, hrSubset⟩ :=
    Metric.mem_nhds_iff.mp (h.def (show 0 < ε / C^n from div_pos hε hPow))
  filter_upwards [hX, Metric.ball_mem_nhds (0 : E) (div_pos hr hC)] with x hx hNear u hu
  have hNorm : ‖x‖ < r/C := by simpa [Metric.mem_ball, dist_zero_right] using hNear
  have hIn : X x u ∈ Metric.ball (0 : F) r := by
    rw [Metric.mem_ball, dist_zero_right]
    apply (hx u hu).trans_lt
    simpa only [mul_comm C] using (lt_div_iff₀ hC).mp hNorm
  have hE := hrSubset hIn
  simp only [Set.mem_ofPred_eq, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)] at hE
  calc
    ‖e (X x u)‖ ≤ (ε / C^n) * ‖X x u‖ ^ n := hE
    _ ≤ (ε / C^n) * (C * ‖x‖) ^ n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hx u hu) _)
        (div_nonneg hε.le hPow.le)
    _ = ε * ‖x‖ ^ n := by rw [mul_pow]; field_simp

theorem interval_average_preserves_uniform_littleO
    {E : Type*} [NormedAddCommGroup E] {h : E → ℝ → ℝ} {n : ℕ}
    (hSmall : ∀ ε > (0:ℝ), ∀ᶠ x : E in 𝓝 0,
      ∀ u ∈ Set.Icc (0:ℝ) 1, ‖h x u‖ ≤ ε * ‖x‖ ^ n) :
    (fun x => ∫ u in (0:ℝ)..1, h x u) =o[𝓝 0] fun x => ‖x‖ ^ n := by
  apply IsLittleO.of_bound
  intro ε hε
  filter_upwards [hSmall ε hε] with x hx
  have hBound : ‖∫ u in (0:ℝ)..1, h x u‖ ≤ ε * ‖x‖ ^ n * |(1:ℝ)-0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun u hu =>
      hx u (by simpa only [Set.uIcc_of_le zero_le_one] using Set.uIoc_subset_uIcc hu)
  simpa [Real.norm_of_nonneg (pow_nonneg (norm_nonneg x) n)] using hBound

theorem interval_average_littleO_of_linear_scale
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {e : F → ℝ} {X : E → ℝ → F} {C : ℝ} {n : ℕ}
    (h : e =o[𝓝 0] (fun x => ‖x‖ ^ n)) (hC : 0 < C)
    (hX : ∀ᶠ x : E in 𝓝 0, ∀ u ∈ Set.Icc (0:ℝ) 1, ‖X x u‖ ≤ C * ‖x‖)
    (w : ℝ → ℝ) (hw : ∀ u ∈ Set.Icc (0:ℝ) 1, ‖w u‖ ≤ 1) :
    (fun x => ∫ u in (0:ℝ)..1, w u * e (X x u)) =o[𝓝 0] fun x => ‖x‖ ^ n := by
  apply interval_average_preserves_uniform_littleO
  intro ε hε
  filter_upwards [uniform_littleO_at_linear_scale h hC hX ε hε] with x hx u hu
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right (hw u hu) (norm_nonneg _)).trans
    (by simpa only [one_mul] using hx u hu)


open scoped Interval

noncomputable def spatialAveragePolynomial {ι κ : Type*} [Fintype ι] (j : ι) (a b : ℝ)
    (P : MvPolynomial ι ℝ) (Q : ι → MvPolynomial κ ℝ) : MvPolynomial κ ℝ :=
  ∑ m ∈ P.support, MvPolynomial.C
    ((a / ((m j : ℝ) + 1) + b / ((m j : ℝ) + 2)) * P.coeff m) *
      ∏ i, Q i ^ (m i)

private theorem spaced_monomial_evaluation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (j : ι) (u : ℝ) (m : ι →₀ ℕ) (q : ι → ℝ) :
    (m.prod fun i n => ((if i = j then u*q i else q i)^n)) = u^(m j) * ∏ i, (q i)^(m i) := by
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  have h (i : ι) : (if i = j then u*q i else q i)^m i =
      (if i = j then u^(m i) else 1)*q i^m i := by
    split_ifs <;> simp [mul_pow]
  simp only [h, Finset.prod_mul_distrib, Fintype.prod_ite_eq']

private theorem integral_affine_mul_pow (a b : ℝ) (n : ℕ) :
    (∫ u in (0:ℝ)..1, (a+b*u)*u^n) = a / ((n : ℝ)+1) + b / ((n : ℝ)+2) := by
  have hu : Continuous (fun u : ℝ => a * u^n) := by fun_prop
  have hv : Continuous (fun u : ℝ => b * u^(n+1)) := by fun_prop
  have h (u : ℝ) : (a+b*u)*u^n = a*u^n + b*u^(n+1) := by rw [pow_succ]; ring
  simp only [h, intervalIntegral.integral_add (hu.intervalIntegrable _ _)
    (hv.intervalIntegrable _ _), intervalIntegral.integral_const_mul, integral_pow,
    one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.cast_add, Nat.cast_one]
  ring

theorem eval_spatialAveragePolynomial {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (j : ι) (a b : ℝ) (P : MvPolynomial ι ℝ) (Q : ι → MvPolynomial κ ℝ) (x : κ → ℝ) :
    (spatialAveragePolynomial j a b P Q).eval x =
      ∫ u in (0:ℝ)..1, (a+b*u) *
        P.eval (fun i => if i = j then u*(Q i).eval x else (Q i).eval x) := by
  classical
  let q (i : ι) := (Q i).eval x
  let M (m : ι →₀ ℕ) := P.coeff m * ∏ i, (q i)^(m i)
  have hEval (u : ℝ) :
      (a+b*u)*P.eval (fun i => if i = j then u*q i else q i) =
        ∑ m ∈ P.support, M m * ((a+b*u)*u^(m j)) := by
    let z (i : ι) := if i = j then u*q i else q i
    have h : P.eval z =
        ∑ m ∈ P.support, (MvPolynomial.monomial m (P.coeff m)).eval z :=
      congrArg (MvPolynomial.eval z) P.as_sum |>.trans (map_sum (MvPolynomial.eval z) _ _)
    change (a+b*u)*P.eval z = _
    rw [h, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    rw [MvPolynomial.eval_monomial]
    change _ * (_ * (m.prod fun i n => (if i = j then u*q i else q i)^n)) = _
    rw [spaced_monomial_evaluation]
    unfold M
    ring
  have hIntegrable (m : ι →₀ ℕ) :
      IntervalIntegrable (fun u : ℝ => M m * ((a+b*u)*u^(m j)))
        MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  change (spatialAveragePolynomial j a b P Q).eval x =
    ∫ u in (0:ℝ)..1, (a+b*u)*P.eval (fun i => if i = j then u*q i else q i)
  simp only [hEval, intervalIntegral.integral_finsetSum (fun m _ => hIntegrable m),
    intervalIntegral.integral_const_mul, integral_affine_mul_pow, spatialAveragePolynomial,
    map_sum, map_mul, MvPolynomial.eval_C, map_prod, map_pow]
  apply Finset.sum_congr rfl
  intro m hm
  unfold M q
  ring

open Asymptotics Filter

def scaleCoordinate {ι : Type*} [DecidableEq ι] (j : ι) (u : ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  if i = j then u*x i else x i

theorem scaleCoordinate_norm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (j : ι) {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (x : ι → ℝ) :
    ‖scaleCoordinate j u x‖ ≤ ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2
  intro i
  unfold scaleCoordinate
  by_cases h : i = j
  · rw [ite_eq_left h,norm_mul,Real.norm_of_nonneg hu.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hu.2).trans (norm_le_pi_norm x i)
  · rw [ite_eq_right h]
    exact norm_le_pi_norm x i

private theorem scaleCoordinate_sub {ι : Type*} [DecidableEq ι]
    (j : ι) (u : ℝ) (x y : ι → ℝ) :
    scaleCoordinate j u x - scaleCoordinate j u y = scaleCoordinate j u (x-y) := by
  funext i
  by_cases h : i = j <;> simp [scaleCoordinate,h,mul_sub]

set_option maxHeartbeats 450000 in
theorem averaged_polynomial_remainder
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] {n : ℕ}
    {f : (ι → ℝ) → ℝ} {p : MvPowerSeries ι ℝ}
    (hf : AnalyticAt ℝ f 0) (hp : HasTruncatedTaylor n f p)
    (j : ι) (a b : ℝ)
    (hw : ∀ u ∈ Set.Icc (0:ℝ) 1, ‖a+b*u‖ ≤ 1)
    {Y : (κ → ℝ) → ι → ℝ} (Q : ι → MvPolynomial κ ℝ)
    (hY : Y =O[𝓝 0] (id : (κ → ℝ) → κ → ℝ))
    (hQ₀ : ∀ i, (Q i).eval 0 = 0)
    (hApprox : (fun x => Y x - fun i => (Q i).eval x) =o[𝓝 0] (fun x => ‖x‖ ^ n)) :
    (fun x =>
      (∫ u in (0:ℝ)..1, (a+b*u)*f (scaleCoordinate j u (Y x))) -
        (spatialAveragePolynomial j a b (p.truncTotal (n+1)) Q).eval x)
      =o[𝓝 0] fun x => ‖x‖ ^ n := by
  let q (x : κ → ℝ) (i : ι) := (Q i).eval x
  let P (x : ι → ℝ) := (p.truncTotal (n+1)).eval x
  let X (x : κ → ℝ) (u : ℝ) := scaleCoordinate j u (Y x)
  let Z (x : κ → ℝ) (u : ℝ) := scaleCoordinate j u (q x)
  have hQdiff : DifferentiableAt ℝ q 0 := by
    apply differentiableAt_pi.2
    intro i
    exact (AnalyticOnNhd.eval_continuousLinearMap (ContinuousLinearMap.id ℝ (κ → ℝ))
      (Q i) 0 (Set.mem_univ _)).differentiableAt
  have hq₀ : q 0 = 0 := funext hQ₀
  have hQO : q =O[𝓝 0] (id : (κ → ℝ) → κ → ℝ) := by
    simpa only [hq₀, sub_zero, id_def] using! hQdiff.isBigO_sub
  have hScale {W : (κ → ℝ) → ι → ℝ} (hW : W =O[𝓝 0] (id : (κ → ℝ) → κ → ℝ)) :
      ∃ c > (0:ℝ), ∀ᶠ x in 𝓝 0, ∀ u ∈ Set.Icc (0:ℝ) 1,
        ‖scaleCoordinate j u (W x)‖ ≤ c*‖x‖ := by
    obtain ⟨c,hc,hW'⟩ := hW.exists_pos
    refine ⟨c,hc,?_⟩
    filter_upwards [hW'.bound] with x hx u hu
    exact (scaleCoordinate_norm_le j hu _).trans hx
  obtain ⟨CX,hCX,hX⟩ := hScale hY
  obtain ⟨CZ,hCZ,hZ⟩ := hScale hQO
  have hFirst := interval_average_littleO_of_linear_scale hp hCX hX (fun u => a+b*u) hw
  have hP : AnalyticAt ℝ P 0 :=
    AnalyticOnNhd.eval_continuousLinearMap (ContinuousLinearMap.id ℝ (ι → ℝ))
      (p.truncTotal (n+1)) 0 (Set.mem_univ _)
  obtain ⟨L,hL,hL'⟩ := hP.hasStrictFDerivAt.isBigO_sub.exists_pos
  have hLip : ∀ᶠ z : (ι → ℝ) × (ι → ℝ) in 𝓝 (0,0),
      ‖P z.1 - P z.2‖ ≤ L * ‖z.1-z.2‖ := hL'.bound
  obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp hLip
  have hNearPair : ∀ᶠ x : κ → ℝ in 𝓝 0, ∀ u ∈ Set.Icc (0:ℝ) 1,
      (X x u, Z x u) ∈ Metric.ball (0,0) r := by
    filter_upwards [hX,hZ,Metric.ball_mem_nhds (0 : κ → ℝ) (div_pos hr hCX),
      Metric.ball_mem_nhds (0 : κ → ℝ) (div_pos hr hCZ)] with x hx hz hnearX hnearZ u hu
    have hX' : ‖x‖ < r/CX := by simpa [Metric.mem_ball,dist_zero_right] using hnearX
    have hZ' : ‖x‖ < r/CZ := by simpa [Metric.mem_ball,dist_zero_right] using hnearZ
    change dist (X x u,Z x u) (0,0) < r
    rw [show ((0,0) : (ι → ℝ) × (ι → ℝ)) = 0 from rfl,dist_zero_right,Prod.norm_def,max_lt_iff]
    exact ⟨(hx u hu).trans_lt (by simpa [mul_comm CX] using (lt_div_iff₀ hCX).mp hX'),
      (hz u hu).trans_lt (by simpa [mul_comm CZ] using (lt_div_iff₀ hCZ).mp hZ')⟩
  have hSecond : (fun x => ∫ u in (0:ℝ)..1, (a+b*u)*(P (X x u)-P (Z x u)))
      =o[𝓝 0] (fun x => ‖x‖ ^ n) := by
    apply interval_average_preserves_uniform_littleO
    intro ε hε
    filter_upwards [hNearPair, hApprox.def (show 0 < ε/L from div_pos hε hL)] with x hx he u hu
    have hBound := hBall (a := (X x u, Z x u)) (hx u hu)
    change ‖P (X x u)-P (Z x u)‖ ≤ L * ‖X x u-Z x u‖ at hBound
    have hXZ : ‖X x u-Z x u‖ ≤ ‖Y x-q x‖ := by
      unfold X Z
      rw [scaleCoordinate_sub]
      exact scaleCoordinate_norm_le j hu _
    have hError : ‖Y x-q x‖ ≤ (ε/L)*‖x‖^n := by
      simpa only [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)] using he
    rw [norm_mul]
    calc
      ‖a+b*u‖*‖P (X x u)-P (Z x u)‖ ≤ ‖P (X x u)-P (Z x u)‖ := by
        exact mul_le_of_le_one_left (norm_nonneg _) (hw u hu)
      _ ≤ L*‖X x u-Z x u‖ := hBound
      _ ≤ L*((ε/L)*‖x‖^n) := mul_le_mul_of_nonneg_left (hXZ.trans hError) hL.le
      _ = ε*‖x‖^n := by field_simp
  obtain ⟨r',hr',hr'Ball⟩ := Metric.mem_nhds_iff.mp hf.eventually_analyticAt
  have hfCont : ContinuousOn f (Metric.ball 0 r') :=
    fun x hx => (hr'Ball hx).continuousAt.continuousWithinAt
  have hEventuallyBall : ∀ᶠ x : κ → ℝ in 𝓝 0, ∀ u ∈ Set.Icc (0:ℝ) 1,
      X x u ∈ Metric.ball 0 r' := by
    filter_upwards [hX, Metric.ball_mem_nhds (0 : κ → ℝ) (div_pos hr' hCX)] with x hx ht u hu
    have h : ‖x‖ < r'/CX := by simpa [Metric.mem_ball,dist_zero_right] using ht
    rw [Metric.mem_ball,dist_zero_right]
    exact (hx u hu).trans_lt (by simpa [mul_comm CX] using (lt_div_iff₀ hCX).mp h)
  refine (hFirst.add hSecond).congr' ?_ .rfl
  filter_upwards [hEventuallyBall] with x hx
  have hCont (g : ι → ℝ) : Continuous (fun u => scaleCoordinate j u g) := by
    apply continuous_pi
    intro i
    by_cases hi : i = j
    · rw [show (fun u : ℝ => scaleCoordinate j u g i) =
        (fun u => u * g i) by funext u; simp [scaleCoordinate, hi] ]
      exact continuous_id.mul_const _
    · simp only [scaleCoordinate, ite_eq_right hi]
      exact continuous_const
  let w (u : ℝ) := a+b*u
  have hwCont : Continuous w := by unfold w; fun_prop
  have hPCont : Continuous P := MvPolynomial.continuous_eval _
  have hxCont : ContinuousOn (fun u => w u * f (X x u)) (Set.Icc 0 1) :=
    hwCont.continuousOn.mul (hfCont.comp (hCont (Y x)).continuousOn hx)
  have hPX : Continuous (fun u => w u * P (X x u)) :=
    hwCont.mul (hPCont.comp (hCont (Y x)))
  have hPZ : Continuous (fun u => w u * P (Z x u)) :=
    hwCont.mul (hPCont.comp (hCont (q x)))
  have hxInt : IntervalIntegrable (fun u => w u * f (X x u)) MeasureTheory.volume 0 1 :=
    (show ContinuousOn (fun u => w u * f (X x u)) (Set.uIcc 0 1) by
      rwa [Set.uIcc_of_le zero_le_one]).intervalIntegrable
  have hA : (∫ u in (0:ℝ)..1, w u * (f (X x u)-P (X x u))) =
      (∫ u in (0:ℝ)..1, w u * f (X x u)) - (∫ u in (0:ℝ)..1, w u * P (X x u)) := by
    simp_rw [mul_sub]
    rw [intervalIntegral.integral_sub hxInt (hPX.intervalIntegrable _ _)]
  have hB : (∫ u in (0:ℝ)..1, w u * (P (X x u)-P (Z x u))) =
      (∫ u in (0:ℝ)..1, w u * P (X x u)) - (∫ u in (0:ℝ)..1, w u * P (Z x u)) := by
    simp_rw [mul_sub]
    rw [intervalIntegral.integral_sub (hPX.intervalIntegrable _ _) (hPZ.intervalIntegrable _ _)]
  change (∫ u in (0:ℝ)..1, w u * (f (X x u)-P (X x u))) +
      (∫ u in (0:ℝ)..1, w u * (P (X x u)-P (Z x u))) =
      (∫ u in (0:ℝ)..1, w u * f (X x u)) -
        (spatialAveragePolynomial j a b (p.truncTotal (n+1)) Q).eval x
  rw [hA,hB,eval_spatialAveragePolynomial]
  change _ = _ - (∫ u in (0:ℝ)..1, w u * P (Z x u))
  ring
