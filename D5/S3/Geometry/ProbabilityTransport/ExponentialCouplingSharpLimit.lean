/- GID: D5/S3/Geometry/ProbabilityTransport/ExponentialCouplingSharpLimit
   generality: G
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/ExponentialCouplingSharpLimit
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp positive-cost limits for fixed exponential observation couplings. -/
import D5.S3.Geometry.ProbabilityTransport.ExponentialCouplingModulus

/-! Real-supremum and full-filter assembly for fixed original marginals. -/

noncomputable section
open MeasureTheory Set Filter Topology
open ExponentialCouplingModulus

namespace ExponentialCouplingSharpLimit

private lemma diagonal_feasible (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (b : ℝ → ℝ) (c : ℝ) (hm : Measurable b) :
    ∃ π : Measure (ℝ × ℝ), IsProbabilityMeasure π ∧ CostTransport.IsCoupling π μ μ ∧
      observationCost b c π = 0 ∧ transportDistance π = 0 := by
  let π := Measure.map (fun x : ℝ => (x, x)) μ
  have hcoup : CostTransport.IsCoupling π μ μ := by
    constructor <;> dsimp [π] <;>
      rw [Measure.map_map (by fun_prop) (by fun_prop)] <;> exact Measure.map_id
  refine ⟨π, inferInstance, hcoup, ?_, ?_⟩
  · rw [observationCost, integral_map (by fun_prop)]
    · simp [observationKernel]
    · apply Measurable.aestronglyMeasurable
      unfold observationKernel
      fun_prop
  · rw [transportDistance, integral_map (by fun_prop)]
    · simp [clippedDistance]
    · apply Measurable.aestronglyMeasurable
      unfold clippedDistance
      fun_prop

private lemma distance_bounds (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π] :
    0 ≤ transportDistance π ∧ transportDistance π ≤ 1 := by
  have hn : ∀ᵐ p ∂π, 0 ≤ clippedDistance p := ae_of_all _ fun p =>
    le_min (by norm_num) (abs_nonneg _)
  refine ⟨integral_nonneg_of_ae hn, ?_⟩
  have hi := integral_mono_of_nonneg hn (integrable_const (1 : ℝ))
    (ae_of_all _ fun p => min_le_left (1 : ℝ) |p.1-p.2|)
  simpa [transportDistance] using hi

private lemma value_set_bounded (μ : Measure ℝ) (b : ℝ → ℝ) (c ε : ℝ) :
    BddAbove {v : ℝ | ∃ π : Measure (ℝ × ℝ), IsProbabilityMeasure π ∧
      CostTransport.IsCoupling π μ μ ∧ observationCost b c π ≤ ε ∧ v = transportDistance π} := by
  refine ⟨1, ?_⟩
  rintro v ⟨π, hp, _, _, rfl⟩
  let := hp
  exact (distance_bounds π).2

private lemma value_set_nonempty (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {b : ℝ → ℝ} {c ε : ℝ} (hm : Measurable b) (hε : 0 ≤ ε) :
    {v : ℝ | ∃ π : Measure (ℝ × ℝ), IsProbabilityMeasure π ∧
      CostTransport.IsCoupling π μ μ ∧ observationCost b c π ≤ ε ∧
        v = transportDistance π}.Nonempty := by
  obtain ⟨π, hp, hc, hj, hd⟩ := diagonal_feasible μ b c hm
  exact ⟨0, π, hp, hc, hj ▸ hε, hd.symm⟩

private lemma modulus_le (μ : Measure ℝ) [IsProbabilityMeasure μ] {b : ℝ → ℝ}
    {c ε B : ℝ} (hm : Measurable b) (hε : 0 ≤ ε)
    (h : ∀ π : Measure (ℝ × ℝ), IsProbabilityMeasure π → CostTransport.IsCoupling π μ μ →
      observationCost b c π ≤ ε → transportDistance π ≤ B) : modulus μ b c ε ≤ B := by
  apply csSup_le (value_set_nonempty μ hm hε)
  rintro v ⟨π, hp, hc, hj, rfl⟩
  exact h π hp hc hj

private lemma distance_le_modulus {μ : Measure ℝ} {π : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure π] {b : ℝ → ℝ} {c ε : ℝ}
    (hc : CostTransport.IsCoupling π μ μ) (hj : observationCost b c π ≤ ε) :
    transportDistance π ≤ modulus μ b c ε :=
  le_csSup (value_set_bounded μ b c ε) ⟨π, inferInstance, hc, hj, rfl⟩

private lemma tail_zero {μ : Measure ℝ} {K : ℝ}
    (htail : Tendsto (fun R : ℝ => μ.real (Ioi R) / (Real.log R / R))
      atTop (𝓝 K)) : Tendsto (fun R : ℝ => μ.real (Ioi R)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun R : ℝ => Real.log R / R) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hi := htail.mul hlog
  simp only [mul_zero] at hi
  apply hi.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with R hR
  exact div_mul_cancel₀ _ (div_pos (Real.log_pos hR) (zero_lt_one.trans hR)).ne'

private lemma tail_scaled_normalized {μ : Measure ℝ} {K q : ℝ} (hq : 0 < q)
    (htail : Tendsto (fun R : ℝ => μ.real (Ioi R) / (Real.log R / R))
      atTop (𝓝 K)) :
    Tendsto (fun L : ℝ => μ.real (Ioi (q * L)) * L / Real.log L)
      atTop (𝓝 (K/q)) := by
  have hscale : Tendsto (fun L : ℝ => q*L) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hq).mpr tendsto_id
  have hlog0 : Tendsto (fun L : ℝ => Real.log q / Real.log L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hlog : Tendsto (fun L : ℝ => Real.log (q*L) / Real.log L) atTop (𝓝 1) := by
    have hi := hlog0.add_const 1
    simp only [zero_add] at hi
    apply hi.congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with L hL
    rw [Real.log_mul hq.ne' (zero_lt_one.trans hL).ne', add_div,
      div_self (Real.log_pos hL).ne']
  have hi := ((htail.comp hscale).mul hlog).div_const q
  simp only [mul_one] at hi
  apply hi.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    hscale.eventually (eventually_gt_atTop (1 : ℝ))] with L hL hqL
  change μ.real (Ioi (q*L)) / (Real.log (q*L)/(q*L)) *
    (Real.log (q*L)/Real.log L) / q = μ.real (Ioi (q*L)) * L / Real.log L
  field_simp [hq.ne', (zero_lt_one.trans hL).ne',
    (Real.log_pos hqL).ne', (Real.log_pos hL).ne']

/-- A single original-marginal family is feasible for every sufficiently large real log budget.
The normalized distance has the displayed coefficient for every fixed slack `a`. -/
theorem sharp_lower_family {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {b : ℝ → ℝ} {K β c L U a : ℝ}
    (hm : Measurable b) (hK : 0 < K) (hβ : 0 ≤ β) (hc : 0 < c)
    (hL : 0 < L) (hU : 0 < U)
    (hb : ∀ x, 0 ≤ x → L * Real.exp (-β * x) ≤ b x ∧
      b x ≤ U * Real.exp (-β * x))
    (htail : Tendsto (fun R : ℝ => μ.real (Ioi R) / (Real.log R / R))
      atTop (𝓝 K)) (ha0 : 0 < a) (ha1 : a < 1) :
    let χ := (Real.sqrt β + Real.sqrt (β + 2*c)) ^ 2
    (∀ᶠ t : ℝ in atTop,
      IsProbabilityMeasure (reflectedTailCoupling μ (t/(a*χ))) ∧
      CostTransport.IsCoupling (reflectedTailCoupling μ (t/(a*χ))) μ μ ∧
      observationCost b c (reflectedTailCoupling μ (t/(a*χ))) ≤ Real.exp (-t)) ∧
    Tendsto (fun t : ℝ => transportDistance (reflectedTailCoupling μ (t/(a*χ))) *
      t / Real.log t) atTop (𝓝 (K*a*χ)) := by
  dsimp only
  let χ := (Real.sqrt β + Real.sqrt (β + 2*c)) ^ 2
  have hA : 0 < β + 2*c := by linarith
  have hχ : 0 < χ := by
    apply sq_pos_of_pos
    exact add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr hA)
  let q := 1/(a*χ)
  have hq : 0 < q := one_div_pos.mpr (mul_pos ha0 hχ)
  have hscale : Tendsto (fun t : ℝ => q*t) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hq).mpr tendsto_id
  have hzero := ((tail_zero htail).comp hscale).const_mul (U^2/2)
  simp only [mul_zero] at hzero
  have hpref := (tendsto_order.mp hzero).2 1 zero_lt_one
  have hf := hscale.eventually (tail_reflection_bound hm hK hβ hc hL hU hb htail
    (η := 1-a) (by linarith) (by linarith))
  constructor
  · filter_upwards [hf, hpref] with t ht hp
    change IsProbabilityMeasure (reflectedTailCoupling μ (t/(a*χ))) ∧ _
    have hid : q*t = t/(a*χ) := by dsimp [q]; ring
    change U^2/2 * μ.real (Ioi (q*t)) < 1 at hp
    rw [hid] at ht hp
    refine ⟨ht.1, ht.2.1, ht.2.2.1.trans ?_⟩
    have hexp : -(1-(1-a))*χ*(t/(a*χ)) = -t := by
      field_simp [ha0.ne', hχ.ne']
      ring
    change U^2/2 * μ.real (Ioi (t/(a*χ))) * Real.exp (-(1-(1-a))*χ*(t/(a*χ))) ≤ _
    rw [hexp]
    exact (mul_le_mul_of_nonneg_right hp.le (Real.exp_pos _).le).trans_eq (one_mul _)
  · have hd := (tail_reflection_distance_limit hK htail).comp hscale
    have ht := tail_scaled_normalized hq htail
    have hi := hd.mul ht
    simp only [one_mul] at hi
    have hvalue : K/q = K*a*χ := by dsimp [q]; field_simp
    rw [hvalue] at hi
    apply hi.congr'
    have hpos := hscale.eventually ((tendsto_order.mp htail).1 (K/2) (by linarith))
    filter_upwards [hpos, hscale.eventually (eventually_gt_atTop (1 : ℝ))] with t ht ht1
    have hbase : 0 < Real.log (q*t)/(q*t) :=
      div_pos (Real.log_pos ht1) (zero_lt_one.trans ht1)
    have hmass : 0 < μ.real (Ioi (q*t)) := by
      have hp := (lt_div_iff₀ hbase).mp ht
      nlinarith
    change transportDistance (reflectedTailCoupling μ (q*t)) / μ.real (Ioi (q*t)) *
      (μ.real (Ioi (q*t)) * t / Real.log t) =
        transportDistance (reflectedTailCoupling μ (t/(a*χ))) * t / Real.log t
    have hid : q*t = t/(a*χ) := by dsimp [q]; ring
    rw [← hid]
    field_simp [hmass.ne']

private lemma exp_error_normalized {d : ℝ} (hd : 0 < d) :
    Tendsto (fun t : ℝ => Real.exp (-d*t) * t / Real.log t) atTop (𝓝 0) := by
  have hs : Tendsto (fun t : ℝ => d*t) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hd).mpr tendsto_id
  have hi := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hs).div_const d
  simp only [zero_div] at hi
  have hi' : Tendsto (fun t : ℝ => Real.exp (-d*t) * t) atTop (𝓝 0) := by
    apply hi.congr
    intro t
    dsimp only [Function.comp_apply]
    field_simp
  exact hi'.div_atTop Real.tendsto_log_atTop

private lemma upper_from_cutoffs {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {b : ℝ → ℝ} {K β c L U r s B : ℝ}
    (hμ : μ (Iio 0) = 0) (hm : Measurable b) (hβ : 0 ≤ β) (hc : 0 < c)
    (hL : 0 < L) (hU : 0 < U)
    (hb : ∀ x, 0 ≤ x → L * Real.exp (-β * x) ≤ b x ∧
      b x ≤ U * Real.exp (-β * x))
    (htail : Tendsto (fun R : ℝ => μ.real (Ioi R) / (Real.log R / R))
      atTop (𝓝 K)) (hr : 0 < r) (hs : 0 < s) (hrs : r ≤ s)
    (hθ : (β+2*c)*r + β*s < 1) (hB : K/r + K/s < B) :
    ∀ᶠ t : ℝ in atTop, modulus μ b c (Real.exp (-t)) * t / Real.log t < B := by
  let θ := (β+2*c)*r + β*s
  let d := (1-θ)/2
  let C := L^2 * (c*Real.exp (-c))^2/2
  have hd : 0 < d := by dsimp [d, θ]; linarith
  have hC : 0 < C := by dsimp [C]; positivity
  let G := fun t : ℝ => μ.real (Ioi (r*t)) + μ.real (Ioi (s*t)) +
    (1+1/(4*C))*Real.exp (-d*t)
  have hG : Tendsto (fun t : ℝ => G t * t / Real.log t) atTop (𝓝 (K/r + K/s)) := by
    have hi := ((tail_scaled_normalized hr htail).add (tail_scaled_normalized hs htail)).add
      ((exp_error_normalized hd).const_mul (1+1/(4*C)))
    simp only [mul_zero, add_zero] at hi
    convert hi using 1
    ext t
    dsimp [G]
    ring
  have hbound : ∀ᶠ t : ℝ in atTop, modulus μ b c (Real.exp (-t)) ≤ G t := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    apply modulus_le μ hm (Real.exp_pos _).le
    intro π hp hπ hJ
    let := hp
    have hcoup := asymmetric_cutoff_bound hπ hμ hm hβ hc hL hU hb
      (mul_le_mul_of_nonneg_right hrs ht) (Real.exp_pos (-d*t))
    have hexp : Real.exp ((β+2*c)*(r*t) + β*(s*t)) /
        (4*C*Real.exp (-d*t)) * Real.exp (-t) = Real.exp (-d*t)/(4*C) := by
      have hh : Real.exp ((β+2*c)*(r*t) + β*(s*t)) * Real.exp (-t) =
          Real.exp (-d*t) * Real.exp (-d*t) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        dsimp [d, θ]
        ring
      field_simp [hC.ne', Real.exp_ne_zero]
      have harg1 : (β+2*c)*(r*t) + β*(s*t) = t*((β+2*c)*r + β*s) := by ring
      have harg2 : -d*t = -(t*d) := by ring
      simpa only [harg1, harg2, pow_two] using hh
    have hcoef : 0 ≤ Real.exp ((β+2*c)*(r*t) + β*(s*t)) /
        (4*C*Real.exp (-d*t)) := by positivity
    have hJ' := mul_le_mul_of_nonneg_left hJ hcoef
    change transportDistance π ≤ μ.real (Ioi (r*t)) + μ.real (Ioi (s*t)) +
      Real.exp (-d*t) + Real.exp ((β+2*c)*(r*t) + β*(s*t)) /
        (4*C*Real.exp (-d*t)) * observationCost b c π at hcoup
    rw [hexp] at hJ'
    dsimp [G]
    rw [show (1+1/(4*C))*Real.exp (-d*t) =
      Real.exp (-d*t) + Real.exp (-d*t)/(4*C) by ring]
    linarith
  have hstrict := (tendsto_order.mp hG).2 B hB
  filter_upwards [hbound, hstrict, eventually_gt_atTop (1 : ℝ)] with t hle hlt ht
  have hlog : 0 < Real.log t := Real.log_pos ht
  have hi := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle
    (zero_lt_one.trans ht).le) hlog.le
  exact hi.trans_lt hlt

private lemma good_cutoffs {K β c B : ℝ} (hK : 0 < K) (hβ : 0 ≤ β) (hc : 0 < c)
    (hB : K * (Real.sqrt β + Real.sqrt (β+2*c))^2 < B) :
    ∃ r s : ℝ, 0 < r ∧ 0 < s ∧ r ≤ s ∧ (β+2*c)*r + β*s < 1 ∧ K/r + K/s < B := by
  have hA : 0 < β+2*c := by linarith
  have hχ : 0 < (Real.sqrt β + Real.sqrt (β+2*c))^2 :=
    sq_pos_of_pos (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr hA))
  have hB0 : 0 < B := (mul_pos hK hχ).trans hB
  obtain ⟨a, ha, ha1⟩ := exists_between ((div_lt_one hB0).mpr hB)
  have ha0 : 0 < a := (div_pos (mul_pos hK hχ) hB0).trans ha
  have haB : K * (Real.sqrt β + Real.sqrt (β+2*c))^2 / a < B := by
    apply (div_lt_iff₀ ha0).mpr
    have hi := (div_lt_iff₀ hB0).mp ha
    nlinarith
  rcases eq_or_lt_of_le hβ with hβ0 | hβp
  · subst β
    have h2c : 0 < 2*c := by positivity
    have hχ0 : (Real.sqrt (0 : ℝ) + Real.sqrt (0+2*c))^2 = 2*c := by
      simp only [Real.sqrt_zero, zero_add]
      exact Real.sq_sqrt h2c.le
    rw [hχ0] at haB
    let r := a/(2*c)
    have hr : 0 < r := div_pos ha0 h2c
    have hKr : K/r = K*(2*c)/a := by dsimp [r]; field_simp
    have hgap : 0 < B-K/r := by rw [hKr]; linarith
    let s := r + K/(B-K/r) + 1
    have hs : 0 < s := by dsimp [s]; positivity
    have hrs : r ≤ s := by dsimp [s]; have h := div_pos hK hgap; linarith
    have hKs : K/s < B-K/r := by
      apply (div_lt_iff₀ hs).mpr
      have hbig : K/(B-K/r) < s := by dsimp [s]; linarith
      have hi := (div_lt_iff₀ hgap).mp hbig
      nlinarith
    refine ⟨r, s, hr, hs, hrs, ?_, by linarith⟩
    have hid : (2*c)*r = a := by dsimp [r]; field_simp
    simpa only [zero_add, zero_mul, add_zero, hid] using ha1
  · let x := Real.sqrt (β+2*c)
    let y := Real.sqrt β
    have hx : 0 < x := Real.sqrt_pos.mpr hA
    have hy : 0 < y := Real.sqrt_pos.mpr hβp
    have hxy : y ≤ x := Real.sqrt_le_sqrt (by linarith)
    have hsum : 0 < x+y := add_pos hx hy
    let r := a/(x*(x+y))
    let s := a/(y*(x+y))
    have hr : 0 < r := div_pos ha0 (mul_pos hx hsum)
    have hs : 0 < s := div_pos ha0 (mul_pos hy hsum)
    have hrs : r ≤ s := by
      apply (div_le_div_iff₀ (mul_pos hx hsum) (mul_pos hy hsum)).mpr
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hxy hsum.le) ha0.le
    have hθ : (β+2*c)*r + β*s = a := by
      calc
        _ = x^2*r + y^2*s := by rw [Real.sq_sqrt hA.le, Real.sq_sqrt hβ]
        _ = a := by
          dsimp [r, s]
          field_simp [hx.ne', hy.ne', hsum.ne']
    have hrecip : K/r + K/s = K*(Real.sqrt β + Real.sqrt (β+2*c))^2/a := by
      change K/r + K/s = K*(y+x)^2/a
      dsimp [r, s]
      field_simp [hx.ne', hy.ne', ha0.ne', hsum.ne']
      ring
    exact ⟨r, s, hr, hs, hrs, hθ ▸ ha1, hrecip ▸ haB⟩

/-- The complete fixed-marginal sharp modulus, through all positive real costs. -/
theorem sharp_modulus_limit {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {b : ℝ → ℝ} {K β c L U : ℝ}
    (hμ : μ (Iio 0) = 0) (hm : Measurable b) (hK : 0 < K)
    (hβ : 0 ≤ β) (hc : 0 < c) (hL : 0 < L) (hU : 0 < U)
    (hb : ∀ x, 0 ≤ x → L * Real.exp (-β * x) ≤ b x ∧ b x ≤ U * Real.exp (-β * x))
    (htail : Tendsto (fun R : ℝ => μ.real (Ioi R) / (Real.log R / R))
      atTop (𝓝 K)) :
    Tendsto (fun ε : ℝ =>
      sSup {v : ℝ | ∃ π : Measure (ℝ × ℝ), IsProbabilityMeasure π ∧
        CostTransport.IsCoupling π μ μ ∧ observationCost b c π ≤ ε ∧
        v = transportDistance π} * Real.log (1/ε) / Real.log (Real.log (1/ε)))
      (𝓝[>] 0) (𝓝 (K*(Real.sqrt β + Real.sqrt (β+2*c))^2)) := by
  let χ := (Real.sqrt β + Real.sqrt (β+2*c))^2
  have hA : 0 < β+2*c := by linarith
  have hχ : 0 < χ := sq_pos_of_pos
    (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr hA))
  have hLlimit : Tendsto (fun t : ℝ => modulus μ b c (Real.exp (-t)) * t / Real.log t)
      atTop (𝓝 (K*χ)) := by
    apply tendsto_order.mpr
    constructor
    · intro B hB
      have hmax : max 0 (B/(K*χ)) < 1 := max_lt_iff.mpr
        ⟨zero_lt_one, (div_lt_one (mul_pos hK hχ)).mpr hB⟩
      obtain ⟨a, ha, ha1⟩ := exists_between hmax
      have ha0 : 0 < a := (le_max_left _ _).trans_lt ha
      have hBa : B < K*a*χ := by
        have hi := (div_lt_iff₀ (mul_pos hK hχ)).mp ((le_max_right _ _).trans_lt ha)
        nlinarith
      have hf := sharp_lower_family hm hK hβ hc hL hU hb htail ha0 ha1
      have hlarge := (tendsto_order.mp hf.2).1 B hBa
      filter_upwards [hf.1, hlarge, eventually_gt_atTop (1 : ℝ)] with t ht hdist ht1
      let := ht.1
      have hM := distance_le_modulus ht.2.1 ht.2.2
      have hi := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hM
        (zero_lt_one.trans ht1).le) (Real.log_pos ht1).le
      exact hdist.trans_le hi
    · intro B hB
      obtain ⟨r, s, hr, hs, hrs, hθ, hsum⟩ := good_cutoffs hK hβ hc hB
      exact upper_from_cutoffs hμ hm hβ hc hL hU hb htail hr hs hrs hθ hsum
  have hinv : Tendsto (fun ε : ℝ => 1/ε) (𝓝[>] 0) atTop := by
    simpa only [one_div] using tendsto_inv_nhdsGT_zero
  have hlog := Real.tendsto_log_atTop.comp hinv
  have hi := hLlimit.comp hlog
  apply hi.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have he : Real.exp (-Real.log (1/ε)) = ε := by
    rw [Real.exp_neg, Real.exp_log (one_div_pos.mpr hε)]
    simp
  change modulus μ b c (Real.exp (-Real.log (1/ε))) * Real.log (1/ε) /
    Real.log (Real.log (1/ε)) = _
  rw [he]
  rfl

end ExponentialCouplingSharpLimit
