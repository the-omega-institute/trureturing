/- GID: D5/S3/Geometry/ProbabilityTransport/ExponentialCouplingModulus
   generality: G
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/ExponentialCouplingModulus
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Fixed-marginal bounds for weighted exponential observations. -/
import D5.S3.Geometry.ProbabilityTransport.CostCoupling
import D5.S3.Analytic.Probability.CompactQuantile
import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Constructions.UnitInterval

/-! Bounded distance and weighted exponential contrast on the original real coupling space. -/

noncomputable section
open MeasureTheory Set Filter Topology

namespace ExponentialCouplingModulus

def clippedDistance (p : ℝ × ℝ) : ℝ := min 1 |p.1 - p.2|

def observationKernel (b : ℝ → ℝ) (c : ℝ) (p : ℝ × ℝ) : ℝ :=
  b p.1 * b p.2 * (Real.exp (-c * p.1) - Real.exp (-c * p.2)) ^ 2 / 2

def observationCost (b : ℝ → ℝ) (c : ℝ) (π : Measure (ℝ × ℝ)) : ℝ :=
  ∫ p, observationKernel b c p ∂π

def transportDistance (π : Measure (ℝ × ℝ)) : ℝ :=
  ∫ p, clippedDistance p ∂π

def modulus (μ : Measure ℝ) (b : ℝ → ℝ) (c ε : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ π : Measure (ℝ × ℝ), IsProbabilityMeasure π ∧
    CostTransport.IsCoupling π μ μ ∧ observationCost b c π ≤ ε ∧
    v = transportDistance π}

private lemma distance_nonneg (p : ℝ × ℝ) : 0 ≤ clippedDistance p :=
  le_min (by norm_num) (abs_nonneg _)

private lemma distance_le_one (p : ℝ × ℝ) : clippedDistance p ≤ 1 := min_le_left _ _

private lemma distance_measurable : Measurable clippedDistance := by
  unfold clippedDistance
  fun_prop

private lemma kernel_measurable {b : ℝ → ℝ} (hb : Measurable b) (c : ℝ) :
    Measurable (observationKernel b c) := by
  unfold observationKernel
  fun_prop

private lemma coupling_support {μ : Measure ℝ} {π : Measure (ℝ × ℝ)}
    (hπ : CostTransport.IsCoupling π μ μ) (hμ : μ (Iio 0) = 0) :
    ∀ᵐ p ∂π, 0 ≤ p.1 ∧ 0 ≤ p.2 := by
  have h : ∀ᵐ x ∂μ, 0 ≤ x := by
    rw [ae_iff]
    have heq : {a : ℝ | ¬0 ≤ a} = Iio 0 := by ext a; simp
    rw [heq]
    exact hμ
  have hf : ∀ᵐ p ∂π, 0 ≤ p.1 :=
    ae_of_ae_map measurable_fst.aemeasurable (hπ.1.symm ▸ h)
  have hs : ∀ᵐ p ∂π, 0 ≤ p.2 :=
    ae_of_ae_map measurable_snd.aemeasurable (hπ.2.symm ▸ h)
  exact hf.and hs

private lemma kernel_bounds {b : ℝ → ℝ} {β c L U : ℝ}
    (hβ : 0 ≤ β) (hc : 0 ≤ c) (hL : 0 < L) (hU : 0 < U)
    (hb : ∀ x, 0 ≤ x → L * Real.exp (-β * x) ≤ b x ∧
      b x ≤ U * Real.exp (-β * x))
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ observationKernel b c (x, y) ∧ observationKernel b c (x, y) ≤ U ^ 2 / 2 := by
  have bx := hb x hx
  have by' := hb y hy
  have bx0 : 0 ≤ b x := (mul_pos hL (Real.exp_pos _)).le.trans bx.1
  have by0 : 0 ≤ b y := (mul_pos hL (Real.exp_pos _)).le.trans by'.1
  have bX : b x ≤ U := bx.2.trans (by
    simpa using mul_le_mul_of_nonneg_left
      (Real.exp_le_one_iff.mpr (by nlinarith : -β * x ≤ 0)) hU.le)
  have bY : b y ≤ U := by'.2.trans (by
    simpa using mul_le_mul_of_nonneg_left
      (Real.exp_le_one_iff.mpr (by nlinarith : -β * y ≤ 0)) hU.le)
  have eX : Real.exp (-c * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have eY : Real.exp (-c * y) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have eqs : (Real.exp (-c * x) - Real.exp (-c * y)) ^ 2 ≤ 1 := by
    have h : |Real.exp (-c * x) - Real.exp (-c * y)| ≤ 1 :=
      abs_le.mpr ⟨by linarith [Real.exp_pos (-c * x)],
        by linarith [Real.exp_pos (-c * y)]⟩
    nlinarith [sq_abs (Real.exp (-c * x) - Real.exp (-c * y)), abs_nonneg
      (Real.exp (-c * x) - Real.exp (-c * y))]
  have bb : b x * b y ≤ U ^ 2 := by
    simpa only [pow_two] using mul_le_mul bX bY by0 hU.le
  dsimp [observationKernel]
  constructor
  · positivity
  · nlinarith [mul_nonneg (mul_nonneg bx0 by0) (sub_nonneg.mpr eqs)]

private lemma distance_integrable (π : Measure (ℝ × ℝ)) [IsFiniteMeasure π] :
    Integrable clippedDistance π := by
  refine (integrable_const (1 : ℝ)).mono' distance_measurable.aestronglyMeasurable ?_
  exact ae_of_all _ fun p => by
    rw [Real.norm_of_nonneg (distance_nonneg p)]
    exact distance_le_one p

private lemma kernel_integrable {μ : Measure ℝ} {π : Measure (ℝ × ℝ)}
    [IsFiniteMeasure π] {b : ℝ → ℝ} {β c L U : ℝ}
    (hπ : CostTransport.IsCoupling π μ μ) (hμ : μ (Iio 0) = 0)
    (hm : Measurable b) (hβ : 0 ≤ β) (hc : 0 ≤ c) (hL : 0 < L) (hU : 0 < U)
    (hb : ∀ x, 0 ≤ x → L * Real.exp (-β * x) ≤ b x ∧
      b x ≤ U * Real.exp (-β * x)) : Integrable (observationKernel b c) π := by
  refine (integrable_const (U ^ 2 / 2)).mono' (kernel_measurable hm c).aestronglyMeasurable ?_
  filter_upwards [coupling_support hπ hμ] with p hp
  have h := kernel_bounds hβ hc hL hU hb hp.1 hp.2
  rw [Real.norm_of_nonneg h.1]
  exact h.2

private lemma exp_gap_lower {c h : ℝ} (hc : 0 ≤ c) (hh : 0 ≤ h) :
    c * Real.exp (-c) * min 1 h ≤ 1 - Real.exp (-c * h) := by
  let d := min 1 h
  have hd0 : 0 ≤ d := le_min (by norm_num) hh
  have hd1 : d ≤ 1 := min_le_left _ _
  have hdh : d ≤ h := min_le_right _ _
  have hcd : Real.exp (-c) ≤ Real.exp (-c * d) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have he := Real.add_one_le_exp (c * d)
  have hp := mul_le_mul_of_nonneg_left he (Real.exp_pos (-c * d)).le
  have hid : Real.exp (-c * d) * Real.exp (c * d) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  rw [hid] at hp
  have hlow : c * Real.exp (-c) * d ≤ 1 - Real.exp (-c * d) := by
    nlinarith [mul_nonneg (mul_nonneg hc hd0) (sub_nonneg.mpr hcd)]
  have hmono : Real.exp (-c * h) ≤ Real.exp (-c * d) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  exact hlow.trans (by linarith)

private lemma kernel_coercive_ordered {b : ℝ → ℝ} {β c L : ℝ}
    (hc : 0 ≤ c) (hL : 0 < L)
    (hb : ∀ x, 0 ≤ x → L * Real.exp (-β * x) ≤ b x)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    (L ^ 2 * (c * Real.exp (-c)) ^ 2 / 2) *
      Real.exp (-((β + 2 * c) * x + β * y)) * clippedDistance (x, y) ^ 2 ≤
      observationKernel b c (x, y) := by
  have hy := hx.trans hxy
  have hd : clippedDistance (x, y) = min 1 (y - x) := by
    simp [clippedDistance, abs_of_nonpos (sub_nonpos.mpr hxy)]
  have hg := exp_gap_lower hc (sub_nonneg.mpr hxy)
  have hgap0 : 0 ≤ 1 - Real.exp (-c * (y - x)) := by
    have he : Real.exp (-c * (y - x)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    linarith
  have hq0 : 0 ≤ c * Real.exp (-c) * min 1 (y - x) := by positivity
  have hsq : (c * Real.exp (-c) * min 1 (y - x)) ^ 2 ≤
      (1 - Real.exp (-c * (y - x))) ^ 2 := by nlinarith
  have hfactor : Real.exp (-c * x) - Real.exp (-c * y) =
      Real.exp (-c * x) * (1 - Real.exp (-c * (y - x))) := by
    rw [mul_sub, mul_one, ← Real.exp_add]
    congr 2
    ring
  have he : Real.exp (-((β + 2 * c) * x + β * y)) =
      Real.exp (-β * x) * Real.exp (-β * y) * Real.exp (-c * x) ^ 2 := by
    simp only [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hlx := hb x hx
  have hly := hb y hy
  have bx0 : 0 ≤ b x := (mul_pos hL (Real.exp_pos _)).le.trans hlx
  have by0 : 0 ≤ b y := (mul_pos hL (Real.exp_pos _)).le.trans hly
  have hprod : (L * Real.exp (-β * x)) * (L * Real.exp (-β * y)) ≤ b x * b y :=
    mul_le_mul hlx hly (by positivity) bx0
  have hi := mul_le_mul hprod hsq (sq_nonneg _) (mul_nonneg bx0 by0)
  have hi' := mul_le_mul_of_nonneg_left hi (sq_nonneg (Real.exp (-c * x)))
  dsimp [observationKernel]
  rw [hfactor, hd, he]
  nlinarith [hi']

private lemma kernel_coercive {b : ℝ → ℝ} {β c L : ℝ}
    (hc : 0 ≤ c) (hL : 0 < L)
    (hb : ∀ x, 0 ≤ x → L * Real.exp (-β * x) ≤ b x)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (L ^ 2 * (c * Real.exp (-c)) ^ 2 / 2) *
      Real.exp (-((β + 2 * c) * min x y + β * max x y)) *
      clippedDistance (x, y) ^ 2 ≤ observationKernel b c (x, y) := by
  rcases le_total x y with h | h
  · simpa only [min_eq_left h, max_eq_right h] using
      kernel_coercive_ordered hc hL hb hx h
  · have hk := kernel_coercive_ordered hc hL hb hy h
    have hs : clippedDistance (y, x) = clippedDistance (x, y) := by
      simp only [clippedDistance, abs_sub_comm]
    have hj : observationKernel b c (y, x) = observationKernel b c (x, y) := by
      dsimp [observationKernel]
      ring
    simpa only [min_eq_right h, max_eq_left h, hs, hj] using hk

private def tailFlags (r : ℝ) (p : ℝ × ℝ) : ℝ :=
  ((Ioi r).indicator (fun _ : ℝ => (1 : ℝ)) p.1 +
    (Ioi r).indicator (fun _ : ℝ => (1 : ℝ)) p.2) / 2

private lemma flags_nonneg (r : ℝ) (p : ℝ × ℝ) : 0 ≤ tailFlags r p := by
  classical
  by_cases hx : r < p.1 <;> by_cases hy : r < p.2 <;>
    simp [tailFlags, hx, hy]

private lemma flags_bad {r s x y : ℝ} (hrs : r ≤ s)
    (h : r < min x y ∨ s < max x y) :
    1 ≤ tailFlags r (x, y) + tailFlags s (x, y) := by
  classical
  simp only [tailFlags, indicator_apply, mem_Ioi]
  rcases h with h | h
  · have hx := (lt_min_iff.mp h).1
    have hy := (lt_min_iff.mp h).2
    rw [ite_eq_left hx, ite_eq_left hy]
    split_ifs <;> norm_num
  · rcases lt_max_iff.mp h with hx | hy
    · have hxr : r < x := hrs.trans_lt hx
      rw [ite_eq_left hx, ite_eq_left hxr]
      split_ifs <;> norm_num
    · have hyr : r < y := hrs.trans_lt hy
      rw [ite_eq_left hy, ite_eq_left hyr]
      split_ifs <;> norm_num

private lemma cutoff_pointwise {b : ℝ → ℝ} {β c L r s t : ℝ}
    (hβ : 0 ≤ β) (hc : 0 < c) (hL : 0 < L)
    (hb : ∀ x, 0 ≤ x → L * Real.exp (-β * x) ≤ b x)
    (hrs : r ≤ s) (ht : 0 < t)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    clippedDistance (x, y) ≤ tailFlags r (x, y) + tailFlags s (x, y) + t +
      Real.exp ((β + 2 * c) * r + β * s) /
        (4 * (L ^ 2 * (c * Real.exp (-c)) ^ 2 / 2) * t) *
        observationKernel b c (x, y) := by
  let a := L ^ 2 * (c * Real.exp (-c)) ^ 2 / 2
  let H := (β + 2 * c) * r + β * s
  have ha : 0 < a := by dsimp [a]; positivity
  have hj : 0 ≤ observationKernel b c (x, y) := by
    have bx0 : 0 ≤ b x := (mul_pos hL (Real.exp_pos _)).le.trans (hb x hx)
    have by0 : 0 ≤ b y := (mul_pos hL (Real.exp_pos _)).le.trans (hb y hy)
    dsimp [observationKernel]
    positivity
  by_cases hg : min x y ≤ r ∧ max x y ≤ s
  · have hH : (β + 2 * c) * min x y + β * max x y ≤ H := by
      dsimp [H]
      exact add_le_add (mul_le_mul_of_nonneg_left hg.1 (by linarith))
        (mul_le_mul_of_nonneg_left hg.2 hβ)
    have hco := kernel_coercive hc.le hL hb hx hy
    have he : Real.exp (-H) ≤
        Real.exp (-((β + 2 * c) * min x y + β * max x y)) :=
      Real.exp_le_exp.mpr (neg_le_neg hH)
    have hsmall : a * Real.exp (-H) * clippedDistance (x, y) ^ 2 ≤
        observationKernel b c (x, y) := by
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he ha.le)
        (sq_nonneg _)).trans hco
    have heq : Real.exp H * Real.exp (-H) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hi := mul_le_mul_of_nonneg_left hsmall (Real.exp_pos H).le
    have hsq : a * clippedDistance (x, y) ^ 2 ≤
        Real.exp H * observationKernel b c (x, y) := by
      calc
        _ = (Real.exp H * Real.exp (-H)) * (a * clippedDistance (x, y) ^ 2) := by
          rw [heq, one_mul]
        _ ≤ _ := by convert hi using 1; ring
    have haux : clippedDistance (x, y) ≤ t + Real.exp H / (4 * a * t) *
        observationKernel b c (x, y) := by
      apply (mul_le_mul_iff_left₀ (by positivity : 0 < 4 * a * t)).mp
      have hsq' := mul_nonneg ha.le (sq_nonneg (clippedDistance (x, y) - 2 * t))
      have hcancel : (Real.exp H / (4 * a * t) * observationKernel b c (x, y)) *
          (4 * a * t) = Real.exp H * observationKernel b c (x, y) := by
        field_simp [ne_of_gt ha, ne_of_gt ht]
      rw [add_mul, hcancel]
      nlinarith
    exact haux.trans (by
      change t + Real.exp H / (4 * a * t) * observationKernel b c (x, y) ≤ _
      linarith [flags_nonneg r (x, y), flags_nonneg s (x, y)])
  · have hbad : r < min x y ∨ s < max x y := by
      simpa only [not_and_or, not_le] using hg
    have hf := flags_bad hrs hbad
    have hz : 0 ≤ Real.exp H / (4 * a * t) * observationKernel b c (x, y) := by
      positivity
    linarith [distance_le_one (x, y)]

private lemma flags_measurable (r : ℝ) : Measurable (tailFlags r) := by
  unfold tailFlags
  exact (((measurable_const.indicator measurableSet_Ioi).comp measurable_fst).add
    ((measurable_const.indicator measurableSet_Ioi).comp measurable_snd)).div_const 2

private lemma flags_integrable (r : ℝ) (π : Measure (ℝ × ℝ)) [IsFiniteMeasure π] :
    Integrable (tailFlags r) π := by
  classical
  refine (integrable_const (1 : ℝ)).mono' (flags_measurable r).aestronglyMeasurable ?_
  refine ae_of_all _ fun p => ?_
  rw [Real.norm_of_nonneg (flags_nonneg r p)]
  by_cases hx : r < p.1 <;> by_cases hy : r < p.2 <;>
    norm_num [tailFlags, hx, hy]

private lemma integral_flags {μ : Measure ℝ} {π : Measure (ℝ × ℝ)}
    [IsFiniteMeasure π] (hπ : CostTransport.IsCoupling π μ μ) (r : ℝ) :
    ∫ p, tailFlags r p ∂π = μ.real (Ioi r) := by
  have hfst : Integrable (fun p : ℝ × ℝ => (Ioi r).indicator (fun _ => (1 : ℝ)) p.1) π := by
    refine (integrable_const (1 : ℝ)).mono'
      ((measurable_const.indicator measurableSet_Ioi).comp measurable_fst).aestronglyMeasurable ?_
    exact ae_of_all _ fun p => by by_cases h : r < p.1 <;> simp [h]
  have hsnd : Integrable (fun p : ℝ × ℝ => (Ioi r).indicator (fun _ => (1 : ℝ)) p.2) π := by
    refine (integrable_const (1 : ℝ)).mono'
      ((measurable_const.indicator measurableSet_Ioi).comp measurable_snd).aestronglyMeasurable ?_
    exact ae_of_all _ fun p => by by_cases h : r < p.2 <;> simp [h]
  have hf := integral_map (μ := π)
    (f := (Ioi r).indicator (fun _ : ℝ => (1 : ℝ))) measurable_fst.aemeasurable
    (measurable_const.indicator (s := Ioi r) measurableSet_Ioi).aestronglyMeasurable
  have hs := integral_map (μ := π)
    (f := (Ioi r).indicator (fun _ : ℝ => (1 : ℝ))) measurable_snd.aemeasurable
    (measurable_const.indicator (s := Ioi r) measurableSet_Ioi).aestronglyMeasurable
  rw [hπ.1, integral_indicator measurableSet_Ioi] at hf
  rw [hπ.2, integral_indicator measurableSet_Ioi] at hs
  simp only [setIntegral_const, smul_eq_mul, mul_one] at hf hs
  simp only [tailFlags, integral_div, integral_add hfst hsnd, ← hf, ← hs]
  ring

/-- The same bound applies to every original-marginal coupling, without symmetry or moments.
The positive free parameter `t` can be chosen after the two cutoffs. -/
theorem asymmetric_cutoff_bound {μ : Measure ℝ} {π : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure π] {b : ℝ → ℝ} {β c L U r s t : ℝ}
    (hπ : CostTransport.IsCoupling π μ μ) (hμ : μ (Iio 0) = 0)
    (hm : Measurable b) (hβ : 0 ≤ β) (hc : 0 < c) (hL : 0 < L) (hU : 0 < U)
    (hb : ∀ x, 0 ≤ x → L * Real.exp (-β * x) ≤ b x ∧
      b x ≤ U * Real.exp (-β * x)) (hrs : r ≤ s) (ht : 0 < t) :
    transportDistance π ≤ μ.real (Ioi r) + μ.real (Ioi s) + t +
      Real.exp ((β + 2 * c) * r + β * s) /
        (4 * (L ^ 2 * (c * Real.exp (-c)) ^ 2 / 2) * t) * observationCost b c π := by
  have hk := kernel_integrable hπ hμ hm hβ hc.le hL hU hb
  let C := Real.exp ((β + 2 * c) * r + β * s) /
    (4 * (L ^ 2 * (c * Real.exp (-c)) ^ 2 / 2) * t)
  have hi := integral_mono_ae (distance_integrable π)
    ((((flags_integrable r π).add (flags_integrable s π)).add
      (integrable_const t)).add (hk.const_mul C)) (by
        filter_upwards [coupling_support hπ hμ] with p hp
        exact cutoff_pointwise hβ hc hL (fun x hx => (hb x hx).1) hrs ht hp.1 hp.2)
  change transportDistance π ≤ ∫ p, tailFlags r p + tailFlags s p + t +
    C * observationKernel b c p ∂π at hi
  have hsum : Integrable (fun p => tailFlags r p + tailFlags s p) π :=
    (flags_integrable r π).add (flags_integrable s π)
  have hsumt : Integrable (fun p => tailFlags r p + tailFlags s p + t) π :=
    hsum.add (integrable_const t)
  rw [integral_add hsumt (hk.const_mul C),
    integral_add hsum (integrable_const t),
    integral_add (flags_integrable r π) (flags_integrable s π), integral_flags hπ,
    integral_flags hπ, integral_const_mul] at hi
  simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul,
    observationCost] using hi

private lemma tail_cond_real {μ : Measure ℝ} {R z : ℝ} (hz : R ≤ z) :
    (ProbabilityTheory.cond μ (Ioi R)).real (Ioi z) =
      μ.real (Ioi z) / μ.real (Ioi R) := by
  have heq : Ioi R ∩ Ioi z = Ioi z := inter_eq_right.mpr (Ioi_subset_Ioi hz)
  simp only [Measure.real, ProbabilityTheory.cond_apply measurableSet_Ioi, heq,
    ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_mul_inv, mul_comm]

private lemma tail_cond_cdf {μ : Measure ℝ} [IsFiniteMeasure μ] {R z : ℝ}
    (hR : μ (Ioi R) ≠ 0) (hz : R ≤ z) :
    (ProbabilityTheory.cond μ (Ioi R)).real (Iic z) =
      1 - μ.real (Ioi z) / μ.real (Ioi R) := by
  let := ProbabilityTheory.cond_isProbabilityMeasure hR
  have h := measureReal_add_measureReal_compl
    (μ := ProbabilityTheory.cond μ (Ioi R)) (s := Ioi z) measurableSet_Ioi
  rw [compl_Ioi, probReal_univ, tail_cond_real hz] at h
  linarith

private lemma tail_quantile_gt_cutoff {μ : Measure ℝ} [IsFiniteMeasure μ] {R u : ℝ}
    (hR : μ (Ioi R) ≠ 0) (hu : u ∈ Ioo (0 : ℝ) 1) :
    R < Measure.quantile (ProbabilityTheory.cond μ (Ioi R)) u := by
  let := ProbabilityTheory.cond_isProbabilityMeasure hR
  have hpos : 0 < μ.real (Ioi R) := ENNReal.toReal_pos hR (measure_ne_top _ _)
  have hcdf := tail_cond_cdf hR (le_refl R)
  rw [div_self hpos.ne', sub_self] at hcdf
  have hiff := Measure.quantile_le_iff (μ := ProbabilityTheory.cond μ (Ioi R)) hu
    (x := R)
  rw [← not_le, hiff]
  change ¬u ≤ (ProbabilityTheory.cond μ (Ioi R)).real (Iic R)
  rw [hcdf, not_le]
  exact hu.1

private lemma tail_quantile_lower_of_comparison {μ : Measure ℝ} [IsFiniteMeasure μ]
    {R a ρ : ℝ} (hR : μ (Ioi R) ≠ 0) (hR0 : 0 < R) (ha : 0 < a) (haρ : a < ρ)
    (hcomp : ∀ z, R ≤ z → ρ * R / z ≤ μ.real (Ioi z) / μ.real (Ioi R))
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    a * R / (1 - u) ≤ Measure.quantile (ProbabilityTheory.cond μ (Ioi R)) u := by
  let := ProbabilityTheory.cond_isProbabilityMeasure hR
  let z := a * R / (1 - u)
  have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
  have hzu : 0 < z := div_pos (mul_pos ha hR0) hu1
  by_cases hz : z ≤ R
  · exact hz.trans (tail_quantile_gt_cutoff hR hu).le
  · have hRz : R ≤ z := (lt_of_not_ge hz).le
    have hcdf := tail_cond_cdf hR hRz
    have hco := hcomp z hRz
    have hstrict : 1 - u < ρ * R / z := by
      apply (lt_div_iff₀ hzu).mpr
      have hcancel : (1 - u) * z = a * R := by
        dsimp [z]
        field_simp [ne_of_gt hu1]
      rw [hcancel]
      exact mul_lt_mul_of_pos_right haρ hR0
    have hiff := Measure.quantile_le_iff (μ := ProbabilityTheory.cond μ (Ioi R)) hu
      (x := z)
    have hq : z < Measure.quantile (ProbabilityTheory.cond μ (Ioi R)) u := by
      rw [← not_le, hiff]
      change ¬ u ≤ (ProbabilityTheory.cond μ (Ioi R)).real (Iic z)
      rw [hcdf]
      linarith
    exact hq.le

/-- Uniform inversion of the strict tail, including jumps of the original law. -/
theorem tail_quantile_uniform_lower {μ : Measure ℝ} [IsFiniteMeasure μ] {K η : ℝ}
    (hK : 0 < K)
    (htail : Tendsto (fun R : ℝ => μ.real (Ioi R) / (Real.log R / R))
      atTop (𝓝 K)) (hη0 : 0 < η) (hη1 : η < 1) :
    ∀ᶠ R : ℝ in atTop, ∀ u ∈ Ioo (0 : ℝ) 1,
      (1 - η) * R / (1 - u) ≤ Measure.quantile (ProbabilityTheory.cond μ (Ioi R)) u := by
  let l := 1 - η / 4
  let h := 1 + η / 4
  let ρ := l / h
  have hl : 0 < l := by dsimp [l]; linarith
  have hh : 0 < h := by dsimp [h]; linarith
  have hρ : 1 - η < ρ := by
    apply (lt_div_iff₀ hh).mpr
    dsimp [h, l]
    nlinarith [sq_nonneg η]
  have hlo : K * l < K := by dsimp [l]; nlinarith [mul_pos hK hη0]
  have hhi : K < K * h := by dsimp [h]; nlinarith [mul_pos hK hη0]
  have henv : ∀ᶠ z : ℝ in atTop, 1 < z ∧
      K * l < μ.real (Ioi z) / (Real.log z / z) ∧
      μ.real (Ioi z) / (Real.log z / z) < K * h :=
    (eventually_gt_atTop 1).and
      (((tendsto_order.mp htail).1 _ hlo).and ((tendsto_order.mp htail).2 _ hhi))
  obtain ⟨N, hN⟩ := eventually_atTop.mp henv
  refine eventually_atTop.mpr ⟨N, fun R hRN => ?_⟩
  have hR := hN R hRN
  have hR0 : 0 < R := lt_trans zero_lt_one hR.1
  have hlogR : 0 < Real.log R := Real.log_pos hR.1
  have hbase : 0 < Real.log R / R := div_pos hlogR hR0
  have hlow := (lt_div_iff₀ hbase).mp hR.2.1
  have hupper := (div_lt_iff₀ hbase).mp hR.2.2
  have hTR : 0 < μ.real (Ioi R) := (mul_pos (mul_pos hK hl) hbase).trans hlow
  have hRmass : μ (Ioi R) ≠ 0 := by
    intro hzero
    simp only [Measure.real, hzero, ENNReal.toReal_zero, lt_self_iff_false] at hTR
  intro u hu
  apply tail_quantile_lower_of_comparison hRmass hR0 (sub_pos.mpr hη1) hρ ?_ hu
  intro z hz
  have hzN := hN z (hRN.trans hz)
  have hz0 : 0 < z := hR0.trans_le hz
  have hzbase : 0 < Real.log z / z := div_pos (Real.log_pos hzN.1) hz0
  have hzlow := (lt_div_iff₀ hzbase).mp hzN.2.1
  apply (le_div_iff₀ hTR).mpr
  calc
    ρ * R / z * μ.real (Ioi R) ≤ ρ * R / z * (K * h * (Real.log R / R)) := by
      apply mul_le_mul_of_nonneg_left hupper.le
      dsimp [ρ]
      positivity
    _ = K * l * Real.log R / z := by
      dsimp [ρ]
      field_simp [ne_of_gt hR0, ne_of_gt hz0, ne_of_gt hh]
    _ ≤ K * l * Real.log z / z := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.log_le_log hR0 hz) (mul_pos hK hl).le) hz0.le
    _ ≤ μ.real (Ioi z) := by simpa only [mul_div_assoc] using hzlow.le

private def rankMeasure : Measure ℝ := volume.restrict (Ioo 0 1)

private instance rank_probability : IsProbabilityMeasure rankMeasure :=
  ⟨by simp [rankMeasure]⟩

private lemma rank_reflection :
    MeasurePreserving (fun u : ℝ => 1 - u) rankMeasure rankMeasure := by
  have h := (volume.measurePreserving_sub_left (1 : ℝ)).restrict_preimage
    (s := Ioo (0 : ℝ) 1) measurableSet_Ioo
  have heq : (fun u : ℝ => 1 - u) ⁻¹' Ioo (0 : ℝ) 1 = Ioo 0 1 := by
    ext u
    simp only [mem_preimage, mem_Ioo]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  rw [heq] at h
  exact h

private def reflectedRanks (ν : Measure ℝ) (u : ℝ) : ℝ × ℝ :=
  (Measure.quantile ν u, Measure.quantile ν (1 - u))

private lemma ranks_measurable (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    AEMeasurable (reflectedRanks ν) rankMeasure := by
  have hq : AEMeasurable (Measure.quantile ν) rankMeasure :=
    Measure.aemeasurable_quantile_restrict_Ioo
  have hqs : AEMeasurable (Measure.quantile ν) (Measure.map (fun u : ℝ => 1-u) rankMeasure) :=
    rank_reflection.map_eq.symm ▸ hq
  exact hq.prodMk (hqs.comp_aemeasurable (by fun_prop))

private lemma ranks_coupling (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    CostTransport.IsCoupling (Measure.map (reflectedRanks ν) rankMeasure) ν ν := by
  have hq : AEMeasurable (Measure.quantile ν) rankMeasure :=
    Measure.aemeasurable_quantile_restrict_Ioo
  constructor
  · rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
      (ranks_measurable ν)]
    exact Measure.map_quantile_volume_Ioo
  · rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable
      (ranks_measurable ν)]
    change Measure.map (fun u => Measure.quantile ν (1 - u)) rankMeasure = ν
    have hqs : AEMeasurable (Measure.quantile ν)
        (Measure.map (fun u : ℝ => 1-u) rankMeasure) := rank_reflection.map_eq.symm ▸ hq
    change Measure.map (Measure.quantile ν ∘ (fun u : ℝ => 1 - u)) rankMeasure = ν
    rw [← AEMeasurable.map_map_of_aemeasurable hqs (by fun_prop), rank_reflection.map_eq]
    exact Measure.map_quantile_volume_Ioo

def reflectedTailCoupling (μ : Measure ℝ) (R : ℝ) : Measure (ℝ × ℝ) :=
  Measure.map (fun x : ℝ => (x, x)) (μ.restrict (Iic R)) +
    μ (Ioi R) • Measure.map (reflectedRanks (ProbabilityTheory.cond μ (Ioi R))) rankMeasure

private lemma reflection_coupling {μ : Measure ℝ} [IsFiniteMeasure μ] {R : ℝ}
    (hR : μ (Ioi R) ≠ 0) : CostTransport.IsCoupling (reflectedTailCoupling μ R) μ μ := by
  let ν := ProbabilityTheory.cond μ (Ioi R)
  let := ProbabilityTheory.cond_isProbabilityMeasure hR
  have htail : μ (Ioi R) • ν = μ.restrict (Ioi R) := by
    dsimp [ν, ProbabilityTheory.cond]
    rw [smul_smul, ENNReal.mul_inv_cancel hR (measure_ne_top _ _), one_smul]
  have hpart : μ.restrict (Iic R) + μ.restrict (Ioi R) = μ := by
    convert Measure.restrict_add_restrict_compl (μ := μ) (s := Iic R) measurableSet_Iic using 1
    simp only [compl_Iic]
  have hranks := ranks_coupling ν
  constructor
  · rw [reflectedTailCoupling, Measure.map_add _ _ measurable_fst,
      Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_map (by fun_prop) (by fun_prop)]
    change Measure.map id (μ.restrict (Iic R)) +
      μ (Ioi R) • Measure.map Prod.fst (Measure.map (reflectedRanks ν) rankMeasure) = μ
    rw [Measure.map_id, hranks.1, htail, hpart]
  · rw [reflectedTailCoupling, Measure.map_add _ _ measurable_snd,
      Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_map (by fun_prop) (by fun_prop)]
    change Measure.map id (μ.restrict (Iic R)) +
      μ (Ioi R) • Measure.map Prod.snd (Measure.map (reflectedRanks ν) rankMeasure) = μ
    rw [Measure.map_id, hranks.2, htail, hpart]

private lemma reflection_probability {μ : Measure ℝ} [IsProbabilityMeasure μ] {R : ℝ}
    (hR : μ (Ioi R) ≠ 0) : IsProbabilityMeasure (reflectedTailCoupling μ R) := by
  have h := (reflection_coupling hR).1
  have : IsProbabilityMeasure (Measure.map Prod.fst (reflectedTailCoupling μ R)) :=
    h.symm ▸ inferInstance
  exact Measure.isProbabilityMeasure_of_map measurable_fst.aemeasurable

private lemma kernel_upper_ordered {b : ℝ → ℝ} {β c L U : ℝ}
    (hc : 0 ≤ c) (hL : 0 < L)
    (hb : ∀ x, 0 ≤ x → L * Real.exp (-β * x) ≤ b x ∧
      b x ≤ U * Real.exp (-β * x))
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    observationKernel b c (x, y) ≤ U ^ 2 / 2 *
      Real.exp (-((β + 2 * c) * x + β * y)) := by
  have hy := hx.trans hxy
  have bx := hb x hx
  have by' := hb y hy
  have bx0 : 0 ≤ b x := (mul_pos hL (Real.exp_pos _)).le.trans bx.1
  have by0 : 0 ≤ b y := (mul_pos hL (Real.exp_pos _)).le.trans by'.1
  have hU0 : 0 ≤ U := by
    have hp := (mul_pos hL (Real.exp_pos (-β * x))).trans_le (bx.1.trans bx.2)
    exact (pos_of_mul_pos_left hp (Real.exp_pos _).le).le
  have hprod : b x * b y ≤ (U * Real.exp (-β * x)) * (U * Real.exp (-β * y)) :=
    mul_le_mul bx.2 by'.2 by0 (by positivity)
  have he : Real.exp (-c * (y - x)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hs : (1 - Real.exp (-c * (y - x))) ^ 2 ≤ 1 := by
    nlinarith [Real.exp_pos (-c * (y - x))]
  have hf : Real.exp (-c * x) - Real.exp (-c * y) =
      Real.exp (-c * x) * (1 - Real.exp (-c * (y - x))) := by
    rw [mul_sub, mul_one, ← Real.exp_add]
    congr 2
    ring
  have hH : Real.exp (-((β + 2 * c) * x + β * y)) =
      Real.exp (-β * x) * Real.exp (-β * y) * Real.exp (-c * x) ^ 2 := by
    simp only [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hi := mul_le_mul_of_nonneg_left hs (sq_nonneg (Real.exp (-c * x)))
  have hi' := mul_le_mul hprod hi (by positivity)
    (mul_nonneg (mul_nonneg hU0 (Real.exp_pos _).le)
      (mul_nonneg hU0 (Real.exp_pos _).le))
  dsimp [observationKernel]
  rw [hf, hH]
  nlinarith [hi']

private lemma kernel_upper {b : ℝ → ℝ} {β c L U : ℝ}
    (hc : 0 ≤ c) (hL : 0 < L)
    (hb : ∀ x, 0 ≤ x → L * Real.exp (-β * x) ≤ b x ∧
      b x ≤ U * Real.exp (-β * x))
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    observationKernel b c (x, y) ≤ U ^ 2 / 2 *
      Real.exp (-((β + 2 * c) * min x y + β * max x y)) := by
  rcases le_total x y with h | h
  · simpa only [min_eq_left h, max_eq_right h] using kernel_upper_ordered hc hL hb hx h
  · have hk := kernel_upper_ordered hc hL hb hy h
    have hj : observationKernel b c (y, x) = observationKernel b c (x, y) := by
      dsimp [observationKernel]
      ring
    simpa only [min_eq_right h, max_eq_left h, hj] using hk

private lemma harmonic_exponent {A B u : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    (Real.sqrt A + Real.sqrt B) ^ 2 ≤ A / (1 - u) + B / u := by
  have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
  have hs := sq_nonneg (Real.sqrt A * u - Real.sqrt B * (1 - u))
  rw [show A / (1-u) + B / u = (A * u + B * (1-u)) / ((1-u)*u) by
    field_simp [ne_of_gt hu1, ne_of_gt hu.1]]
  apply (le_div_iff₀ (mul_pos hu1 hu.1)).mpr
  nlinarith [Real.sq_sqrt hA, Real.sq_sqrt hB]

private lemma rank_kernel_bound {μ : Measure ℝ} [IsFiniteMeasure μ]
    {b : ℝ → ℝ} {β c L U R a : ℝ} (hR : μ (Ioi R) ≠ 0) (hR0 : 0 < R)
    (hβ : 0 ≤ β) (hc : 0 < c) (hL : 0 < L) (ha : 0 ≤ a)
    (hb : ∀ x, 0 ≤ x → L * Real.exp (-β * x) ≤ b x ∧
      b x ≤ U * Real.exp (-β * x))
    (hq : ∀ u ∈ Ioo (0 : ℝ) 1,
      a * R / (1 - u) ≤ Measure.quantile (ProbabilityTheory.cond μ (Ioi R)) u)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    observationKernel b c (reflectedRanks (ProbabilityTheory.cond μ (Ioi R)) u) ≤
      U ^ 2 / 2 * Real.exp (-a *
        (Real.sqrt β + Real.sqrt (β + 2 * c)) ^ 2 * R) := by
  let ν := ProbabilityTheory.cond μ (Ioi R)
  let := ProbabilityTheory.cond_isProbabilityMeasure hR
  have hv : 1 - u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hx : 0 ≤ Measure.quantile ν u :=
    hR0.le.trans (tail_quantile_gt_cutoff hR hu).le
  have hy : 0 ≤ Measure.quantile ν (1-u) :=
    hR0.le.trans (tail_quantile_gt_cutoff hR hv).le
  have hA : 0 ≤ β + 2*c := by linarith
  have hlow (v : ℝ) (hv : v ∈ Ioo (0 : ℝ) 1) :
      a * R * (Real.sqrt β + Real.sqrt (β + 2*c)) ^ 2 ≤
        (β + 2*c) * Measure.quantile ν v + β * Measure.quantile ν (1-v) := by
    have hv' : 1-v ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hv.2], by linarith [hv.1]⟩
    have h1 := hq v hv
    have h2 := hq (1-v) hv'
    rw [show 1 - (1-v) = v by ring] at h2
    have hh := harmonic_exponent hA hβ hv
    have hi := mul_le_mul_of_nonneg_left hh (mul_nonneg ha hR0.le)
    have hi1 := mul_le_mul_of_nonneg_left h1 hA
    have hi2 := mul_le_mul_of_nonneg_left h2 hβ
    calc
      _ = a * R * (Real.sqrt (β + 2*c) + Real.sqrt β) ^ 2 := by ring
      _ ≤ a * R * ((β + 2*c) / (1-v) + β / v) := hi
      _ = (β + 2*c) * (a * R / (1-v)) + β * (a * R / v) := by ring
      _ ≤ _ := add_le_add hi1 hi2
  have hH : a * R * (Real.sqrt β + Real.sqrt (β + 2*c)) ^ 2 ≤
      (β+2*c) * min (Measure.quantile ν u) (Measure.quantile ν (1-u)) +
        β * max (Measure.quantile ν u) (Measure.quantile ν (1-u)) := by
    rcases le_total u (1-u) with h | h
    · have hmono := Measure.monotoneOn_quantile (μ := ν) hu hv h
      simpa only [min_eq_left hmono, max_eq_right hmono] using hlow u hu
    · have hmono := Measure.monotoneOn_quantile (μ := ν) hv hu h
      have hi := hlow (1-u) hv
      rw [show 1-(1-u)=u by ring] at hi
      simpa only [min_eq_right hmono, max_eq_left hmono] using hi
  have hi := kernel_upper hc.le hL hb hx hy
  refine hi.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
  nlinarith

private lemma reflection_integral {μ : Measure ℝ} [IsFiniteMeasure μ] {R : ℝ}
    (hR : μ (Ioi R) ≠ 0) {f : ℝ × ℝ → ℝ} (hf : Measurable f)
    (hdiag : ∀ x, f (x, x) = 0)
    (hi : Integrable (fun u => f (reflectedRanks (ProbabilityTheory.cond μ (Ioi R)) u))
      rankMeasure) :
    ∫ p, f p ∂reflectedTailCoupling μ R = μ.real (Ioi R) *
      ∫ u, f (reflectedRanks (ProbabilityTheory.cond μ (Ioi R)) u) ∂rankMeasure := by
  let ν := ProbabilityTheory.cond μ (Ioi R)
  let := ProbabilityTheory.cond_isProbabilityMeasure hR
  have hγ : Integrable f (Measure.map (reflectedRanks ν) rankMeasure) :=
    (integrable_map_measure hf.aestronglyMeasurable (ranks_measurable ν)).mpr hi
  have hhead : Integrable f (Measure.map (fun x : ℝ => (x, x)) (μ.restrict (Iic R))) := by
    apply (integrable_map_measure hf.aestronglyMeasurable (by fun_prop)).mpr
    change Integrable (fun x : ℝ => f (x, x)) (μ.restrict (Iic R))
    simp only [hdiag]
    exact integrable_zero ℝ ℝ _
  rw [reflectedTailCoupling, integral_add_measure hhead (hγ.smul_measure (measure_ne_top _ _)),
    integral_smul_measure, integral_map (by fun_prop) hf.aestronglyMeasurable,
    integral_map (ranks_measurable ν) hf.aestronglyMeasurable]
  simp only [hdiag, integral_zero, zero_add, smul_eq_mul, Measure.real, ν]

/-- One original-marginal coupling has the sharp exponential cost exponent, also when `β = 0`.
Its distance is evaluated on that same coupling, through the displayed real quantiles. -/
theorem tail_reflection_bound {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {b : ℝ → ℝ} {K β c L U η : ℝ}
    (hm : Measurable b) (hK : 0 < K) (hβ : 0 ≤ β) (hc : 0 < c)
    (hL : 0 < L) (hU : 0 < U)
    (hb : ∀ x, 0 ≤ x → L * Real.exp (-β * x) ≤ b x ∧
      b x ≤ U * Real.exp (-β * x))
    (htail : Tendsto (fun R : ℝ => μ.real (Ioi R) / (Real.log R / R))
      atTop (𝓝 K)) (hη0 : 0 < η) (hη1 : η < 1) :
    ∀ᶠ R : ℝ in atTop,
      IsProbabilityMeasure (reflectedTailCoupling μ R) ∧
      CostTransport.IsCoupling (reflectedTailCoupling μ R) μ μ ∧
      observationCost b c (reflectedTailCoupling μ R) ≤
        U ^ 2 / 2 * μ.real (Ioi R) * Real.exp (-(1 - η) *
          (Real.sqrt β + Real.sqrt (β + 2 * c)) ^ 2 * R) ∧
      transportDistance (reflectedTailCoupling μ R) = μ.real (Ioi R) *
        ∫ u in Ioo (0 : ℝ) 1,
          min 1 |Measure.quantile (ProbabilityTheory.cond μ (Ioi R)) u -
            Measure.quantile (ProbabilityTheory.cond μ (Ioi R)) (1 - u)| := by
  have hq := tail_quantile_uniform_lower hK htail hη0 hη1
  have hp : ∀ᶠ R : ℝ in atTop, 0 < μ.real (Ioi R) := by
    have hn := (tendsto_order.mp htail).1 (K/2) (by linarith)
    filter_upwards [hn, eventually_gt_atTop (1 : ℝ)] with R hR hR1
    have hbase : 0 < Real.log R / R := div_pos (Real.log_pos hR1) (by linarith)
    have h := (lt_div_iff₀ hbase).mp hR
    nlinarith
  filter_upwards [hq, hp, eventually_gt_atTop (0 : ℝ)] with R hq hmass hR0
  have hR : μ (Ioi R) ≠ 0 := by
    intro hzero
    simp only [Measure.real, hzero, ENNReal.toReal_zero, lt_self_iff_false] at hmass
  let ν := ProbabilityTheory.cond μ (Ioi R)
  let := ProbabilityTheory.cond_isProbabilityMeasure hR
  let C := U ^ 2 / 2 * Real.exp (-(1 - η) *
    (Real.sqrt β + Real.sqrt (β + 2*c)) ^ 2 * R)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hkb : ∀ᵐ u ∂rankMeasure,
      0 ≤ observationKernel b c (reflectedRanks ν u) ∧
        observationKernel b c (reflectedRanks ν u) ≤ C := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with u hu
    have hu' : 1-u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    refine ⟨?_, rank_kernel_bound hR hR0 hβ hc hL (sub_pos.mpr hη1).le hb hq hu⟩
    exact (kernel_bounds hβ hc.le hL hU hb
      (hR0.le.trans (tail_quantile_gt_cutoff hR hu).le)
      (hR0.le.trans (tail_quantile_gt_cutoff hR hu').le)).1
  have hki : Integrable (fun u => observationKernel b c (reflectedRanks ν u)) rankMeasure := by
    refine (integrable_const C).mono'
      ((kernel_measurable hm c).aestronglyMeasurable.comp_aemeasurable (ranks_measurable ν)) ?_
    filter_upwards [hkb] with u hu
    rw [Real.norm_of_nonneg hu.1]
    exact hu.2
  have hdi : Integrable (fun u => clippedDistance (reflectedRanks ν u)) rankMeasure := by
    refine (integrable_const (1 : ℝ)).mono'
      (distance_measurable.aestronglyMeasurable.comp_aemeasurable (ranks_measurable ν)) ?_
    exact ae_of_all _ fun u => by
      rw [Real.norm_of_nonneg (distance_nonneg _)]
      exact distance_le_one _
  refine ⟨reflection_probability hR, reflection_coupling hR, ?_, ?_⟩
  · rw [observationCost, reflection_integral hR (kernel_measurable hm c)
      (by intro x; simp [observationKernel]) hki]
    have hi := integral_mono_ae hki (integrable_const C) (hkb.mono fun _ hu => hu.2)
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hi
    have hmul := mul_le_mul_of_nonneg_left hi hmass.le
    convert hmul using 1; dsimp [C]; ring
  · exact reflection_integral hR distance_measurable (by intro x; simp [clippedDistance]) hdi

private lemma tail_scale_ratio {μ : Measure ℝ} {K b : ℝ} (hK : 0 < K) (hb : 0 < b)
    (htail : Tendsto (fun R : ℝ => μ.real (Ioi R) / (Real.log R / R))
      atTop (𝓝 K)) :
    Tendsto (fun R : ℝ => μ.real (Ioi (b * R)) / μ.real (Ioi R))
      atTop (𝓝 (1 / b)) := by
  have hscale : Tendsto (fun R : ℝ => b * R) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hb).mpr tendsto_id
  have hlog0 : Tendsto (fun R : ℝ => Real.log b / Real.log R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hlog : Tendsto (fun R : ℝ => Real.log (b * R) / Real.log R) atTop (𝓝 1) := by
    have hi := hlog0.add_const 1
    simp only [zero_add] at hi
    apply hi.congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with R hR
    rw [Real.log_mul hb.ne' (ne_of_gt (lt_trans zero_lt_one hR)), add_div]
    rw [div_self (Real.log_pos hR).ne']
  have hi := (((htail.comp hscale).div htail hK.ne').mul hlog).div_const b
  rw [div_self hK.ne', one_mul] at hi
  apply hi.congr'
  have hp := (tendsto_order.mp htail).1 (K/2) (by linarith)
  filter_upwards [hp, eventually_gt_atTop (1 : ℝ),
    hscale.eventually (eventually_gt_atTop (1 : ℝ))] with R hp hR hbR
  have hR0 : 0 < R := lt_trans zero_lt_one hR
  have hbase : 0 < Real.log R / R := div_pos (Real.log_pos hR) hR0
  have hTR : 0 < μ.real (Ioi R) := by
    have h := (lt_div_iff₀ hbase).mp hp
    nlinarith
  change (μ.real (Ioi (b * R)) / (Real.log (b * R) / (b * R))) /
    (μ.real (Ioi R) / (Real.log R / R)) * (Real.log (b * R) / Real.log R) / b =
      μ.real (Ioi (b * R)) / μ.real (Ioi R)
  field_simp [ne_of_gt hTR, ne_of_gt hR0, ne_of_gt hb,
    (Real.log_pos hR).ne', (Real.log_pos hbR).ne']

private lemma tail_quantile_upper_at_level {μ : Measure ℝ} [IsFiniteMeasure μ]
    {K u b : ℝ} (hK : 0 < K)
    (htail : Tendsto (fun R : ℝ => μ.real (Ioi R) / (Real.log R / R))
      atTop (𝓝 K)) (hu : u ∈ Ioo (0 : ℝ) 1) (hb : 1 / (1-u) < b) :
    ∀ᶠ R : ℝ in atTop,
      Measure.quantile (ProbabilityTheory.cond μ (Ioi R)) u ≤ b * R := by
  have hu1 : 0 < 1-u := sub_pos.mpr hu.2
  have hb1 : 1 < b := by
    have h : 1 < 1 / (1-u) := (one_lt_div hu1).mpr (by linarith [hu.1])
    exact h.trans hb
  have hb0 : 0 < b := zero_lt_one.trans hb1
  have hlim := tail_scale_ratio hK hb0 htail
  have hineq : 1/b < 1-u := (div_lt_iff₀ hb0).mpr (by
    simpa only [mul_comm] using (div_lt_iff₀ hu1).mp hb)
  have hi := (tendsto_order.mp hlim).2 (1-u) hineq
  have hp := (tendsto_order.mp htail).1 (K/2) (by linarith)
  filter_upwards [hi, hp, eventually_gt_atTop (1 : ℝ)] with R hratio hpos hR1
  have hR0 : 0 < R := zero_lt_one.trans hR1
  have hbase : 0 < Real.log R / R := div_pos (Real.log_pos hR1) hR0
  have hTR : 0 < μ.real (Ioi R) := by
    have h := (lt_div_iff₀ hbase).mp hpos
    nlinarith
  have hR : μ (Ioi R) ≠ 0 := by
    intro hzero
    simp only [Measure.real, hzero, ENNReal.toReal_zero, lt_self_iff_false] at hTR
  let := ProbabilityTheory.cond_isProbabilityMeasure hR
  rw [Measure.quantile_le_iff hu]
  change u ≤ (ProbabilityTheory.cond μ (Ioi R)).real (Iic (b*R))
  rw [tail_cond_cdf hR (by nlinarith)]
  linarith

private lemma tail_quantile_scaled_limit {μ : Measure ℝ} [IsFiniteMeasure μ]
    {K u : ℝ} (hK : 0 < K)
    (htail : Tendsto (fun R : ℝ => μ.real (Ioi R) / (Real.log R / R))
      atTop (𝓝 K)) (hu : u ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun R : ℝ => Measure.quantile (ProbabilityTheory.cond μ (Ioi R)) u / R)
      atTop (𝓝 (1 / (1-u))) := by
  have hu1 : 0 < 1-u := sub_pos.mpr hu.2
  apply tendsto_order.mpr
  constructor
  · intro a ha
    let η := min (1/2) ((1-a*(1-u))/2)
    have ha' : a*(1-u) < 1 := (lt_div_iff₀ hu1).mp ha
    have hη0 : 0 < η := lt_min (by norm_num) (by linarith)
    have hη1 : η < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hηa : a < (1-η)/(1-u) := by
      apply (lt_div_iff₀ hu1).mpr
      have h := min_le_right (1/2 : ℝ) ((1-a*(1-u))/2)
      dsimp [η]
      linarith
    have hq := tail_quantile_uniform_lower hK htail hη0 hη1
    filter_upwards [hq, eventually_gt_atTop (0 : ℝ)] with R hR hR0
    apply (lt_div_iff₀ hR0).mpr
    calc
      a * R < ((1-η)/(1-u)) * R := mul_lt_mul_of_pos_right hηa hR0
      _ = (1-η)*R/(1-u) := by ring
      _ ≤ _ := hR u hu
  · intro b hb
    let b' := (1/(1-u) + b) / 2
    have hb' : 1/(1-u) < b' := by dsimp [b']; linarith
    have hb'b : b' < b := by dsimp [b']; linarith
    have hq := tail_quantile_upper_at_level hK htail hu hb'
    filter_upwards [hq, eventually_gt_atTop (0 : ℝ)] with R hR hR0
    apply (div_lt_iff₀ hR0).mpr
    exact hR.trans_lt (mul_lt_mul_of_pos_right hb'b hR0)

/-- The distance of the same reflected coupling saturates its complete strict-tail mass. -/
theorem tail_reflection_distance_limit {μ : Measure ℝ} [IsProbabilityMeasure μ] {K : ℝ}
    (hK : 0 < K)
    (htail : Tendsto (fun R : ℝ => μ.real (Ioi R) / (Real.log R / R))
      atTop (𝓝 K)) :
    Tendsto (fun R : ℝ => transportDistance (reflectedTailCoupling μ R) /
      μ.real (Ioi R)) atTop (𝓝 1) := by
  let F := fun R u : ℝ => clippedDistance
    (reflectedRanks (ProbabilityTheory.cond μ (Ioi R)) u)
  have hp : ∀ᶠ R : ℝ in atTop, μ (Ioi R) ≠ 0 := by
    have hi := (tendsto_order.mp htail).1 (K/2) (by linarith)
    filter_upwards [hi, eventually_gt_atTop (1 : ℝ)] with R hi hR
    have hbase : 0 < Real.log R / R := div_pos (Real.log_pos hR) (by linarith)
    have h := (lt_div_iff₀ hbase).mp hi
    have hTR : 0 < μ.real (Ioi R) := by nlinarith
    intro hz
    simp only [Measure.real, hz, ENNReal.toReal_zero, lt_self_iff_false] at hTR
  have hm : ∀ᶠ R : ℝ in atTop, AEStronglyMeasurable (F R) rankMeasure := by
    filter_upwards [hp] with R hR
    let := ProbabilityTheory.cond_isProbabilityMeasure hR
    exact distance_measurable.aestronglyMeasurable.comp_aemeasurable (ranks_measurable _)
  have hbd : ∀ᶠ R : ℝ in atTop, ∀ᵐ u ∂rankMeasure, ‖F R u‖ ≤ (1 : ℝ) := by
    exact Eventually.of_forall fun R => ae_of_all _ fun u => by
      rw [Real.norm_of_nonneg (distance_nonneg _)]
      exact distance_le_one _
  have hlim : ∀ᵐ u ∂rankMeasure, Tendsto (fun R : ℝ => F R u) atTop (𝓝 (1 : ℝ)) := by
    have hne : ∀ᵐ u ∂rankMeasure, u ≠ (1/2 : ℝ) := by
      rw [ae_iff]
      simp [rankMeasure]
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo,
      hne] with u hu hne
    have hu1 : 0 < 1-u := sub_pos.mpr hu.2
    have hv : 1-u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have h1 := tail_quantile_scaled_limit hK htail hu
    have h2 := tail_quantile_scaled_limit hK htail hv
    rw [show 1-(1-u)=u by ring] at h2
    let g := |1/(1-u) - 1/u|
    have hg : 0 < g := by
      apply abs_pos.mpr
      intro he
      have he' : 1/(1-u) = 1/u := sub_eq_zero.mp he
      have hz := (div_eq_div_iff hu1.ne' hu.1.ne').mp he'
      apply hne
      linarith
    have hgap : Tendsto (fun R : ℝ =>
        |Measure.quantile (ProbabilityTheory.cond μ (Ioi R)) u -
          Measure.quantile (ProbabilityTheory.cond μ (Ioi R)) (1-u)| / R)
        atTop (𝓝 g) := by
      apply ((h1.sub h2).abs).congr'
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      rw [← sub_div, abs_div, abs_of_pos hR]
    have hevent := (tendsto_order.mp hgap).1 (g/2) (by linarith)
    apply tendsto_const_nhds.congr'
    filter_upwards [hevent, eventually_gt_atTop (max 0 (2/g))] with R hR hlarge
    have hR0 : 0 < R := lt_of_le_of_lt (le_max_left _ _) hlarge
    have hRbig : 2/g < R := lt_of_le_of_lt (le_max_right _ _) hlarge
    have hbig := (div_lt_iff₀ hg).mp hRbig
    have hgapR := (lt_div_iff₀ hR0).mp hR
    change 1 = min 1 _
    symm
    apply min_eq_left
    change 1 ≤ |Measure.quantile (ProbabilityTheory.cond μ (Ioi R)) u -
      Measure.quantile (ProbabilityTheory.cond μ (Ioi R)) (1-u)|
    nlinarith
  have hi := tendsto_integral_filter_of_dominated_convergence
    (μ := rankMeasure) (fun _ : ℝ => (1 : ℝ)) hm hbd (integrable_const 1) hlim
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hi
  apply hi.congr'
  filter_upwards [hp, hm] with R hR hmR
  have hdi : Integrable (F R) rankMeasure := by
    refine (integrable_const (1 : ℝ)).mono' hmR ?_
    exact ae_of_all _ fun u => by
      rw [Real.norm_of_nonneg (distance_nonneg _)]
      exact distance_le_one _
  have hid := reflection_integral hR distance_measurable
    (by intro x; simp [clippedDistance]) hdi
  have hTR : μ.real (Ioi R) ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hR, measure_ne_top _ _⟩
  change (∫ u, F R u ∂rankMeasure) = transportDistance (reflectedTailCoupling μ R) /
    μ.real (Ioi R)
  rw [transportDistance, hid, mul_div_cancel_left₀ _ hTR]

end ExponentialCouplingModulus
