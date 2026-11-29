/- GID: D5/S3/Observer/Hilbert/NymanAnchorTailPhase
   generality: G
   mirror-B: D5/B/S3/Observer/Hilbert/NymanAnchorTailPhase
   mirror-E: none(waiver:universal-quadrature-bound)
   anchors: [mathlib/module/Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic]
   utility: none
   digest: Phase-dependent enclosure for the omitted Nyman anchor cross-moment. -/

module

public import D5.S3.Observer.Hilbert.NymanGramTailPhase
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Bounds for the omitted Nyman anchor cross-moment. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Observer.Hilbert.NymanAnchorTailPhase

open Set MeasureTheory

@[expose] noncomputable def anchorKernel (a t : ℝ) : ℝ :=
  t / (a + t) ^ 2

@[expose] noncomputable def anchorWeight (a : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, anchorKernel a t

private theorem anchorKernel_integrable {a : ℝ} (ha : 0 < a) :
    IntervalIntegrable (anchorKernel a) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
  unfold anchorKernel
  apply continuousOn_id.div ((continuousOn_const.add continuousOn_id).pow 2)
  intro t ht
  have ht₀ : 0 ≤ t := ht.1
  exact pow_ne_zero _ (ne_of_gt (add_pos_of_pos_of_nonneg ha ht₀))

private theorem anchorKernel_difference {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    anchorKernel a t - anchorKernel (a + 1) t =
      t / ((a + t) * (a + 1 + t) ^ 2) +
        t / ((a + t) ^ 2 * (a + 1 + t)) := by
  unfold anchorKernel
  have ha₀ : a + t ≠ 0 := by positivity
  have ha₁ : a + 1 + t ≠ 0 := by positivity
  field_simp
  ring

private theorem anchorWeight_difference_antitone {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    anchorWeight b - anchorWeight (b + 1) ≤ anchorWeight a - anchorWeight (a + 1) := by
  have hb : 0 < b := ha.trans_le hab
  unfold anchorWeight
  rw [← intervalIntegral.integral_sub (anchorKernel_integrable hb)
      (anchorKernel_integrable (by positivity : 0 < b + 1)),
    ← intervalIntegral.integral_sub (anchorKernel_integrable ha)
      (anchorKernel_integrable (by positivity : 0 < a + 1))]
  refine intervalIntegral.integral_mono_on (by norm_num)
    ((anchorKernel_integrable hb).sub (anchorKernel_integrable (by positivity)))
    ((anchorKernel_integrable ha).sub (anchorKernel_integrable (by positivity))) ?_
  intro t ht
  have ht₀ : 0 ≤ t := ht.1
  rw [anchorKernel_difference hb ht₀, anchorKernel_difference ha ht₀]
  gcongr


private theorem anchorWeight_eq_log {a : ℝ} (ha : 0 < a) :
    anchorWeight a = Real.log ((a + 1) / a) - (a + 1)⁻¹ := by
  let F (t : ℝ) := Real.log (a + t) + a * (a + t)⁻¹
  have hderiv (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt F (anchorKernel a t) t := by
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have ht₀ : 0 ≤ t := ht.1
    have hne : a + t ≠ 0 := by positivity
    have hbase : HasDerivAt (fun s : ℝ ↦ a + s) 1 t :=
      (hasDerivAt_id t).const_add a
    have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (a + s)) (a + t)⁻¹ t := by
      simpa only [Function.comp_def, mul_one] using (Real.hasDerivAt_log hne).comp t hbase
    have hsum := hlog.add ((hbase.inv hne).const_mul a)
    convert hsum using 1
    unfold anchorKernel
    field_simp
    ring
  unfold anchorWeight
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (anchorKernel_integrable ha)]
  dsimp [F]
  rw [add_zero, Real.log_div (by positivity : a + 1 ≠ 0) ha.ne']
  field_simp
  ring


private theorem anchorWeight_eq_cell {j : ℕ} (hj : 0 < j) :
    (∫ x in Ioc (((j : ℝ) + 1)⁻¹) ((j : ℝ)⁻¹), Int.fract x⁻¹) = anchorWeight j := by
  have hj₀ : 0 < (j : ℝ) := by exact_mod_cast hj
  have hsucc : 0 < (j : ℝ) + 1 := by positivity
  have hle : ((j : ℝ) + 1)⁻¹ ≤ (j : ℝ)⁻¹ :=
    (inv_le_inv₀ hsucc hj₀).mpr (by linarith)
  have hleft : 0 < ((j : ℝ) + 1)⁻¹ := inv_pos.mpr hsucc
  have hright : 0 < (j : ℝ)⁻¹ := inv_pos.mpr hj₀
  rw [setIntegral_congr_fun measurableSet_Ioc
      (g := fun x : ℝ ↦ x⁻¹ - j) (fun x hx ↦ ?_)]
  · have hint : IntervalIntegrable (fun x : ℝ ↦ x⁻¹) volume
        ((j : ℝ) + 1)⁻¹ (j : ℝ)⁻¹ := by
      apply ContinuousOn.intervalIntegrable_of_Icc hle
      exact continuousOn_id.inv₀ (fun x hx ↦ ne_of_gt (hleft.trans_le hx.1))
    rw [← intervalIntegral.integral_of_le hle,
      intervalIntegral.integral_sub hint intervalIntegrable_const,
      integral_inv_of_pos hleft hright, intervalIntegral.integral_const, smul_eq_mul,
      anchorWeight_eq_log hj₀]
    have hquot : (j : ℝ)⁻¹ / ((j : ℝ) + 1)⁻¹ = ((j : ℝ) + 1) / j := by
      field_simp
    rw [hquot]
    field_simp
    ring
  · have hx₀ : 0 < x := hleft.trans hx.1
    have hbot : (j : ℝ) ≤ x⁻¹ :=
      (inv_le_inv₀ (inv_pos.mpr hx₀) hj₀).mp (by simpa using hx.2)
    have htop : x⁻¹ < (j : ℝ) + 1 :=
      (inv_lt_inv₀ hsucc (inv_pos.mpr hx₀)).mp (by simpa using hx.1)
    have hfloor : ⌊x⁻¹⌋ = (j : ℤ) :=
      Int.floor_eq_iff.mpr (by simpa using And.intro hbot htop)
    rw [Int.fract, hfloor, Int.cast_natCast]


open Finset Filter Topology

private theorem anchorWeight_nonneg {a : ℝ} (ha : 0 < a) : 0 ≤ anchorWeight a := by
  unfold anchorWeight
  refine intervalIntegral.integral_nonneg (μ := volume) (by norm_num : (0 : ℝ) ≤ 1) ?_
  intro t ht
  have ht₀ : 0 ≤ t := ht.1
  unfold anchorKernel
  positivity

private theorem anchorWeight_difference_nonneg {a : ℝ} (ha : 0 < a) :
    0 ≤ anchorWeight a - anchorWeight (a + 1) := by
  unfold anchorWeight
  rw [← intervalIntegral.integral_sub (anchorKernel_integrable ha)
    (anchorKernel_integrable (by positivity : 0 < a + 1))]
  refine intervalIntegral.integral_nonneg (μ := volume) (by norm_num : (0 : ℝ) ≤ 1) ?_
  intro t ht
  change 0 ≤ anchorKernel a t - anchorKernel (a + 1) t
  have ht₀ : 0 ≤ t := ht.1
  rw [anchorKernel_difference ha ht₀]
  positivity

private theorem anchorWeight_hasSum {M : ℕ} (hM : 0 < M) :
    HasSum (fun i : ℕ ↦ anchorWeight ((M + i : ℕ) : ℝ))
      ((harmonic M : ℝ) - Real.log M - Real.eulerMascheroniConstant) := by
  let G (n : ℕ) : ℝ := (harmonic n : ℝ) - Real.log n
  have hs (i : ℕ) : anchorWeight ((M + i : ℕ) : ℝ) = G (M + i) - G (M + i + 1) := by
    have hpos : 0 < ((M + i : ℕ) : ℝ) := by
      exact_mod_cast hM.trans_le (Nat.le_add_right M i)
    rw [anchorWeight_eq_log hpos, Real.log_div (by positivity) hpos.ne']
    simp only [G, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_add,
      Nat.cast_one]
    ring
  have hprefix (n : ℕ) :
      (∑ i ∈ range n, anchorWeight ((M + i : ℕ) : ℝ)) = G M - G (M + n) := by
    simp_rw [hs]
    simpa only [Nat.add_zero, Nat.add_assoc] using
      sum_range_sub' (fun i : ℕ ↦ G (M + i)) n
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun i ↦ anchorWeight_nonneg
    (by exact_mod_cast hM.trans_le (Nat.le_add_right M i))) _).mpr
  simp_rw [hprefix]
  have hl : Tendsto (fun i : ℕ ↦ G (M + i)) atTop (𝓝 Real.eulerMascheroniConstant) := by
    simpa only [G, Function.comp_def, Nat.add_comm M] using
      Real.tendsto_harmonic_sub_log.comp (tendsto_add_atTop_nat M)
  exact tendsto_const_nhds.sub hl


open NymanGramTailPhase

/-- The omitted anchor cross-moment at cutoff M. -/
@[expose] noncomputable def omittedAnchor (M k : ℕ) : ℝ :=
  ∫ x in Ioc (0 : ℝ) ((M : ℝ)⁻¹), centeredFractional k x * Int.fract x⁻¹

private theorem anchor_integral_as_series {M k : ℕ} (hM : 0 < M) (hk : 0 < k) :
    omittedAnchor M k =
      ∑' i : ℕ, anchorWeight ((M + i : ℕ) : ℝ) * residueFraction k (M + i) := by
  let f (x : ℝ) := centeredFractional k x * Int.fract x⁻¹
  have hfrac : Measurable (fun x : ℝ ↦ Int.fract x⁻¹) :=
    measurable_fract.comp measurable_id.inv
  have hcenter : Measurable (centeredFractional k) := by
    unfold centeredFractional
    exact (measurable_fract.comp (measurable_id.inv.div_const _)).sub (hfrac.div_const _)
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hint : IntegrableOn f (Ioc (0 : ℝ) ((M : ℝ)⁻¹)) := by
    apply Measure.integrableOn_of_bounded (M := 2) measure_Ioc_lt_top.ne
      (hcenter.mul hfrac).aestronglyMeasurable
    filter_upwards with x
    have h0 := Int.fract_nonneg x⁻¹
    have h1 := Int.fract_lt_one x⁻¹
    have hdiv₀ : 0 ≤ Int.fract x⁻¹ / (k : ℝ) := div_nonneg h0 (by linarith)
    have hdiv₁ : Int.fract x⁻¹ / (k : ℝ) ≤ 1 :=
      (div_le_iff₀ (by linarith)).2 (by linarith)
    have hc : |centeredFractional k x| ≤ 2 := by
      unfold centeredFractional
      exact abs_le.mpr
        ⟨by linarith [Int.fract_nonneg (x⁻¹ / (k : ℝ))],
         by linarith [Int.fract_lt_one (x⁻¹ / (k : ℝ))]⟩
    change ‖centeredFractional k x * Int.fract x⁻¹‖ ≤ 2
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
    exact (mul_le_of_le_one_right (abs_nonneg _) h1.le).trans hc
  change (∫ x in Ioc (0 : ℝ) ((M : ℝ)⁻¹), f x) = _
  rw [← reciprocalCell_cover hM] at hint ⊢
  rw [integral_iUnion (s := fun i : ℕ ↦ reciprocalCell (M + i))
    (fun _ ↦ measurableSet_Ioc) (reciprocalCell_disjoint hM) hint]
  apply tsum_congr
  intro i
  have hj : 0 < M + i := hM.trans_le (Nat.le_add_right M i)
  rw [setIntegral_congr_fun (s := reciprocalCell (M + i)) measurableSet_Ioc
      (g := fun x ↦ residueFraction k (M + i) * Int.fract x⁻¹)
      (fun x hx ↦ by simp only [f, centeredFractional_on_cell hk hj hx]),
    integral_const_mul, reciprocalCell,
    anchorWeight_eq_cell hj, mul_comm]


/-- The phase-corrected value and error budget for the omitted anchor integral. -/
@[expose] noncomputable def anchorPhaseEstimate (M k : ℕ) : ℝ × ℝ :=
  let profile := residueFraction k
  let mean := partialSum profile k / k
  let S := partialSum (fun i ↦ profile (M + i) - mean)
  let drift := partialSum (fun i ↦ S (i + 1)) k / k
  let E := periodMax (partialSum (fun i ↦ S (i + 1) - drift)) k
  (mean * ((harmonic M : ℝ) - Real.log M - Real.eulerMascheroniConstant) +
      drift * anchorWeight M,
    E * (anchorWeight M - anchorWeight ((M : ℝ) + 1)))

/-- The first-difference budget encloses the actual omitted anchor integral. -/
theorem actual_anchor_tail_bound (M k : ℕ) (hM : 0 < M) (hk : 0 < k) :
    |omittedAnchor M k - (anchorPhaseEstimate M k).1| ≤ (anchorPhaseEstimate M k).2 := by
  let profile := residueFraction k
  let f (i : ℕ) := profile (M + i)
  let mean := partialSum profile k / k
  let S := partialSum (fun i ↦ f i - mean)
  let drift := partialSum (fun i ↦ S (i + 1)) k / k
  let T := partialSum (fun i ↦ S (i + 1) - drift)
  let w (i : ℕ) := anchorWeight ((M + i : ℕ) : ℝ)
  have hp : Function.Periodic profile k := by
    intro j
    simp [profile, residueFraction]
  have hf : Function.Periodic f k := by
    intro i
    simpa only [f, Nat.add_assoc] using hp (M + i)
  have hm : partialSum f k / k = mean := by
    change partialSum (fun i ↦ profile (M + i)) k / k = partialSum profile k / k
    exact congrArg (fun x : ℝ ↦ x / k) (shifted_period_sum profile hp M)
  have hS : Function.Periodic S k := by
    dsimp only [S]
    rw [← hm]
    exact centered_prefix_periodic f hk hf
  have hT : Function.Periodic T k := by
    have hnext : Function.Periodic (fun i ↦ S (i + 1)) k := by
      intro i
      simpa only [Nat.add_right_comm] using hS (i + 1)
    exact centered_prefix_periodic (fun i ↦ S (i + 1)) hk hnext
  have hpos (i : ℕ) : 0 < ((M + i : ℕ) : ℝ) := by
    exact_mod_cast hM.trans_le (Nat.le_add_right M i)
  have hw (i : ℕ) : 0 ≤ w i := anchorWeight_nonneg (hpos i)
  have hδ (i : ℕ) : 0 ≤ w i - w (i + 1) := by
    simpa only [w, Nat.add_assoc, Nat.cast_add, Nat.cast_one, add_assoc] using
      anchorWeight_difference_nonneg (hpos i)
  have hanti : Antitone (fun i ↦ w i - w (i + 1)) := by
    intro i j hij
    have horder : ((M + i : ℕ) : ℝ) ≤ ((M + j : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_left hij M
    simpa only [w, Nat.add_assoc, Nat.cast_add, Nat.cast_one, add_assoc] using
      anchorWeight_difference_antitone (hpos i) horder
  have hweights := anchorWeight_hasSum hM
  have hweighted : Summable (fun i ↦ w i * f i) :=
    hweights.summable.of_nonneg_of_le
      (fun i ↦ mul_nonneg (hw i) (residueFraction_nonneg _ _))
      (fun i ↦ mul_le_of_le_one_right (hw i) (residueFraction_le_one hk _))
  have h := two_step_bound f w mean drift (periodMax T k) (periodMax S k)
    (∑' i, w i * f i) _ hweights.summable.tendsto_atTop_zero hw hweights
    hweighted.hasSum hanti hδ (abs_le_periodMax S hk hS) (abs_le_periodMax T hk hT)
  rw [anchor_integral_as_series hM hk]
  simpa only [anchorPhaseEstimate, profile, f, mean, drift, S, T, w, sub_add_eq_sub_sub,
    Prod.fst, Prod.snd, Nat.add_zero, Nat.zero_add, Nat.cast_add, Nat.cast_zero, Nat.cast_one,
    zero_add, add_zero] using h

end D5.S3.Observer.Hilbert.NymanAnchorTailPhase
