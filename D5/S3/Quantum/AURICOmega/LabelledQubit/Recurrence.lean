/- GID: D5/S3/Quantum/AURICOmega/LabelledQubit/Recurrence
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/LabelledQubit/Recurrence
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A stopped logarithmic drift forces repeated fixed-band returns. -/

import D5.S3.Quantum.AURICOmega.LabelledQubit.CriticalDrift
import D5.S3.Quantum.AURICOmega.LabelledQubit.RowLaw
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Probability.Process.HittingTime
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

open MeasureTheory Filter Finset
open scoped ENNReal Topology

namespace D5.S3.Quantum.AURICOmega.LabelledQubit

noncomputable section

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
variable {ℱ : Filtration ℕ mΩ}

/-- Each one-step drift estimate is tested on history-measurable subsets of the
region above the band. Stopping there gives convergence of the stopped log and
summability of the stopped reciprocal-square costs. -/
theorem ae_stoppedLog_converges_and_summable
    {Y : ℕ → Ω → ℝ} {L d : ℝ} (hd : 0 < d)
    (hY : StronglyAdapted ℱ Y) (hpos : ∀ n ω, 1 ≤ Y n ω)
    (hint : ∀ n, Integrable (fun ω => Real.log (Y n ω)) μ)
    (hstep : ∀ n (s : Set Ω), MeasurableSet[ℱ n] s → (∀ ω ∈ s, L < Y n ω) →
      (∫ ω in s, Real.log (Y (n + 1) ω) + d / (Y n ω) ^ 2 ∂μ) ≤
        ∫ ω in s, Real.log (Y n ω) ∂μ) :
    let τ := hittingAfter Y (Set.Iic L) 0
    (∀ᵐ ω ∂μ, ∃ c : ℝ,
      Tendsto (fun n => Real.log (stoppedProcess Y τ n ω)) atTop (𝓝 c)) ∧
    (∀ᵐ ω ∂μ, Summable (fun n : ℕ =>
      if (n : WithTop ℕ) < τ ω then d / (Y n ω) ^ 2 else 0)) := by
  classical
  let τ := hittingAfter Y (Set.Iic L) 0
  let Z : ℕ → Ω → ℝ := fun n ω => Real.log (Y n ω)
  let A : ℕ → Set Ω := fun n => {ω | (n : WithTop ℕ) < τ ω}
  let cost : ℕ → Ω → ℝ := fun n ω => d / (Y n ω) ^ 2
  let D : ℕ → Ω → ℝ := fun n => (A n).indicator (cost n)
  let S : ℕ → Ω → ℝ := fun n ω => ∑ k ∈ range n, D k ω
  let Zs := stoppedProcess Z τ
  have hτ : IsStoppingTime ℱ τ :=
    hY.adapted.isStoppingTime_hittingAfter measurableSet_Iic
  have hA n : MeasurableSet[ℱ n] (A n) :=
    (hτ n).compl.congr (by ext ω; simp [A, not_le])
  have hZA : StronglyAdapted ℱ Z :=
    fun n => (Real.measurable_log.comp (hY n).measurable).stronglyMeasurable
  have hZsA : StronglyAdapted ℱ Zs :=
    hZA.stoppedProcess_of_discrete hτ
  have hZsi n : Integrable (Zs n) μ := integrable_stoppedProcess hτ hint n
  have hcA n : StronglyMeasurable[ℱ n] (cost n) :=
    (measurable_const.div ((hY n).measurable.pow_const 2)).stronglyMeasurable
  have hci n : Integrable (cost n) μ := by
    apply Integrable.of_bound ((hcA n).mono (ℱ.le n)).aestronglyMeasurable d
    refine ae_of_all _ fun ω => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [cost]; positivity)]
    apply div_le_self hd.le
    nlinarith [hpos n ω]
  have hDi n : Integrable (D n) μ := (hci n).indicator (ℱ.le n _ (hA n))
  have hSA : StronglyAdapted ℱ S := by
    intro n
    change StronglyMeasurable[ℱ n] (fun ω => ∑ k ∈ range n, D k ω)
    simp_rw [← Finset.sum_apply]
    exact Finset.stronglyMeasurable_sum _ fun k hk =>
      (((hcA k).indicator (hA k)).mono (ℱ.mono (Nat.le_of_lt (mem_range.mp hk))))
  have hSi n : Integrable (S n) μ :=
    integrable_finsetSum _ fun k _ => hDi k
  have hD0 n ω : 0 ≤ D n ω := Set.indicator_nonneg (fun _ _ => by dsimp [cost]; positivity) _
  have hZ0 n ω : 0 ≤ Zs n ω := Real.log_nonneg (hpos _ _)
  let W : ℕ → Ω → ℝ := fun n => Zs n + S n
  have hWi n : Integrable (W n) μ := (hZsi n).add (hSi n)
  have hW0 n ω : 0 ≤ W n ω := add_nonneg (hZ0 n ω) (sum_nonneg fun k _ => hD0 k ω)
  have hdiff n : (fun ω => W (n + 1) ω - W n ω) =
      (A n).indicator (fun ω => Z (n + 1) ω + cost n ω - Z n ω) := by
    ext ω
    change Zs (n + 1) ω + S (n + 1) ω - (Zs n ω + S n ω) = _
    rw [show S (n + 1) ω = S n ω + D n ω from sum_range_succ _ _]
    by_cases ha : ω ∈ A n
    · have hn : (n : WithTop ℕ) < τ ω := ha
      have hn' : ((n + 1 : ℕ) : WithTop ℕ) ≤ τ ω := by
        cases h : τ ω with
        | top => simp
        | coe k =>
          rw [h] at hn
          exact WithTop.coe_le_coe.mpr (Nat.succ_le_of_lt (WithTop.coe_lt_coe.mp hn))
      rw [Set.indicator_of_mem ha, show D n ω = cost n ω from Set.indicator_of_mem ha _]
      dsimp only [Zs]
      rw [stoppedProcess_eq_of_le (u := Z) (i := n) hn.le,
        stoppedProcess_eq_of_le (u := Z) (i := n + 1) hn']
      ring
    · have hn : τ ω ≤ (n : WithTop ℕ) := le_of_not_gt ha
      rw [Set.indicator_of_notMem ha, show D n ω = 0 from Set.indicator_of_notMem ha _]
      dsimp only [Zs]
      rw [stoppedProcess_eq_of_ge (u := Z) (i := n) hn,
        stoppedProcess_eq_of_ge (u := Z) (i := n + 1)
        (hn.trans (WithTop.coe_le_coe.mpr (Nat.le_succ n)))]
      ring
  have hW : Supermartingale W ℱ μ := by
    apply supermartingale_of_setIntegral_succ_le
      (show StronglyAdapted ℱ W from fun n => (hZsA n).add (hSA n)) hWi
    intro n s hs
    have hsub : s ∩ A n ⊆ {ω | L < Y n ω} := by
      intro ω hω
      change L < Y n ω
      apply lt_of_not_ge
      intro hle
      exact (show (n : WithTop ℕ) < τ ω from hω.2).not_ge
        (hittingAfter_le_of_mem (Nat.zero_le n) hle)
    have h := hstep n (s ∩ A n) (hs.inter (hA n)) hsub
    have hnonpos : (∫ ω in s, W (n + 1) ω - W n ω ∂μ) ≤ 0 := by
      rw [hdiff n, setIntegral_indicator (ℱ.le n _ (hA n))]
      change (∫ ω in s ∩ A n, ((Z (n + 1) + cost n) ω) - Z n ω ∂μ) ≤ 0
      rw [integral_sub (((hint (n + 1)).add (hci n)).integrableOn) ((hint n).integrableOn)]
      exact sub_nonpos.mpr h
    rw [integral_sub (hWi (n + 1)).integrableOn (hWi n).integrableOn] at hnonpos
    exact sub_nonpos.mp hnonpos
  have hbdd n : eLpNorm ((-W) n) 1 μ ≤ ENNReal.ofReal (∫ ω, W 0 ω ∂μ) := by
    have hnorm : (fun ω => ‖(-W n) ω‖) = W n := by
      ext ω
      simp [Real.norm_eq_abs, abs_of_nonneg (hW0 n ω)]
    change eLpNorm (-W n) 1 μ ≤ _
    rw [eLpNorm_one_eq_lintegral_enorm ((hWi n).neg.aestronglyMeasurable),
      ← ofReal_integral_norm_eq_lintegral_enorm (hWi n).neg, hnorm]
    exact ENNReal.ofReal_le_ofReal (by
      simpa only [setIntegral_univ] using hW.setIntegral_le (Nat.zero_le n) MeasurableSet.univ)
  have hconv := hW.neg.exists_ae_tendsto_of_bdd hbdd
  have hsum : ∀ᵐ ω ∂μ, Summable (fun k => D k ω) := by
    filter_upwards [hconv] with ω hω
    obtain ⟨c, hc⟩ := hω
    obtain ⟨b, hb⟩ := hc.neg.bddAbove_range
    exact summable_of_sum_range_le (fun n => hD0 n ω) (fun n =>
      (le_add_of_nonneg_left (hZ0 n ω)).trans (hb ⟨n, by simp only [Pi.neg_apply, neg_neg]; rfl⟩))
  refine ⟨?_, ?_⟩
  · filter_upwards [hconv, hsum] with ω hω hs
    obtain ⟨c, hc⟩ := hω
    refine ⟨-c - ∑' k, D k ω, ?_⟩
    convert hc.neg.sub hs.hasSum.tendsto_sum_nat using 1
    ext n
    change Zs n ω = -(-W n ω) - S n ω
    change Zs n ω = -(-(Zs n ω + S n ω)) - S n ω
    ring
  · filter_upwards [hsum] with ω hω
    apply hω.congr
    intro n
    change (A n).indicator (cost n) ω =
      (if (n : WithTop ℕ) < τ ω then cost n ω else 0)
    by_cases hn : (n : WithTop ℕ) < τ ω
    · rw [Set.indicator_of_mem (show ω ∈ A n from hn)]
      exact (ite_eq_left hn).symm
    · rw [Set.indicator_of_notMem (show ω ∉ A n from hn)]
      exact (ite_eq_right hn).symm

/-- A negative logarithmic drift of order (Y^{-2}) forces an almost-sure visit
to the fixed band. Above the band forever, the stopped log would bound the
coordinate above while the reciprocal-square costs would have finite sum. -/
theorem ae_hits_fixedBand_of_log_drift
    {Y : ℕ → Ω → ℝ} {L d : ℝ} (hd : 0 < d)
    (hY : StronglyAdapted ℱ Y) (hpos : ∀ n ω, 1 ≤ Y n ω)
    (hint : ∀ n, Integrable (fun ω => Real.log (Y n ω)) μ)
    (hstep : ∀ n (s : Set Ω), MeasurableSet[ℱ n] s → (∀ ω ∈ s, L < Y n ω) →
      (∫ ω in s, Real.log (Y (n + 1) ω) + d / (Y n ω) ^ 2 ∂μ) ≤
        ∫ ω in s, Real.log (Y n ω) ∂μ) :
    ∀ᵐ ω ∂μ, ∃ n, Y n ω ≤ L := by
  let τ := hittingAfter Y (Set.Iic L) 0
  obtain ⟨hconv, hsum⟩ := ae_stoppedLog_converges_and_summable hd hY hpos hint hstep
  filter_upwards [hconv, hsum] with ω hω hs
  by_contra hmiss
  have htop : τ ω = ⊤ := by
    simp [τ, hittingAfter, Set.mem_Iic, hmiss]
  obtain ⟨c, hc⟩ := hω
  obtain ⟨b, hb⟩ := hc.bddAbove_range
  have hbound n : Y n ω ≤ Real.exp b := by
    have hh := hb ⟨n, rfl⟩
    change Real.log (stoppedProcess Y τ n ω) ≤ b at hh
    rw [stoppedProcess_eq_of_le (i := n) (by simp [htop])] at hh
    simpa [Real.exp_log (lt_of_lt_of_le zero_lt_one (hpos n ω))]
      using Real.exp_le_exp.mpr hh
  have hsmall n : d / Real.exp b ^ 2 ≤ d / (Y n ω) ^ 2 := by
    apply div_le_div_of_nonneg_left hd.le (by have := hpos n ω; positivity)
    exact pow_le_pow_left₀ (zero_le_one.trans (hpos n ω)) (hbound n) _
  have hz := hs.tendsto_atTop_zero
  change Tendsto (fun n : ℕ => if (n : WithTop ℕ) < τ ω then d / (Y n ω) ^ 2 else 0)
    atTop (𝓝 0) at hz
  simp only [htop] at hz
  have hh := le_of_tendsto_of_tendsto' tendsto_const_nhds hz hsmall
  exact (not_lt_of_ge hh) (by positivity : 0 < d / Real.exp b ^ 2)

/-- The band is visited at arbitrarily late times under the same one-step drift. -/
theorem ae_returns_fixedBand_of_log_drift
    {Y : ℕ → Ω → ℝ} {L d : ℝ} (hd : 0 < d)
    (hY : StronglyAdapted ℱ Y) (hpos : ∀ n ω, 1 ≤ Y n ω)
    (hint : ∀ n, Integrable (fun ω => Real.log (Y n ω)) μ)
    (hstep : ∀ n (s : Set Ω), MeasurableSet[ℱ n] s → (∀ ω ∈ s, L < Y n ω) →
      (∫ ω in s, Real.log (Y (n + 1) ω) + d / (Y n ω) ^ 2 ∂μ) ≤
        ∫ ω in s, Real.log (Y n ω) ∂μ) :
    ∀ᵐ ω ∂μ, ∀ m : ℕ, ∃ n ≥ m, Y n ω ≤ L := by
  rw [ae_all_iff]
  intro m
  let shifted : Filtration ℕ mΩ :=
    ⟨fun n => ℱ (m + n), fun _ _ h => ℱ.mono (Nat.add_le_add_left h m), fun n => ℱ.le (m + n)⟩
  have hshift : StronglyAdapted shifted (fun n ω => Y (m + n) ω) := fun n => hY (m + n)
  have hh := ae_hits_fixedBand_of_log_drift hd hshift (fun n => hpos (m + n))
    (fun n => hint (m + n)) (fun n s hs hy => by
      simpa only [← Nat.add_assoc] using hstep (m + n) s hs hy)
  filter_upwards [hh] with ω hω
  obtain ⟨n, hn⟩ := hω
  exact ⟨m + n, Nat.le_add_right m n, hn⟩

/-- Log multiplier for the unnormalized squared coordinate. -/
def squaredLogIncrement (i j : Row) : ℝ :=
  if j = i then 2 * Real.log 2 else -Real.log 2

/-- Twice the corrected negative log-amplitude of an occupied axis. -/
def correctedCoordinate (p : Row) (q : Population) (i : Row) : ℝ :=
  8 - Real.log (q i) - squaredLogIncrement i p / 3

/-- Minimum corrected coordinate over the nonempty occupied support. -/
def correctedHeight (I : Finset Row) (hI : I.Nonempty) (p : Row) (q : Population) : ℝ :=
  I.inf' hI (correctedCoordinate p q)

private def centeredIncrement (p i j : Row) : ℝ :=
  (2 * Real.log 2) * correctedNoise i p j

private lemma rowWeight_nonnegative (p j : Row) : 0 ≤ rowWeight p j := by
  unfold rowWeight
  split <;> norm_num

private lemma squaredLogIncrement_bounds (p i : Row) :
    -2 ≤ squaredLogIncrement i p ∧ squaredLogIncrement i p ≤ 2 := by
  have h₀ := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
  have h₁ := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  unfold squaredLogIncrement
  split <;> constructor <;> linarith

private lemma squaredLogIncrement_eq (i j : Row) :
    squaredLogIncrement i j = (2 * Real.log 2) * freeLogUnit i j := by
  by_cases h : i = j
  · subst j
    simp [squaredLogIncrement, freeLogUnit]
  · simp only [squaredLogIncrement, freeLogUnit, ite_eq_right h, ite_eq_right (Ne.symm h)]
    ring

private lemma attenuation_range (j i : Row) : 0 < attenuation j i ∧ attenuation j i ≤ 1 := by
  unfold attenuation
  split <;> norm_num

private lemma dampedSq_nonnegative (j : Row) {q : Population} (hq : physical q) :
    0 ≤ dampedSq j q :=
  sum_nonneg fun i _ => mul_nonneg (attenuation_range j i).1.le (hq.1 i)

private lemma log_beat (j i : Row) {q : Population} (hq : physical q) (hi : 0 < q i) :
    Real.log (beat j q i) = Real.log (q i) + squaredLogIncrement i j -
      2 * Real.log (1 + dampedSq j q) := by
  have hden : 0 < 1 + dampedSq j q := by linarith [dampedSq_nonnegative j hq]
  have hatt : 0 < 4 * attenuation j i := by positivity [ (attenuation_range j i).1 ]
  have hg : Real.log (4 * attenuation j i) = squaredLogIncrement i j := by
    by_cases hj : j = i
    · have he : (4 : ℝ) = 2 ^ 2 := by norm_num
      simp [attenuation, squaredLogIncrement, hj, he, Real.log_pow]
    · have he : (4 : ℝ) * (1 / 8) = 2⁻¹ := by norm_num
      rw [attenuation, squaredLogIncrement, ite_eq_right hj, ite_eq_right hj, he, Real.log_inv]
  rw [beat, Real.log_div (mul_pos hatt hi).ne' (pow_pos hden 2).ne',
    Real.log_mul hatt.ne' hi.ne', Real.log_pow, hg]
  push_cast
  ring

private lemma correctedCoordinate_beat (p j i : Row) {q : Population}
    (hq : physical q) (hi : 0 < q i) :
    correctedCoordinate j (beat j q) i =
      correctedCoordinate p q i + centeredIncrement p i j +
        2 * Real.log (1 + dampedSq j q) := by
  unfold correctedCoordinate centeredIncrement
  rw [log_beat j i hq hi]
  simp only [squaredLogIncrement_eq, correctedNoise]
  ring

private lemma correctedHeight_ge_one (I : Finset Row) (hI : I.Nonempty) (p : Row)
    {q : Population} (hq : physical q) (hactive : ∀ i ∈ I, 0 < q i) :
    1 ≤ correctedHeight I hI p q := by
  apply le_inf' _ _
  intro i hi
  have hqi : q i ≤ 1 :=
    (single_le_sum (fun k _ => hq.1 k) (mem_univ i)).trans hq.2
  have hlog := Real.log_nonpos (hactive i hi).le hqi
  have hg := (squaredLogIncrement_bounds p i).2
  unfold correctedCoordinate
  linarith

private lemma correctedHeight_next_ge_one (I : Finset Row) (hI : I.Nonempty) (j : Row)
    {q : Population} (hq : physical q) (hactive : ∀ i ∈ I, 0 < q i) :
    1 ≤ correctedHeight I hI j (beat j q) := by
  have h := orbit_physical_support (fun _ => j) hq 1
  exact correctedHeight_ge_one I hI j h.1 fun i hi => (h.2.1 i).mpr (hactive i hi)

private lemma dampedSq_le_exp_height (I : Finset Row) (hI : I.Nonempty) (p j : Row)
    {q : Population} (hq : physical q)
    (hsupport : ∀ i, i ∈ I ↔ 0 < q i) :
    dampedSq j q ≤ 3 * Real.exp (9 - correctedHeight I hI p q) := by
  have hqexp (i : Row) : q i ≤ Real.exp (9 - correctedHeight I hI p q) := by
    by_cases hi : i ∈ I
    · have h := inf'_le (correctedCoordinate p q) hi
      have hg := (squaredLogIncrement_bounds p i).1
      have hlog : Real.log (q i) ≤ 9 - correctedHeight I hI p q := by
        change correctedHeight I hI p q ≤ _ at h
        unfold correctedCoordinate at h
        linarith
      simpa only [Real.exp_log ((hsupport i).mp hi)] using Real.exp_le_exp.mpr hlog
    · have hz : q i = 0 := le_antisymm (le_of_not_gt (fun hp => hi ((hsupport i).mpr hp))) (hq.1 i)
      rw [hz]
      exact (Real.exp_pos _).le
  unfold dampedSq
  calc
    _ ≤ ∑ _i : Row, Real.exp (9 - correctedHeight I hI p q) :=
      sum_le_sum fun i _ => (mul_le_of_le_one_left (hq.1 i) (attenuation_range j i).2).trans
        (hqexp i)
    _ = _ := by rw [Fin.sum_univ_three]; ring

/-- The actual critical row kernel has a uniform negative log-height drift above
a fixed threshold on every nonempty occupied support. -/
theorem critical_correctedHeight_log_drift :
    ∃ L d : ℝ, 8 ≤ L ∧ 0 < d ∧
      ∀ (I : Finset Row) (hI : I.Nonempty) (p : Row) (q : Population), physical q →
        (∀ i, i ∈ I ↔ 0 < q i) → L < correctedHeight I hI p q →
        (∑ j, rowWeight p j * Real.log (correctedHeight I hI j (beat j q))) +
          d / correctedHeight I hI p q ^ 2 ≤ Real.log (correctedHeight I hI p q) := by
  let a : ℝ := 2 * Real.log 2
  have ha : 0 < a := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have ha' : a ≤ 2 := by
    dsimp [a]
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hdecay : Tendsto (fun y : ℝ => 288 * Real.exp 9 * (y * Real.exp (-y))) atTop (𝓝 0) := by
    have ht := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul (288 * Real.exp 9)
    simpa only [pow_one, mul_zero] using ht
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp (hdecay.eventually_lt_const (sq_pos_of_pos ha))
  refine ⟨max 8 L₀, a ^ 2 / 24, le_max_left _ _, by positivity, ?_⟩
  intro I hI p q hq hsupport hlarge
  let y := correctedHeight I hI p q
  have hy : 8 ≤ y := (le_max_left _ _).trans hlarge.le
  have hy₀ : 0 < y := by linarith
  have hsmall := hL₀ y ((le_max_right _ _).trans hlarge.le)
  have herror : 6 * Real.exp (9 - y) ≤ a ^ 2 / (48 * y) := by
    rw [le_div_iff₀ (by positivity : 0 < 48 * y), sub_eq_add_neg, Real.exp_add]
    nlinarith only [hsmall]
  obtain ⟨i, hi, hieq⟩ := exists_mem_eq_inf' hI (correctedCoordinate p q)
  let u := fun j => 2 * Real.log (1 + dampedSq j q)
  have hu j : 0 ≤ u j ∧ u j ≤ a ^ 2 / (48 * y) := by
    constructor
    · exact mul_nonneg (by norm_num)
        (Real.log_nonneg (by linarith [dampedSq_nonnegative j hq]))
    · have hd := dampedSq_le_exp_height I hI p j hq hsupport
      have hl := Real.log_le_sub_one_of_pos (show 0 < 1 + dampedSq j q by
        linarith [dampedSq_nonnegative j hq])
      dsimp only [u]
      change dampedSq j q ≤ 3 * Real.exp (9 - y) at hd
      linarith
  have hpoint j : Real.log (correctedHeight I hI j (beat j q)) ≤
      Real.log (y + a * correctedNoise i p j + u j) := by
    apply Real.log_le_log
      (zero_lt_one.trans_le (correctedHeight_next_ge_one I hI j hq (fun i hi => (hsupport i).mp hi)))
    calc
      _ ≤ correctedCoordinate j (beat j q) i := inf'_le _ hi
      _ = _ := by
        rw [correctedCoordinate_beat p j i hq ((hsupport i).mp hi)]
        exact congrArg (fun b => b + a * correctedNoise i p j + u j) hieq.symm
  have hsum := sum_le_sum (s := (univ : Finset Row)) fun j _ =>
    mul_le_mul_of_nonneg_left (hpoint j) (rowWeight_nonnegative p j)
  have hdrift := corrected_log_drift i p a y ha (by linarith) u hu
  have heq : a ^ 2 / (24 * y ^ 2) = (a ^ 2 / 24) / y ^ 2 := by ring
  change (∑ j, rowWeight p j * Real.log (correctedHeight I hI j (beat j q))) +
    (a ^ 2 / 24) / y ^ 2 ≤ Real.log y
  linarith

private lemma exists_component_ge_of_correctedHeight_le
    (I : Finset Row) (hI : I.Nonempty) (p : Row) {q : Population} {L : ℝ}
    (hactive : ∀ i ∈ I, 0 < q i) (hband : correctedHeight I hI p q ≤ L) :
    ∃ i ∈ I, Real.exp (7 - L) ≤ q i := by
  obtain ⟨i, hi, heq⟩ := exists_mem_eq_inf' hI (correctedCoordinate p q)
  change correctedHeight I hI p q = _ at heq
  rw [heq] at hband
  have hg := (squaredLogIncrement_bounds p i).2
  have hlog : 7 - L ≤ Real.log (q i) := by
    unfold correctedCoordinate at hband
    linarith
  exact ⟨i, hi, by simpa only [Real.exp_log (hactive i hi)] using Real.exp_le_exp.mpr hlog⟩

private def observedRows (n : ℕ) (rows : ℕ → Row) (k : Fin n) : Row :=
  rows k

private def extendObservedRows {n : ℕ} (word : Fin n → Row) (k : ℕ) : Row :=
  if hk : k < n then word ⟨k, hk⟩ else 0

private lemma extendObservedRows_apply (rows : ℕ → Row) {k n : ℕ} (hk : k < n) :
    extendObservedRows (observedRows n rows) k = rows k := by
  simp [extendObservedRows, observedRows, hk]

private lemma measurable_observedRows (n : ℕ) : Measurable (observedRows n) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

private def rowHistory : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Row)) where
  seq n := MeasurableSpace.comap (observedRows n) inferInstance
  mono' := by
    intro n k h
    exact MeasurableSpace.comap_le_comap_of_eq_comp
      (fun (p : Fin k → Row) (i : Fin n) => p (i.castLE h)) Measurable.of_discrete rfl
  le' n := (measurable_observedRows n).comap_le

private lemma orbit_eq_of_observedRows_eq (q : Population) (rows rows' : ℕ → Row)
    {n : ℕ} (h : ∀ k < n, rows k = rows' k) : orbit rows q n = orbit rows' q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [orbit, orbit, ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

private lemma rowBefore_eq_of_observedRows_eq (p : Row) (rows rows' : ℕ → Row)
    {n : ℕ} (h : ∀ k < n, rows k = rows' k) : rowBefore p rows n = rowBefore p rows' n := by
  cases n with
  | zero => rfl
  | succ n => exact h n (Nat.lt_succ_self n)

private lemma observation_factors {n : ℕ} {f : (ℕ → Row) → ℝ}
    (hf : ∀ rows rows', (∀ k < n, rows k = rows' k) → f rows = f rows') :
    f = (f ∘ extendObservedRows) ∘ observedRows n :=
  funext fun rows => hf _ _ fun _ hk => (extendObservedRows_apply rows hk).symm

private lemma observation_stronglyMeasurable {n : ℕ} {f : (ℕ → Row) → ℝ}
    (hf : ∀ rows rows', (∀ k < n, rows k = rows' k) → f rows = f rows') :
    StronglyMeasurable[rowHistory n] f := by
  rw [observation_factors hf]
  exact (Measurable.of_discrete.comp (comap_measurable (observedRows n))).stronglyMeasurable

private lemma observation_integrable (p : Row) {n : ℕ} {f : (ℕ → Row) → ℝ}
    (hf : ∀ rows rows', (∀ k < n, rows k = rows' k) → f rows = f rows') :
    Integrable f (rowLaw p) := by
  rw [observation_factors hf]
  exact Integrable.of_finite.comp_measurable (measurable_observedRows n)

private lemma integral_next_row_on_history (p : Row) (n : ℕ) (s : Set (ℕ → Row))
    (hs : MeasurableSet[rowHistory n] s) (F : (ℕ → Row) → Row → ℝ)
    (hF : ∀ rows rows', (∀ k < n, rows k = rows' k) → ∀ j, F rows j = F rows' j) :
    (∫ rows in s, F rows (rows n) ∂rowLaw p) =
      ∫ rows in s, ∑ j, rowWeight (rowBefore p rows n) j * F rows j ∂rowLaw p := by
  classical
  have hs' : MeasurableSet s := rowHistory.le n _ hs
  obtain ⟨t, _, hst⟩ := (show ∃ t : Set (Fin n → Row),
    MeasurableSet t ∧ observedRows n ⁻¹' t = s from hs)
  let g := fun (j : Row) (r : Fin n → Row) => t.indicator (fun r => F (extendObservedRows r) j) r
  have hg (rows : ℕ → Row) (j : Row) :
      g j (observedRows n rows) = s.indicator (fun rows => F rows j) rows := by
    have he := hF (extendObservedRows (observedRows n rows)) rows
      (fun k hk => extendObservedRows_apply rows hk) j
    rw [← hst]
    by_cases h : observedRows n rows ∈ t <;> simp [g, Set.indicator, h, he]
  have hsi (j : Row) : IntegrableOn
      (fun rows => F rows j * (if rows n = j then (1 : ℝ) else 0)) s (rowLaw p) := by
    apply Integrable.integrableOn
    apply observation_integrable p (n := n + 1)
    intro rows rows' h
    rw [hF rows rows' (fun k hk => h k (Nat.lt_succ_of_lt hk)) j, h n (Nat.lt_succ_self n)]
  have hwi (j : Row) : IntegrableOn
      (fun rows => rowWeight (rowBefore p rows n) j * F rows j) s (rowLaw p) := by
    apply Integrable.integrableOn
    apply observation_integrable p (n := n)
    intro rows rows' h
    rw [rowBefore_eq_of_observedRows_eq p rows rows' h, hF rows rows' h j]
  have hj (j : Row) :
      (∫ rows in s, F rows j * (if rows n = j then (1 : ℝ) else 0) ∂rowLaw p) =
        ∫ rows in s, rowWeight (rowBefore p rows n) j * F rows j ∂rowLaw p := by
    rw [← integral_indicator hs', ← integral_indicator hs']
    convert rowLaw_next p j n (g j) using 1
    · apply congrArg (fun f : (ℕ → Row) → ℝ => ∫ rows, f rows ∂rowLaw p)
      funext rows
      change _ = g j (observedRows n rows) * _
      rw [hg]
      by_cases h : rows ∈ s <;> simp [Set.indicator, h]
    · apply congrArg (fun f : (ℕ → Row) → ℝ => ∫ rows, f rows ∂rowLaw p)
      funext rows
      change _ = g j (observedRows n rows) * _
      rw [hg]
      by_cases h : rows ∈ s <;> simp [Set.indicator, h, mul_comm]
  have hsum (rows : ℕ → Row) :
      (∑ j, F rows j * (if rows n = j then (1 : ℝ) else 0)) = F rows (rows n) := by
    simp [mul_ite]
  calc
    _ = ∫ rows in s, ∑ j, F rows j * (if rows n = j then (1 : ℝ) else 0) ∂rowLaw p :=
      integral_congr_ae (ae_of_all _ fun rows => (hsum rows).symm)
    _ = ∑ j, ∫ rows in s, F rows j * (if rows n = j then (1 : ℝ) else 0) ∂rowLaw p :=
      integral_finsetSum univ (fun j _ => hsi j)
    _ = ∑ j, ∫ rows in s, rowWeight (rowBefore p rows n) j * F rows j ∂rowLaw p :=
      sum_congr rfl fun j _ => hj j
    _ = _ := (integral_finsetSum univ (fun j _ => hwi j)).symm

/-- From any noncentral physical preparation and any prescribed preceding row,
the critical acting-row law visits states with a uniformly positive squared
component at arbitrarily late times. -/
theorem rowLaw_ae_returns_fixedBand :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (p : Row) (q : Population), physical q → (∃ i, 0 < q i) →
        ∀ᵐ rows ∂rowLaw p, ∀ m : ℕ,
          ∃ n ≥ m, ∃ i, δ ≤ orbit rows q n i := by
  classical
  obtain ⟨L, d, _, hd, hdrift⟩ := critical_correctedHeight_log_drift
  refine ⟨Real.exp (7 - L), Real.exp_pos _, ?_⟩
  intro p q hq hnonzero
  let I : Finset Row := univ.filter fun i => 0 < q i
  have hI : I.Nonempty := by
    obtain ⟨i, hi⟩ := hnonzero
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  have hsupport (rows : ℕ → Row) (n : ℕ) (i : Row) :
      i ∈ I ↔ 0 < orbit rows q n i := by
    simpa only [I, mem_filter, mem_univ, true_and] using
      ((orbit_physical_support rows hq n).2.1 i).symm
  let Y : ℕ → (ℕ → Row) → ℝ :=
    fun n rows => correctedHeight I hI (rowBefore p rows n) (orbit rows q n)
  have hcongr (n : ℕ) (rows rows' : ℕ → Row) (h : ∀ k < n, rows k = rows' k) :
      Y n rows = Y n rows' := by
    dsimp only [Y]
    rw [rowBefore_eq_of_observedRows_eq p rows rows' h, orbit_eq_of_observedRows_eq q rows rows' h]
  have hYa : StronglyAdapted rowHistory Y := fun n =>
    observation_stronglyMeasurable (hcongr n)
  have hYpos n rows : 1 ≤ Y n rows :=
    correctedHeight_ge_one I hI _ (orbit_physical_support rows hq n).1
      fun i hi => (hsupport rows n i).mp hi
  have hZi (n : ℕ) : Integrable (fun rows => Real.log (Y n rows)) (rowLaw p) :=
    observation_integrable p fun rows rows' h => congrArg Real.log (hcongr n rows rows' h)
  have hCi (n : ℕ) : Integrable (fun rows => d / (Y n rows) ^ 2) (rowLaw p) :=
    observation_integrable p fun rows rows' h => congrArg (fun y => d / y ^ 2) (hcongr n rows rows' h)
  have hstep (n : ℕ) (s : Set (ℕ → Row)) (hs : MeasurableSet[rowHistory n] s)
      (hband : ∀ rows ∈ s, L < Y n rows) :
      (∫ rows in s, Real.log (Y (n + 1) rows) + d / (Y n rows) ^ 2 ∂rowLaw p) ≤
        ∫ rows in s, Real.log (Y n rows) ∂rowLaw p := by
    let F := fun (rows : ℕ → Row) j =>
      Real.log (correctedHeight I hI j (beat j (orbit rows q n)))
    have hF (rows rows' : ℕ → Row) (h : ∀ k < n, rows k = rows' k) (j : Row) :
        F rows j = F rows' j :=
      congrArg (fun q' => Real.log (correctedHeight I hI j (beat j q')))
        (orbit_eq_of_observedRows_eq q rows rows' h)
    rw [integral_add (hZi (n + 1)).integrableOn (hCi n).integrableOn]
    change (∫ rows in s, F rows (rows n) ∂rowLaw p) +
      (∫ rows in s, d / (Y n rows) ^ 2 ∂rowLaw p) ≤ _
    have hWi : Integrable (fun rows =>
        ∑ j, rowWeight (rowBefore p rows n) j * F rows j) (rowLaw p) := by
      apply observation_integrable p (n := n)
      intro rows rows' h
      simp only [rowBefore_eq_of_observedRows_eq p rows rows' h, hF rows rows' h]
    rw [integral_next_row_on_history p n s hs F hF,
      ← integral_add hWi.integrableOn (hCi n).integrableOn]
    apply setIntegral_mono_on (hWi.add (hCi n)).integrableOn
      (hZi n).integrableOn (rowHistory.le n _ hs)
    intro rows hrows
    exact hdrift I hI _ _ (orbit_physical_support rows hq n).1
      (hsupport rows n) (hband rows hrows)
  filter_upwards [ae_returns_fixedBand_of_log_drift hd hYa hYpos hZi hstep] with rows hrows
  intro m
  obtain ⟨n, hmn, hn⟩ := hrows m
  obtain ⟨i, _, hi⟩ := exists_component_ge_of_correctedHeight_le I hI _
    (fun i hi => (hsupport rows n i).mp hi) hn
  exact ⟨n, hmn, i, hi⟩

end

end D5.S3.Quantum.AURICOmega.LabelledQubit
