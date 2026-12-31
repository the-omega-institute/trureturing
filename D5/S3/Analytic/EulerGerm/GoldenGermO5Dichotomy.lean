/- GID: D5/S3/Analytic/EulerGerm/GoldenGermO5Dichotomy
   generality: I
   mirror-B: D5/B/S3/Analytic/EulerGerm/GoldenGermO5Dichotomy
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Off-line zero order and isolated changes of values of the golden Euler germ. -/

import D5.S3.Analytic.EulerGerm.GoldenGermCriticalStripZeros
import D5.S3.Analytic.GermWindow.GermZeroCertificate

/-! The punctured germ forces positive order, while isolated values can be reassigned. -/

noncomputable section

namespace D5.S3.Analytic.EulerGerm.GoldenGermO5Dichotomy

open D5.S3.Analytic.GoldenEulerBeta GoldenLocalFactor GermProductAnalytic
open D5.S3.Analytic.GermWindow.GermZeroCertificateReduction
open D5.S3.Analytic.GermWindow.GermZeroCertificate
open GoldenGermContinuation GoldenGermCriticalStripZeros Filter Topology
open scoped goldenRatio

open private goldenRatio_gt_eight_fifths from D5.S3.Analytic.GoldenEulerBeta

local notation "U" => (Set.ofPred (fun s : ℂ => 0 < Complex.re s))
local notation "a" => (1 / φ ^ 2 : ℝ)
local notation "b" => (1 / (2 * φ ^ 3) : ℝ)
local notation "l" => (1 / (2 * φ ^ 2) : ℝ)
local notation "G" => (fun s : ℂ => ∏' p : Nat.Primes, germLocalFactor s p)
local notation "P" => (fun s : ℂ => ∏' p : ℕ, ite (Nat.Prime p)
  (∑' v : ℕ, (p : ℂ) ^ (-s * (o5Beta v : ℂ))) 1)

-- The reindexing in the anonymous example of GoldenGermContinuation works at every s.
private theorem reindex (s : ℂ) : G s = P s := by
  refine (tprod_subtype {p : ℕ | p.Prime} (germLocalFactor s)).trans ?_
  refine tprod_congr fun p => ?_
  by_cases hp : p.Prime <;> simp [Set.mulIndicator, hp, germLocalFactor]

private theorem location {z : ℂ} (hz : z ∈ Metric.ball c (1 / 10 ^ 8)) :
    b < z.re ∧ l < z.re ∧ z.re < a ∧ z.im ≠ 0 := by
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have hr := abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt hz)
  have hi := (abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt hz)).1
  rw [Complex.sub_re] at hr
  rw [Complex.sub_im] at hi
  norm_num [c] at hr hi
  have hline : l < z.re := by
    refine lt_trans ?_ (by linarith : 1 / 5 < z.re)
    refine one_div_lt_one_div_of_lt (by norm_num) ?_
    rw [Real.goldenRatio_sq]
    linarith [goldenRatio_gt_eight_fifths]
  refine ⟨lt_trans ?_ hline, hline, ?_, ne_of_gt (by linarith)⟩
  · exact one_div_lt_one_div_of_lt (by positivity)
      (mul_lt_mul_of_pos_left (pow_lt_pow_right₀ Real.one_lt_goldenRatio (by decide)) two_pos)
  · refine lt_trans (by linarith : z.re < 1 / 3) ?_
    refine one_div_lt_one_div_of_lt (by positivity) ?_
    rw [Real.goldenRatio_sq]
    linarith [Real.goldenRatio_lt_two]

private theorem finite_order {Z : ℂ → ℂ} (hm : MeromorphicOn Z U)
    (he : ∀ s : ℂ, a < s.re → Z s = G s) {w : ℂ} (hw : 0 < w.re) :
    meromorphicOrderAt Z w ≠ ⊤ := by
  have hp := (golden_germ_real_axis_singularities Z
    (fun s hs => hm s (lt_trans (by positivity : 0 < 1 / φ ^ 4) hs)) he).2.1
  have hx : 1 / (φ : ℂ) ^ 3 ∈ U := by
    change 0 < (1 / (φ : ℂ) ^ 3).re
    rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
    positivity
  apply hm.meromorphicOrderAt_ne_top_of_isPreconnected
    (convex_halfSpace_re_gt 0).isPreconnected hx hw
  exact fun h => (WithTop.coe_lt_top (-1 : ℤ)).ne (hp.symm.trans h)

/-- One point defeats order localization for all continuations. Continuity there suffices
for the value obstruction, and normal form there suffices even with an analyticity guard. -/
theorem golden_germ_meromorphic_offline_zero :
    ∃ z ∈ Metric.ball c (1 / 10 ^ 8), germLocalFactor z 2 = 0 ∧
      b < z.re ∧ l < z.re ∧ z.re < a ∧ z.re ≠ l ∧ z.im ≠ 0 ∧
      ∀ Z : ℂ → ℂ, MeromorphicOn Z U →
      ((∀ s : ℂ, a < s.re → Z s = G s) ∨ (∀ s : ℂ, a < s.re → Z s = P s)) →
      0 < meromorphicOrderAt Z z ∧ meromorphicOrderAt Z z ≠ ⊤ ∧
      Tendsto Z (𝓝[≠] z) (𝓝 0) ∧
      (ContinuousAt Z z → Z z = 0) ∧
      (MeromorphicNFAt Z z → AnalyticAt ℂ Z z ∧ Z z = 0) ∧
      (¬ ∀ w : ℂ, b < w.re → w.re < a → 0 < meromorphicOrderAt Z w → w.re = l) ∧
      (ContinuousAt Z z →
        ¬ ∀ w : ℂ, b < w.re → w.re < a → ContinuousAt Z w → Z w = 0 → w.re = l) ∧
      (MeromorphicNFAt Z z →
        ¬ ∀ w : ℂ, b < w.re → w.re < a → AnalyticAt ℂ Z w → Z w = 0 → w.re = l) := by
  obtain ⟨z, hz, h₂⟩ := germLocalFactor_two_has_zero_near_candidate
  obtain ⟨hb, hl, ha, hi⟩ := location hz
  refine ⟨z, hz, h₂, hb, hl, ha, hl.ne', hi, ?_⟩
  intro Z hm hagree
  have he : ∀ s : ℂ, a < s.re → Z s = G s :=
    hagree.elim id fun h s hs => (h s hs).trans (reindex s).symm
  let N := toMeromorphicNFOn Z U
  have hn : MeromorphicNFOn N U := meromorphicNFOn_toMeromorphicNFOn _ _
  have en (s : ℂ) (hs : a < s.re) : N s = G s := by
    have hv : IsOpen {w : ℂ | a < w.re} := isOpen_lt continuous_const Complex.continuous_re
    have hnear : Z =ᶠ[𝓝 s] G := (hv.eventually_mem hs).mono fun w hw => he w hw
    have hnf := (meromorphicNFAt_congr hnear).mpr
      (germProduct_analyticOnNhd s hs).meromorphicNFAt
    have hu : s ∈ U := lt_trans (by positivity : 0 < a) hs
    unfold N
    rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hm hu, toMeromorphicNFAt_eq_self.mpr hnf]
    exact he s hs
  obtain ⟨han, hiff⟩ := (golden_germ_critical_halfplane_zeros N
    (fun _ hs => hn (lt_trans (by positivity : 0 < 1 / φ ^ 4) hs)) en).1 z hl.le hi
  have hzero := hiff.mpr (.inr (.inr (.inl h₂)))
  have hu : 0 < z.re := lt_trans (by positivity : 0 < l) hl
  have hlim : Tendsto Z (𝓝[≠] z) (𝓝 0) := by
    rw [← hzero]
    exact han.continuousAt.continuousWithinAt.tendsto.congr'
      (hm.toMeromorphicNFOn_eq_self_on_nhdsNE hu)
  have ho := (tendsto_zero_iff_meromorphicOrderAt_pos (hm z hu)).mp hlim
  have hc (h : ContinuousAt Z z) : Z z = 0 :=
    tendsto_nhds_unique h.continuousWithinAt.tendsto hlim
  have hf (h : MeromorphicNFAt Z z) : AnalyticAt ℂ Z z ∧ Z z = 0 := by
    have ht := h.meromorphicOrderAt_nonneg_iff_analyticAt.mp ho.le
    exact ⟨ht, hc ht.continuousAt⟩
  exact ⟨ho, finite_order hm he hu, hlim, hc, hf, fun h => hl.ne' (h z hb ha ho),
    fun h q => hl.ne' (q z hb ha h (hc h)),
    fun h q => hl.ne' (q z hb ha (hf h).1 (hf h).2)⟩

/-- Replace every off-line zero value of the normal representative in the open band.
The order at each changed point distinguishes analytic zeros from poles. -/
theorem golden_germ_bare_meromorphic_o5_evasion :
    ∃ Z : ℂ → ℂ, MeromorphicOn Z U ∧
      (∀ s : ℂ, a < s.re → Z s = G s ∧ Z s = P s) ∧
      (∀ s : ℂ, b < s.re → s.re < a → Z s = 0 → s.re = l) ∧
      ∃ N : ℂ → ℂ, MeromorphicNFOn N U ∧ (∀ s : ℂ, a < s.re → N s = G s) ∧
        (∀ w : ℂ, 0 < w.re → meromorphicOrderAt N w ≠ ⊤ ∧
          (∀ᶠ u in 𝓝[≠] w, N u ≠ 0) ∧ Z =ᶠ[𝓝[≠] w] N ∧
          meromorphicOrderAt Z w = meromorphicOrderAt N w) ∧
        (∀ w : ℂ, Z w = if b < w.re ∧ w.re < a ∧ w.re ≠ l ∧ N w = 0 then 1 else N w) ∧
        (∀ w : ℂ, b < w.re → w.re < a → w.re ≠ l → N w = 0 →
          Z w = 1 ∧ meromorphicOrderAt Z w ≠ ⊤ ∧ meromorphicOrderAt Z w ≠ 0 ∧
          (0 < meromorphicOrderAt Z w ↔ AnalyticAt ℂ N w) ∧
          ¬ ContinuousAt Z w ∧ ¬ AnalyticAt ℂ Z w) ∧
        ∃ z ∈ Metric.ball c (1 / 10 ^ 8), germLocalFactor z 2 = 0 ∧
          b < z.re ∧ l < z.re ∧ z.re < a ∧ z.im ≠ 0 ∧ N z = 0 ∧ Z z = 1 ∧
          0 < meromorphicOrderAt Z z ∧ meromorphicOrderAt Z z ≠ ⊤ ∧
          ¬ ContinuousAt Z z ∧ ¬ AnalyticAt ℂ Z z := by
  obtain ⟨N, hm, hn, he, _⟩ := golden_germ_continuation
  let Z (w : ℂ) := if b < w.re ∧ w.re < a ∧ w.re ≠ l ∧ N w = 0 then 1 else N w
  have iso (w : ℂ) (hw : 0 < w.re) : ∀ᶠ u in 𝓝[≠] w, N u ≠ 0 :=
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hm w hw)).mp (finite_order hm he hw)
  have near (w : ℂ) (hw : 0 < w.re) : Z =ᶠ[𝓝[≠] w] N := by
    filter_upwards [iso w hw] with u hu
    simp [Z, hu]
  have hz : MeromorphicOn Z U := fun w hw => (hm w hw).congr (near w hw).symm
  have changeValue (w : ℂ) (hb : b < w.re) (ha : w.re < a) (hl : w.re ≠ l) (h : N w = 0) :
      Z w = 1 ∧ meromorphicOrderAt Z w ≠ ⊤ ∧ meromorphicOrderAt Z w ≠ 0 ∧
      (0 < meromorphicOrderAt Z w ↔ AnalyticAt ℂ N w) ∧
      ¬ ContinuousAt Z w ∧ ¬ AnalyticAt ℂ Z w := by
    have hw : 0 < w.re := lt_trans (by positivity : 0 < b) hb
    have hv : Z w = 1 := by
      unfold Z
      exact ite_eq_left ⟨hb, ha, hl, h⟩
    have heq := meromorphicOrderAt_congr (near w hw)
    have hne : meromorphicOrderAt Z w ≠ 0 :=
      fun e => ((hn hw).meromorphicOrderAt_eq_zero_iff.mp (heq.symm.trans e)) h
    have hnc : ¬ ContinuousAt Z w := fun hc =>
      hne ((tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero (hz w hw)).mp
        ⟨Z w, by rw [hv]; exact one_ne_zero, hc.continuousWithinAt.tendsto⟩)
    refine ⟨hv, fun e => finite_order hm he hw (heq.symm.trans e), hne, ?_, hnc,
      fun h' => hnc h'.continuousAt⟩
    rw [← (hn hw).meromorphicOrderAt_nonneg_iff_analyticAt, ← heq]
    exact ⟨le_of_lt, fun hle => lt_of_le_of_ne hle hne.symm⟩
  refine ⟨Z, hz, ?_, ?_, N, hn, he, ?_, fun _ => rfl, changeValue, ?_⟩
  · intro s hs
    have e : Z s = G s := by
      unfold Z
      rw [ite_eq_right (fun h => hs.not_gt h.2.1)]
      exact he s hs
    exact ⟨e, e.trans (reindex s)⟩
  · intro s hb ha h
    by_contra hl
    by_cases h0 : N s = 0
    · exact one_ne_zero ((changeValue s hb ha hl h0).1.symm.trans h)
    · unfold Z at h
      rw [ite_eq_right (fun e => h0 e.2.2.2)] at h
      exact h0 h
  · intro w hw
    exact ⟨finite_order hm he hw, iso w hw, near w hw, meromorphicOrderAt_congr (near w hw)⟩
  · obtain ⟨z, hball, h₂, hb, hl, ha, hne, hi, hall⟩ := golden_germ_meromorphic_offline_zero
    have hw : 0 < z.re := lt_trans (by positivity : 0 < b) hb
    obtain ⟨han, hzero⟩ := (hall N hm (.inl he)).2.2.2.2.1 (hn hw)
    obtain ⟨hv, hf, _, hp, hc, hd⟩ := changeValue z hb ha hne hzero
    exact ⟨z, hball, h₂, hb, hl, ha, hi, hzero, hv, hp.mpr han, hf, hc, hd⟩

end D5.S3.Analytic.EulerGerm.GoldenGermO5Dichotomy
