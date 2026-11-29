/- GID: D5/S3/Combinatorics/Graph/Walks/Q61Rotation/PartitionedRotationSlack
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Walks/Q61Rotation/PartitionedRotationSlack
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic]
   utility: none
   digest: Integrated Bellman slack and endpoint mismatch bounds for partitioned rotations. -/
import OmegaBuild.Commands
import D5.S3.Combinatorics.Graph.Walks.Q61CriticalPotential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

compile_only_with_mathlib

/-! The real integral argument applied to the one-step inequalities from
`Q61CriticalPotential.feasible_iff` in the translated phase coordinate. -/

open Set MeasureTheory
open scoped BigOperators

namespace Q61PartitionedRotationSlack

noncomputable section

/-- Consecutive closed cells with their center gains and physical durations. -/
structure Cells (lo hi : ℝ) where
  count : ℕ
  count_pos : 0 < count
  cut : ℕ → ℝ
  first : cut 0 = lo
  last : cut count = hi
  increasing : ∀ i < count, cut i < cut (i + 1)
  tau : ℕ → ℝ
  ell : ℕ → ℝ
  ell_pos : ∀ i < count, 0 < ell i

namespace Cells

variable {lo hi : ℝ} (p : Cells lo hi)

def width (i : ℕ) : ℝ := p.cut (i + 1) - p.cut i

def durationMass : ℝ := ∑ i ∈ Finset.range p.count, p.width i * p.ell i

def gainMass : ℝ := ∑ i ∈ Finset.range p.count, p.width i * p.tau i

def slack (d c : ℝ) (h : ℝ → ℝ) (i : ℕ) (x : ℝ) : ℝ :=
  c * p.ell i - p.tau i + h x - h (x + d)

def area (d c : ℝ) (h : ℝ → ℝ) (i : ℕ) : ℝ :=
  ∫ x in (p.cut i)..(p.cut (i + 1)), p.slack d c h i x

def totalSlack (d c : ℝ) (h : ℝ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range p.count, p.area d c h i

def NonnegativeSlack (d c : ℝ) (h : ℝ → ℝ) : Prop :=
  ∀ i < p.count, ∀ x ∈ Icc (p.cut i) (p.cut (i + 1)), 0 ≤ p.slack d c h i x

theorem durationMass_pos : 0 < p.durationMass := by
  have hterm (i : ℕ) (hi : i < p.count) : 0 < p.width i * p.ell i :=
    mul_pos (sub_pos.mpr (p.increasing i hi)) (p.ell_pos i hi)
  exact (hterm 0 p.count_pos).trans_le
    (Finset.single_le_sum (fun i hi => (hterm i (Finset.mem_range.mp hi)).le)
      (Finset.mem_range.mpr p.count_pos))

private theorem continuous_slack {h : ℝ → ℝ} (hh : Continuous h) (d c : ℝ) (i : ℕ) :
    Continuous (p.slack d c h i) :=
  (continuous_const.add hh).sub (hh.comp (continuous_id.add continuous_const))

private theorem lipschitz_slack {h : ℝ → ℝ} (hh : LipschitzWith (1 / 2) h)
    (d c : ℝ) (i : ℕ) : LipschitzWith 1 (p.slack d c h i) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hxy := hh.dist_le_mul x y
  have hshift := hh.dist_le_mul (x + d) (y + d)
  simp only [Real.dist_eq, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at hxy hshift
  rw [show x + d - (y + d) = x - y by ring] at hshift
  simp only [Real.dist_eq, NNReal.coe_one, one_mul]
  calc
    |p.slack d c h i x - p.slack d c h i y| = |(h x - h y) - (h (x + d) - h (y + d))| := by
      congr 1
      unfold slack
      ring
    _ ≤ |h x - h y| + |h (x + d) - h (y + d)| := by
      simpa only [sub_eq_add_neg, abs_neg] using
        abs_add_le (h x - h y) (-(h (x + d) - h (y + d)))
    _ ≤ |x - y| := by linarith only [hxy, hshift]

theorem totalSlack_eq {h : ℝ → ℝ} (hh : Continuous h) (d c : ℝ) :
    p.totalSlack d c h = c * p.durationMass - p.gainMass +
      (∫ x in lo..hi, h x) - (∫ x in (lo + d)..(hi + d), h x) := by
  have hunshifted := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (a := p.cut) (n := p.count) (fun i _ => hh.intervalIntegrable (p.cut i) (p.cut (i + 1)))
  have hshifted := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (a := fun i => p.cut i + d) (n := p.count)
    (fun i _ => hh.intervalIntegrable (p.cut i + d) (p.cut (i + 1) + d))
  rw [p.first, p.last] at hunshifted
  simp only [p.first, p.last] at hshifted
  calc
    p.totalSlack d c h = ∑ i ∈ Finset.range p.count,
        (c * (p.width i * p.ell i) - p.width i * p.tau i +
          (∫ x in (p.cut i)..(p.cut (i + 1)), h x) -
          (∫ x in (p.cut i + d)..(p.cut (i + 1) + d), h x)) := by
      apply Finset.sum_congr rfl
      intro i _
      have hc : Continuous (fun _ : ℝ => c * p.ell i - p.tau i) := continuous_const
      have ht : Continuous (fun x => h (x + d)) := hh.comp (continuous_id.add continuous_const)
      have hsum : IntervalIntegrable (fun x => c * p.ell i - p.tau i + h x)
          volume (p.cut i) (p.cut (i + 1)) := (hc.add hh).intervalIntegrable _ _
      unfold area slack
      rw [intervalIntegral.integral_sub hsum (ht.intervalIntegrable _ _),
        intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hh.intervalIntegrable _ _),
        intervalIntegral.integral_const, intervalIntegral.integral_comp_add_right, smul_eq_mul]
      unfold width
      ring
    _ = _ := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        durationMass, gainMass, hunshifted, hshifted]

theorem area_nonneg {d c : ℝ} {h : ℝ → ℝ} (hs : p.NonnegativeSlack d c h)
    {i : ℕ} (hi : i < p.count) : 0 ≤ p.area d c h i :=
  intervalIntegral.integral_nonneg (p.increasing i hi).le (hs i hi)

theorem totalSlack_nonneg {d c : ℝ} {h : ℝ → ℝ} (hs : p.NonnegativeSlack d c h) :
    0 ≤ p.totalSlack d c h :=
  Finset.sum_nonneg fun i hi => p.area_nonneg hs (Finset.mem_range.mp hi)

theorem slack_eq_zero_of_totalSlack_eq_zero {d c : ℝ} {h : ℝ → ℝ} (hh : Continuous h)
    (hs : p.NonnegativeSlack d c h) (ht : p.totalSlack d c h = 0)
    {i : ℕ} (hi : i < p.count) {x : ℝ} (hx : x ∈ Icc (p.cut i) (p.cut (i + 1))) :
    p.slack d c h i x = 0 := by
  have hle : p.area d c h i ≤ p.totalSlack d c h :=
    Finset.single_le_sum (fun j hj => p.area_nonneg hs (Finset.mem_range.mp hj))
      (Finset.mem_range.mpr hi)
  apply le_antisymm _ (hs i hi x hx)
  by_contra! hpos
  have harea : 0 < p.area d c h i :=
    intervalIntegral.integral_pos (p.increasing i hi) (p.continuous_slack hh d c i).continuousOn
      (fun y hy => hs i hi y (Ioc_subset_Icc_self hy)) ⟨x, hx, hpos⟩
  linarith only [hle, harea, ht]

theorem adjacent_centered_eq {d c : ℝ} {h : ℝ → ℝ} (hh : Continuous h)
    (hs : p.NonnegativeSlack d c h) (ht : p.totalSlack d c h = 0)
    {i : ℕ} (hi : i + 1 < p.count) :
    p.tau i - c * p.ell i = p.tau (i + 1) - c * p.ell (i + 1) := by
  have hi' : i < p.count := (Nat.lt_succ_self i).trans hi
  have hleft := p.slack_eq_zero_of_totalSlack_eq_zero hh hs ht hi'
    (x := p.cut (i + 1)) ⟨(p.increasing i hi').le, le_rfl⟩
  have hright := p.slack_eq_zero_of_totalSlack_eq_zero hh hs ht hi
    (x := p.cut (i + 1)) ⟨le_rfl, (p.increasing (i + 1) hi).le⟩
  unfold slack at hleft hright
  linarith only [hleft, hright]

end Cells

section Rotation

variable {W a : ℝ} (plus : Cells 0 (W - a)) (minus : Cells (W - a) W)

def weightedDuration : ℝ := plus.durationMass + minus.durationMass

def rotationRate : ℝ := (plus.gainMass + minus.gainMass) / weightedDuration plus minus

theorem sum_integral_slack {h : ℝ → ℝ} (hh : Continuous h) (c : ℝ) :
    plus.totalSlack a c h + minus.totalSlack (a - W) c h =
      (c - rotationRate plus minus) * weightedDuration plus minus := by
  have hsource := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hh.intervalIntegrable 0 (W - a)) (hh.intervalIntegrable (W - a) W)
  have htarget := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hh.intervalIntegrable 0 a) (hh.intervalIntegrable a W)
  have hD : 0 < weightedDuration plus minus := add_pos plus.durationMass_pos minus.durationMass_pos
  have hv : rotationRate plus minus * weightedDuration plus minus = plus.gainMass + minus.gainMass :=
    (div_mul_cancel₀ _ hD.ne')
  rw [plus.totalSlack_eq hh, minus.totalSlack_eq hh, zero_add,
    show W - a + a = W by ring, show W - a + (a - W) = 0 by ring,
    show W + (a - W) = a by ring, sub_mul, hv]
  unfold weightedDuration
  rw [mul_add]
  linarith only [hsource, htarget]

theorem rotationRate_le {h : ℝ → ℝ} (hh : Continuous h) {c : ℝ}
    (hp : plus.NonnegativeSlack a c h) (hm : minus.NonnegativeSlack (a - W) c h) :
    rotationRate plus minus ≤ c := by
  have hD : 0 < weightedDuration plus minus := add_pos plus.durationMass_pos minus.durationMass_pos
  have hs := add_nonneg (plus.totalSlack_nonneg hp) (minus.totalSlack_nonneg hm)
  rw [sum_integral_slack plus minus hh] at hs
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hs hD)

theorem totalSlacks_eq_zero_at_rotationRate {h : ℝ → ℝ} (hh : Continuous h)
    (hp : plus.NonnegativeSlack a (rotationRate plus minus) h)
    (hm : minus.NonnegativeSlack (a - W) (rotationRate plus minus) h) :
    plus.totalSlack a (rotationRate plus minus) h = 0 ∧
      minus.totalSlack (a - W) (rotationRate plus minus) h = 0 := by
  have he := sum_integral_slack plus minus hh (rotationRate plus minus)
  rw [sub_self, zero_mul] at he
  have hp' := plus.totalSlack_nonneg hp
  have hm' := minus.totalSlack_nonneg hm
  exact ⟨by linarith only [he, hp', hm'], by linarith only [he, hp', hm']⟩

end Rotation

private theorem area_ge_on_subinterval {f : ℝ → ℝ} {l u s t m : ℝ}
    (hf : Continuous f) (hn : ∀ x ∈ Icc l u, 0 ≤ f x)
    (hls : l ≤ s) (hst : s ≤ t) (htu : t ≤ u) (hm : ∀ x ∈ Icc s t, m ≤ f x) :
    m * (t - s) ≤ ∫ x in l..u, f x := by
  have hleft := intervalIntegral.integral_nonneg (μ := volume) hls (fun x hx => hn x ⟨hx.1, hx.2.trans (hst.trans htu)⟩)
  have hright := intervalIntegral.integral_nonneg (μ := volume) htu (fun x hx => hn x ⟨(hls.trans hst).trans hx.1, hx.2⟩)
  have hsplitLeft := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf.intervalIntegrable l s) (hf.intervalIntegrable s t)
  have hsplitRight := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf.intervalIntegrable l t) (hf.intervalIntegrable t u)
  have hmiddle := intervalIntegral.integral_mono_on (μ := volume) hst
    ((continuous_const : Continuous (fun _ : ℝ => m)).intervalIntegrable s t)
    (hf.intervalIntegrable s t) hm
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm (t - s)] at hmiddle
  linarith only [hleft, hright, hsplitLeft, hsplitRight, hmiddle]

private theorem endpoint_area {f : ℝ → ℝ} {l u δ : ℝ}
    (hf : LipschitzWith 1 f) (hlu : l ≤ u) (hδ : 0 ≤ δ) (hn : ∀ x ∈ Icc l u, 0 ≤ f x) :
    (δ ≤ f l → δ / 2 * min (u - l) (δ / 2) ≤ ∫ x in l..u, f x) ∧
    (δ ≤ f u → δ / 2 * min (u - l) (δ / 2) ≤ ∫ x in l..u, f x) := by
  let r := min (u - l) (δ / 2)
  have hr : 0 ≤ r := le_min (sub_nonneg.mpr hlu) (div_nonneg hδ (by norm_num))
  have hrw : r ≤ u - l := min_le_left _ _
  have hrd : r ≤ δ / 2 := min_le_right _ _
  constructor
  · intro hfl
    have hm (x : ℝ) (hx : x ∈ Icc l (l + r)) : δ / 2 ≤ f x := by
      have hd := hf.dist_le_mul x l
      simp only [Real.dist_eq, NNReal.coe_one, one_mul, abs_of_nonneg (sub_nonneg.mpr hx.1)] at hd
      linarith only [(abs_le.mp hd).1, hx.2, hrd, hfl]
    have ha := area_ge_on_subinterval hf.continuous hn (le_refl l)
      (show l ≤ l + r by linarith only [hr]) (show l + r ≤ u by linarith only [hrw]) hm
    rwa [show l + r - l = r by ring] at ha
  · intro hfu
    have hm (x : ℝ) (hx : x ∈ Icc (u - r) u) : δ / 2 ≤ f x := by
      have hd := hf.dist_le_mul x u
      simp only [Real.dist_eq, NNReal.coe_one, one_mul, abs_of_nonpos (sub_nonpos.mpr hx.2)] at hd
      linarith only [(abs_le.mp hd).1, hx.1, hrd, hfu]
    have ha := area_ge_on_subinterval hf.continuous hn (show l ≤ u - r by linarith only [hrw])
      (show u - r ≤ u by linarith only [hr]) (le_refl u) hm
    rwa [show u - (u - r) = r by ring] at ha

/-- At a shared cut, the cell with the larger endpoint slack pays the area bound. -/
theorem Cells.cut_mismatch_bound {lo hi d c : ℝ} (p : Cells lo hi) {h : ℝ → ℝ}
    (hh : LipschitzWith (1 / 2) h) (hs : p.NonnegativeSlack d c h)
    {i : ℕ} (hi : i + 1 < p.count) :
    let x := p.cut (i + 1)
    let δ := |p.slack d c h i x - p.slack d c h (i + 1) x|
    (δ ≤ p.slack d c h i x ∧ δ / 2 * min (p.width i) (δ / 2) ≤ p.area d c h i) ∨
      (δ ≤ p.slack d c h (i + 1) x ∧
        δ / 2 * min (p.width (i + 1)) (δ / 2) ≤ p.area d c h (i + 1)) := by
  let x := p.cut (i + 1)
  let δ := |p.slack d c h i x - p.slack d c h (i + 1) x|
  change (δ ≤ p.slack d c h i x ∧ _) ∨ (δ ≤ p.slack d c h (i + 1) x ∧ _)
  have hi' : i < p.count := (Nat.lt_succ_self i).trans hi
  have hleft := hs i hi' x ⟨(p.increasing i hi').le, le_rfl⟩
  have hright := hs (i + 1) hi x ⟨le_rfl, (p.increasing (i + 1) hi).le⟩
  rcases le_total (p.slack d c h (i + 1) x) (p.slack d c h i x) with hle | hle
  · have hδ : δ ≤ p.slack d c h i x := by
      dsimp only [δ]
      rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      linarith only [hright]
    exact Or.inl ⟨hδ, (endpoint_area (p.lipschitz_slack hh d c i) (p.increasing i hi').le
      (abs_nonneg _) (hs i hi')).2 hδ⟩
  · have hδ : δ ≤ p.slack d c h (i + 1) x := by
      dsimp only [δ]
      rw [abs_of_nonpos (sub_nonpos.mpr hle)]
      linarith only [hleft]
    exact Or.inr ⟨hδ, (endpoint_area (p.lipschitz_slack hh d c (i + 1)) (p.increasing (i + 1) hi).le
      (abs_nonneg _) (hs (i + 1) hi)).1 hδ⟩

open Q61CriticalPotential Q61ExactMarkedTwoState in
/-- Actual uncut min-plus steps give nonnegative slack in a lifted cell chart. -/
theorem Cells.nonnegativeSlack_of_subsolution {S : Type*} {lo hi R c d : ℝ}
    (p : Cells lo hi) {A : S → Payoff₂} {ell : S → ℝ} {h : ℝ → ℝ}
    (hsub : Subsolution A ell R c h) (lift : ℝ → ℝ) (label : ℕ → S)
    (parameters : ∀ i < p.count, p.ell i = ell (label i) ∧ p.tau i = Q61ExactMarkedTwoState.tau (A (label i)))
    (uncut : ∀ i < p.count, ∀ x ∈ Icc (p.cut i) (p.cut (i + 1)),
      lift x ∈ strip R ∧ lift x ∈ zeroPenaltyInterval (A (label i)) ∧
        wordPhase A (lift x) [label i] = lift (x + d)) :
    p.NonnegativeSlack d c (h ∘ lift) := by
  intro i hi x hx
  obtain ⟨hstrip, hguard, hphase⟩ := uncut i hi x hx
  obtain ⟨hduration, hgain⟩ := parameters i hi
  have hs := hsub (label i) (lift x) hstrip
  rw [uncut_step_gain hguard, hphase, ← hduration] at hs
  unfold Cells.slack
  dsimp only [Function.comp_apply]
  rw [hgain]
  linarith only [hs]

end

end Q61PartitionedRotationSlack
