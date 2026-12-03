/- GID: D5/S3/Observer/Conditioning/LogScaleCountInversion
   generality: G
   mirror-B: D5/B/S3/Observer/Conditioning/LogScaleCountInversion
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Uniform local counts invert to the total displacement of an index block and a vanishing bound on every adjacent gap in it. -/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic

noncomputable section
namespace D5.S3.Observer.Conditioning.LogScaleCountInversion
open Filter Topology

/-- The height of occurrence h relative to a starting index, and the inclusive counting function. -/
structure Window where
  displacement : ℕ → ℝ
  count : ℝ → ℝ
  nonnegative : ∀ j, 0 ≤ displacement j
  brackets : ∀ j : ℕ, ∀ a : ℝ, 0 ≤ a → (displacement j ≤ a ↔ (j : ℝ) ≤ count a)

/-- Subsequent indexed heights and their common local intensity, in a family of finite blocks. -/
structure Scan where
  input : ℕ → ℕ → Window
  last : ℕ → ℕ
  intensity : ℕ → ℝ

/-- The total displacement from the initial occurrence to the selected end index. -/
def observed (p : Scan) (n : ℕ) : ℝ := (p.input n 0).displacement (p.last n)

/-- Counts based at every block index approximate intensity times each fixed positive height. -/
def localCounts (p : Scan) : Prop :=
  ∀ a : ℝ, 0 < a → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ k ≤ p.last n,
    |(p.input n k).count a / p.intensity n - a| < ε

private theorem range_at (p : Scan) (scale : ∀ᶠ n in atTop, 0 < p.intensity n)
    (counts : localCounts p) (target : ℝ) (nonneg : 0 ≤ target)
    (index : Tendsto (fun n => (p.last n : ℝ) / p.intensity n) atTop (𝓝 target)) :
    Tendsto (observed p) atTop (𝓝 target) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hp
  have upper := counts (target + ε / 2) (by linarith) (ε / 8) (by linarith)
  have idx := (Metric.tendsto_nhds.mp index) (ε / 8) (by linarith)
  have lower : ∀ᶠ n in atTop, target - ε < observed p n := by
    by_cases near : target < ε
    · exact Filter.Eventually.of_forall fun n => by
        have z := (p.input n 0).nonnegative (p.last n)
        change target - ε < (p.input n 0).displacement (p.last n)
        linarith
    · have aPos : 0 < target - ε / 2 := by linarith
      have lo := counts (target - ε / 2) aPos (ε / 8) (by linarith)
      filter_upwards [lo, idx, scale] with n lo idx hpos
      have obs := (abs_lt.mp (lo 0 (Nat.zero_le _))).2
      rw [Real.dist_eq] at idx
      have ih := (abs_lt.mp idx).1
      have reverse : (p.input n 0).count (target - ε / 2) / p.intensity n <
          (p.last n : ℝ) / p.intensity n := by
        linarith
      have nc := (div_lt_div_iff_of_pos_right hpos).1 reverse
      have bound := (p.input n 0).brackets (p.last n) (target - ε / 2) aPos.le
      have greater : target - ε / 2 < observed p n :=
        lt_of_not_ge fun h => nc.not_ge (bound.1 h)
      linarith
  filter_upwards [upper, idx, lower, scale] with n upper idx lower hpos
  have lo := (abs_lt.mp (upper 0 (Nat.zero_le _))).1
  rw [Real.dist_eq] at idx ⊢
  have ih := (abs_lt.mp idx).2
  have ineq : (p.last n : ℝ) / p.intensity n ≤
      (p.input n 0).count (target + ε / 2) / p.intensity n := by
    linarith
  have atMost := (p.input n 0).brackets (p.last n) (target + ε / 2) (by linarith)
  have bound : observed p n ≤ target + ε / 2 :=
    atMost.2 ((div_le_div_iff_of_pos_right hpos).1 ineq)
  apply abs_lt.mpr
  constructor <;> linarith

/-- Inverting uniform local counts gives the block displacement limit and uniform control of
 every next gap from an index at or before the selected end. -/
theorem count_to_mesh (p : Scan)
    (growing : Tendsto p.intensity atTop atTop) (counts : localCounts p)
    (target : ℝ) (index : Tendsto (fun n => (p.last n : ℝ) / p.intensity n) atTop (𝓝 target)) :
    Tendsto (observed p) atTop (𝓝 target) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ k ≤ p.last n, (p.input n k).displacement 1 < ε := by
  have eventually_one := (tendsto_atTop.1 growing) (1 : ℝ)
  have positive : ∀ᶠ n in atTop, 0 < p.intensity n :=
    eventually_one.mono fun _ h => lt_of_lt_of_le zero_lt_one h
  have nonneg : 0 ≤ target := le_of_tendsto_of_tendsto tendsto_const_nhds index
    (positive.mono fun _ hn => div_nonneg (Nat.cast_nonneg _) hn.le)
  refine ⟨range_at p positive counts target nonneg index, ?_⟩
  intro ε hp
  have obs := counts (ε / 2) (by linarith) (ε / 4) (by linarith)
  have large := (tendsto_atTop.1 growing) (4 / ε)
  filter_upwards [obs, large, positive] with n obs large hpos
  intro k hk
  have low := (abs_lt.mp (obs k hk)).1
  have bound : ε / 4 < (p.input n k).count (ε / 2) / p.intensity n := by linarith
  have inc := (lt_div_iff₀ hpos).1 bound
  have big := (div_le_iff₀ hp).1 large
  have one : (1 : ℝ) ≤ (p.input n k).count (ε / 2) := by nlinarith
  have pass := ((p.input n k).brackets 1 (ε / 2) (by linarith)).2 (by exact_mod_cast one)
  linarith

end D5.S3.Observer.Conditioning.LogScaleCountInversion
