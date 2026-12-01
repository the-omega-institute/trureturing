import D5.S3.Arith.Robin.PriceRecord.FixedPriceMinimizerClock
import Batteries.Tactic.OpenPrivate

/-! The baseline slope has eventually supported minimizing selections. -/

open Filter Real
open scoped Topology
open D5.S3.Arith.Robin.PriceRecord.RealInfimumPrimeBoundary
  (prefixH prefixPrice prefixH_atTop)
open D5.S3.Arith.Robin.PriceRecord.FixedPriceMinimizerClock (IsMinimizer)
open D5.S3.Arith.Robin.PriceRecord.FixedSupportIntegerActivationEnvelope (linearCost)
open private sum_local_minima_isLeast from
  D5.S3.Arith.Robin.PriceRecord.FixedLayerFiniteActivation

example : ∃ (lam : ℕ → ℝ) (a : ℕ → ℕ → ℕ) (l r : ℝ),
    Tendsto (fun P => lam P / prefixPrice P) atTop (𝓝 1) ∧
    (∀ᶠ P : ℕ in atTop, IsMinimizer (Nat.primesLE P) (lam P) (a P)) ∧
    l < sqrt 2 ∧ sqrt 2 < r := by
  classical
  have hprice {P : ℕ} (hP : 1 < prefixH P) : 0 < prefixPrice P :=
    one_div_pos.mpr (mul_pos (zero_lt_one.trans hP) (log_pos hP))
  have hmin (P : ℕ) (hP : 1 < prefixH P) :
      ∃ a, IsMinimizer (Nat.primesLE P) (prefixPrice P) a := by
    have hleast := sum_local_minima_isLeast
      (S := Nat.primesLE P) (fun _ hp => (Nat.mem_primesLE.mp hp).2) (hprice hP)
    obtain ⟨a, ha, he⟩ := hleast.1
    refine ⟨a, ha, fun b hb => ?_⟩
    rw [he]
    exact hleast.2 ⟨b, hb, rfl⟩
  let a (P : ℕ) := if h : 1 < prefixH P then Classical.choose (hmin P h) else fun _ => 1
  refine ⟨prefixPrice, a, 0, sqrt 2 + 1, ?_, ?_, sqrt_pos.mpr (by norm_num), by linarith⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [prefixH_atTop.eventually_gt_atTop 1] with P hP
    exact (div_self (hprice hP).ne').symm
  · filter_upwards [prefixH_atTop.eventually_gt_atTop 1] with P hP
    dsimp only [a]
    rw [dite_eq_left hP]
    exact Classical.choose_spec (hmin P hP)
