/- GID: D5/S3/Arith/AgamaCompleteSubsetCount/Refutation
   generality: G
   mirror-B: D5/B/S3/Arith/AgamaCompleteSubsetCount/Refutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: [mathlib/module/Mathlib.Analysis.Asymptotics.Defs, mathlib/module/Mathlib.Analysis.SpecialFunctions.Log.Basic, mathlib/module/Mathlib.Data.Nat.Choose.Bounds]
   utility: kind=numeric-reduction; basis=refutes=gid:D5/S3/Arith/AgamaCompleteSubsetCount/Refutation.claim; result=D5/S3/Arith/AgamaCompleteSubsetCount/Refutation.result; claim=D5/S3/Arith/AgamaCompleteSubsetCount/Refutation.claim
   digest: A fourth-degree lower bound along N = 4k-1 refutes the proposed complete-subset counting bound. -/

import D5.S3.Arith.AgamaCompleteSubsetCount.Families
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The original counting conjecture compares the complete-subset count to
`N * log N * log (log N)`. A fourth-degree lower bound along `N = 4k - 1`
contradicts the bound, since the proposed scale is at most cubic there. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Arith.AgamaCompleteSubsetCount

private theorem quartic_le_middle_choose {k : ℕ} (hk : 6 ≤ k) :
    (k : ℝ) ^ 4 ≤ 24 * (Nat.choose (2 * k - 3) (k - 2) : ℝ) := by
  have hbase : k ≤ (2 * k - 3) - 3 := by omega
  have hmiddle : (2 * k - 3) / 2 = k - 2 := by omega
  have hchoose := Nat.choose_le_middle 4 (2 * k - 3)
  rw [hmiddle] at hchoose
  have hfour := Nat.pow_le_choose (α := ℝ) 4 (2 * k - 3)
  norm_num [Nat.factorial] at hfour
  calc
    (k : ℝ) ^ 4 ≤ (((2 * k - 3) - 3 : ℕ) : ℝ) ^ 4 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hbase) 4
    _ ≤ 24 * (Nat.choose (2 * k - 3) 4 : ℝ) := by linarith
    _ ≤ 24 * (Nat.choose (2 * k - 3) (k - 2) : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hchoose) (by norm_num)

/-- A middle-binomial lower bound on the subsequence `4 * k - 1` rules out the
scale `N * log N * log (log N)` in Agama's Conjecture 4.1. -/
private theorem not_isBigO_of_choose_lower_bound (u : ℕ → ℕ)
    (hlower : ∀ k : ℕ, 1 ≤ k → Nat.choose (2 * k - 3) (k - 2) ≤ u (4 * k - 1)) :
    ¬ Asymptotics.IsBigO Filter.atTop (fun N : ℕ => (u N : ℝ))
      (fun N : ℕ => (N : ℝ) * Real.log N * Real.log (Real.log N)) := by
  intro hbigO
  obtain ⟨c, hc, hbound⟩ := Asymptotics.isBigO_iff'.1 hbigO
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 hbound
  obtain ⟨m, hm⟩ := exists_nat_gt (max (1536 * c) (Real.exp 1))
  -- Enforce the fourth-degree estimate, the eventual bound, and the analytic thresholds.
  let k := max (max 6 K) m
  have hk6 : 6 ≤ k := (le_max_left _ _).trans (le_max_left _ _)
  have hKk : K ≤ k := (le_max_right _ _).trans (le_max_left _ _)
  have hmk : (m : ℝ) ≤ k := by exact_mod_cast (le_max_right (max 6 K) m)
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hlarge : 1536 * c < (k : ℝ) := ((le_max_left _ _).trans_lt hm).trans_le hmk
  -- At this argument both logarithms are nonnegative and at most x.
  let n := 4 * k - 1
  let x : ℝ := (n : ℕ)
  have hkn : k ≤ n := by dsimp [n]; omega
  have hkx : (k : ℝ) ≤ x := by
    change (k : ℝ) ≤ (n : ℝ)
    exact_mod_cast hkn
  have hx : 0 < x := hkpos.trans_le hkx
  have hx_upper : x ≤ 4 * (k : ℝ) := by
    change (n : ℝ) ≤ 4 * (k : ℝ)
    exact_mod_cast (Nat.sub_le (4 * k) 1)
  have hlog_one : 1 ≤ Real.log x :=
    (Real.le_log_iff_exp_le hx).2 <| (le_max_right _ _).trans (hm.le.trans (hmk.trans hkx))
  have hlog_pos : 0 < Real.log x := by linarith
  have hloglog_nonneg : 0 ≤ Real.log (Real.log x) := Real.log_nonneg hlog_one
  have hlog_le : Real.log x ≤ x := by linarith [Real.log_le_sub_one_of_pos hx]
  have hloglog_le : Real.log (Real.log x) ≤ x := by
    linarith [Real.log_le_sub_one_of_pos hlog_pos]
  have hscale : x * Real.log x * Real.log (Real.log x) ≤ x ^ 3 := calc
    _ ≤ x * x * x := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hlog_le hx.le) hloglog_le
        hloglog_nonneg (mul_nonneg hx.le hx.le)
    _ = x ^ 3 := by ring
  have hu := hK n (hKk.trans hkn)
  change ‖(u n : ℝ)‖ ≤ c * ‖x * Real.log x * Real.log (Real.log x)‖ at hu
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (mul_nonneg (mul_nonneg hx.le hlog_pos.le) hloglog_nonneg)] at hu
  have hchoose : (Nat.choose (2 * k - 3) (k - 2) : ℝ) ≤ (u n : ℝ) := by
    exact_mod_cast hlower k (by omega)
  have hquartic : (k : ℝ) ^ 4 ≤ 24 * (u n : ℝ) :=
    (quartic_le_middle_choose hk6).trans (mul_le_mul_of_nonneg_left hchoose (by norm_num))
  have hupper : (k : ℝ) ^ 4 ≤ (1536 * c) * (k : ℝ) ^ 3 := calc
    _ ≤ 24 * (u n : ℝ) := hquartic
    _ ≤ 24 * (c * x ^ 3) :=
      mul_le_mul_of_nonneg_left (hu.trans (mul_le_mul_of_nonneg_left hscale hc.le)) (by norm_num)
    _ ≤ 24 * (c * (4 * (k : ℝ)) ^ 3) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hx_upper 3) hc.le)
        (by norm_num)
    _ = _ := by ring
  apply (not_lt_of_ge hupper)
  calc
    (1536 * c) * (k : ℝ) ^ 3 < (k : ℝ) * (k : ℝ) ^ 3 :=
      mul_lt_mul_of_pos_right hlarge (pow_pos hkpos _)
    _ = (k : ℝ) ^ 4 := by ring

/-- Agama's Conjecture 4.1 (journal and arXiv v2). -/
def claim : Prop :=
  Asymptotics.IsBigO Filter.atTop
    (fun N : ℕ => (completeCount N : ℝ))
    (fun N : ℕ => (N : ℝ) * Real.log N * Real.log (Real.log N))

/-- The original complete-subset count violates the conjectured big-O bound. -/
theorem result : ¬ claim :=
  not_isBigO_of_choose_lower_bound completeCount choose_le_completeCount

end D5.S3.Arith.AgamaCompleteSubsetCount
