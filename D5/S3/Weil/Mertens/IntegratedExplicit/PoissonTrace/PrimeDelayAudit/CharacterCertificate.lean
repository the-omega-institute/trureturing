/- GID: D5/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/PrimeDelayAudit/CharacterCertificate
   generality: I
   mirror-B: D5/B/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/PrimeDelayAudit/CharacterCertificate
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/PrimeDelayAudit/CharacterCertificate.certified_character_root; instance=D5/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/PrimeDelayAudit/CharacterCertificate.endpoint_sign_certificates
   digest: Rational interval arithmetic locates the four damped Liouville character zeros for low prime registers. -/

import D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.PrimeDelayAudit.Coefficients
import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IntermediateValue
import D5.S3.Arith.GoldenResource.RobinRationalBasis
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Floor

open scoped BigOperators

namespace D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.PrimeDelayAudit

def liouville (n : ℕ) : ℝ := ArithmeticFunction.liouville n

theorem liouville_sign {n : ℕ} (h : n ≠ 0) :
    liouville n = 1 ∨ liouville n = -1 := by
  unfold liouville
  rw [ArithmeticFunction.liouville_apply h]
  push_cast
  exact neg_one_pow_eq_or ℝ _

theorem liouville_mul (m n : ℕ) : liouville (m*n) = liouville m * liouville n := by
  unfold liouville
  rw [ArithmeticFunction.liouville_apply_mul]
  push_cast
  rfl

def lowerDyadic (p : ℕ) : ℚ :=
  if p = 2 then 707106/1000000 else if p = 3 then 577350/1000000
  else if p = 5 then 447213/1000000 else 377964/1000000

def upperDyadic (p : ℕ) : ℚ := lowerDyadic p + 1/1000000

theorem inv_sqrt_bracket (p : ℝ) (p0 : 0 < p) (l u : ℝ)
    (l0 : 0 ≤ l) (u0 : 0 ≤ u) (hl : l^2*p ≤ 1) (hu : 1 ≤ u^2*p) :
    l ≤ 1 / Real.sqrt p ∧ 1 / Real.sqrt p ≤ u := by
  have r0 := Real.sqrt_pos.mpr p0
  have sq := Real.sq_sqrt p0.le
  constructor
  · rw [le_div_iff₀ r0]
    have h : (l * Real.sqrt p)^2 ≤ 1^2 := by rw [mul_pow, sq]; norm_num; exact hl
    exact (sq_le_sq₀ (by positivity) (by norm_num)).mp h
  · rw [div_le_iff₀ r0]
    have h : (1 : ℝ)^2 ≤ (u * Real.sqrt p)^2 := by rw [mul_pow, sq]; norm_num; exact hu
    exact (sq_le_sq₀ (by norm_num) (by positivity)).mp h


end D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.PrimeDelayAudit

open Set

namespace D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.PrimeDelayAudit

noncomputable def character (σ : ℝ) (n : ℕ) : ℝ :=
  liouville n * (n : ℝ)^(-σ)

noncomputable def characterValue (q σ : ℝ) : ℝ :=
  ∑' n : ℕ, coefficient q n * character σ (n+1)

theorem character_one (σ : ℝ) : character σ 1 = 1 := by
  simp [character, liouville, ArithmeticFunction.liouville_apply_one]

theorem character_mul (σ : ℝ) (m n : ℕ) :
    character σ (m*n) = character σ m * character σ n := by
  unfold character
  rw [Nat.cast_mul, liouville_mul, Real.mul_rpow (by positivity) (by positivity)]
  ring

theorem character_abs (σ : ℝ) {n : ℕ} (n0 : n ≠ 0) :
    |character σ n| = (n : ℝ)^(-σ) := by
  unfold character
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  rcases liouville_sign n0 with h|h <;> simp [h]

theorem character_cap {σ : ℝ} (hs : 0 ≤ σ) (n : ℕ) :
    |character σ n| ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn, character, liouville]
  rw [character_abs σ hn]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
    (neg_nonpos.mpr hs)

theorem character_term_bound {σ q : ℝ} (hs : 0 ≤ σ) (hq : 0 ≤ q) (n : ℕ) :
    ‖coefficient q n * character σ (n+1)‖ ≤ coefficient q n := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by unfold coefficient; positivity)]
  exact mul_le_of_le_one_right (by unfold coefficient; positivity) (character_cap hs _)

theorem character_summable {q σ : ℝ} (q0 : 0 ≤ q) (q1 : q < 1) (hs : 0 ≤ σ) :
    Summable (fun n : ℕ => ‖coefficient q n * character σ (n+1)‖) := by
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (character_term_bound hs q0)
    (coefficient_sum (by rwa [abs_of_nonneg q0])).summable

theorem characterValue_continuousOn {q : ℝ} (q0 : 0 ≤ q) (q1 : q < 1) :
    ContinuousOn (characterValue q) (Ici 0) := by
  unfold characterValue
  apply continuousOn_tsum (u := coefficient q)
  · intro n
    apply Continuous.continuousOn
    unfold character
    exact continuous_const.mul
      (continuous_const.mul (Real.continuous_const_rpow (a := ((n+1 : ℕ) : ℝ))
        (by positivity) |>.comp continuous_neg))
  · exact (coefficient_sum (by rwa [abs_of_nonneg q0])).summable
  · intro n σ hσ
    exact character_term_bound hσ q0 n


end D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.PrimeDelayAudit

open Finset
open D5.S3.Arith.GoldenResource.RobinRationalBasis

namespace D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.PrimeDelayAudit

private def logPartial (y : ℚ) : ℚ :=
  let t := (y-1)/(y+1)
  2 * ∑ j ∈ range 9, t^(2*j+1) / (2*j+1)

private def logCorrection (y : ℚ) : ℚ :=
  let t := (y-1)/(y+1)
  2 * t^19 / (19*(1-t^2))

def scaledLogLower (k : ℕ) (y : ℚ) : ℚ :=
  k * (6931471803/10000000000) + logPartial y

def scaledLogUpper (k : ℕ) (y : ℚ) : ℚ :=
  k * (6931471808/10000000000) + logPartial y + logCorrection y

theorem scaled_log_bounds {x y : ℚ} {k : ℕ} (hx : x = 2^k*y)
    (hk : 1 ≤ k) (hy1 : 1 ≤ y) (hy2 : y < 2) :
    (scaledLogLower k y : ℝ) ≤ Real.log (x : ℝ) ∧
      Real.log (x : ℝ) ≤ (scaledLogUpper k y : ℝ) := by
  have hxR : (x:ℝ) = 2^k*(y:ℝ) := by exact_mod_cast hx
  rw [hxR]
  have raw := log_pow_two_mul_bounds (y : ℝ) k 9 hk
    (by exact_mod_cast hy1) (by exact_mod_cast hy2)
  constructor
  · simpa [scaledLogLower, logPartial, atanhPartial, atanhParameter] using raw.1.le
  · simpa [scaledLogUpper, logPartial, logCorrection, atanhPartial, atanhParameter, show (2 * 9 + 1 : ℝ) = 19 by norm_num] using raw.2.le

private def taylor (x : ℚ) : ℚ := ∑ j ∈ range 12, x^j / j.factorial

private def expError : ℚ := 13 / (Nat.factorial 12 * 12)

private theorem taylor_bounds {x : ℚ} (hx : |x| ≤ 1) :
    ((taylor x - expError : ℚ) : ℝ) ≤ Real.exp (x : ℝ) ∧
      Real.exp (x : ℝ) ≤ ((taylor x + expError : ℚ) : ℝ) := by
  have hxR : |(x:ℝ)| ≤ 1 := by exact_mod_cast hx
  have raw := Real.exp_bound hxR (n := 12) (by decide)
  have relax : |(x:ℝ)| ^ 12 ≤ 1 := pow_le_one₀ (abs_nonneg _) hxR
  have err : (0:ℝ) ≤ 13 / (↑(Nat.factorial 12) * 12) := by positivity
  have habs : |Real.exp (x:ℝ) - (taylor x : ℝ)| ≤ (expError : ℝ) := by
    unfold taylor expError
    push_cast
    apply raw.trans
    norm_num only [Nat.reduceSucc, Nat.cast_ofNat, one_mul]
    simpa [Nat.factorial] using mul_le_mul_of_nonneg_right relax err
  have ss := abs_le.mp habs
  constructor <;> push_cast <;> linarith [ss.1, ss.2]

def trialPowerLower (logUpper σ : ℚ) : ℚ :=
  max 0 (taylor (-σ*logUpper/8) - expError) ^ 8

def trialPowerUpper (logLower σ : ℚ) : ℚ :=
  (taylor (-σ*logLower/8) + expError) ^ 8

theorem trial_power_bounds {m : ℕ} (m0 : 0 < m)
    {logLower logUpper σ : ℚ} (s0 : 0 ≤ σ) (l0 : 0 ≤ logLower)
    (wide : σ*logUpper ≤ 8)
    (lo : (logLower:ℝ) ≤ Real.log m) (hi : Real.log m ≤ (logUpper:ℝ)) :
    (trialPowerLower logUpper σ : ℝ) ≤ (m:ℝ)^(-(σ:ℝ)) ∧
      (m:ℝ)^(-(σ:ℝ)) ≤ (trialPowerUpper logLower σ : ℝ) := by
  have s0R : (0:ℝ) ≤ (σ:ℝ) := by exact_mod_cast s0
  have phase_lo : |(-σ*logUpper/8 : ℚ)| ≤ 1 := by
    rw [abs_le]
    have dp := mul_nonneg s0 (show 0 ≤ logUpper by
      exact_mod_cast (show 0 ≤ (logUpper : ℝ) from (show 0 ≤ (logLower:ℝ) by exact_mod_cast l0).trans
        (lo.trans hi)))
    constructor <;> linarith only [wide, dp]
  have phase_hi : |(-σ*logLower/8 : ℚ)| ≤ 1 := by
    have ld : logLower ≤ logUpper := by exact_mod_cast lo.trans hi
    rw [abs_le]
    have w := mul_le_mul_of_nonneg_left ld s0
    have dp := mul_nonneg s0 l0
    constructor <;> linarith only [wide,w,dp]
  have lp := taylor_bounds phase_lo
  have rp := taylor_bounds phase_hi
  have phL : ((-σ*logUpper/8 : ℚ) : ℝ) ≤ -(σ:ℝ) * Real.log m / 8 := by
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hi s0R]
  have phU : -(σ:ℝ) * Real.log m / 8 ≤ ((-σ*logLower/8 : ℚ) : ℝ) := by
    push_cast
    linarith only [mul_le_mul_of_nonneg_left lo s0R]
  have powEq : Real.exp (-(σ:ℝ)*Real.log m/8)^8 = (m:ℝ)^(-(σ:ℝ)) := by
    rw [← Real.exp_nat_mul, Real.rpow_def_of_pos (by exact_mod_cast m0)]
    congr 1
    push_cast
    ring
  rw [← powEq]
  unfold trialPowerLower trialPowerUpper
  push_cast
  constructor
  · apply pow_le_pow_left₀ (le_max_left _ _)
    exact max_le (Real.exp_nonneg _) (by
      simpa using lp.1.trans (Real.exp_le_exp_of_le phL))
  · apply pow_le_pow_left₀ (Real.exp_nonneg _)
    simpa using (Real.exp_le_exp_of_le phU).trans rp.2

end D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.PrimeDelayAudit

open Finset

namespace D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.PrimeDelayAudit

private def reduced (m : ℕ) : ℚ := m / 2^(Nat.log 2 m)

private def logLower (m : ℕ) : ℚ :=
  if m = 1 then 0 else scaledLogLower (Nat.log 2 m) (reduced m)

private def logUpper (m : ℕ) : ℚ :=
  if m = 1 then 0 else scaledLogUpper (Nat.log 2 m) (reduced m)

private theorem natural_log_bounds {m : ℕ} (m0 : 0 < m) :
    (logLower m : ℝ) ≤ Real.log m ∧ Real.log m ≤ (logUpper m : ℝ) := by
  by_cases h : m = 1
  · simp [h, logLower, logUpper]
  have m2 : 2 ≤ m := by omega
  have loN := Nat.pow_log_le_self 2 m0.ne'
  have hiN := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
  have den : 0 < (2:ℚ) ^ Nat.log 2 m := by positivity
  have loQ : (2:ℚ)^Nat.log 2 m ≤ m := by exact_mod_cast loN
  have hiQ : (m:ℚ) < 2 * 2^Nat.log 2 m := by
    rw [mul_comm, ← pow_succ]
    exact_mod_cast hiN
  have r := scaled_log_bounds (x := (m : ℚ)) (y := reduced m)
    (k := Nat.log 2 m) (by unfold reduced; field_simp)
    (Nat.log_pos (by decide) m2)
    (by unfold reduced; rwa [le_div_iff₀ den, one_mul])
    (by unfold reduced; rwa [div_lt_iff₀ den])
  simpa [logLower, logUpper, h] using r

private def roundDown (x : ℚ) : ℚ := ⌊100000000*x⌋ / (100000000:ℚ)
private def roundUp (x : ℚ) : ℚ := ⌈100000000*x⌉ / (100000000:ℚ)

private theorem round_down (x : ℚ) : roundDown x ≤ x := by
  apply (div_le_iff₀ (by decide : (0:ℚ) < 100000000)).mpr
  simpa [mul_comm] using Int.floor_le (100000000*x)

private theorem round_up (x : ℚ) : x ≤ roundUp x := by
  apply (le_div_iff₀ (by decide : (0:ℚ) < 100000000)).mpr
  simpa [mul_comm] using Int.le_ceil (100000000*x)

def powerLower (σ : ℚ) (m : ℕ) : ℚ :=
  if m = 1 then 1 else max 0 (roundDown (trialPowerLower (logUpper m) σ))

def powerUpper (σ : ℚ) (m : ℕ) : ℚ :=
  if m = 1 then 1 else roundUp (trialPowerUpper (logLower m) σ)

theorem powerLower_nonneg (σ : ℚ) (m : ℕ) : 0 ≤ powerLower σ m := by
  unfold powerLower
  split
  · norm_num
  · exact le_max_left _ _

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem logarithm_domain :
    ∀ m : Fin 96, 0 ≤ logLower (m.val+1) ∧ logUpper (m.val+1) ≤ 5 := by
  decide +kernel

theorem power_bounds {σ : ℚ} (s0 : 0 ≤ σ) (s1 : σ ≤ 8/5) (n : Fin 96) :
    (powerLower σ (n.val+1) : ℝ) ≤ ((n.val+1 : ℕ):ℝ)^(-(σ:ℝ)) ∧
      ((n.val+1 : ℕ):ℝ)^(-(σ:ℝ)) ≤ (powerUpper σ (n.val+1) : ℝ) := by
  let m := n.val+1
  change (powerLower σ m : ℝ) ≤ (m:ℝ)^(-(σ:ℝ)) ∧
      (m:ℝ)^(-(σ:ℝ)) ≤ (powerUpper σ m : ℝ)
  by_cases h : m = 1
  · simp [h, powerLower, powerUpper]
  have lower0 : 0 ≤ logLower m := (logarithm_domain n).1
  have upper5 : logUpper m ≤ 5 := (logarithm_domain n).2
  have wide : σ * logUpper m ≤ 8 := by
    calc
      _ ≤ σ*5 := mul_le_mul_of_nonneg_left upper5 s0
      _ ≤ (8/5:ℚ)*5 := mul_le_mul_of_nonneg_right s1 (by decide)
      _ = _ := by norm_num
  obtain ⟨logl, logu⟩ := natural_log_bounds (m := m) (Nat.succ_pos _)
  obtain ⟨pow_l,pow_u⟩ := trial_power_bounds (Nat.succ_pos _ : 0 < m) s0 lower0 wide logl logu
  simp only [powerLower, powerUpper, h, ite_false]
  push_cast
  refine ⟨max_le (Real.rpow_nonneg (by positivity) _) (?_ : _ ≤ _), pow_u.trans ?_⟩
  · apply le_trans _ pow_l
    exact_mod_cast round_down (trialPowerLower (logUpper m) σ)
  · exact_mod_cast round_up (trialPowerUpper (logLower m) σ)

end D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.PrimeDelayAudit

open Finset

namespace D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.PrimeDelayAudit

def exponentLower (p : ℕ) : ℚ :=
  if p = 2 then 10953/10000 else if p = 3 then 7416/10000
  else if p = 5 then 3260/10000 else 610/10000

def exponentUpper (p : ℕ) : ℚ := exponentLower p + 1/10000

def readingLower (p : ℕ) (σ : ℚ) (n : ℕ) : ℚ :=
  if ArithmeticFunction.liouville (n+1) = 1 then
    (n+1:ℚ) * lowerDyadic p ^ n * powerLower σ (n+1)
  else -((n+1:ℚ) * upperDyadic p ^ n * powerUpper σ (n+1))

def readingUpper (p : ℕ) (σ : ℚ) (n : ℕ) : ℚ :=
  if ArithmeticFunction.liouville (n+1) = 1 then
    (n+1:ℚ) * upperDyadic p ^ n * powerUpper σ (n+1)
  else -((n+1:ℚ) * lowerDyadic p ^ n * powerLower σ (n+1))

/-- A valid endpoint bracket has admissible dyadic and exponent bounds
and finite signed sums that dominate the uniform infinite tail allowance. -/
def EndpointBracketValid (p : ℕ) (lo hi : ℚ) : Prop :=
    (0 < lowerDyadic p ∧ upperDyadic p < 71/100 ∧
      lowerDyadic p^2*p ≤ 1 ∧ 1 ≤ upperDyadic p^2*p) ∧
    (0 < lo ∧ lo < hi ∧ hi < 8/5) ∧
    (∑ n ∈ range 96, readingUpper p lo n) < -(1/10000000) ∧
      1/10000000 < ∑ n ∈ range 96, readingLower p hi n

instance (p : ℕ) (lo hi : ℚ) : Decidable (EndpointBracketValid p lo hi) := by
  unfold EndpointBracketValid
  infer_instance

/-- Check a proposed rational bracket at any positive integral parameter. -/
def checkEndpointBracket (p : ℕ) (lo hi : ℚ) : Bool := decide (EndpointBracketValid p lo hi)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
/-- The four requested brackets pass the uniform rational checker. -/
theorem endpoint_sign_certificates (p : ℕ) (low : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7) :
    checkEndpointBracket p (exponentLower p) (exponentUpper p) = true := by
  rcases low with rfl|rfl|rfl|rfl <;> decide +kernel

end D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.PrimeDelayAudit

open Finset Set

namespace D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.PrimeDelayAudit

private theorem term_bounds {p : ℕ} {σ q : ℝ} {s : ℚ}
    (σeq : σ = s) (s0 : 0 ≤ s) (s1 : s ≤ 8/5)
    (l0 : 0 ≤ lowerDyadic p) (ql : (lowerDyadic p : ℝ) ≤ q)
    (qu : q ≤ (upperDyadic p : ℝ)) {n : ℕ} (hn : n < 96) :
    (readingLower p s n : ℝ) ≤ coefficient q n * character σ (n+1) ∧
      coefficient q n * character σ (n+1) ≤ (readingUpper p s n : ℝ) := by
  subst σ
  have l0R : (0:ℝ) ≤ (lowerDyadic p : ℝ) := by exact_mod_cast l0
  have pow0 : (0:ℝ) ≤ (powerLower s (n+1) : ℝ) := by exact_mod_cast powerLower_nonneg s (n+1)
  have ⟨pl, pu⟩ := power_bounds s0 s1 ⟨n,hn⟩
  have nonneg : (0:ℝ) ≤ ((n:ℝ)+1) := by positivity
  have qn0 : (0:ℝ) ≤ (n+1)*q^n := mul_nonneg nonneg (pow_nonneg (l0R.trans ql) _)
  have qu0 : (0:ℝ) ≤ (n+1)*(upperDyadic p : ℝ)^n :=
    mul_nonneg nonneg (pow_nonneg ((l0R.trans ql).trans qu) _)
  have cl := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ l0R ql n) nonneg
  have cu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (l0R.trans ql) qu n) nonneg
  have lower := mul_le_mul cl pl pow0 qn0
  have upper := mul_le_mul cu pu (Real.rpow_nonneg (by positivity : 0 ≤ ((n+1:ℕ):ℝ)) _) qu0
  rcases liouville_sign (Nat.succ_ne_zero n) with plus|minus
  · have eq : ArithmeticFunction.liouville (n+1) = 1 := by unfold liouville at plus; exact_mod_cast plus
    simpa [readingLower, readingUpper, eq, coefficient, character, plus] using And.intro lower upper
  · have ne : ArithmeticFunction.liouville (n+1) ≠ 1 := by
      intro h
      have hp : liouville (n+1) = 1 := by unfold liouville; exact_mod_cast h
      linarith
    simpa [readingLower, readingUpper, ne, coefficient, character, minus] using
      And.intro (neg_le_neg upper) (neg_le_neg lower)

private theorem fixed_tail : HasSum (fun n => coefficient (71/100) (n+96))
    ((71/100:ℝ)^96 * (1/(1-71/100)^2 + 96/(1-71/100))) := by
  have g := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 71/100)
    (by norm_num : (71/100:ℝ) < 1)
  have h := coefficient_sum (q := 71/100) (by norm_num)
  have s := (h.add (g.mul_left 96)).mul_left ((71/100:ℝ)^96)
  convert s using 1
  · funext n
    unfold coefficient
    rw [pow_add, Nat.cast_add]
    push_cast
    ring
  · ring

private theorem tail_small {q σ : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 71/100) (σ0 : 0 ≤ σ) :
    |∑' n : ℕ, coefficient q (n+96) * character σ (n+96+1)| < 1/10000000 := by
  have summ := (summable_nat_add_iff 96).mpr (character_summable q0 (by linarith) σ0)
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm summ).trans_lt ?_
  have bound : (∑' n : ℕ, ‖coefficient q (n+96) * character σ (n+96+1)‖) ≤
      ∑' n, coefficient (71/100) (n+96) := by
    apply summ.tsum_le_tsum _ fixed_tail.summable
    intro n
    apply (character_term_bound σ0 q0 (n+96)).trans
    unfold coefficient
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ q0 q1 _) (by positivity)
  refine bound.trans_lt ?_
  rw [fixed_tail.tsum_eq]
  norm_num

/-- If the rational endpoint checker accepts, the actual infinite character
sum has a real zero strictly inside the checked bracket. -/
theorem endpoint_checker_root (p : ℕ) (lo hi : ℚ)
    (accepted : checkEndpointBracket p lo hi = true) :
    ∃ σ : ℝ, (lo : ℝ) < σ ∧ σ < (hi : ℝ) ∧
      characterValue (1/Real.sqrt p) σ = 0 := by
  have valid : EndpointBracketValid p lo hi := of_decide_eq_true accepted
  obtain ⟨⟨l0, u1, pl, pu⟩,⟨sL,sOrder,sU⟩,left,right⟩ := valid
  let q := 1/Real.sqrt p
  have p_pos : 0 < p := by
    by_contra h
    have zero : p = 0 := by omega
    rw [zero] at pu
    norm_num at pu
  have p0 : (0:ℝ) < p := by exact_mod_cast p_pos
  have l0R : (0:ℝ) ≤ (lowerDyadic p : ℝ) := by exact_mod_cast l0.le
  have u0 : (0:ℝ) ≤ (upperDyadic p : ℝ) := by unfold upperDyadic; push_cast; positivity
  have u1R : (upperDyadic p : ℝ) < 71/100 := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr u1
  obtain ⟨ql,qu⟩ := inv_sqrt_bracket p p0 (lowerDyadic p) (upperDyadic p)
    l0R u0 (by exact_mod_cast pl) (by exact_mod_cast pu)
  have q0 : 0 ≤ q := l0R.trans ql
  have q71 : q ≤ 71/100 := qu.trans u1R.le
  have q1 : q < 1 := by linarith
  have s0R : (0:ℝ) < (lo : ℝ) := by exact_mod_cast sL
  have sOrderR : (lo : ℝ) < (hi : ℝ) := by exact_mod_cast sOrder
  have sUR : (hi : ℝ) < (8:ℝ)/5 := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr sU
  let f (s : ℝ) (n : ℕ) := coefficient q n * character s (n+1)
  have split (s : ℝ) (hs : 0 ≤ s) :
      characterValue q s = (∑ n ∈ range 96, f s n) + ∑' n, f s (n+96) := by
    simpa [characterValue, f] using ((character_summable q0 q1 hs).of_norm.sum_add_tsum_nat_add 96).symm
  have first_sign : characterValue q (lo) < 0 := by
    rw [split _ s0R.le]
    have le_finite := sum_le_sum (fun n (hn : n ∈ range 96) =>
      (term_bounds rfl sL.le (sOrder.trans sU).le l0.le ql qu (mem_range.mp hn)).2)
    have leftR : (∑ n ∈ range 96, (readingUpper p (lo) n : ℝ)) < -(1/10000000) := by
      simpa only [Rat.cast_sum, Rat.cast_neg, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
        (Rat.cast_lt (K := ℝ)).mpr left
    have t := (abs_lt.mp (tail_small q0 q71 s0R.le)).2
    change (∑ n ∈ range 96, f (lo) n) + (∑' n, f (lo) (n+96)) < 0
    linarith only [le_finite.trans_lt leftR, t]
  have second_sign : 0 < characterValue q (hi) := by
    have s0 : (0:ℝ) ≤ (hi : ℝ) := (s0R.trans sOrderR).le
    rw [split _ s0]
    have le_finite := sum_le_sum (fun n (hn : n ∈ range 96) =>
      (term_bounds rfl (sL.trans sOrder).le sU.le l0.le ql qu (mem_range.mp hn)).1)
    have rightR : (1/10000000:ℝ) < ∑ n ∈ range 96, (readingLower p (hi) n : ℝ) := by
      simpa only [Rat.cast_sum, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
        (Rat.cast_lt (K := ℝ)).mpr right
    have t := (abs_lt.mp (tail_small q0 q71 s0)).1
    change 0 < (∑ n ∈ range 96, f (hi) n) + ∑' n, f (hi) (n+96)
    linarith only [rightR.trans_le le_finite, t]
  have restricted : Icc (lo : ℝ) (hi : ℝ) ⊆ Ici (0:ℝ) :=
    fun _ ht => s0R.le.trans ht.1
  obtain ⟨σ, inside, zero⟩ := intermediate_value_Icc sOrderR.le
    ((characterValue_continuousOn q0 q1).mono restricted)
    (show 0 ∈ Icc (characterValue q (lo)) (characterValue q (hi)) from
      ⟨first_sign.le, second_sign.le⟩)
  refine ⟨σ, lt_of_le_of_ne inside.1 ?_, lt_of_le_of_ne inside.2 ?_, zero⟩
  · intro eq
    rw [eq, zero] at first_sign
    exact (lt_irrefl 0 first_sign)
  · intro eq
    rw [← eq, zero] at second_sign
    exact (lt_irrefl 0 second_sign)


/-- The first four parameter instances give the requested real-root brackets. -/
theorem certified_character_root (p : ℕ) (low : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7) :
    ∃ σ : ℝ, (exponentLower p : ℝ) < σ ∧ σ < (exponentUpper p : ℝ) ∧
      characterValue (1/Real.sqrt p) σ = 0 := by
  exact endpoint_checker_root p _ _ (endpoint_sign_certificates p low)

end D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.PrimeDelayAudit
