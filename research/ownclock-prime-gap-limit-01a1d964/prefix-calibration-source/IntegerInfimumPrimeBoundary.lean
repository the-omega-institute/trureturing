/- GID: D5/S3/Arith/Robin/PriceRecord/IntegerInfimumPrimeBoundary
   generality: I
   mirror-B: D5/B/S3/Arith/Robin/PriceRecord/IntegerInfimumPrimeBoundary
   mirror-E: none(waiver:general-asymptotic-analysis)
   anchors: []
   utility: none
   digest: Exact finite fixed-price rounding squeeze for the full integer Robin image. -/

import D5.S3.Arith.Robin.PriceRecord.FixedSupportIntegerActivationEnvelope
import D5.S3.Arith.Robin.PriceRecord.OwnClockRobinGap
import D5.S3.Arith.Robin.PriceRecord.RealInfimumPrimeBoundary

/-! The shared fixed-price comparison is in RealInfimumPrimeBoundary.
The rounding sum uses the price at the baseline clock. Each integer vector
uses its own clock in the nonlinear objective. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Arith.Robin.PriceRecord.IntegerInfimumPrimeBoundary

open Real Finset Set
open BoundaryPrimePrice OwnClockFixedSupport FixedSupportIntegerActivationEnvelope
open RealInfimumPrimeBoundary
open OwnClockRobinGap (phi_eq_robin_margin supportInteger)
open D5.S3.Arith.Robin.ActualRobinClockCovariance (g)
open D5.S3.Weil.GronwallLowerEnvelope (robinLogMargin)

/-- The image comprises the literal Robin margins of all supported products
with every exponent at least one, translated by the common baseline. -/
theorem integer_values_eq_robin_image {S : Finset ℕ} (hS : primeSupport S) :
    integerValues S =
      {v : ℝ | ∃ a : ℕ → ℕ, supportedAdmissible S a ∧
        robinLogMargin (supportInteger S a) - baseline S = v} := by
  ext v
  change (∃ a : ℕ → ℕ, supportedAdmissible S a ∧
      phi S (fun p => (a p : ℝ)) - baseline S = v) ↔
    (∃ a : ℕ → ℕ, supportedAdmissible S a ∧
      robinLogMargin (supportInteger S a) - baseline S = v)
  simp only [phi_eq_robin_margin hS]

/-- The exact integer losses replace the zero real loss in the fixed-price
squeeze. The lower bound applies to the entire admissible image. One vector
of attaining integer exponents supplies the upper bound. -/
theorem integer_infimum_fixed_price_squeeze {S : Finset ℕ} (hS : primeSupport S)
    (hcard : 3 ≤ S.card) (hlog : 1 ≤ log (theta S)) {r : ℝ} (hr : 0 < r) :
    let H := theta S
    let ell := log H
    let lam := g H
    let b : ℕ → ℝ := fun p => boundary p lam
    let Q := phi S b - baseline S + tangentRemainder H (clock S b)
    let Δ := ∑ p ∈ S, integerGap p lam
    let A := exp (ell * (exp r - 1)) - 1
    min r (Q + Δ - A ^ 2 / ell) ≤ integerInfimum S ∧
      integerInfimum S ≤ Q + Δ := by
  classical
  let H := theta S
  let ell := log H
  let lam := g H
  let b : ℕ → ℝ := fun p => boundary p lam
  let Q := phi S b - baseline S + tangentRemainder H (clock S b)
  let Δ := ∑ p ∈ S, integerGap p lam
  let A := exp (ell * (exp r - 1)) - 1
  change min r (Q + Δ - A ^ 2 / ell) ≤ integerInfimum S ∧
    integerInfimum S ≤ Q + Δ
  have hH : 1 < H := theta_gt_one hS hcard
  have hlam : 0 < lam := by
    dsimp only [lam, g]
    exact one_div_pos.mpr (mul_pos (zero_lt_one.trans hH) (log_pos hH))
  have hpR (p : ℕ) (hp : p ∈ S) : (1 : ℝ) < p := by
    exact_mod_cast (hS p hp).one_lt
  have hx (a : ℕ → ℕ) (ha : supportedAdmissible S a) :
      admissible S (fun p => (a p : ℝ)) := by
    intro p hp
    exact_mod_cast ha p hp
  have hnonempty : (integerValues S).Nonempty :=
    ⟨phi S (fun _ => (1 : ℝ)) - baseline S,
      fun _ => 1, fun _ _ => le_rfl, by simp only [Nat.cast_one]⟩
  have hbounded : BddBelow (integerValues S) := by
    refine ⟨0, ?_⟩
    rintro v ⟨a, ha, rfl⟩
    obtain ⟨hlower, hupper⟩ := real_infimum_bounds hS hcard (hx a ha)
    exact sub_nonneg.mpr (hlower.trans hupper)
  constructor
  · change min r (Q + Δ - A ^ 2 / ell) ≤ sInf (integerValues S)
    apply le_csInf hnonempty
    rintro v ⟨a, ha, rfl⟩
    have hloss : Δ ≤ ∑ p ∈ S, priceLoss p lam (a p : ℝ) := by
      apply sum_le_sum
      intro p hp
      have hk : (1 : ℤ) ≤ (a p : ℤ) := by exact_mod_cast ha p hp
      simpa only [Int.cast_natCast] using
        (integer_gap_bounds (hpR p hp) hlam (a p : ℤ) hk).2
    exact fixed_price_sublevel_lower hS hcard hlog hr (gap := Δ) (hx a ha) hloss
  · have hattained (p : ℕ) : ∃ k : ℕ, 1 ≤ k ∧
        (p ∈ S → priceLoss p lam (k : ℝ) = integerGap p lam) := by
      by_cases hp : p ∈ S
      · obtain ⟨k, hk, hgap, _⟩ := integer_gap_attained (hpR p hp) hlam
        have hk0 : 0 ≤ k := (by norm_num : (0 : ℤ) ≤ 1).trans hk
        have hkNat : (1 : ℤ) ≤ (k.toNat : ℤ) := by
          simpa only [Int.toNat_of_nonneg hk0] using hk
        have hkReal : (k.toNat : ℝ) = (k : ℝ) := by
          exact_mod_cast (Int.toNat_of_nonneg hk0)
        refine ⟨k.toNat, by exact_mod_cast hkNat, fun _ => ?_⟩
        rw [hkReal]
        exact hgap.symm
      · exact ⟨1, le_rfl, fun hpS => (hp hpS).elim⟩
    let a : ℕ → ℕ := fun p => Classical.choose (hattained p)
    have ha : supportedAdmissible S a := fun p _ => (Classical.choose_spec (hattained p)).1
    let x : ℕ → ℝ := fun p => (a p : ℝ)
    have hloss : (∑ p ∈ S, priceLoss p lam (x p)) = Δ := by
      apply sum_congr rfl
      intro p hp
      exact (Classical.choose_spec (hattained p)).2 hp
    have hid := fixed_price_loss_identity S x
    change phi S x - baseline S =
      Q + (∑ p ∈ S, priceLoss p lam (x p)) - tangentRemainder H (clock S x) at hid
    rw [hloss] at hid
    have hK := (tangent_remainder_nonnegative hH (clock_gt_one hS hcard (hx a ha))).1
    have hmem : phi S x - baseline S ∈ integerValues S := ⟨a, ha, rfl⟩
    calc
      integerInfimum S ≤ phi S x - baseline S := csInf_le hbounded hmem
      _ ≤ Q + Δ := by rw [hid]; exact sub_le_self _ hK

/-- The prime-prefix squeeze uses the same baseline clock, price and Q as the
real calibration. The infimum is over the full supported integer image. -/
theorem prime_prefix_integer_infimum_squeeze (P : ℕ)
    (hcard : 3 ≤ (Nat.primesLE P).card) (hlog : 1 ≤ prefixEll P)
    {r : ℝ} (hr : 0 < r) :
    let Δ := ∑ p ∈ Nat.primesLE P, integerGap p (prefixPrice P)
    let A := exp (prefixEll P * (exp r - 1)) - 1
    min r (prefixQ P + Δ - A ^ 2 / prefixEll P) ≤ integerInfimum (Nat.primesLE P) ∧
      integerInfimum (Nat.primesLE P) ≤ prefixQ P + Δ := by
  exact integer_infimum_fixed_price_squeeze (fun p hp => (Nat.mem_primesLE.mp hp).2)
    hcard hlog hr

/-!
The sharp limit to prove after the prime-sum theorem is

  Tendsto (fun P : ℕ =>
    Real.sqrt (prefixH P) * prefixEll P *
      (integerInfimum (Nat.primesLE P) -
        (realInfimum (Nat.primesLE P) - baseline (Nat.primesLE P))))
    atTop (𝓝 (2 * Real.sqrt 2))

Write H = prefixH P, ell = prefixEll P, Q = prefixQ P, and Δ for the
sum in prime_prefix_integer_infimum_squeeze. Put r = 1 / sqrt H,
u = ell * (exp r - 1), A = exp u - 1, and s = sqrt H * ell.
The prime-sum theorem to prove separately gives the limit 2 * sqrt 2 for
sqrt L * log L times the exact gap sum over Nat.primesLE ⌊L⌋₊ at price
g L as L tends to infinity. On compact intervals in p / sqrt L away from
zero, eventually p^2 < 1 + L log L < p^3. The exact floor and ceiling are
1 and 2. The uniform log remainder bound gives the scaled loss profile
min (L / p^2) (1 / 2) for L * integerGap p (g L). Below the compact
interval use the ceiling loss bound g L * log p ≤ 1 / L. Above it use the
loss at 1, bounded by 4 / (3 * p^2). Prime counting controls the small-prime
sum and the dyadic large-prime tail. The rescaled counting measure from
PNT has density 2, giving 2 * integral_0^infty min (1 / v^2) (1 / 2) dv
= 2 * sqrt 2 by splitting at sqrt 2.

Compose the prime-sum limit with prefixH_atTop. The endpoint limits
prefix_Y_div_cutoff and prefix_H_ratio put prefixY P below both P and H
eventually. Every prime excluded by either prefix then satisfies
p^2 ≥ prefixC P. On that domain boundary = 1 and the bounds at exponent 1
give integerGap = 0. This identifies the two finite sums at L = H and
includes equality at the activation endpoint.

Use calibrated_Q_second_order, prefix_Y_div_sqrt_H_ell and
prefix_log_Y_div_ell to obtain sqrt H * ell * sqrt ell * Q → 8 and
hence sqrt H * Q → 0. The composed prime sum also gives sqrt H * Δ → 0 by
multiplying by 1 / ell. Eventually Q + Δ ≤ r, so the minimum in the finite
squeeze selects Q + Δ - A^2 / ell. For I = integerInfimum (Nat.primesLE P),
that squeeze gives 0 ≤ Q + Δ - I ≤ A^2 / ell. The two uses of
exp_difference_quotient in actual_calibration_error_negligible give
A / (ell * r) → 1. Then s * (A^2 / ell) equals
(A / (ell * r))^2 * ell^2 / sqrt H and tends to zero by log-power decay.
Use squeeze_zero' to send s * (Q + Δ - I) to zero.

The real calibration theorem gives s * (Q - R) → 0 after multiplication
by 1 / (ell * sqrt ell), where R is realInfimum (Nat.primesLE P) minus its
baseline. Combine the three limits using the exact identity
s * (I - R) = s * Δ + s * (Q - R) - s * (Q + Δ - I).
The finite minimum and the two-sided squeeze handle the infima directly.
-/

end D5.S3.Arith.Robin.PriceRecord.IntegerInfimumPrimeBoundary
