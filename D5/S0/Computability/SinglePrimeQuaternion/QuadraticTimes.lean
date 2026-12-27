/- GID: D5/S0/Computability/SinglePrimeQuaternion/QuadraticTimes
   generality: G
   mirror-B: D5/B/S0/Computability/SinglePrimeQuaternion/QuadraticTimes
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: At every odd prime a two-rule Hurwitz program has exactly quadratic halting times. -/

import D5.S0.Computability.SinglePrimeQuaternion.CounterReduction
import Mathlib.Basic.Real.Basic

/-!
# Quadratic halting times at every odd prime

Let `π` be a split Hurwitz quaternion of norm `p ^ r` and `ν` a unit with `π ν = ν π̄`. The two
rules `π̄² / p ^ r` and `ν π̄ / p ^ r` move one unit from the first exponent of `π ^ u π̄ ^ w` to
the second, and exchange the exponents at the cost of one unit when the first is used up.

* `haltingTime_quadratic` gives the exact number of steps from every start `ε π ^ u π̄ ^ w`.
* `exists_program_without_linear_bound` states the consequence for every odd prime: a program of two
  rules whose halting times exceed every linear function of the height.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.Computability.SinglePrimeQuaternion.QuadraticTimes

open scoped Quaternion
open Quaternion (normSq)
open Machine CounterReduction

/-- The counter rules of the quadratic program. -/
private def rules : List (Bool × ℤ × ℤ) := [(false, -1, 1), (true, -1, 0)]

private theorem haltingTime_rules (n : ℕ) : ∀ u w : ℕ, u + w = n →
    haltingTime (counterStep rules) ((u : ℤ), (w : ℤ)) = ((u + n * (n + 1) / 2 : ℕ) : ℕ∞) := by
  induction n with
  | zero =>
    intro u w huw
    obtain ⟨rfl, rfl⟩ : u = 0 ∧ w = 0 := by omega
    have hs : counterStep rules (((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ)) = none := by decide
    rw [haltingTime_eq, hs]
    simp
  | succ n ihn =>
    intro u
    induction u with
    | zero =>
      intro w hw
      obtain rfl : w = n + 1 := by omega
      have hs : counterStep rules (((0 : ℕ) : ℤ), ((n + 1 : ℕ) : ℤ)) =
          some ((n : ℤ), ((0 : ℕ) : ℤ)) := by
        simp [counterStep, rules, counterMove]
      rw [haltingTime_eq, hs, Option.elim_some, ihn n 0 (by omega)]
      have h1 : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
      have h2 : n + n * (n + 1) / 2 + 1 = 0 + (n + 1) * (n + 1 + 1) / 2 := by omega
      rw [← h2]
      push_cast
      rfl
    | succ u ihu =>
      intro w hw
      have hs : counterStep rules (((u + 1 : ℕ) : ℤ), (w : ℤ)) =
          some ((u : ℤ), ((w + 1 : ℕ) : ℤ)) := by
        have h0 : (0 : ℤ) ≤ (w : ℤ) + 1 := by omega
        simp [counterStep, rules, counterMove, h0]
      rw [haltingTime_eq, hs, Option.elim_some, ihu (w + 1) (by omega)]
      have h2 : u + (n + 1) * (n + 1 + 1) / 2 + 1 = u + 1 + (n + 1) * (n + 1 + 1) / 2 := by omega
      rw [← h2]
      push_cast
      rfl

variable {p r : ℕ} {π ν : ℍ[ℚ]}

private theorem ne_zero (D : SplitDatum p r π ν) (hp : p.Prime) : π ≠ 0 := by
  rw [← Quaternion.normSq_ne_zero, D.normSq_eq]
  exact pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne_zero)

private theorem program_eq (D : SplitDatum p r π ν) (hp : p.Prime) :
    [star π ^ 2 / (p : ℍ[ℚ]) ^ r, ν * star π / (p : ℍ[ℚ]) ^ r] = rules.map (ruleOf π ν) := by
  have hπ := ne_zero D hp
  have hN : (p : ℍ[ℚ]) ^ r = π * star π := by
    rw [Quaternion.self_mul_star, D.normSq_eq]
    push_cast
    rfl
  have h1 : star π / (p : ℍ[ℚ]) ^ r = π⁻¹ := by
    rw [hN, div_eq_mul_inv, mul_inv_rev, mul_inv_cancel_left₀ (star_ne_zero.2 hπ)]
  have hc0 : Commute (star π) π := star_comm_self' π
  have hc : Commute (star π) π⁻¹ := hc0.inv_right₀
  have h2 : star π ^ 2 / (p : ℍ[ℚ]) ^ r = π⁻¹ * star π := by
    rw [sq, mul_div_assoc, h1, hc.eq]
  rw [h2, mul_div_assoc, h1]
  simp [rules, ruleOf]

/-- **Exact quadratic halting times.** The rules `π̄² / p ^ r` and `ν π̄ / p ^ r` form a program
over `p` with reduced norms `1` and `p ^ (-r)`. A start `ε π ^ u π̄ ^ w`, with `ε` a unit of the
Hurwitz order, has height `r n` with `n = u + w`, and the program halts from it after exactly
`u + n (n + 1) / 2` steps. -/
theorem haltingTime_quadratic (D : SplitDatum p r π ν) (hp : p.Prime) (ε : hurwitzˣ) (u w : ℕ) :
    IsProgram p [star π ^ 2 / (p : ℍ[ℚ]) ^ r, ν * star π / (p : ℍ[ℚ]) ^ r] ∧
      normSq (star π ^ 2 / (p : ℍ[ℚ]) ^ r) = 1 ∧
      normSq (ν * star π / (p : ℍ[ℚ]) ^ r) = (p : ℚ) ^ (-(r : ℤ)) ∧
      height p (((ε : hurwitz) : ℍ[ℚ]) * π ^ u * star π ^ w) = r * (u + w) ∧
      haltingTime (step [star π ^ 2 / (p : ℍ[ℚ]) ^ r, ν * star π / (p : ℍ[ℚ]) ^ r])
        (((ε : hurwitz) : ℍ[ℚ]) * π ^ u * star π ^ w) =
          ((u + (u + w) * (u + w + 1) / 2 : ℕ) : ℕ∞) := by
  obtain ⟨h1, h2, h3, h4⟩ := haltingTime_eq_counter D hp rules ε u w
  have he := program_eq D hp
  obtain ⟨e1, e2⟩ : star π ^ 2 / (p : ℍ[ℚ]) ^ r = ruleOf π ν (false, -1, 1) ∧
      ν * star π / (p : ℍ[ℚ]) ^ r = ruleOf π ν (true, -1, 0) := by
    simpa [rules] using he
  refine ⟨he ▸ h1, ?_, ?_, h3, ?_⟩
  · rw [e1, h2]
    simp
  · rw [e2, h2]
    congr 1
    ring
  · rw [he, h4]
    exact haltingTime_rules (u + w) u w rfl

/-- **No linear bound at any odd prime.** For every odd prime `p` there are an exponent `r ∈ {1, 2}`
and a program of two rules over `p`, of norms `1` and `p ^ (-r)`, that halts after exactly
`n (n + 3) / 2` steps from a suitable start of height `r n`, for every `n`. In particular its
halting times exceed every linear function of the height. -/
theorem exists_program_without_linear_bound {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    ∃ (r : ℕ) (q₁ q₂ : ℍ[ℚ]), (r = 1 ∨ r = 2) ∧ IsProgram p [q₁, q₂] ∧ normSq q₁ = 1 ∧
      normSq q₂ = (p : ℚ) ^ (-(r : ℤ)) ∧
      (∀ n : ℕ, ∃ Ψ ∈ hurwitz, Ψ ≠ 0 ∧ height p Ψ = r * n ∧
        haltingTime (step [q₁, q₂]) Ψ = ((n * (n + 3) / 2 : ℕ) : ℕ∞)) ∧
      ∀ C : ℝ, ∃ Ψ ∈ hurwitz, Ψ ≠ 0 ∧ ∃ T : ℕ, haltingTime (step [q₁, q₂]) Ψ = T ∧
        C * (1 + height p Ψ) < T := by
  obtain ⟨a₀, a₁, a₂, r, hr, -, -, -, D⟩ := exists_splitDatum hp h2
  generalize (⟨a₀, a₁, a₂, 0⟩ : ℍ[ℚ]) = π at D
  generalize (⟨0, 0, 0, 1⟩ : ℍ[ℚ]) = ν at D
  have hall : ∀ n : ℕ, π ^ n ∈ hurwitz ∧ π ^ n ≠ 0 ∧ height p (π ^ n) = r * n ∧
      haltingTime (step [star π ^ 2 / (p : ℍ[ℚ]) ^ r, ν * star π / (p : ℍ[ℚ]) ^ r]) (π ^ n) =
        ((n * (n + 3) / 2 : ℕ) : ℕ∞) := by
    intro n
    have h := haltingTime_quadratic D hp 1 n 0
    simp only [Units.val_one, OneMemClass.coe_one, one_mul, pow_zero, mul_one, add_zero,
      Nat.cast_zero] at h
    refine ⟨hurwitz.pow_mem D.mem n, pow_ne_zero _ (ne_zero D hp), h.2.2.2.1, ?_⟩
    rw [h.2.2.2.2]
    congr 1
    have : n * (n + 3) = n * (n + 1) + 2 * n := by ring
    omega
  obtain ⟨h1, h3, h4, -, -⟩ := haltingTime_quadratic D hp 1 0 0
  refine ⟨r, _, _, hr, h1, h3, h4, fun n => ⟨_, hall n⟩, fun C => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * |C| * (r + 1))
  obtain ⟨m1, m2, m3, m4⟩ := hall n
  refine ⟨_, m1, m2, _, m4, ?_⟩
  rw [m3]
  have h5 : (n : ℝ) * (n + 3) = 2 * ((n * (n + 3) / 2 : ℕ) : ℝ) := by
    have h6 : 2 * (n * (n + 3) / 2) = n * (n + 3) := by
      have he : 2 ∣ n * (n + 3) := by
        have h7 : n * (n + 3) = n * (n + 1) + 2 * n := by ring
        rw [h7]
        exact (Nat.even_mul_succ_self n).two_dvd.add (dvd_mul_right 2 n)
      omega
    exact_mod_cast h6.symm
  have hC0 := abs_nonneg C
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hn1 : (1 : ℝ) ≤ n := by
    have : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
    exact_mod_cast Nat.pos_of_ne_zero (by rintro rfl; simp at this)
  push_cast
  have h7 : C * (1 + r * n) ≤ |C| * (1 + r * n) :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
  have h8 : |C| * (1 + r * n) ≤ |C| * ((r + 1) * n) := by
    apply mul_le_mul_of_nonneg_left _ hC0
    nlinarith
  have h9 : 2 * |C| * (r + 1) * n < n * n := mul_lt_mul_of_pos_right hn (by linarith)
  nlinarith

end D5.S0.Computability.SinglePrimeQuaternion.QuadraticTimes
