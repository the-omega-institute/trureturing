/- GID: D5/S3/Combinatorics/Permutation/Cayley/Song1212Series
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Permutation/Cayley/Song1212Series
   mirror-E: none(waiver:evidence - not - specified - by - formal - manifest)
   anchors: []
   utility: none
   digest: The 1212-avoider series satisfies Song's formal derivative and integral identities. -/

module

public import D5.S3.Combinatorics.Permutation.Cayley.Song1212Runs
public import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Equation (25) for 1212 avoidance

The binomial transform for positive lengths is the coefficient identity
for the product of the derivative of the primitive series and the exponential
series. The constant term of the general series is one.
-/

public section

namespace D5.S3.Combinatorics.Permutation.Cayley.Song1212

open scoped PowerSeries BigOperators Nat

/-- The EGF of a sequence of finite counts. -/
def egf (a : ℕ → ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (a n : ℚ) / (n ! : ℚ)

/-- Antiderivative of a rational formal power series with zero constant term. -/
noncomputable def integralZero (f : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk (fun
    | 0 => 0
    | n + 1 => PowerSeries.coeff n f / (n + 1 : ℚ))

private theorem derivative_egf_coeff (a : ℕ → ℕ) (n : ℕ) :
    PowerSeries.coeff n (d⁄dX (egf a)) = (a (n + 1) : ℚ) / (n ! : ℚ) := by
  rw [PowerSeries.coeff_derivative, egf, PowerSeries.coeff_mk, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add_one]
  have hn : (n + 1 : ℚ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
  have hf : (n ! : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero n)
  field_simp

/-- Equation (25) as a derivative identity over rational formal power series. -/
theorem derivative_identity :
    d⁄dX (egf generalCount) = PowerSeries.exp ℚ * d⁄dX (egf primitiveCount) := by
  rw [mul_comm]
  ext n
  rw [derivative_egf_coeff, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, binomial_transform]
  simp only [Nat.cast_sum, Nat.cast_mul, div_eq_mul_inv, Finset.sum_mul, PowerSeries.coeff_exp,
    Algebra.algebraMap_self, RingHom.id_apply, derivative_egf_coeff]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hchoose : (n.choose j : ℚ) * (j ! : ℚ) * ((n - j)! : ℚ) = (n ! : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
  have hf : (n ! : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero n)
  have hfj : (j ! : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero j)
  have hfd : ((n - j)! : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero (n - j))
  field_simp
  linear_combination (primitiveCount (j + 1) : ℚ) * hchoose

/-- The forward EGF equation with the constant term fixed by the empty word. -/
theorem integral_identity :
    egf generalCount = 1 + integralZero (PowerSeries.exp ℚ * d⁄dX (egf primitiveCount)) := by
  apply PowerSeries.derivative.ext
  · rw [derivative_identity]
    ext n
    simp only [map_add, PowerSeries.derivative_one, zero_add, PowerSeries.coeff_derivative,
      integralZero, PowerSeries.coeff_mk]
    have hn : (n + 1 : ℚ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
    field_simp
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [egf, integralZero, general_count_zero]

end D5.S3.Combinatorics.Permutation.Cayley.Song1212
