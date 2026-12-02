/- GID: D5/S3/Combinatorics/Graph/Polynomials/ConsecutiveViolationPolynomial
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Polynomials/ConsecutiveViolationPolynomial
   mirror-E: none(waiver:exact-polynomial-determinant)
   anchors: [mathlib/module/Mathlib.Analysis.Polynomial.Basic]
   utility: none
   digest: Reflected candidate polynomials have arbitrarily long consecutive violations. -/

import D5.S3.Combinatorics.Graph.Polynomials.IndependencePowerCoefficients
import D5.S3.Combinatorics.Graph.Polynomials.ConsecutiveViolationParameters
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Tactic.FieldSimp

/-! The polynomial stage of the proposed tree construction in issue #35404. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Combinatorics.Graph.Polynomials.ConsecutiveViolationPolynomial

open Polynomial Filter
open IndependencePowerCoefficients ConsecutiveViolationParameters
open scoped Polynomial

private def qA : ℚ[X] := 10 + 15 * X + 7 * X ^ 2 + X ^ 3
private def qB : ℚ[X] := 6 + 11 * X + 6 * X ^ 2 + X ^ 3
private def hA (l : ℕ) : ℚ[X] := (1 + X) ^ l + X * (2 + X) ^ l
private def hB (l : ℕ) : ℚ[X] := (2 + X) ^ l

/-- The reflected polynomial predicted by the two cases of root occupancy. -/
def reflectedPolynomial (l m : ℕ) : ℚ[X] :=
  ((1 + X) ^ l + X * (2 + X) ^ l) * (1 + 10 * X + 15 * X ^ 2 + 7 * X ^ 3 + X ^ 4) ^ m +
    (2 + X) ^ l * (1 + 6 * X + 11 * X ^ 2 + 6 * X ^ 3 + X ^ 4) ^ m

private def exponentCoeff (l r : ℕ) : ℚ[X] :=
  exponentPolynomial (hA l) qA r + exponentPolynomial (hB l) qB r

private def topCoeff (l r : ℕ) : ℚ := (10 ^ r + 2 ^ l * 6 ^ r) / (r.factorial : ℚ)

private theorem eval_exponentCoeff (l r m : ℕ) :
    (exponentCoeff l r).eval (m : ℚ) = (reflectedPolynomial l m).coeff r := by
  rw [exponentCoeff, eval_add, eval_exponentPolynomial, eval_exponentPolynomial,
    reflectedPolynomial, coeff_add]
  have ha : 1 + X * qA = (1 + 10 * X + 15 * X ^ 2 + 7 * X ^ 3 + X ^ 4 : ℚ[X]) := by
    unfold qA; ring
  have hb : 1 + X * qB = (1 + 6 * X + 11 * X ^ 2 + 6 * X ^ 3 + X ^ 4 : ℚ[X]) := by
    unfold qB; ring
  rw [ha, hb, hA, hB]

private theorem degree_exponentCoeff (l r : ℕ) : (exponentCoeff l r).natDegree ≤ r :=
  natDegree_add_le_of_degree_le (natDegree_exponentPolynomial_le _ _ _)
    (natDegree_exponentPolynomial_le _ _ _)

private theorem coeff_exponentCoeff (l r : ℕ) : (exponentCoeff l r).coeff r = topCoeff l r := by
  simp only [exponentCoeff, coeff_add, coeff_exponentPolynomial_top]
  change constantCoeff (hA l) * constantCoeff qA ^ r / _ +
    constantCoeff (hB l) * constantCoeff qB ^ r / _ = _
  have hx : constantCoeff (X : ℚ[X]) = 0 := by
    change (X : ℚ[X]).coeff 0 = 0
    simp
  have ha : constantCoeff (hA l) = 1 := by
    simp only [hA, map_add, map_mul, map_pow, map_one, hx, add_zero,
      one_pow, zero_mul]
  have hb : constantCoeff (hB l) = (2 : ℚ) ^ l := by
    simp only [hB, map_pow, map_add, map_ofNat, hx, add_zero]
  rw [ha, hb]
  simp [qA, qB, topCoeff, add_div]

/-- The exact rational polynomial in the number of path copies whose evaluation
is the log-concavity determinant at the positive reflected index `n+1`. -/
def determinantPolynomial (l n : ℕ) : ℚ[X] :=
  exponentCoeff l n * exponentCoeff l (n + 2) - exponentCoeff l (n + 1) ^ 2

private theorem determinant_degree (l n : ℕ) :
    (determinantPolynomial l n).natDegree ≤ (n + 1) + (n + 1) := by
  unfold determinantPolynomial
  rw [pow_two]
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · exact (natDegree_mul_le_of_le (degree_exponentCoeff l n)
      (degree_exponentCoeff l (n + 2))).trans (by omega)
  · exact natDegree_mul_le_of_le (degree_exponentCoeff l (n + 1))
      (degree_exponentCoeff l (n + 1))

private theorem determinant_coeff (l n : ℕ) :
    (determinantPolynomial l n).coeff ((n + 1) + (n + 1)) =
      topCoeff l n * topCoeff l (n + 2) - topCoeff l (n + 1) ^ 2 := by
  unfold determinantPolynomial
  rw [pow_two, coeff_sub]
  have he : (n + 1) + (n + 1) = n + (n + 2) := by omega
  conv_lhs =>
    lhs
    rw [he, coeff_mul_add_eq_of_natDegree_le (degree_exponentCoeff l n)
      (degree_exponentCoeff l (n + 2))]
  rw [coeff_mul_add_eq_of_natDegree_le (degree_exponentCoeff l (n + 1))
    (degree_exponentCoeff l (n + 1)), coeff_exponentCoeff, coeff_exponentCoeff,
    coeff_exponentCoeff, pow_two]

private theorem determinant_eval (l n m : ℕ) : (determinantPolynomial l n).eval (m : ℚ) =
    (reflectedPolynomial l m).coeff n * (reflectedPolynomial l m).coeff (n + 2) -
      ((reflectedPolynomial l m).coeff (n + 1)) ^ 2 := by
  simp [determinantPolynomial, eval_exponentCoeff]

/-- Exact leading-degree coefficient of the determinant polynomial. -/
theorem determinant_top (l n : ℕ) :
    (determinantPolynomial l n).coeff ((n + 1) + (n + 1)) =
      let t : ℚ := 2 ^ l * (3 / 5) ^ (n + 1)
      (10 : ℚ) ^ ((n + 1) + (n + 1)) /
        (((n + 1).factorial : ℚ) ^ 2 * (n + 2 : ℕ)) *
          (4 * ((n + 1 : ℕ) : ℚ) / 15 * t - (1 + t) ^ 2) := by
  rw [determinant_coeff]
  let u : ℚ := 10 ^ n
  let v : ℚ := 2 ^ l * 6 ^ n
  let t : ℚ := 2 ^ l * (3 / 5) ^ (n + 1)
  have ht : 10 * u * t = 6 * v := by
    have h : (10 : ℚ) ^ n * (3 / 5 : ℚ) ^ n = 6 ^ n := by
      rw [← mul_pow]
      norm_num
    dsimp [u, v, t]
    rw [pow_succ]
    calc
      _ = 6 * 2 ^ l * ((10 : ℚ) ^ n * (3 / 5 : ℚ) ^ n) := by ring
      _ = _ := by rw [h]; ring
  have hv : v = 10 * u * t / 6 := by linarith
  have h0 : topCoeff l n = (u + v) / (n.factorial : ℚ) := rfl
  have h1 : topCoeff l (n + 1) = (10 * u + 6 * v) /
      (((n + 1 : ℕ) : ℚ) * n.factorial) := by
    unfold topCoeff u v
    rw [Nat.factorial_succ]
    push_cast
    simp only [pow_succ]
    ring
  have h2 : topCoeff l (n + 2) = (100 * u + 36 * v) /
      (((n + 2 : ℕ) : ℚ) * ((n + 1 : ℕ) : ℚ) * n.factorial) := by
    unfold topCoeff u v
    rw [show n + 2 = (n + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    simp only [pow_succ]
    ring
  rw [h0, h1, h2, hv]
  change _ = _ * (4 * ((n + 1 : ℕ) : ℚ) / 15 * t - (1 + t) ^ 2)
  rw [pow_add, Nat.factorial_succ]
  push_cast
  simp only [pow_succ]
  have hu : (10 : ℚ) ^ n = u := rfl
  rw [hu]
  have hf : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
  have hn2 : (n : ℚ) + 2 ≠ 0 := by positivity
  field_simp
  ring

private theorem determinant_eventually_pos (l n : ℕ)
    (h : 0 < (determinantPolynomial l n).coeff ((n + 1) + (n + 1))) :
    ∀ᶠ m : ℕ in atTop,
      (reflectedPolynomial l m).coeff (n + 1) ^ 2 <
        (reflectedPolynomial l m).coeff n * (reflectedPolynomial l m).coeff (n + 2) := by
  let d := determinantPolynomial l n
  have hdeg : d.natDegree = (n + 1) + (n + 1) :=
    natDegree_eq_of_le_of_coeff_ne_zero (determinant_degree l n) h.ne'
  have hlead : 0 < d.leadingCoeff := by rw [← coeff_natDegree, hdeg]; exact h
  have hdpos : 0 < d.degree := natDegree_pos_iff_degree_pos.mp (by rw [hdeg]; omega)
  have hlim := (d.tendsto_atTop_of_leadingCoeff_nonneg hdpos hlead.le).comp
    (tendsto_natCast_atTop_atTop (R := ℚ))
  filter_upwards [hlim.eventually_gt_atTop (0 : ℚ)] with m hm
  change 0 < (determinantPolynomial l n).eval (m : ℚ) at hm
  rw [determinant_eval] at hm
  exact sub_pos.mp hm

/-- For every positive K there are fixed arm and index parameters for which
all sufficiently large copy counts give K consecutive positive determinants
in the candidate reflected polynomial. -/
theorem eventually_consecutive_violations (K : ℕ) (hK : 0 < K) :
    ∃ j : ℕ, 0 < j ∧ ∀ᶠ m : ℕ in atTop,
      ∀ h : Fin K,
        (reflectedPolynomial (15 * 5 ^ K) m).coeff (j + h.val) ^ 2 <
          (reflectedPolynomial (15 * 5 ^ K) m).coeff (j + h.val - 1) *
            (reflectedPolynomial (15 * 5 ^ K) m).coeff (j + h.val + 1) := by
  obtain ⟨j, hj, _, hblock⟩ := exists_positive_block K hK
  have hjpos : 0 < j := by omega
  refine ⟨j, hjpos, ?_⟩
  rw [Filter.eventually_all]
  intro h
  let n := j + h.val - 1
  have hn : n + 1 = j + h.val := by dsimp [n]; omega
  have hpos := (hblock h.val h.isLt).2.2
  have htop : 0 < (determinantPolynomial (15 * 5 ^ K) n).coeff ((n + 1) + (n + 1)) := by
    rw [determinant_top, hn]
    dsimp only
    exact mul_pos (by positivity) hpos
  have he := determinant_eventually_pos (15 * 5 ^ K) n htop
  simpa only [hn, show n + 2 = j + h.val + 1 by omega, n] using he

#print axioms determinant_top
#print axioms eventually_consecutive_violations

end D5.S3.Combinatorics.Graph.Polynomials.ConsecutiveViolationPolynomial
