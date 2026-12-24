/- GID: D5/S3/Arith/Pisano/BenfieldLippardTable8Refutation
   generality: I
   mirror-B: D5/B/S3/Arith/Pisano/BenfieldLippardTable8Refutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Arith/Pisano/BenfieldLippardTable8Refutation.claim; result=D5/S3/Arith/Pisano/BenfieldLippardTable8Refutation.result; claim=D5/S3/Arith/Pisano/BenfieldLippardTable8Refutation.claim
   digest: The (1, 2) cell of Table 8 predicts two zeros modulo six, but the period has one. -/

import D5.S3.Arith.Pisano.BenfieldLippardPisanoInfiniteRangeRefutation

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Arith.Pisano.BenfieldLippardTable8Refutation

open D5.S3.Arith.Pisano.BenfieldLippardPisanoInfiniteRangeRefutation (fib TailPeriod zeroCount)

private def residue (m k : ℕ) : ZMod m := (fib 4 (-1) k : ZMod m)

private def IsLeastPositivePeriod (a : ℤ) (m p : ℕ) : Prop :=
  0 < p ∧ TailPeriod a (-1) m 0 p ∧
    ∀ q : ℕ, 0 < q → TailPeriod a (-1) m 0 q → p ≤ q

private theorem residue_step (m k : ℕ) :
    residue m (k + 2) = 4 * residue m (k + 1) + (-1) * residue m k := by
  change ((4 * fib 4 (-1) (k + 1) + (-1) * fib 4 (-1) k : ℤ) : ZMod m) = _
  simp only [Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_ofNat, Int.cast_one, residue]

private theorem period_of_return (m p : ℕ)
    (hzero : residue m (0 + p) = residue m 0)
    (hone : residue m (1 + p) = residue m 1) :
    ∀ k : ℕ, residue m (k + p) = residue m k
  | 0 => hzero
  | 1 => hone
  | k + 2 => by
    rw [show k + 2 + p = (k + p) + 2 by omega, residue_step m (k + p),
      residue_step m k, show k + p + 1 = k + 1 + p by omega,
      period_of_return m p hzero hone (k + 1), period_of_return m p hzero hone k]

-- Returning to the initial pair gives a period by the recurrence. Every smaller
-- positive shift must fail to return to that pair for the period to be least.
private theorem least_period_of_return (m p : ℕ) (hpos : 0 < p)
    (hzero : residue m (0 + p) = residue m 0)
    (hone : residue m (1 + p) = residue m 1)
    (hsmall : ∀ q : Fin p, 0 < q.val →
      ¬ (residue m (0 + q.val) = residue m 0 ∧ residue m (1 + q.val) = residue m 1)) :
    IsLeastPositivePeriod 4 m p := by
  refine ⟨hpos, ?_, ?_⟩
  · intro k _
    exact period_of_return m p hzero hone k
  · intro q hq hperiod
    by_cases h : p ≤ q
    · exact h
    · exact False.elim (hsmall ⟨q, Nat.lt_of_not_ge h⟩ hq
        ⟨hperiod 0 (by decide), hperiod 1 (by decide)⟩)

/-- The unrestricted reading of Benfield–Lippard, arXiv:2407.20048v2,
Conjecture 5.2, Table 8, cell `(1, 2)`, for nondegenerate `(a,-1)` recurrences.
The claim makes no additional parity assumption on the parameters and moduli. -/
def claim : Prop :=
  ∀ (a : ℤ) (m n pm pn pl : ℕ), 2 < a.natAbs → 1 < m → 1 < n →
    IsLeastPositivePeriod a m pm → IsLeastPositivePeriod a n pn →
    IsLeastPositivePeriod a (Nat.lcm m n) pl →
    zeroCount a (-1) m 0 pm = 1 → zeroCount a (-1) n 0 pn = 2 →
    zeroCount a (-1) (Nat.lcm m n) 0 pl = 2

/-- The period modulo six is `0, 1, 4, 3, 2, 5`, with exactly one zero. -/
theorem result : ¬ claim := by
  intro hclaim
  have hp2 : IsLeastPositivePeriod 4 2 2 :=
    least_period_of_return 2 2 (by decide) (by decide) (by decide) (by decide)
  have hp3 : IsLeastPositivePeriod 4 3 6 :=
    least_period_of_return 3 6 (by decide) (by decide) (by decide) (by decide)
  have hp6 : IsLeastPositivePeriod 4 (Nat.lcm 2 3) 6 :=
    least_period_of_return 6 6 (by decide) (by decide) (by decide) (by decide)
  have hz2 : zeroCount 4 (-1) 2 0 2 = 1 := by decide
  have hz3 : zeroCount 4 (-1) 3 0 6 = 2 := by decide
  have hz6 : zeroCount 4 (-1) (Nat.lcm 2 3) 0 6 = 1 := by decide
  have h := hclaim 4 2 3 2 6 6 (by decide) (by decide) (by decide) hp2 hp3 hp6 hz2 hz3
  rw [hz6] at h
  contradiction

end D5.S3.Arith.Pisano.BenfieldLippardTable8Refutation
