/- GID: D5/S3/Combinatorics/TraceAvoidingArrays/Recurrence/HardinWidthFourTransfer
   generality: I
   mirror-B: D5/B/S3/Combinatorics/TraceAvoidingArrays/Recurrence/HardinWidthFourTransfer
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Saturated width-four transfer action and recurrence for every proper word. -/

import D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinActualTransfers
import D5.S3.StatisticalMechanics.Potts.CrossedStripDefects.HardinA229530Strip

/-! The original saturated scanner supplies the proper-word quotient on every power. -/

open scoped BigOperators

namespace D5.S3.Combinatorics.TraceAvoidingArrays.HardinWidthFourTransfer

open HardinActualTransfers
open HardinThinGraphTransport (Row proper compatible continuation)
open HardinSourceContinuations (sourceClass M)
open D5.S3.StatisticalMechanics.Potts.CrossedStripDefects

-- Index zero is unreachable in the saturated scanner and is completed as a fixed point.
/-- The saturated three-colour transfer on the four source class indices. -/
def quotient : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 3, 1, 4], ![0, 1, 1, 2], ![0, 2, 1, 3]]

private theorem class_ne_zero (p : Row 3) : sourceClass (true, true) p ≠ 0 := by
  simp only [sourceClass, Bool.true_eq_false, ite_false]
  split_ifs <;> decide

private theorem quotient_entry :
    ∀ i j : Fin 4, i ≠ 0 → quotient i j = M i j / 16 := by
  intro i j hi
  fin_cases i <;> fin_cases j <;> first | exact (hi rfl).elim | decide +kernel

private theorem row_fibres (p : Word 3) (j : Fin 4) :
    (∑ q : Word 3, if sourceClass (true, true) q.val = j then wordTransfer true 3 p q else 0) =
      quotient (sourceClass (true, true) p.val) j := by
  change (∑ q : Word 3, if sourceClass (true, true) q.val = j then
    if compatible true p.val q.val then (1 : ℤ) else 0 else 0) = _
  rw [sum_words (fun q => if sourceClass (true, true) q = j then
    if compatible true p.val q then (1 : ℤ) else 0 else 0)]
  rw [quotient_entry _ _ (class_ne_zero p.val),
    ← Int.eq_ediv_of_mul_eq_right (by decide : (16 : ℤ) ≠ 0)
      (HardinA229530Strip.raw_successors p.val p.property j)]
  apply Finset.sum_congr rfl
  intro q _
  by_cases hp : proper q <;> by_cases hc : compatible true p.val q <;>
    by_cases hj : sourceClass (true, true) q = j <;> simp [hp, hc, hj]

/-- Every power acts on every pulled-back integer vector by the same source quotient. -/
theorem power_action (v : Fin 4 → ℤ) (m : ℕ) (p : Word 3) :
    ((wordTransfer true 3) ^ m).mulVec (fun q => v (sourceClass (true, true) q.val)) p =
      (quotient ^ m).mulVec v (sourceClass (true, true) p.val) :=
  (row_fibres_iff_pow_mulVec (wordTransfer true 3) quotient
    (fun q => sourceClass (true, true) q.val)).mp row_fibres v m p

private def powers : Fin 4 → Fin 4 → ℤ :=
  ![![1, 1, 1, 1], ![1, 8, 4, 6], ![1, 52, 24, 38], ![1, 332, 152, 242]]

private theorem base_relation : IsLagRelation quotient 0 (![8, -11, 4] : Fin 3 → ℤ) := by
  have tabulated := TransferMatrix.tabulatedPowers quotient 3 powers
    (List.ofFn_inj.mp rfl)
    (fun t => by fin_cases t <;> (apply List.ofFn_inj.mp; rfl))
  have lhs : (quotient ^ 3).mulVec (1 : Fin 4 → ℤ) = powers (Fin.last 3) :=
    tabulated (Fin.last 3)
  have rhs (j : Fin 3) : (quotient ^ (3 - (j.val + 1))).mulVec (1 : Fin 4 → ℤ) =
      powers ⟨3 - (j.val + 1), by omega⟩ := tabulated ⟨_, _⟩
  have last : powers (Fin.last 3) = ∑ j : Fin 3,
      (![8, -11, 4] : Fin 3 → ℤ) j • powers ⟨3 - (j.val + 1), by omega⟩ :=
    List.ofFn_inj.mp rfl
  simpa only [IsLagRelation, Nat.zero_add, lhs, rhs] using last

private theorem quotient_relation (m : ℕ) :
    IsLagRelation quotient m (![8, -11, 4] : Fin 3 → ℤ) := by
  have base := base_relation
  simp only [IsLagRelation, Nat.zero_add] at base
  have shifted := congrArg (fun v => (quotient ^ m).mulVec v) base
  have exponent (j : Fin 3) : m + (3 - (j.val + 1)) = m + 3 - (j.val + 1) := by
    have hj := j.isLt
    omega
  simpa only [IsLagRelation, Matrix.mulVec_sum, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    ← pow_add, exponent] using shifted

/-- The actual width-four proper-word continuation satisfies the source lag at every shift. -/
theorem continuation_recurrence (m : ℕ) (p : Word 3) :
    (continuation true (m + 3) p.val : ℤ) =
      ∑ j : Fin 3, (![8, -11, 4] : Fin 3 → ℤ) j *
        (continuation true (m + 3 - (j.val + 1)) p.val : ℤ) := by
  have action (n : ℕ) : (continuation true n p.val : ℤ) =
      (quotient ^ n).mulVec (1 : Fin 4 → ℤ) (sourceClass (true, true) p.val) :=
    (word_power true 3 n p).symm.trans (power_action (1 : Fin 4 → ℤ) n p)
  have h := quotient_relation m
  unfold IsLagRelation at h
  simpa only [action, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
    congrFun h (sourceClass (true, true) p.val)

end D5.S3.Combinatorics.TraceAvoidingArrays.HardinWidthFourTransfer
