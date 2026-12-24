/- GID: D5/S0/Automata/ComplementaryBitBlocks
   generality: G
   mirror-B: D5/B/S0/Automata/ComplementaryBitBlocks
   mirror-E: none(waiver:bit-block-characterization)
   anchors: []
   utility: none
   digest: No-11 on complementary bit blocks is controlled by alternation and the join. -/

import Init.Data.BitVec.Lemmas
import Lean.Elab.Tactic.Omega

set_option autoImplicit false

namespace D5.S0.Automata.ComplementaryBitBlocks

private theorem no11_iff {width : Nat} (word : BitVec width) :
    word &&& (word >>> 1) = 0 ↔
      ∀ i, i + 1 < width → (word.getLsbD i && word.getLsbD (i + 1)) = false := by
  change word &&& (word >>> 1) = 0#width ↔ _
  rw [BitVec.eq_of_getLsbD_eq_iff]
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero, Nat.add_comm 1]
  constructor
  · exact fun h i hi => h i (by omega)
  · intro h i hi
    by_cases next : i + 1 < width
    · exact h i next
    · simp [BitVec.getLsbD_of_ge word (i + 1) (by omega)]

/-- Nonempty equal-width complementary blocks have no adjacent ones exactly
when the high block alternates and the two bits across the join are not both one.
Indices count from the least significant bit. -/
theorem no11_complementary_append_iff {width : Nat} (q : BitVec (width + 1)) :
    (q ++ ~~~q) &&& ((q ++ ~~~q) >>> 1) = 0 ↔
      (∀ i, i < width → q.getLsbD i ≠ q.getLsbD (i + 1)) ∧
      (!q.getLsbD width && q.getLsbD 0) = false := by
  rw [no11_iff]
  have joinBits :
      ((q ++ ~~~q).getLsbD width && (q ++ ~~~q).getLsbD (width + 1)) =
        (!q.getLsbD width && q.getLsbD 0) := by
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_not,
      show width < width + 1 by omega, ite_true, Nat.lt_irrefl, ite_false,
      Nat.sub_self, decide_true, Bool.true_and]
  constructor
  · intro h
    constructor
    · intro i hi
      have low := h i (by omega)
      have high := h (width + 1 + i) (by omega)
      simp only [BitVec.getLsbD_append, show i + 1 < width + 1 by omega,
        show i < width + 1 by omega, ite_true, BitVec.getLsbD_not, decide_true,
        Bool.true_and] at low
      simp only [BitVec.getLsbD_append, ite_false, show ¬ width + 1 + i < width + 1 by omega,
        show ¬ width + 1 + i + 1 < width + 1 by omega,
        show width + 1 + i - (width + 1) = i by omega,
        show width + 1 + i + 1 - (width + 1) = i + 1 by omega] at high
      revert low high
      cases q.getLsbD i <;> cases q.getLsbD (i + 1) <;> decide
    · exact joinBits ▸ h width (by omega)
  · rintro ⟨alternates, join⟩ i hi
    by_cases hLow : i < width
    · have h := alternates i hLow
      simp only [BitVec.getLsbD_append, show i + 1 < width + 1 by omega,
        show i < width + 1 by omega, ite_true, BitVec.getLsbD_not, decide_true, Bool.true_and]
      revert h
      cases q.getLsbD i <;> cases q.getLsbD (i + 1) <;> decide
    · by_cases hJoin : i = width
      · subst i
        exact joinBits.symm ▸ join
      · have startHigh : width + 1 ≤ i := by omega
        let j := i - (width + 1)
        have h := alternates j (by dsimp [j]; omega)
        simp only [BitVec.getLsbD_append, ite_false, show ¬ i < width + 1 by omega,
          show ¬ i + 1 < width + 1 by omega, show i + 1 - (width + 1) = j + 1 by
            dsimp [j]
            omega, show i - (width + 1) = j by rfl]
        revert h
        cases q.getLsbD j <;> cases q.getLsbD (j + 1) <;> decide

/-- In an alternating word, the endpoint agrees with the initial bit precisely at
an even index. The final bit determines the parity restriction at the join. -/
private theorem alternating_endpoint {width : Nat} (q : BitVec (width + 1))
    (h : ∀ i, i < width → q.getLsbD i ≠ q.getLsbD (i + 1)) (i : Nat) (hi : i ≤ width) :
    q.getLsbD i = if i % 2 = 0 then q.getLsbD 0 else !q.getLsbD 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    have alt : q.getLsbD (i + 1) = !q.getLsbD i := by
      have next := h i (by omega)
      revert next
      cases q.getLsbD i <;> cases q.getLsbD (i + 1) <;> decide
    rw [alt, ih (by omega)]
    by_cases even : i % 2 = 0
    · simp [even, show (i + 1) % 2 ≠ 0 by omega]
    · simp [even, show (i + 1) % 2 = 0 by omega]

/-- For odd block length the join accepts either alternating phase. For even
block length the high block must end in zero, since its most significant bit
is opposite its least significant bit. The high block is written first. -/
theorem no11_complementary_append_iff_parity {width : Nat} (q : BitVec (width + 1)) :
    (q ++ ~~~q) &&& ((q ++ ~~~q) >>> 1) = 0 ↔
      (∀ i, i < width → q.getLsbD i ≠ q.getLsbD (i + 1)) ∧
      (width % 2 = 0 ∨ q.getLsbD 0 = false) := by
  rw [no11_complementary_append_iff]
  refine and_congr_right fun h => ?_
  rw [alternating_endpoint q h width (Nat.le_refl _)]
  by_cases even : width % 2 = 0
  · simp [even]
  · simp [even]

end D5.S0.Automata.ComplementaryBitBlocks
