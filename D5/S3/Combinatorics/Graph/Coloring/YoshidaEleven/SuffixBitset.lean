/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/SuffixBitset
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/PrefixTree.checkTree_sound; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/SixVertices/Target10/Upper.forces_eleven
   digest: Represent suffix domains and incident color agreements as bitsets. -/

import D5.S3.Combinatorics.Graph.YoshidaCycleProbe.Replay

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven

/-- A bitset indexed by the complete numeric domain of incident masks. -/
def domain (n : Nat) : Nat := 2 ^ (2 ^ n) - 1

/-- Bit `s` is set when suffix `s` has the required colors at the occupied
positions below `n`. Each free edge doubles the represented cube. -/
def cube (occupied red : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 =>
    let lo := cube occupied red n
    let hi := lo <<< (2 ^ n)
    if occupied.testBit n then
      if red.testBit n then hi else lo
    else lo ||| hi

def SuffixMatches (occupied red n s : Nat) : Prop :=
  ∀ i < n, occupied.testBit i = true → s.testBit i = red.testBit i

private theorem matches_succ {o r n s : Nat} :
    SuffixMatches o r (n + 1) s ↔
      SuffixMatches o r n s ∧ (o.testBit n = true → s.testBit n = r.testBit n) := by
  constructor
  · intro h
    exact ⟨fun i hi => h i (by omega), h n (by omega)⟩
  · rintro ⟨lo, hi⟩ i hb
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hb) with h | rfl
    · exact lo i h
    · exact hi

private theorem matches_add {o r n s : Nat} :
    SuffixMatches o r n (2 ^ n + s) ↔ SuffixMatches o r n s := by
  unfold SuffixMatches
  constructor <;> intro h i hi hb
  · rw [← Nat.testBit_two_pow_add_gt hi s]
    exact h i hi hb
  · rw [Nat.testBit_two_pow_add_gt hi s]
    exact h i hi hb

theorem cube_bit (occupied red n s : Nat) :
    (cube occupied red n).testBit s = true ↔
      s < 2 ^ n ∧ SuffixMatches occupied red n s := by
  induction n generalizing s with
  | zero => simp [cube, SuffixMatches, Nat.testBit_one_eq_true_iff_self_eq_zero]
  | succ n ih =>
    by_cases hlo : s < 2 ^ n
    · have hb : s.testBit n = false := Nat.testBit_lt_two_pow hlo
      have hn : s < 2 ^ (n + 1) := by rw [Nat.pow_succ]; omega
      rw [matches_succ]
      cases ho : occupied.testBit n <;> cases hr : red.testBit n <;>
        simp [cube, ho, hr, Nat.testBit_or, Nat.not_le_of_lt hlo, hb, ih, hlo, hn]
    · have hz : (cube occupied red n).testBit s = false := by
        apply Bool.eq_false_iff.mpr
        exact fun h => hlo ((ih s).mp h).1
      have hle : 2 ^ n ≤ s := by omega
      have hs : s = 2 ^ n + (s - 2 ^ n) := by omega
      have hbound : s < 2 ^ (n + 1) ↔ s - 2 ^ n < 2 ^ n := by
        rw [Nat.pow_succ]
        omega
      have hm : SuffixMatches occupied red n s ↔
          SuffixMatches occupied red n (s - 2 ^ n) := by
        conv_lhs => rw [hs]
        exact matches_add
      rw [matches_succ, hbound, hm]
      by_cases hn : s - 2 ^ n < 2 ^ n
      · have hb : s.testBit n = true := by
          conv_lhs => rw [hs]
          rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hn]
          rfl
        cases ho : occupied.testBit n <;> cases hr : red.testBit n <;>
          simp [cube, ho, hr, Nat.testBit_or, hle, hz, hb, ih, hn]
      · have hh : (cube occupied red n).testBit (s - 2 ^ n) = false := by
          apply Bool.eq_false_iff.mpr
          exact fun h => hn ((ih _).mp h).1
        cases ho : occupied.testBit n <;> cases hr : red.testBit n <;>
          simp only [cube, ho, hr, Bool.false_eq_true, ite_false, ite_true, Nat.testBit_or,
            Nat.testBit_shiftLeft, hle, decide_true, Bool.true_and, hz, hh, Bool.or_self, hn,
            Bool.false_eq_true, false_and]

theorem domain_bit (n s : Nat) : (domain n).testBit s = true ↔ s < 2 ^ n := by
  simp [domain]

/-- Clear every donated point from the set still awaiting a witness. -/
def remove (remaining donated : Nat) : Nat :=
  remaining ^^^ (remaining &&& donated)

theorem remove_bit (remaining donated s : Nat) :
    (remove remaining donated).testBit s =
      (remaining.testBit s && !donated.testBit s) := by
  simp only [remove, Nat.testBit_xor, Nat.testBit_and]
  cases remaining.testBit s <;> cases donated.testBit s <;> rfl

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven
