/- GID: D5/S3/Combinatorics/CircularWords/RingClosureRules
   generality: G
   mirror-B: D5/B/S3/Combinatorics/CircularWords/RingClosureRules
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Subsets of a finite ring of positions closed under two step rules, and the rules that force the whole ring. -/
import Mathlib.Data.List.TFAE
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace D5.S3.Combinatorics.CircularWords.RingClosureRules

/-- The first two rules produce two adjacent members and place two adjacent members beyond every
hole that follows such a pair. If no hole is of this kind, the pair is carried round the ring. -/
private theorem eq_univ_of_no_isolated_hole {n : ℕ} [NeZero n] {Y : Set (ZMod n)}
    (hY : Y.Nonempty)
    (step : ∀ i, i ∈ Y → i + 1 ∈ Y ∨ i + 2 ∈ Y)
    (skip : ∀ i, i ∈ Y → i + 2 ∈ Y → i + 1 ∈ Y ∨ i + 3 ∈ Y)
    (hole : ∀ i, i ∈ Y → i + 1 ∈ Y → i + 3 ∈ Y → i + 4 ∈ Y → i + 2 ∈ Y) :
    Y = Set.univ := by
  obtain ⟨a, ha, ha'⟩ : ∃ a, a ∈ Y ∧ a + 1 ∈ Y := by
    obtain ⟨i, hi⟩ := hY
    rcases step i hi with h | h
    · exact ⟨i, hi, h⟩
    · rcases skip i hi h with h1 | h3
      · exact ⟨i, hi, h1⟩
      · exact ⟨i + 2, h, by convert h3 using 1; ring⟩
  have next : ∀ i, i ∈ Y → i + 1 ∈ Y → i + 2 ∈ Y := by
    intro i hi hi'
    rcases step (i + 1) hi' with h | h
    · convert h using 1; ring
    · rcases skip (i + 1) hi' h with h4 | h4
      · convert h4 using 1; ring
      · exact hole i hi hi' (by convert h using 1; ring) (by convert h4 using 1; ring)
  have walk : ∀ k : ℕ, a + k ∈ Y ∧ a + k + 1 ∈ Y := by
    intro k
    induction k with
    | zero => simpa using ⟨ha, ha'⟩
    | succ k ih =>
      refine ⟨by convert ih.2 using 1; push_cast; ring, ?_⟩
      convert next _ ih.1 ih.2 using 1
      push_cast
      ring
  refine Set.eq_univ_of_forall fun x => ?_
  obtain ⟨k, hk⟩ := ZMod.natCast_zmod_surjective (x - a)
  convert (walk k).1 using 1
  rw [hk]
  ring

/-- Let `Y` be a nonempty set of positions on a ring of `n ≥ 1` positions such that each member is
followed by a member one or two places on, and of two members at distance two, the position between
them or the position directly after them is a member. Then the following are equivalent: `Y` is the
whole ring; two adjacent members are followed directly by a third; of two members at distance three,
the place after the first is a member; no hole of `Y` sits alone between two adjacent members on
each side. -/
theorem ring_closure_tfae (n : ℕ) [NeZero n] (Y : Set (ZMod n)) (hY : Y.Nonempty)
    (step : ∀ i, i ∈ Y → i + 1 ∈ Y ∨ i + 2 ∈ Y)
    (skip : ∀ i, i ∈ Y → i + 2 ∈ Y → i + 1 ∈ Y ∨ i + 3 ∈ Y) :
    List.TFAE [
      Y = Set.univ,
      ∀ i, i ∈ Y → i + 1 ∈ Y → i + 2 ∈ Y,
      ∀ i, i ∈ Y → i + 3 ∈ Y → i + 1 ∈ Y,
      ∀ i, i ∈ Y → i + 1 ∈ Y → i + 3 ∈ Y → i + 4 ∈ Y → i + 2 ∈ Y] := by
  tfae_have 1 → 2 := by rintro rfl; simp
  tfae_have 1 → 3 := by rintro rfl; simp
  tfae_have 2 → 4 := fun h i hi hi' _ _ => h i hi hi'
  tfae_have 3 → 4 := by
    intro h i _ hi' _ h4
    convert h (i + 1) hi' (by convert h4 using 1; ring) using 1
    ring
  tfae_have 4 → 1 := eq_univ_of_no_isolated_hole hY step skip
  tfae_finish

/-- A nonempty set `Y` of positions on a ring of `n ≥ 1` positions has the two properties that each
member is followed by a member one or two places on and that two members at distance two are followed
directly by a third, if and only if `Y` is the whole ring or `3` divides `n` and `Y` is the
complement of one residue class modulo `3`. -/
theorem ring_closure_classification (n : ℕ) [NeZero n] (Y : Set (ZMod n)) (hY : Y.Nonempty) :
    ((∀ i, i ∈ Y → i + 1 ∈ Y ∨ i + 2 ∈ Y) ∧ (∀ i, i ∈ Y → i + 2 ∈ Y → i + 3 ∈ Y)) ↔
      Y = Set.univ ∨ ∃ (h : 3 ∣ n) (c : ZMod 3), Y = {i | ZMod.castHom h (ZMod 3) i ≠ c} := by
  constructor
  · rintro ⟨step, skip⟩
    by_cases triple : ∃ i, i ∈ Y ∧ i + 1 ∈ Y ∧ i + 2 ∈ Y
    · left
      obtain ⟨a, h0, h1, h2⟩ := triple
      have walk : ∀ k : ℕ, a + k ∈ Y ∧ a + k + 1 ∈ Y ∧ a + k + 2 ∈ Y := by
        intro k
        induction k with
        | zero => simpa using ⟨h0, h1, h2⟩
        | succ k ih =>
          refine ⟨by convert ih.2.1 using 1; push_cast; ring,
            by convert ih.2.2 using 1; push_cast; ring,
            by convert skip _ ih.1 ih.2.2 using 1; push_cast; ring⟩
      refine Set.eq_univ_of_forall fun x => ?_
      obtain ⟨k, hk⟩ := ZMod.natCast_zmod_surjective (x - a)
      convert (walk k).1 using 1
      rw [hk]; ring
    · right
      push Not at triple
      obtain ⟨a, ha, ha'⟩ : ∃ a, a ∈ Y ∧ a + 1 ∈ Y := by
        obtain ⟨i, hi⟩ := hY
        rcases step i hi with h | h
        · exact ⟨i, hi, h⟩
        · exact ⟨i + 2, h, by convert skip i hi h using 1; ring⟩
      have walk : ∀ k : ℕ, a + (3 * k : ℕ) ∈ Y ∧ a + (3 * k : ℕ) + 1 ∈ Y := by
        intro k
        induction k with
        | zero => simpa using ⟨ha, ha'⟩
        | succ k ih =>
          have h3 := (step _ ih.2).resolve_left fun h => triple _ ih.1 ih.2 (by convert h using 1; ring)
          have h4 := skip _ ih.2 h3
          exact ⟨by convert h3 using 1; push_cast; ring, by convert h4 using 1; push_cast; ring⟩
      have gap : ∀ k : ℕ, a + (3 * k : ℕ) + 2 ∉ Y := fun k => triple _ (walk k).1 (walk k).2
      have h3 : 3 ∣ n := by
        -- Otherwise `2` is a multiple of `3` modulo `n`, and the walk reaches the first gap.
        by_contra h
        have co : Nat.Coprime 3 n := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h
        obtain ⟨k, hk⟩ := ZMod.natCast_zmod_surjective ((((ZMod.unitOfCoprime 3 co)⁻¹ : (ZMod n)ˣ) : ZMod n) * 2)
        have e : ((3 * k : ℕ) : ZMod n) = 2 := by
          push_cast
          rw [hk, ← mul_assoc]
          have := (ZMod.unitOfCoprime 3 co).mul_inv
          rw [ZMod.coe_unitOfCoprime] at this
          push_cast at this
          rw [this, one_mul]
        have := gap 0
        apply this
        convert (walk k).1 using 1
        rw [e]; simp
      refine ⟨h3, ZMod.castHom h3 (ZMod 3) a + 2, ?_⟩
      ext x
      obtain ⟨m, hm⟩ := ZMod.natCast_zmod_surjective (x - a)
      obtain rfl : x = a + m := by rw [hm]; ring
      have three : ((3 : ℕ) : ZMod 3) = 0 := by decide
      have split := Nat.div_add_mod m 3
      have lt := Nat.mod_lt m (show 0 < 3 by norm_num)
      generalize m / 3 = q at split
      generalize m % 3 = r at split lt
      subst split
      simp only [Set.mem_ofPred_eq, map_add, map_natCast, ne_eq, add_right_inj]
      interval_cases r
      · refine iff_of_true (by simpa using (walk q).1) ?_
        push_cast; rw [show (3 : ZMod 3) = 0 by decide]; simp; decide
      · have := (walk q).2
        have e : a + ((3 * q + 1 : ℕ) : ZMod n) = a + (3 * q : ℕ) + 1 := by push_cast; ring
        rw [e]
        refine iff_of_true this ?_
        push_cast; rw [show (3 : ZMod 3) = 0 by decide]; simp; decide
      · have := gap q
        have e : a + ((3 * q + 2 : ℕ) : ZMod n) = a + (3 * q : ℕ) + 2 := by push_cast; ring
        rw [e]
        refine iff_of_false this ?_
        push_cast; rw [show (3 : ZMod 3) = 0 by decide]; simp
  · rintro (rfl | ⟨h, c, rfl⟩)
    · simp
    · clear hY
      simp only [Set.mem_ofPred_eq, map_add, map_one, map_ofNat]
      generalize ZMod.castHom h (ZMod 3) = f
      constructor <;> intro i
      · generalize f i = x; revert x c; decide
      · generalize f i = x; revert x c; decide

end D5.S3.Combinatorics.CircularWords.RingClosureRules
