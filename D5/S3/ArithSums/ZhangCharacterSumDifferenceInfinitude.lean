/- GID: D5/S3/ArithSums/ZhangCharacterSumDifferenceInfinitude
   generality: I
   mirror-B: D5/B/S3/ArithSums/ZhangCharacterSumDifferenceInfinitude
   mirror-E: none(waiver:symbolic-proof-no-numeric-artifact)
   anchors: [mathlib/module/Mathlib.NumberTheory.LegendreSymbol.Basic]
   utility: none
   digest: Infinitely many pairs of integer polynomials have fixed Legendre character-sum difference one at every odd prime. -/

/-
proof_shape: result: content
escape_witness: The injective powers-of-two construction in result, using the
nonzero-shift identity shift_pair on its membership proof path.
admission_basis: open-problem-resolution (#13770, Proved)
-/

import D5.S3.ArithSums.ZhangCharacterSumDifferenceRefutation

/-! Zhang's Question (B) appears in equation (2) on printed page 3.
[Zhang, arXiv:2506.17235v1](https://arxiv.org/pdf/2506.17235v1#page=3) -/

open scoped BigOperators
open D5.S3.ArithSums.ZhangCharacterSumDifferenceRefutation (characterSum FundamentallyDifferent)

namespace D5.S3.ArithSums.ZhangCharacterSumDifferenceInfinitude

/-- A shift nonzero modulo p changes exactly one symbol on the summation interval. -/
private theorem shift_pair (p : ℕ) [Fact p.Prime] (b : ℤ) (hb : (b : ZMod p) ≠ 0) :
    FundamentallyDifferent p (Polynomial.X ^ 2) ((Polynomial.X - Polynomial.C b) ^ 2) ∧
      characterSum p (Polynomial.X ^ 2) -
        characterSum p ((Polynomial.X - Polynomial.C b) ^ 2) = 1 := by
  let a := (b : ZMod p).val
  have ha_ne : a ≠ 0 := fun h => hb ((ZMod.val_eq_zero (b : ZMod p)).mp h)
  have ha_lt : a < p := ZMod.val_lt (b : ZMod p)
  have ha_mem : a ∈ Finset.Ico 1 p := Finset.mem_Ico.mpr ⟨Nat.one_le_iff_ne_zero.mpr ha_ne, ha_lt⟩
  have hval (x : ℕ) (hx : x ∈ Finset.Ico 1 p) : (x : ZMod p).val = x :=
    ZMod.val_natCast_of_lt (Finset.mem_Ico.mp hx).2
  have hroot (x : ℕ) (hx : x ∈ Finset.Ico 1 p) :
      (x : ZMod p) = (b : ZMod p) ↔ x = a := by
    constructor
    · intro h
      have hvals := congrArg ZMod.val h
      rw [hval x hx] at hvals
      exact hvals
    · intro h
      rw [h]
      exact ZMod.natCast_zmod_val (b : ZMod p)
  have hpoint (x : ℕ) (hx : x ∈ Finset.Ico 1 p) :
      legendreSym p ((Polynomial.X ^ 2).eval (x : ℤ)) -
          legendreSym p (((Polynomial.X - Polynomial.C b) ^ 2).eval (x : ℤ)) =
        if x = a then (1 : ℤ) else 0 := by
    have hx_ne : (x : ZMod p) ≠ 0 := by
      intro h
      have hx_zero := hval x hx
      rw [h, ZMod.val_zero] at hx_zero
      exact (Nat.ne_of_gt (Finset.mem_Ico.mp hx).1) hx_zero.symm
    have hleft : legendreSym p ((x : ℤ) ^ 2) = 1 := by
      apply legendreSym.sq_one' p
      rwa [Int.cast_natCast]
    simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [hleft]
    by_cases hxa : x = a
    · have hright : legendreSym p (((x : ℤ) - b) ^ 2) = 0 := by
        rw [legendreSym.eq_zero_iff, Int.cast_pow, Int.cast_sub, Int.cast_natCast]
        rw [(hroot x hx).mpr hxa, sub_self]
        exact zero_pow (by decide)
      rw [ite_eq_left hxa, hright, sub_zero]
    · have hright : legendreSym p (((x : ℤ) - b) ^ 2) = 1 := by
        apply legendreSym.sq_one' p
        rw [Int.cast_sub, Int.cast_natCast]
        intro h
        exact hxa ((hroot x hx).mp (sub_eq_zero.mp h))
      simp [hright, hxa]
  constructor
  · refine ⟨a, ha_mem, ?_⟩
    intro heq
    have h := hpoint a ha_mem
    rw [heq, sub_self] at h
    simp at h
  · unfold characterSum
    rw [← Finset.sum_sub_distrib]
    calc
      _ = ∑ x ∈ Finset.Ico 1 p, if x = a then (1 : ℤ) else 0 :=
        Finset.sum_congr rfl hpoint
      _ = 1 := by simp [ha_mem]

/-- Infinitely many pairs satisfy Zhang's Question (B) with the common constant one. -/
theorem result :
    ∃ c : ℤ, c = 1 ∧ Set.Infinite {fg : Polynomial ℤ × Polynomial ℤ |
      ∀ (p : ℕ) (hp : p.Prime), p ≠ 2 →
        haveI : Fact p.Prime := ⟨hp⟩
        FundamentallyDifferent p fg.1 fg.2 ∧
          characterSum p fg.1 - characterSum p fg.2 = c} := by
  let pair (r : ℕ) : Polynomial ℤ × Polynomial ℤ :=
    (Polynomial.X ^ 2, (Polynomial.X - Polynomial.C ((2 : ℤ) ^ r)) ^ 2)
  refine ⟨1, rfl, Set.infinite_of_injective_forall_mem (f := pair) ?_ ?_⟩
  · intro r s hrs
    have heval := congrArg (fun fg : Polynomial ℤ × Polynomial ℤ =>
      fg.2.eval ((2 : ℤ) ^ r)) hrs
    have hsq : ((2 : ℤ) ^ r - (2 : ℤ) ^ s) ^ 2 = 0 := by
      simpa only [pair, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0)] using heval.symm
    have hpow := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    exact (pow_right_strictMono₀ (by decide : (1 : ℤ) < 2)).injective hpow
  · intro r
    change ∀ (p : ℕ) (hp : p.Prime), p ≠ 2 →
      haveI : Fact p.Prime := ⟨hp⟩
      FundamentallyDifferent p (pair r).1 (pair r).2 ∧
        characterSum p (pair r).1 - characterSum p (pair r).2 = 1
    intro p hp hne
    let : Fact p.Prime := ⟨hp⟩
    have hp2 := hp.two_le
    have hp_gt : 2 < p := by omega
    have htwo : (2 : ZMod p) ≠ 0 := by
      intro h
      have hval : (2 : ZMod p).val = 2 := ZMod.val_ofNat_of_lt hp_gt
      rw [h, ZMod.val_zero] at hval
      nomatch hval
    have hshift : (((2 : ℤ) ^ r : ℤ) : ZMod p) ≠ 0 := by
      simpa only [Int.cast_pow, Int.cast_ofNat] using (pow_ne_zero r htwo)
    exact shift_pair p ((2 : ℤ) ^ r) hshift

end D5.S3.ArithSums.ZhangCharacterSumDifferenceInfinitude
