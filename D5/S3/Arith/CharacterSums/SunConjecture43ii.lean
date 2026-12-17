/- GID: D5/S3/Arith/CharacterSums/SunConjecture43ii
   generality: G
   mirror-B: D5/B/S3/Arith/CharacterSums/SunConjecture43ii
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.NumberTheory.LegendreSymbol.Basic]
   utility: none
   digest: Right triangles with square perimeter and area modulo primes above 31. -/

import Mathlib.NumberTheory.LegendreSymbol.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Sun's Conjecture 4.3(ii)

For every prime greater than 31, there is an integer right triangle with all sides below
the prime and with perimeter and area both nonzero squares modulo the prime.
The construction also bounds the hypotenuse by 41.
-/

namespace SunConjecture43ii

private theorem nonzeroSquare_of_legendreSym_eq_one {p n : ℕ} [Fact p.Prime]
    (h : legendreSym p (n : ℤ) = 1) :
    (n : ZMod p) ≠ 0 ∧ IsSquare (n : ZMod p) := by
  have hn : (n : ZMod p) ≠ 0 := by
    intro hzero
    have hs := (legendreSym.eq_zero_iff p (n : ℤ)).2 (by simpa only [Int.cast_natCast] using hzero)
    rw [h] at hs
    exact one_ne_zero hs
  exact ⟨hn, (legendreSym.eq_one_iff' p hn).1 h⟩

theorem exists_pythagorean_triangle (p : ℕ) (hp : p.Prime) (hp31 : 31 < p) :
    ∃ a b c : ℕ,
      0 < a ∧ a < b ∧ b < c ∧ c < p ∧ c ≤ 41 ∧
      a ^ 2 + b ^ 2 = c ^ 2 ∧ 2 * (a * b / 2) = a * b ∧
      (((a + b + c : ℕ) : ZMod p) ≠ 0 ∧ IsSquare ((a + b + c : ℕ) : ZMod p)) ∧
      (((a * b / 2 : ℕ) : ZMod p) ≠ 0 ∧ IsSquare ((a * b / 2 : ℕ) : ZMod p)) := by
  by_cases hp41 : 41 < p
  · let : Fact p.Prime := ⟨hp⟩
    have cast_ne_zero (n : ℕ) (hn : 0 < n) (hnp : n < p) : ((n : ℤ) : ZMod p) ≠ 0 := by
      rw [Int.cast_natCast, ne_eq, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt hn hnp
    have char6 : legendreSym p 6 = legendreSym p 2 * legendreSym p 3 :=
      legendreSym.mul p 2 3
    have char30 : legendreSym p 30 = legendreSym p 6 * legendreSym p 5 :=
      legendreSym.mul p 6 5
    rcases legendreSym.eq_one_or_neg_one p (a := 6) (cast_ne_zero 6 (by decide) (by omega))
      with h6 | h6
    · -- The perimeter and area are both 24 = 2² · 6.
      have h24 : legendreSym p 24 = 1 := by
        rw [show (24 : ℤ) = 2 ^ 2 * 6 by decide, legendreSym.mul,
          legendreSym.sq_one' p (a := 2) (cast_ne_zero 2 (by decide) (by omega)), h6, mul_one]
      have hs := nonzeroSquare_of_legendreSym_eq_one (n := 24) h24
      exact ⟨6, 8, 10, by decide, by decide, by decide, by omega, by decide, by decide, by decide,
        hs, hs⟩
    by_cases h30 : legendreSym p 30 = 1
    · -- The perimeter and area are both 30.
      have hs := nonzeroSquare_of_legendreSym_eq_one (n := 30) h30
      exact ⟨5, 12, 13, by decide, by decide, by decide, by omega, by decide, by decide, by decide,
        hs, hs⟩
    have h30neg : legendreSym p 30 = -1 :=
      (legendreSym.eq_neg_one_iff_not_one p (cast_ne_zero 30 (by decide) (by omega))).2 h30
    have h5 : legendreSym p 5 = 1 := by
      rw [h30neg, h6, neg_one_mul] at char30
      omega
    rcases legendreSym.eq_one_or_neg_one p (a := 2) (cast_ne_zero 2 (by decide) (by omega))
      with h2 | h2
    · -- The perimeter is 90 = 3² · (2 · 5) and the area is 180 = 6² · 5.
      have h90 : legendreSym p 90 = 1 := by
        rw [show (90 : ℤ) = 3 ^ 2 * (2 * 5) by decide, legendreSym.mul,
          legendreSym.sq_one' p (a := 3) (cast_ne_zero 3 (by decide) (by omega)), legendreSym.mul,
          h2, h5, one_mul, one_mul]
      have h180 : legendreSym p 180 = 1 := by
        rw [show (180 : ℤ) = 6 ^ 2 * 5 by decide, legendreSym.mul,
          legendreSym.sq_one' p (a := 6) (cast_ne_zero 6 (by decide) (by omega)), h5, mul_one]
      exact ⟨9, 40, 41, by decide, by decide, by decide, hp41, by decide, by decide, by decide,
        nonzeroSquare_of_legendreSym_eq_one (n := 90) h90,
        nonzeroSquare_of_legendreSym_eq_one (n := 180) h180⟩
    · -- The perimeter is 80 = 4² · 5 and the area is 240 = 4² · 3 · 5.
      have h3 : legendreSym p 3 = 1 := by
        rw [h6, h2, neg_one_mul] at char6
        omega
      have char16 : legendreSym p (4 ^ 2) = 1 :=
        legendreSym.sq_one' p (cast_ne_zero 4 (by decide) (by omega))
      have h80 : legendreSym p 80 = 1 := by
        rw [show (80 : ℤ) = 4 ^ 2 * 5 by decide, legendreSym.mul, char16, h5, mul_one]
      have h240 : legendreSym p 240 = 1 := by
        rw [show (240 : ℤ) = 4 ^ 2 * (3 * 5) by decide, legendreSym.mul, char16,
          legendreSym.mul, h3, h5, one_mul, one_mul]
      exact ⟨16, 30, 34, by decide, by decide, by decide, by omega, by decide, by decide, by decide,
        nonzeroSquare_of_legendreSym_eq_one (n := 80) h80,
        nonzeroSquare_of_legendreSym_eq_one (n := 240) h240⟩
  · have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
    have h33 : p ≠ 33 := fun h => (by decide : ¬ Nat.Prime 33) (h ▸ hp)
    have h35 : p ≠ 35 := fun h => (by decide : ¬ Nat.Prime 35) (h ▸ hp)
    have h39 : p ≠ 39 := fun h => (by decide : ¬ Nat.Prime 39) (h ▸ hp)
    have hsmall : p = 37 ∨ p = 41 := by omega
    rcases hsmall with rfl | rfl
    · have h30 : ((30 : ℕ) : ZMod 37) ≠ 0 ∧ IsSquare ((30 : ℕ) : ZMod 37) :=
        ⟨by decide, ⟨17, by decide⟩⟩
      exact ⟨5, 12, 13, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
        h30, h30⟩
    · have h84 : ((84 : ℕ) : ZMod 41) ≠ 0 ∧ IsSquare ((84 : ℕ) : ZMod 41) :=
        ⟨by decide, ⟨17, by decide⟩⟩
      have h210 : ((210 : ℕ) : ZMod 41) ≠ 0 ∧ IsSquare ((210 : ℕ) : ZMod 41) :=
        ⟨by decide, ⟨13, by decide⟩⟩
      exact ⟨12, 35, 37, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
        h84, h210⟩

end SunConjecture43ii
