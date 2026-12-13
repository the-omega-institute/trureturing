/- GID: D5/S1/Recurrence/Algebraic/BarryA080100
   generality: I
   mirror-B: D5/B/S1/Recurrence/Algebraic/BarryA080100
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [D5/S1/Recurrence/Invariants/CatalanCompositionSquareParity.catalan_equation]
   utility: none
   digest: Barry's two printed arrays give A080100 by summing entry residues modulo two. -/

import D5.S1.Recurrence.Invariants.CatalanCompositionSquareParity
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Digits.Defs

/-!
Omega original.

The two arrays from §6 of Paul Barry's *On the vertical and horizontal halves of
a Sprugnoli array*. Their in-range entries have the same residues modulo two,
and the natural-number sum of either row is A080100.
-/

open PowerSeries
open scoped BigOperators

namespace D5.S1.Recurrence.Algebraic.BarryA080100

noncomputable section

local notation "F" => ZMod 2
local notation "ρ" => PowerSeries.map (Int.castRingHom (ZMod 2))
local notation "E" => PowerSeries.expand 2 (by decide : (2 : ℕ) ≠ 0)
local notation "Cℤ" => D5.S1.Recurrence.Invariants.CatalanCompositionSquareParity.catalanUnit

open D5.S1.Recurrence.Invariants.CatalanCompositionSquareParity in
private def U : PowerSeries F := ρ catalanSeries

private theorem U_eq : U = X + U ^ 2 := by
  open D5.S1.Recurrence.Invariants.CatalanCompositionSquareParity in
  simpa [U] using congrArg (fun s => ρ s) catalan_equation.2.2

private theorem sq_expand (s : PowerSeries F) : s ^ 2 = E s := by
  have h := MvPowerSeries.map_frobenius_expand (f := s) 2 (by decide)
  rw [ZMod.frobenius_zmod, MvPowerSeries.map_id] at h
  exact h.symm

private theorem even_power (k : ℕ) : U ^ (2 * k) = E (U ^ k) := by
  rw [mul_comm, pow_mul, sq_expand]

private theorem odd_power (k : ℕ) : U ^ (2 * k + 1) = X * E (U ^ k) + E (U ^ (k + 1)) := by
  rw [pow_succ, even_power]
  calc
    E (U ^ k) * U = E (U ^ k) * (X + E U) := by
      exact congrArg (fun t => E (U ^ k) * t) (U_eq.trans (congrArg (X + ·) (sq_expand U)))
    _ = X * E (U ^ k) + E (U ^ (k + 1)) := by
      rw [mul_add, pow_succ, map_mul, mul_comm X]

private theorem odd_power_even (r k : ℕ) :
    coeff (2 * r) (U ^ (2 * k + 1)) = coeff r (U ^ (k + 1)) := by
  rw [odd_power, map_add, coeff_expand_mul]
  cases r with
  | zero => simp [coeff_zero_eq_constantCoeff]
  | succ r =>
    rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, coeff_succ_X_mul,
      coeff_expand_of_not_dvd 2 (by decide) _ (by omega : ¬ 2 ∣ 2 * r + 1), zero_add]

private theorem odd_power_odd (r k : ℕ) :
    coeff (2 * r + 1) (U ^ (2 * k + 1)) = coeff r (U ^ k) := by
  rw [odd_power, map_add, coeff_succ_X_mul, coeff_expand_mul,
    coeff_expand_of_not_dvd 2 (by decide) _ (by omega : ¬ 2 ∣ 2 * r + 1), add_zero]

private theorem even_power_even (r k : ℕ) :
    coeff (2 * r) (U ^ (2 * k)) = coeff r (U ^ k) := by
  rw [even_power, coeff_expand_mul]

private theorem even_power_odd (r k : ℕ) :
    coeff (2 * r + 1) (U ^ (2 * k)) = 0 := by
  rw [even_power, coeff_expand_of_not_dvd 2 (by decide) _ (by omega : ¬ 2 ∣ 2 * r + 1)]

private def denominator : PowerSeries ℤ := 1 - 4 * X ^ 2
private def g : PowerSeries ℤ := invOfUnit denominator 1
private def f₂ : PowerSeries ℤ := X * E Cℤ
private def f₁ : PowerSeries ℤ := X * (1 + f₂)

private theorem g_inverse : denominator * g = 1 := by
  apply mul_invOfUnit
  simp [denominator]

private theorem map_g : ρ g = 1 := by
  have hbase : (4 : F) = 0 := by decide
  have h₄ : ρ (4 : PowerSeries ℤ) = 0 := by
    rw [map_ofNat, ← map_ofNat (PowerSeries.C : F →+* PowerSeries F) 4, hbase, map_zero]
  have h : ρ denominator = 1 := by simp [denominator, h₄]
  simpa [h] using congrArg (fun s => ρ s) g_inverse

private theorem map_xf₂ : ρ (X * f₂) = U ^ 2 := by
  change ρ (X * (X * E Cℤ)) = (ρ (X * Cℤ)) ^ 2
  rw [sq_expand]
  simp only [map_mul, map_X, map_expand, expand_X, pow_two, mul_assoc]

private theorem map_f₁ : ρ f₁ = U := by
  rw [f₁, mul_add, mul_one, map_add, map_X, map_xf₂]
  exact U_eq.symm

private def column (k : ℕ) : PowerSeries ℤ :=
  g * f₁ ^ (k % 2) * (X * f₂) ^ (k / 2)

/-- The integral entry from the stated Sprugnoli triple, using the §2 column formula. -/
def printedEntry (n k : ℕ) : ℤ := coeff n (column k)
/-- Sum of the least nonnegative residues of the printed Sprugnoli row. -/
def printedRow (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), (printedEntry n k % 2).toNat

private theorem map_column (k : ℕ) : ρ (column k) = U ^ k := by
  have hk : k % 2 + 2 * (k / 2) = k := by omega
  unfold column
  rw [map_mul, map_mul, map_g, map_pow, map_pow, map_f₁, map_xf₂,
    one_mul, ← pow_mul, ← pow_add, hk]

private theorem printed_residue (n k : ℕ) :
    (printedEntry n k % 2).toNat = (coeff n (U ^ k)).val := by
  have h := congrArg (coeff n) (map_column k)
  rw [coeff_map] at h
  change (↑(printedEntry n k) : F) = _ at h
  rw [← h]
  simpa only [Int.toNat_natCast, Nat.cast_ofNat] using
    (congrArg Int.toNat (ZMod.val_intCast (n := 2) (printedEntry n k))).symm

private def S (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), (coeff n (U ^ k)).val

private theorem printedRow_eq_S (n : ℕ) : printedRow n = S n := by
  simp only [printedRow, S, printed_residue]

private theorem sum_pairs (f : ℕ → ℕ) (r : ℕ) :
    (∑ k ∈ Finset.range (2 * r), f k) =
      (∑ k ∈ Finset.range r, f (2 * k)) + ∑ k ∈ Finset.range r, f (2 * k + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega,
      Finset.sum_range_succ (f := f), Finset.sum_range_succ (f := f), ih]
    simp only [Finset.sum_range_succ]
    ac_rfl

private theorem S_zero : S 0 = 1 := by
  simp [S]
  rfl

private theorem S_even (r : ℕ) (hr : 0 < r) : S (2 * r) = 2 * S r := by
  unfold S
  rw [Finset.sum_range_succ, sum_pairs]
  simp only [even_power_even, odd_power_even]
  have hz : (coeff r (U ^ 0)).val = 0 := by simp [coeff_one, Nat.ne_of_gt hr]
  have hs := Finset.sum_range_succ' (f := fun k => (coeff r (U ^ k)).val) r
  have ht := Finset.sum_range_succ (f := fun k => (coeff r (U ^ k)).val) r
  omega

private theorem S_odd (r : ℕ) : S (2 * r + 1) = S r := by
  unfold S
  rw [show 2 * r + 1 + 1 = 2 * (r + 1) by omega, sum_pairs]
  simp [even_power_odd, odd_power_odd]

private def z (n : ℕ) : ℕ := (Nat.digits 2 n).count 0

private theorem z_zero : z 0 = 0 := by simp [z]

private theorem z_even (r : ℕ) (hr : 0 < r) : z (2 * r) = z r + 1 := by
  unfold z
  rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 2) (by omega : 2 * r ≠ 0),
    show (2 * r) % 2 = 0 by omega, show (2 * r) / 2 = r by omega]
  simp

private theorem z_odd (r : ℕ) : z (2 * r + 1) = z r := by
  unfold z
  rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 2) (by omega : 2 * r + 1 ≠ 0),
    show (2 * r + 1) % 2 = 1 by omega, show (2 * r + 1) / 2 = r by omega]
  simp

private theorem row_induction (a : ℕ → ℕ) (h₀ : a 0 = 1)
    (he : ∀ r, 0 < r → a (2 * r) = 2 * a r) (ho : ∀ r, a (2 * r + 1) = a r)
    (n : ℕ) : a n = 2 ^ z n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · simp [hn, h₀, z_zero]
    · by_cases hp : n % 2 = 0
      · obtain ⟨r, h⟩ : ∃ r, n = 2 * r := ⟨n / 2, by omega⟩
        rw [h, he r (by omega), z_even r (by omega), ih r (by omega), pow_succ, mul_comm]
      · obtain ⟨r, h⟩ : ∃ r, n = 2 * r + 1 := ⟨n / 2, by omega⟩
        rw [h, ho, z_odd, ih r (by omega)]

private theorem printed_all_rows (n : ℕ) : printedRow n = 2 ^ z n := by
  rw [printedRow_eq_S]
  exact row_induction S S_zero S_even S_odd n

/-- The integer entry of the vertical half, for `k ≤ n`. -/
def verticalEntry (n k : ℕ) : ℤ :=
  ↑(((2 * n - k) % 2).choose (n % 2) * ((2 * n - k) / 2).choose (n / 2))

/-- Sum of the least nonnegative residues of the vertical-half row. -/
def verticalRow (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), (verticalEntry n k % 2).toNat

private theorem choose_section (a b : ℕ) :
    (a.choose b : F) = (((a % 2).choose (b % 2) : ℕ) : F) * ((a / 2).choose (b / 2) : ℕ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
  exact Choose.choose_modEq_choose_mod_mul_choose_div_nat

private theorem vertical_cast (n k : ℕ) :
    (verticalEntry n k : F) = ((2 * n - k).choose n : ℕ) := by
  rw [choose_section (2 * n - k) n]
  rw [verticalEntry, Int.cast_natCast, Nat.cast_mul]

private theorem coefficient_choose (n k : ℕ) (hk : k ≤ n) :
    coeff n (U ^ k) = ((2 * n - k).choose n : ℕ) := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    by_cases hn : n = 0
    · have hk0 : k = 0 := by omega
      subst n
      subst k
      simp
    have half_lt : n / 2 < n := by omega
    obtain ⟨r, hr, (h₀ | h₁)⟩ :
        ∃ r, r = n / 2 ∧ (n = 2 * r ∨ n = 2 * r + 1) := by
      exact ⟨n / 2, rfl, by omega⟩
    all_goals
      have hrlt : r < n := hr ▸ half_lt
      obtain ⟨s, (h₂ | h₃)⟩ : ∃ s, k = 2 * s ∨ k = 2 * s + 1 := ⟨k / 2, by omega⟩
    · rw [h₀, h₂, even_power_even, ih r hrlt s (by omega),
        choose_section (2 * (2 * r) - 2 * s) (2 * r)]
      rw [show (2 * (2 * r) - 2 * s) / 2 = 2 * r - s by omega,
        show (2 * r) / 2 = r by omega, show (2 * r) % 2 = 0 by omega]
      simp
    · rw [h₀, h₃, odd_power_even, ih r hrlt (s + 1) (by omega),
        choose_section (2 * (2 * r) - (2 * s + 1)) (2 * r)]
      rw [show (2 * (2 * r) - (2 * s + 1)) / 2 = 2 * r - (s + 1) by omega,
        show (2 * r) / 2 = r by omega, show (2 * r) % 2 = 0 by omega]
      simp
    · rw [h₁, h₂, even_power_odd, choose_section]
      rw [show (2 * (2 * r + 1) - 2 * s) % 2 = 0 by omega,
        show (2 * r + 1) % 2 = 1 by omega]
      simp
    · rw [h₁, h₃, odd_power_odd, ih r hrlt s (by omega),
        choose_section (2 * (2 * r + 1) - (2 * s + 1)) (2 * r + 1)]
      rw [show (2 * (2 * r + 1) - (2 * s + 1)) % 2 = 1 by omega,
        show (2 * (2 * r + 1) - (2 * s + 1)) / 2 = 2 * r - s by omega,
        show (2 * r + 1) % 2 = 1 by omega, show (2 * r + 1) / 2 = r by omega]
      simp

private theorem vertical_residue (n k : ℕ) (hk : k ≤ n) :
    (verticalEntry n k % 2).toNat = (printedEntry n k % 2).toNat := by
  rw [printed_residue, coefficient_choose n k hk, ← vertical_cast]
  simpa only [Int.toNat_natCast, Nat.cast_ofNat] using
    (congrArg Int.toNat (ZMod.val_intCast (n := 2) (verticalEntry n k))).symm

private theorem verticalRow_eq_printedRow (n : ℕ) : verticalRow n = printedRow n := by
  apply Finset.sum_congr rfl
  intro k hk
  exact vertical_residue n k (by simpa using hk)

/-- Both printed arrays have the A080100 row sums, including row zero. -/
theorem result (n : ℕ) :
    printedRow n = 2 ^ (Nat.digits 2 n).count 0 ∧
    verticalRow n = 2 ^ (Nat.digits 2 n).count 0 := by
  rw [verticalRow_eq_printedRow]
  exact ⟨printed_all_rows n, printed_all_rows n⟩

end

end D5.S1.Recurrence.Algebraic.BarryA080100
