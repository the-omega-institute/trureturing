/- GID: D5/S3/Analytic/PetojevicTamura/Sieve/ProgressionRemainder
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Progression Remainder. -/

module

public import Mathlib.Data.Int.CardIntervalMod
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Prime.Basic

open Finset

namespace PetojevicTamura

private theorem residue_count_error (X : ℕ) {m : ℕ} (hm : 0 < m) (a : ℕ) :
    |(#{t ∈ Ioc 0 X | t ≡ a [MOD m]} : ℝ) - (X : ℝ) / m| ≤ 1 := by
  have hmQ : 0 < (m : ℚ) := by exact_mod_cast hm
  let b : ℚ := ((X : ℚ) - a) / m
  let c : ℚ := (0 - (a : ℚ)) / m
  have hcb : c ≤ b := by
    apply div_le_div_of_nonneg_right _ hmQ.le
    linarith [Nat.cast_nonneg (α := ℚ) X]
  have hcard : (#{t ∈ Ioc 0 X | t ≡ a [MOD m]} : ℤ) = ⌊b⌋ - ⌊c⌋ := by
    rw [Nat.Ioc_filter_modEq_card 0 X hm]
    change max (⌊b⌋ - ⌊c⌋) 0 = ⌊b⌋ - ⌊c⌋
    rw [max_eq_left (sub_nonneg.mpr (Int.floor_mono hcb))]
  have hcardQ : (#{t ∈ Ioc 0 X | t ≡ a [MOD m]} : ℚ) =
      (⌊b⌋ : ℚ) - (⌊c⌋ : ℚ) := by exact_mod_cast hcard
  have hmain : b - c = (X : ℚ) / m := by
    dsimp [b, c]
    rw [← sub_div]
    congr 1
    ring
  have hQ : |(#{t ∈ Ioc 0 X | t ≡ a [MOD m]} : ℚ) - (X : ℚ) / m| ≤ 1 := by
    rw [hcardQ, ← hmain, abs_le]
    constructor <;>
      linarith only [Int.floor_le b, Int.floor_le c, Int.lt_floor_add_one b, Int.lt_floor_add_one c]
  have hcast := (Rat.cast_le (K := ℝ)).2 hQ
  simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast, Rat.cast_one] using hcast

/-- Every divisor coprime to the progression modulus has counting error at most one. -/
public theorem progression_divisor_count_error (X r : ℕ) {q d : ℕ}
    (hq : 0 < q) (hd : 0 < d) (hqd : q.Coprime d) :
    |(#{t ∈ (Ioc 0 X).filter (fun t ↦ t ≡ r [MOD q]) | d ∣ t} : ℝ) -
      ((X : ℝ) / q) / d| ≤ 1 := by
  let a := Nat.chineseRemainder hqd r 0
  have hcrt : ((Ioc 0 X).filter (fun t ↦ t ≡ r [MOD q])).filter (fun t ↦ d ∣ t) =
      (Ioc 0 X).filter (fun t ↦ t ≡ (a : ℕ) [MOD q * d]) := by
    ext t
    simp only [mem_filter, and_assoc, Nat.modEq_zero_iff_dvd.symm]
    refine and_congr_right fun _ ↦ ⟨fun h ↦ Nat.chineseRemainder_modEq_unique hqd h.1 h.2, ?_⟩
    intro h
    exact ⟨(h.of_dvd (dvd_mul_right q d)).trans a.property.1,
      (h.of_dvd (dvd_mul_left d q)).trans a.property.2⟩
  rw [hcrt, div_div, ← Nat.cast_mul]
  exact residue_count_error X (Nat.mul_pos hq hd) a

/-- An odd sieve divisor is coprime to each dyadic progression modulus. -/
public theorem dyadic_divisor_count_error (X r n : ℕ) {d : ℕ} (hd : Odd d) :
    |(#{t ∈ (Ioc 0 X).filter (fun t ↦ t ≡ r [MOD 2 ^ n]) | d ∣ t} : ℝ) -
      ((X : ℝ) / ((2 ^ n : ℕ) : ℝ)) / d| ≤ 1 := by
  exact progression_divisor_count_error X r (by positivity)
    (Nat.pos_of_ne_zero (by rintro rfl; simp at hd))
    ((Nat.coprime_two_left.mpr hd).pow_left n)

end PetojevicTamura
