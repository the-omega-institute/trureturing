/- GID: D5/S1/Depth/ContinuedFractions/KimStolarskyQPrefixRefutation
   generality: I
   mirror-B: D5/B/S1/Depth/ContinuedFractions/KimStolarskyQPrefixRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: [mathlib/module/Mathlib.Algebra.BigOperators.Intervals]
   utility: kind=certified-instance; basis=refutes=gid:D5/S1/Depth/ContinuedFractions/KimStolarskyQPrefixRefutation.claim; result=D5/S1/Depth/ContinuedFractions/KimStolarskyQPrefixRefutation.result; claim=D5/S1/Depth/ContinuedFractions/KimStolarskyQPrefixRefutation.claim
   digest: At indices congruent to two modulo three no Q root has the printed prefix. -/

import D5.S1.Depth.ContinuedFractions.KimStolarskyEventualPrefixRefutation
import Mathlib.Algebra.BigOperators.Intervals
import OmegaBuild.Commands

/-! The standalone odd Q clause of the Kim–Stolarsky continued-fraction conjecture. -/

compile_only_with_mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S1.Depth.ContinuedFractions.KimStolarskyQPrefixRefutation

open Filter
open scoped Topology BigOperators
open KimStolarskyEventualPrefixRefutation (HasPrefix parameter pOdd qDigits qOdd)
open QuadraticImpliesPeriodic (completeQuotient)

/-- The standalone Q clause of Integers 26, A98, Remark 3 and arXiv:2511.15133v1,
Remark 4, with the root limit and all four printed digits. -/
def claim : Prop :=
  ∃ (q : ℕ → ℝ) (N : ℕ), 1 ≤ N ∧ Tendsto q atTop (𝓝 (-4)) ∧
    ∀ n, N ≤ n → qOdd (parameter n) (q n) = 0 ∧ HasPrefix (-q n) (qDigits n)

private def quadraticCoefficient (m : ℝ) : ℝ := m ^ 2 * (m + 1) ^ 2

private def linearCoefficient (m : ℝ) : ℝ := m * (m + 1) * (5 * m ^ 2 + 5 * m - 4)

private def constantCoefficient (m : ℝ) : ℝ := 4 * (m + 1) * (m + 2) * (m ^ 2 - 2 * m - 1)

private def quadratic (m y : ℝ) : ℝ :=
  (quadraticCoefficient m + 4) * y ^ 2 - (linearCoefficient m - 4) * y + constantCoefficient m

private theorem pOdd_closed (m : ℕ) (x : ℝ) :
    4 * pOdd m x = quadraticCoefficient m * x ^ 2 + linearCoefficient m * x +
      constantCoefficient m := by
  induction m with
  | zero => norm_num [pOdd, quadraticCoefficient, linearCoefficient, constantCoefficient]
  | succ m ih =>
    have hsum : pOdd (m + 1) x = pOdd m x +
        (4 * ((m + 1 : ℕ) : ℝ) + 1 + ((m + 1 : ℕ) : ℝ) * x) *
          ((((m + 1 : ℕ) : ℝ) + 1) * (((m + 1 : ℕ) : ℝ) - 2) +
            ((m + 1 : ℕ) : ℝ) ^ 2 * x) := by
      simp only [pOdd, Finset.sum_Icc_succ_top (Nat.zero_le (m + 1))]
    change 4 * pOdd (m + 1) x = _
    rw [hsum, mul_add, ih]
    push_cast
    unfold quadraticCoefficient linearCoefficient constantCoefficient
    ring

private theorem quadratic_of_root (m : ℕ) (y : ℝ) (hy : 4 < y)
    (hroot : qOdd m (-y) = 0) : quadratic m y = 0 := by
  have hfactor : 4 * qOdd m (-y) = -y * quadratic m y := by
    unfold qOdd quadratic
    linear_combination -y * pOdd_closed m (-y)
  rw [hroot, mul_zero] at hfactor
  exact (mul_eq_zero.mp hfactor.symm).resolve_left (by linarith)

private theorem progression (t : ℕ) :
    parameter (3 * t + 2) % 35 = 25 ∧ 10 ^ 10 ≤ parameter (3 * t + 2) := by
  unfold parameter
  have he : 4 * (3 * t + 2) + 2 = 12 * t + 10 := by omega
  rw [he]
  clear he
  constructor
  · induction t with
    | zero => decide
    | succ t ih =>
      rw [show 12 * (t + 1) + 10 = (12 * t + 10) + 12 by omega, pow_add, Nat.mul_mod, ih]
      decide
  · exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem printed_ceiling (m : ℕ) (hmod : m % 35 = 25) :
    (⌈(6 * (m : ℝ) + 100) / 35⌉ : ℝ) = (6 * (m : ℝ) + 95) / 35 + 1 := by
  let s := m / 35
  have hm : m = 35 * s + 25 := by
    have h := Nat.mod_add_div m 35
    dsimp [s]
    omega
  have hmR : (m : ℝ) = 35 * (s : ℝ) + 25 := by exact_mod_cast hm
  have hceil : ⌈(6 * (m : ℝ) + 100) / 35⌉ = (6 * (s : ℤ) + 8) := by
    apply Int.ceil_eq_iff.mpr
    push_cast
    rw [hmR]
    constructor <;> linarith
  rw [hceil, hmR]
  push_cast
  ring

private def denominator (m w : ℝ) : ℝ := (9 * m + 4) * w + 3 * m

private noncomputable def endpoint (m w : ℝ) : ℝ :=
  4 + (12 * w + 4) / denominator m w

private theorem denominator_pos {m w : ℝ} (hm : 0 < m) (hw : 0 < w) :
    0 < denominator m w := by
  unfold denominator
  positivity

private theorem endpoint_le {m u v : ℝ} (hm : 0 < m) (hu : 0 < u) (huv : u ≤ v) :
    endpoint m v ≤ endpoint m u := by
  unfold endpoint
  apply add_le_add_right
  apply (div_le_div_iff₀ (denominator_pos hm (hu.trans_le huv)) (denominator_pos hm hu)).2
  unfold denominator
  nlinarith only [huv]

private theorem quadratic_le {m u v : ℝ} (hm : 0 < m) (hu : 4 ≤ u) (huv : u ≤ v) :
    quadratic m u ≤ quadratic m v := by
  let a := quadraticCoefficient m + 4
  let b := linearCoefficient m - 4
  have ha : 0 ≤ a := by
    unfold a quadraticCoefficient
    positivity
  have hbase : 8 * a - b = 3 * m ^ 4 + 6 * m ^ 3 + 7 * m ^ 2 + 4 * m + 36 := by
    unfold a b quadraticCoefficient linearCoefficient
    ring
  have hpos : 0 ≤ 8 * a - b := by rw [hbase]; positivity
  have hsum : 0 ≤ a * (u + v - 8) := mul_nonneg ha (by linarith)
  have hfactor : 0 ≤ a * (u + v) - b := by linarith
  have hdiff : quadratic m v - quadratic m u = (v - u) * (a * (u + v) - b) := by
    unfold quadratic a b
    ring
  exact sub_nonneg.mp (hdiff ▸ mul_nonneg (sub_nonneg.mpr huv) hfactor)

private theorem printed_endpoint_neg {m : ℝ} (hm : 10 ^ 6 ≤ m) :
    quadratic m (endpoint m ((6 * m + 95) / 35 + 1)) < 0 := by
  let w := (6 * m + 95) / 35 + 1
  have hm1 : 1 ≤ m := by linarith
  have hm0 : 0 < m := by linarith
  have hw : 0 < w := by dsimp [w]; positivity
  have hD := denominator_pos hm0 hw
  have hEval : 1225 * denominator m w ^ 2 * quadratic m (endpoint m w) =
      -8 * (226 * m ^ 4 - 652409 * m ^ 3 - 16489397 * m ^ 2 -
        22423270 * m - 7856600) := by
    unfold quadratic endpoint
    field_simp [ne_of_gt hD]
    unfold w denominator quadraticCoefficient linearCoefficient constantCoefficient
    ring
  have hm2 : m ≤ m ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hm1 hm0.le]
  have hm3 : m ^ 2 ≤ m ^ 3 := by
    nlinarith only [mul_le_mul_of_nonneg_left hm1 (sq_nonneg m)]
  have hlower : 0 < m ^ 3 * (226 * m - 47421676) :=
    mul_pos (pow_pos hm0 _) (by linarith)
  have hsign : 0 < 226 * m ^ 4 - 652409 * m ^ 3 - 16489397 * m ^ 2 -
      22423270 * m - 7856600 := by
    nlinarith only [hlower, hm3, hm2.trans hm3, hm1.trans (hm2.trans hm3)]
  by_contra! h
  have hnonneg : 0 ≤ 1225 * denominator m w ^ 2 * quadratic m (endpoint m w) :=
    mul_nonneg (by positivity) h
  linarith only [hEval, hsign, hnonneg]

private theorem qDigits_second (n : ℕ) :
    (75 : ℝ) * 10 ^ (4 * n) = 3 * (parameter n : ℝ) / 4 := by
  unfold parameter
  push_cast
  rw [pow_add]
  norm_num
  ring

private theorem prefix_endpoint (n : ℕ) (y : ℝ) (hm : 0 < (parameter n : ℝ))
    (hp : HasPrefix y (qDigits n)) :
    4 < y ∧ ∃ w : ℝ, (⌈(6 * (parameter n : ℝ) + 100) / 35⌉ : ℝ) ≤ w ∧
      y = endpoint (parameter n) w := by
  let m : ℝ := parameter n
  let u := (Int.fract y)⁻¹
  let v := (Int.fract u)⁻¹
  let w := (Int.fract v)⁻¹
  have hf0 : (⌊y⌋ : ℝ) = 4 := (hp 0 (by simp [qDigits])).1
  have hf1 : (⌊u⌋ : ℝ) = 75 * 10 ^ (4 * n) := (hp 1 (by simp [qDigits])).1
  have hf2 : (⌊v⌋ : ℝ) = 3 := (hp 2 (by simp [qDigits])).1
  have hf3 : (⌊w⌋ : ℝ) = (⌈(6 * m + 100) / 35⌉ : ℝ) := (hp 3 (by simp [qDigits])).1
  have hfrac0 : 0 < Int.fract y :=
    lt_of_le_of_ne (Int.fract_nonneg _) ((hp 0 (by simp [qDigits])).2 (by simp [qDigits])).symm
  have hfrac2 : 0 < Int.fract v :=
    lt_of_le_of_ne (Int.fract_nonneg _) ((hp 2 (by simp [qDigits])).2 (by simp [qDigits])).symm
  have hw : 0 < w := inv_pos.mpr hfrac2
  have hy : y = 4 + u⁻¹ := by
    dsimp [u]
    rw [inv_inv, Int.fract, hf0]
    ring
  have hu : u = 3 * m / 4 + v⁻¹ := by
    change u = 3 * m / 4 + ((Int.fract u)⁻¹)⁻¹
    rw [inv_inv, Int.fract, hf1, qDigits_second]
    ring
  have hv : v = 3 + w⁻¹ := by
    change v = 3 + ((Int.fract v)⁻¹)⁻¹
    rw [inv_inv, Int.fract, hf2]
    ring
  have hsub : y = endpoint m w := by
    rw [hy, hu, hv]
    have hvpos : 0 < 3 + w⁻¹ := by positivity
    have hupos : 0 < 3 * m / 4 + (3 + w⁻¹)⁻¹ := by positivity
    unfold endpoint
    field_simp [ne_of_gt hw, ne_of_gt hvpos, ne_of_gt hupos, ne_of_gt (denominator_pos hm hw)]
    unfold denominator
    ring
  have hy_gt : 4 < y := by
    rw [Int.fract, hf0] at hfrac0
    linarith
  exact ⟨hy_gt, w, hf3 ▸ Int.floor_le w, hsub⟩

private theorem no_printed_prefix (t : ℕ) (q : ℝ)
    (hroot : qOdd (parameter (3 * t + 2)) q = 0) :
    ¬ HasPrefix (-q) (qDigits (3 * t + 2)) := by
  intro hp
  let m : ℕ := parameter (3 * t + 2)
  let k : ℝ := (6 * (m : ℝ) + 95) / 35
  have ⟨hmod, hlarge⟩ := progression t
  have hm : (10 : ℝ) ^ 10 ≤ (m : ℝ) := by exact_mod_cast hlarge
  have hm0 : 0 < (m : ℝ) := by linarith
  obtain ⟨hy, w, hw, hsub⟩ := prefix_endpoint (3 * t + 2) (-q) hm0 hp
  rw [printed_ceiling m hmod] at hw
  have hk : 0 < k + 1 := by dsimp [k]; positivity
  have hle : -q ≤ endpoint m (k + 1) := hsub.trans_le (endpoint_le hm0 hk hw)
  have hzero : quadratic m (-q) = 0 := quadratic_of_root m (-q) hy (by simpa using hroot)
  have hneg : quadratic m (endpoint m (k + 1)) < 0 := printed_endpoint_neg (by linarith)
  have hmono := quadratic_le hm0 hy.le hle
  linarith only [hzero, hneg, hmono]

/-- Each proposed threshold is defeated by the original Q expression at index `3 * N + 2`. -/
theorem result : ¬ claim := by
  rintro ⟨q, N, _, _, h⟩
  obtain ⟨hroot, hp⟩ := h (3 * N + 2) (by omega)
  exact no_printed_prefix N (q (3 * N + 2)) hroot hp

#print axioms result

end D5.S1.Depth.ContinuedFractions.KimStolarskyQPrefixRefutation
