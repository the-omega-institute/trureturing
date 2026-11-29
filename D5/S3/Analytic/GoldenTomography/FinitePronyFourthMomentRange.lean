/- GID: D5/S3/Analytic/GoldenTomography/FinitePronyFourthMomentRange
   generality: G
   mirror-B: D5/B/S3/Analytic/GoldenTomography/FinitePronyFourthMomentRange
   mirror-E: none(waiver:exact-symbolic-construction)
   anchors: []
   utility: none
   digest: Fixing the first four positive Prony moments determines the exact range of the fifth. -/

import D5.S3.Analytic.GoldenTomography.FinitePronyHankelReconstruction
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import OmegaBuild.Commands

/-!
# The attainable fourth centered moments of positive Prony families

The normalized, centered scalar Prony coefficients in Chapter 14 §14.3
of *Omega Unification* have an exact fifth-coefficient range once the
first four have been prescribed.
-/

compile_only_with_mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.GoldenTomography.FinitePronyFourthMomentRange

open D5.S3.Analytic.GoldenTomography.FinitePronyHankelReconstruction

open scoped BigOperators

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Centered moments through degree four of a positive probability distribution
on distinct nodes in an open interval. -/
private def WeightedData (n : ℕ) (A B v c d : K) : Prop :=
  ∃ y w : Fin n → K, Function.Injective y ∧
    (∀ i, -A < y i ∧ y i < B) ∧ (∀ i, 0 < w i) ∧
    (∑ i, w i) = 1 ∧ (∑ i, w i * y i) = 0 ∧
    (∑ i, w i * y i ^ 2) = v ∧ (∑ i, w i * y i ^ 3) = c ∧
    (∑ i, w i * y i ^ 4) = d

private def lower (v c : K) : K := v ^ 2 + c ^ 2 / v

private def upper (A B v c : K) : K :=
  A * B * v + (B - A) * c - ((B - A) * v - c) ^ 2 / (A * B - v)

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem sum_quartic {n : ℕ} {y w : Fin n → K} {m₃ m₄ v : K}
    (h₀ : (∑ i, w i) = 1) (h₁ : (∑ i, w i * y i) = 0)
    (h₂ : (∑ i, w i * y i ^ 2) = v)
    (h₃ : (∑ i, w i * y i ^ 3) = m₃)
    (h₄ : (∑ i, w i * y i ^ 4) = m₄)
    (a₀ a₁ a₂ a₃ a₄ : K) :
    (∑ i, w i * (a₀ + a₁ * y i + a₂ * y i ^ 2 + a₃ * y i ^ 3 + a₄ * y i ^ 4)) =
      a₀ + a₂ * v + a₃ * m₃ + a₄ * m₄ := by
  calc
    _ = a₀ * (∑ i, w i) + a₁ * (∑ i, w i * y i) +
        a₂ * (∑ i, w i * y i ^ 2) + a₃ * (∑ i, w i * y i ^ 3) +
        a₄ * (∑ i, w i * y i ^ 4) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by rw [h₀, h₁, h₂, h₃, h₄]; ring

private theorem lower_identity {n : ℕ} {y w : Fin n → K} {v c d : K}
    (hv : 0 < v)
    (h₀ : (∑ i, w i) = 1) (h₁ : (∑ i, w i * y i) = 0)
    (h₂ : (∑ i, w i * y i ^ 2) = v)
    (h₃ : (∑ i, w i * y i ^ 3) = c)
    (h₄ : (∑ i, w i * y i ^ 4) = d) :
    (∑ i, w i * (y i ^ 2 - (c / v) * y i - v) ^ 2) = d - lower v c := by
  calc
    _ = ∑ i, w i * (v ^ 2 + (2 * (c / v) * v) * y i +
          ((c / v)^2 - 2*v) * y i^2 + (-2 * (c / v)) * y i^3 + 1 * y i^4) :=
      Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by
      rw [sum_quartic h₀ h₁ h₂ h₃ h₄]
      unfold lower
      field_simp
      ring

private theorem upper_identity {n : ℕ} {y w : Fin n → K} {A B v c d : K}
    (hgap : v < A * B)
    (h₀ : (∑ i, w i) = 1) (h₁ : (∑ i, w i * y i) = 0)
    (h₂ : (∑ i, w i * y i ^ 2) = v)
    (h₃ : (∑ i, w i * y i ^ 3) = c)
    (h₄ : (∑ i, w i * y i ^ 4) = d) :
    let t := ((B - A) * v - c) / (A * B - v)
    (∑ i, w i * ((y i + A) * (B - y i)) * (y i - t) ^ 2) =
      upper A B v c - d := by
  dsimp only
  let t := ((B - A) * v - c) / (A * B - v)
  change (∑ i, w i * ((y i + A) * (B - y i)) * (y i - t) ^ 2) = _
  calc
    _ = ∑ i, w i * (A * B * t ^ 2 + ((B - A) * t ^ 2 - 2 * A * B * t) * y i +
        (A * B - 2 * (B - A) * t - t ^ 2) * y i ^ 2 +
        (B - A + 2 * t) * y i ^ 3 + (-1) * y i ^ 4) :=
      Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by
      rw [sum_quartic h₀ h₁ h₂ h₃ h₄]
      dsimp [t, upper]
      field_simp [ne_of_gt (sub_pos.mpr hgap)]
      ring

private theorem moment_bounds {n : ℕ} {A B v c d : K} (hv : 0 < v)
    (hgap : v < A * B) (h : WeightedData n A B v c d) :
    lower v c ≤ d ∧ d < upper A B v c := by
  obtain ⟨y, w, _, hy, hw, h₀, h₁, h₂, h₃, h₄⟩ := h
  have hLower := lower_identity hv h₀ h₁ h₂ h₃ h₄
  have hNonneg : 0 ≤ ∑ i, w i * (y i ^ 2 - (c / v) * y i - v) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le (sq_nonneg _)
  rw [hLower] at hNonneg
  refine ⟨sub_nonneg.mp hNonneg, ?_⟩
  let t := ((B - A) * v - c) / (A * B - v)
  have hSome : ∃ i, y i ≠ t := by
    by_contra! hall
    have ht : t = 0 := by
      simpa only [hall, ← Finset.sum_mul, h₀, one_mul] using h₁
    have hv0 : 0 = v := by
      simpa only [hall, ht, zero_pow (by decide : 2 ≠ 0), mul_zero, Finset.sum_const_zero]
        using h₂
    exact hv.ne' hv0.symm
  obtain ⟨j, hj⟩ := hSome
  have hWeight (i : Fin n) : 0 < w i * ((y i + A) * (B - y i)) :=
    mul_pos (hw i) (mul_pos (by linarith [(hy i).1]) (sub_pos.mpr (hy i).2))
  have hSum : 0 < ∑ i, w i * ((y i + A) * (B - y i)) * (y i - t) ^ 2 :=
    Finset.sum_pos' (fun i _ => mul_nonneg (hWeight i).le (sq_nonneg _))
      ⟨j, Finset.mem_univ _, mul_pos (hWeight j) (sq_pos_of_ne_zero (sub_ne_zero.mpr hj))⟩
  rw [upper_identity hgap h₀ h₁ h₂ h₃ h₄] at hSum
  exact sub_pos.mp hSum

private theorem two_moments {A B v c d : K} (hv : 0 < v)
    (h : WeightedData 2 A B v c d) : d = lower v c := by
  obtain ⟨y, w, _, _, _, h₀, h₁, h₂, h₃, h₄⟩ := h
  let p := y 0 + y 1
  let k := y 0 * y 1
  have hRoot (i : Fin 2) : y i ^ 2 - p * y i + k = 0 := by
    fin_cases i <;> dsimp [p, k] <;> ring
  have hk : k = -v := by
    have hz := sum_quartic h₀ h₁ h₂ h₃ h₄ k (-p) 1 0 0
    have hp (i : Fin 2) :
        w i * (k + (-p) * y i + 1 * y i ^ 2 + 0 * y i ^ 3 + 0 * y i ^ 4) = 0 := by
      convert mul_eq_zero.mpr (Or.inr (hRoot i)) using 1 <;> ring
    rw [Finset.sum_eq_zero (fun i _ => hp i)] at hz
    linarith
  have hp : p = c / v := by
    have hz := sum_quartic h₀ h₁ h₂ h₃ h₄ 0 k (-p) 1 0
    have hm (i : Fin 2) :
        w i * ((0 : K) + k * y i + (-p) * y i ^ 2 + 1 * y i ^ 3 + 0 * y i ^ 4) = 0 := by
      calc
        _ = w i * y i * (y i ^ 2 - p * y i + k) := by ring
        _ = 0 := by rw [hRoot, mul_zero]
    rw [Finset.sum_eq_zero (fun i _ => hm i)] at hz
    apply (eq_div_iff hv.ne').mpr
    linarith
  have hz := lower_identity hv h₀ h₁ h₂ h₃ h₄
  rw [← hp] at hz
  have hTerm (i : Fin 2) : w i * (y i ^ 2 - p * y i - v) ^ 2 = 0 := by
    rw [← neg_eq_iff_eq_neg.mpr hk, sub_neg_eq_add, hRoot]
    simp
  rw [Finset.sum_eq_zero (fun i _ => hTerm i)] at hz
  linarith

private theorem at_least_two {n : ℕ} {A B v c d : K} (hv : 0 < v)
    (h : WeightedData n A B v c d) : 2 ≤ n := by
  obtain ⟨y, w, _, _, hw, h₀, h₁, h₂, _⟩ := h
  by_contra hn
  have hn' : n = 0 ∨ n = 1 := by omega
  rcases hn' with rfl | rfl
  · simp at h₀
  · simp only [Fin.sum_univ_one] at h₁ h₂
    have hy := (mul_eq_zero.mp h₁).resolve_left (hw 0).ne'
    simp [hy] at h₂
    exact hv.ne' h₂.symm

private theorem three_moments {A B a b v c : K}
    (ha : 0 < a) (hb : 0 < b) (hgap : v < a * b)
    (haA : a < A) (hbB : b < B)
    (hleft : 0 < v * (a ^ 2 - v) + a * c)
    (hright : 0 < v * (b ^ 2 - v) - b * c) :
    WeightedData 3 A B v c (upper a b v c) := by
  let t := ((b - a) * v - c) / (a * b - v)
  have hden : 0 < a * b - v := sub_pos.mpr hgap
  have htden : t * (a * b - v) = (b - a) * v - c :=
    div_mul_cancel₀ _ hden.ne'
  have hwt₁ : 0 < v + t * b := by
    apply pos_of_mul_pos_left _ hden.le
    linear_combination hright - b * htden
  have hwt₃ : 0 < v - a * t := by
    apply pos_of_mul_pos_left _ hden.le
    linear_combination hleft + a * htden
  have hat : 0 < a + t := by
    apply pos_of_mul_pos_left _ hb.le
    linear_combination hwt₁ + hgap
  have hbt : 0 < b - t := by
    apply pos_of_mul_pos_left _ ha.le
    linear_combination hwt₃ + hgap
  have hab : 0 < a + b := add_pos ha hb
  let y : Fin 3 → K := ![-a, t, b]
  let w : Fin 3 → K :=
    ![(v + t * b) / ((a + t) * (a + b)),
      (a * b - v) / ((a + t) * (b - t)),
      (v - a * t) / ((a + b) * (b - t))]
  have h₀ : (∑ i, w i) = 1 := by
    simp [Fin.sum_univ_three, w]
    field_simp [hat.ne', hbt.ne', hab.ne']
    ring
  have h₁ : (∑ i, w i * y i) = 0 := by
    simp [Fin.sum_univ_three, y, w]
    field_simp [hat.ne', hbt.ne', hab.ne']
    ring
  have h₂ : (∑ i, w i * y i ^ 2) = v := by
    simp [Fin.sum_univ_three, y, w]
    field_simp [hat.ne', hbt.ne', hab.ne']
    ring
  let m₃ := ∑ i, w i * y i ^ 3
  let m₄ := ∑ i, w i * y i ^ 4
  have h₃ : (∑ i, w i * y i ^ 3) = c := by
    have hEval := sum_quartic h₀ h₁ h₂ (rfl : _ = m₃) (rfl : _ = m₄)
      (-a * b * t) (a * b - (b - a) * t) ((b - a) + t) (-1) 0
    have hZero (i : Fin 3) : (y i + a) * (b - y i) * (y i - t) = 0 := by
      fin_cases i <;> simp [y]
    have hTerm (i : Fin 3) :
        w i * (-a * b * t + (a * b - (b - a) * t) * y i +
          ((b - a) + t) * y i ^ 2 + (-1) * y i ^ 3 + 0 * y i ^ 4) = 0 := by
      calc
        _ = w i * ((y i + a) * (b - y i) * (y i - t)) := by ring
        _ = 0 := by rw [hZero, mul_zero]
    rw [Finset.sum_eq_zero (fun i _ => hTerm i)] at hEval
    change m₃ = c
    linear_combination hEval - htden
  have h₄ : (∑ i, w i * y i ^ 4) = upper a b v c := by
    have hEval := upper_identity hgap h₀ h₁ h₂ h₃ (rfl : _ = m₄)
    change (∑ i, w i * ((y i + a) * (b - y i)) * (y i - t) ^ 2) =
      upper a b v c - m₄ at hEval
    have hZero (i : Fin 3) :
        w i * ((y i + a) * (b - y i)) * (y i - t) ^ 2 = 0 := by
      fin_cases i <;> simp [y]
    rw [Finset.sum_eq_zero (fun i _ => hZero i)] at hEval
    exact (sub_eq_zero.mp hEval.symm).symm
  refine ⟨y, w, ?_, ?_, ?_, h₀, h₁, h₂, h₃, h₄⟩
  · apply StrictMono.injective
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · change -a < t
      linarith
    · change t < b
      linarith
  · intro i
    have hlt : -a < t := by linarith
    have hgt : t < b := by linarith
    fin_cases i
    · change -A < -a ∧ -a < B
      constructor <;> linarith
    · change -A < t ∧ t < B
      constructor <;> linarith
    · change -A < b ∧ b < B
      constructor <;> linarith
  · intro i
    fin_cases i
    · exact div_pos hwt₁ (mul_pos hat hab)
    · exact div_pos hden (mul_pos hat hbt)
    · exact div_pos hwt₃ (mul_pos hab hbt)

private theorem gaussian_two {A B a b v c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (haA : a < A) (hbB : b < B) (hab : a * b = v) (hc : (b - a) * v = c) :
    WeightedData 2 A B v c (lower v c) := by
  have hv : 0 < v := hab ▸ mul_pos ha hb
  have hsum : 0 < a + b := add_pos ha hb
  have hq : c / v = b - a := (div_eq_iff hv.ne').mpr hc.symm
  let y : Fin 2 → ℝ := ![-a, b]
  let w : Fin 2 → ℝ := ![b / (a + b), a / (a + b)]
  have h₀ : (∑ i, w i) = 1 := by
    simp [Fin.sum_univ_two, w]
    field_simp [hsum.ne']
    ring
  have h₁ : (∑ i, w i * y i) = 0 := by
    simp [Fin.sum_univ_two, w, y]
    field_simp [hsum.ne']
    ring
  have h₂ : (∑ i, w i * y i ^ 2) = v := by
    rw [← hab]
    simp [Fin.sum_univ_two, w, y]
    field_simp [hsum.ne']
  have h₃ : (∑ i, w i * y i ^ 3) = c := by
    rw [← hc, ← hab]
    simp [Fin.sum_univ_two, w, y]
    field_simp [hsum.ne']
    ring
  have h₄ : (∑ i, w i * y i ^ 4) = lower v c := by
    have hEval := lower_identity hv h₀ h₁ h₂ h₃
      (rfl : (∑ i, w i * y i ^ 4) = _)
    have hZero (i : Fin 2) : y i ^ 2 - (c / v) * y i - v = 0 := by
      rw [hq, ← hab]
      fin_cases i <;> simp [y] <;> ring
    simp only [hZero, zero_pow (by decide : 2 ≠ 0), mul_zero, Finset.sum_const_zero] at hEval
    exact sub_eq_zero.mp hEval.symm
  refine ⟨y, w, ?_, ?_, ?_, h₀, h₁, h₂, h₃, h₄⟩
  · apply StrictMono.injective
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    change -a < b
    linarith
  · intro i
    fin_cases i
    · change -A < -a ∧ -a < B
      constructor <;> linarith
    · change -A < b ∧ b < B
      constructor <;> linarith
  · intro i
    fin_cases i
    · exact div_pos hb hsum
    · exact div_pos ha hsum

private theorem lower_card {n : ℕ} {A B a b v c : ℝ} (hv : 0 < v)
    (hab : a * b = v) (hc : (b - a) * v = c)
    (h : WeightedData n A B v c (lower v c)) : n ≤ 2 := by
  classical
  obtain ⟨y, w, hInjective, _, hw, h₀, h₁, h₂, h₃, h₄⟩ := h
  have hq : c / v = b - a := (div_eq_iff hv.ne').mpr hc.symm
  have hSquares := lower_identity hv h₀ h₁ h₂ h₃ h₄
  rw [sub_self] at hSquares
  have hRoot (i : Fin n) : y i = -a ∨ y i = b := by
    have hz :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => mul_nonneg (hw i).le (sq_nonneg _))).mp hSquares i (Finset.mem_univ i)
    have hz' := (mul_eq_zero.mp hz).resolve_left (hw i).ne'
    have hf : (y i + a) * (y i - b) = 0 := by
      calc
        _ = y i ^ 2 - (c / v) * y i - v := by rw [hq, ← hab]; ring
        _ = 0 := by simpa using hz'
    rcases mul_eq_zero.mp hf with h | h
    · exact Or.inl (eq_neg_of_add_eq_zero_left h)
    · exact Or.inr (sub_eq_zero.mp h)
  let f (i : Fin n) : Fin 2 := if y i = -a then 0 else 1
  have hInjectiveF : Function.Injective f := by
    intro i j hij
    apply hInjective
    by_cases hi : y i = -a <;> by_cases hj : y j = -a
    · exact hi.trans hj.symm
    · simp [f, hi, hj] at hij
    · simp [f, hi, hj] at hij
    · exact ((hRoot i).resolve_left hi).trans ((hRoot j).resolve_left hj).symm
  simpa using Fintype.card_le_of_injective f hInjectiveF

private theorem gaussian_offsets {A B v c : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hv : 0 < v) (hc₁ : v * (v / A - A) < c) (hc₂ : c < v * (B - v / B)) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a < A ∧ b < B ∧ a * b = v ∧ (b - a) * v = c := by
  let q := c / v
  let s := Real.sqrt (q ^ 2 + 4 * v)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs₂ : s ^ 2 = q ^ 2 + 4 * v := Real.sq_sqrt (by positivity)
  have hs₁ : q < s := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ q + s by linarith)]
  have hs₃ : -q < s := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ -q + s by linarith)]
  let a := (s - q) / 2
  let b := (s + q) / 2
  have ha : 0 < a := by dsimp [a]; linarith
  have hb : 0 < b := by dsimp [b]; linarith
  have hab : a * b = v := by dsimp [a, b]; linear_combination hs₂ / 4
  have hdiff : b - a = q := by dsimp [a, b]; ring
  have hc : (b - a) * v = c := by rw [hdiff]; exact div_mul_cancel₀ _ hv.ne'
  have hqa : v / A - A < q := (lt_div_iff₀ hv).mpr (by linarith only [hc₁])
  have hqb : q < B - v / B := (div_lt_iff₀ hv).mpr (by linarith only [hc₂])
  have haA : a < A := by
    have hd : (v / A) * A = v := div_mul_cancel₀ _ hA.ne'
    have hp := mul_pos (sub_pos.mpr hqa) hA
    have hprod : 0 < (A - a) * (A + b) := by
      rw [← hdiff] at hp
      linear_combination hp - hd + hab
    exact sub_pos.mp (pos_of_mul_pos_left hprod (add_pos hA hb).le)
  have hbB : b < B := by
    have hd : (v / B) * B = v := div_mul_cancel₀ _ hB.ne'
    have hp := mul_pos (sub_pos.mpr hqb) hB
    have hprod : 0 < (B - b) * (B + a) := by
      rw [← hdiff] at hp
      linear_combination hp - hd + hab
    exact sub_pos.mp (pos_of_mul_pos_left hprod (add_pos hB ha).le)
  exact ⟨a, b, ha, hb, haA, hbB, hab, hc⟩

private theorem interior {A B a b v c d : ℝ} (ha : 0 < a) (hb : 0 < b)
    (haA : a < A) (hbB : b < B) (hab : a * b = v)
    (hc : (b - a) * v = c) (hd₁ : lower v c < d) (hd₂ : d < upper A B v c) :
    WeightedData 3 A B v c d := by
  have hv : 0 < v := hab ▸ mul_pos ha hb
  let b₀ := (b + B) / 2
  have hbb₀ : b < b₀ := by dsimp [b₀]; linarith
  have hb₀B : b₀ < B := by dsimp [b₀]; linarith
  let left (x : ℝ) := a + x * (A - a)
  let right (x : ℝ) := b₀ + x * (B - b₀)
  let f (x : ℝ) := upper (left x) (right x) v c
  have hleft {x : ℝ} (hx : 0 ≤ x) : a ≤ left x :=
    le_add_of_nonneg_right (mul_nonneg hx (sub_nonneg.mpr haA.le))
  have hright {x : ℝ} (hx : 0 ≤ x) : b < right x :=
    hbb₀.trans_le (le_add_of_nonneg_right (mul_nonneg hx (sub_nonneg.mpr hb₀B.le)))
  have hprod {x : ℝ} (hx : 0 ≤ x) : v < left x * right x := by
    rw [← hab]
    exact mul_lt_mul' (hleft hx) (hright hx) hb.le (ha.trans_le (hleft hx))
  have hcont : ContinuousOn f (Set.Icc 0 1) := by
    unfold f upper
    apply ContinuousOn.sub
    · exact Continuous.continuousOn (by unfold left right; fun_prop)
    · apply ContinuousOn.div
      · exact Continuous.continuousOn (by unfold left right; fun_prop)
      · exact Continuous.continuousOn (by unfold left right; fun_prop)
      · exact fun x hx => (sub_pos.mpr (hprod hx.1)).ne'
  have hf₀ : f 0 = lower v c := by
    have hden : a * b₀ - v ≠ 0 := by
      simpa [left, right] using (sub_pos.mpr (hprod (x := 0) le_rfl)).ne'
    have hnum : (b₀ - a) * v - c = b * (a * b₀ - v) := by
      linear_combination hc - b₀ * hab
    have hfrac :
        (b * (a * b₀ - v)) ^ 2 / (a * b₀ - v) = b ^ 2 * (a * b₀ - v) := by
      field_simp [hden]
    have hratio : c ^ 2 / v = (b - a) ^ 2 * v := by
      rw [← hc]
      field_simp [hv.ne']
    simp only [f, left, right, zero_mul, add_zero, upper, lower, hnum, hfrac, hratio]
    rw [← hc]
    linear_combination (v - b₀ * b) * hab
  have hf₁ : f 1 = upper A B v c := by
    have hl : left 1 = A := by unfold left; ring
    have hr : right 1 = B := by unfold right; ring
    simp only [f, hl, hr]
  have hmem : d ∈ Set.Icc (f 0) (f 1) := by
    rw [hf₀, hf₁]
    exact ⟨hd₁.le, hd₂.le⟩
  obtain ⟨x, hx, hxd⟩ := intermediate_value_Icc zero_le_one hcont hmem
  have hx₀ : 0 < x := by
    rcases eq_or_lt_of_le hx.1 with eq | lt
    · rw [← eq, hf₀] at hxd
      exact (hd₁.ne hxd).elim
    · exact lt
  have hx₁ : x < 1 := by
    rcases eq_or_lt_of_le hx.2 with eq | lt
    · rw [eq, hf₁] at hxd
      exact (hd₂.ne hxd.symm).elim
    · exact lt
  have hla : a < left x := lt_add_of_pos_right a (mul_pos hx₀ (sub_pos.mpr haA))
  have hrb : b < right x := hright hx₀.le
  have hlA : left x < A := by
    have hp := mul_pos (sub_pos.mpr hx₁) (sub_pos.mpr haA)
    unfold left
    linear_combination hp
  have hrB : right x < B := by
    have hp := mul_pos (sub_pos.mpr hx₁) (sub_pos.mpr hb₀B)
    unfold right
    linear_combination hp
  have hleftWeight : 0 < v * (left x ^ 2 - v) + left x * c := by
    have hp := mul_pos hv
      (mul_pos (sub_pos.mpr hla) (add_pos (ha.trans hla) hb))
    linear_combination hp + left x * hc - v * hab
  have hrightWeight : 0 < v * (right x ^ 2 - v) - right x * c := by
    have hp := mul_pos hv
      (mul_pos (sub_pos.mpr hrb) (add_pos (hb.trans hrb) ha))
    linear_combination hp - right x * hc - v * hab
  rw [← hxd]
  exact three_moments (ha.trans hla) (hb.trans hrb) (hprod hx₀.le)
    hlA hrB hleftWeight hrightWeight

/-- Positive real Prony data whose mass is one and whose mean is zero. -/
def HasMoments (n : ℕ) (A B v c d : ℝ) : Prop :=
  ∃ y w : Fin n → ℝ, Function.Injective y ∧
    (∀ i, -A < y i ∧ y i < B) ∧ (∀ i, 0 < w i) ∧
    pronyMoment y w 0 = 1 ∧ pronyMoment y w 1 = 0 ∧
    pronyMoment y w 2 = v ∧ pronyMoment y w 3 = c ∧ pronyMoment y w 4 = d

private theorem hasMoments_iff (n : ℕ) (A B v c d : ℝ) :
    HasMoments n A B v c d ↔
      WeightedData n A B v c d := by
  simp only [HasMoments, WeightedData,
    pronyMoment, pow_zero, pow_one, mul_one]

/-- The exact range and minimum pole count for the fifth normalized, centered
scalar Prony coefficient. -/
theorem finite_prony_fourth_moment_range {A B v c d : ℝ}
    (hA : 0 < A) (hB : 0 < B)
    (hc₁ : v * (v / A - A) < c) (hc₂ : c < v * (B - v / B)) :
    let L := v ^ 2 + c ^ 2 / v
    let U := A * B * v + (B - A) * c - ((B - A) * v - c) ^ 2 / (A * B - v)
    ((∃ n, HasMoments n A B v c d) ↔ L ≤ d ∧ d < U) ∧
    (∀ n, HasMoments n A B v c d → 2 ≤ n ∧ (n = 2 ↔ d = L)) ∧
    (d = L → HasMoments 2 A B v c d) ∧
    (L < d → d < U → HasMoments 3 A B v c d) := by
  have hv : 0 < v := by
    by_contra! hv
    have hvA : v / A * A = v := div_mul_cancel₀ _ hA.ne'
    have hvB : v / B * B = v := div_mul_cancel₀ _ hB.ne'
    have hwidth := mul_pos (sub_pos.mpr (hc₁.trans hc₂)) (mul_pos hA hB)
    have hprod : 0 < v * ((A + B) * (A * B - v)) := by
      linear_combination hwidth - v * B * hvA - v * A * hvB
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hv
      (mul_nonneg (add_pos hA hB).le (sub_nonneg.mpr (hv.trans (mul_pos hA hB).le))))) hprod
  simp only [hasMoments_iff]
  change ((∃ n, WeightedData n A B v c d) ↔ lower v c ≤ d ∧ d < upper A B v c) ∧
    (∀ n, WeightedData n A B v c d → 2 ≤ n ∧ (n = 2 ↔ d = lower v c)) ∧
    (d = lower v c → WeightedData 2 A B v c d) ∧
    (lower v c < d → d < upper A B v c → WeightedData 3 A B v c d)
  obtain ⟨a, b, ha, hb, haA, hbB, hab, hc⟩ := gaussian_offsets hA hB hv hc₁ hc₂
  have hgap : v < A * B := calc
    v = a * b := hab.symm
    _ < A * b := mul_lt_mul_of_pos_right haA hb
    _ < A * B := mul_lt_mul_of_pos_left hbB hA
  have htwo (h : d = lower v c) : WeightedData 2 A B v c d := by
    rw [h]
    exact gaussian_two ha hb haA hbB hab hc
  have hthree := interior ha hb haA hbB hab hc (d := d)
  refine ⟨⟨?_, ?_⟩, ?_, htwo, hthree⟩
  · rintro ⟨n, hn⟩
    exact moment_bounds hv hgap hn
  · rintro ⟨hl, hu⟩
    rcases eq_or_lt_of_le hl with he | hlt
    · exact ⟨2, htwo he.symm⟩
    · exact ⟨3, hthree hlt hu⟩
  · intro n hn
    have hn₂ := at_least_two hv hn
    refine ⟨hn₂, ⟨?_, ?_⟩⟩
    · rintro rfl
      exact two_moments hv hn
    · intro hd
      have hh := hd ▸ hn
      exact le_antisymm (lower_card hv hab hc hh) hn₂

end D5.S3.Analytic.GoldenTomography.FinitePronyFourthMomentRange
