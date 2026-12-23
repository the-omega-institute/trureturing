/- GID: D5/S3/Analytic/PetojevicTamura/Sieve/SelbergWeights
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Selberg Weights. -/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Data.Nat.Totient
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith

open Finset Nat ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace PetojevicTamura

private theorem complement_complement {P d : ℕ} (hP : 0 < P) (hd : d ∣ P) :
    P / (P / d) = d := by
  have h := Nat.div_mul_cancel hd
  have hc : 0 < P / d := Nat.div_pos (Nat.le_of_dvd hP hd) (Nat.pos_of_dvd_of_pos hd hP)
  calc
    P / (P / d) = (P / d * d) / (P / d) := by rw [h]
    _ = d := Nat.mul_div_cancel_left d hc

private theorem reverse_divisor_sum {P l : ℕ} (hP : 0 < P) (hl : l ∈ P.divisors)
    (f : ℕ → ℝ) :
    (∑ d ∈ P.divisors, if l ∣ d then f (P / d) else 0) =
      ∑ d ∈ (P / l).divisors, f d := by
  rw [← sum_filter]
  refine sum_bij (fun d _ ↦ P / d) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro d hd
    obtain ⟨hd, hld⟩ := mem_filter.mp hd
    have hdP := dvd_of_mem_divisors hd
    have hlP := dvd_of_mem_divisors hl
    exact mem_divisors.mpr ⟨(Nat.div_dvd_div_iff_left hP hdP hlP).2 hld,
      (Nat.div_pos (Nat.le_of_dvd hP hlP) (pos_of_mem_divisors hl)).ne'⟩
  · intro d hd e he h
    have h₁ := complement_complement hP (dvd_of_mem_divisors (mem_filter.mp hd).1)
    have h₂ := complement_complement hP (dvd_of_mem_divisors (mem_filter.mp he).1)
    rw [← h₁, ← h₂, h]
  · intro d hd
    have hlP := dvd_of_mem_divisors hl
    have hdP : d ∣ P := (dvd_of_mem_divisors hd).trans (Nat.div_dvd_of_dvd hlP)
    have hdiv : P / d ∣ P := Nat.div_dvd_of_dvd hdP
    have hcompl := complement_complement hP hdP
    refine ⟨P / d, mem_filter.mpr ⟨mem_divisors.mpr ⟨hdiv, hP.ne'⟩, ?_⟩, hcompl⟩
    apply (Nat.div_dvd_div_iff_left hP hdiv hlP).1
    rw [hcompl]
    exact dvd_of_mem_divisors hd

/-- The sums over multiples in a divisor lattice can be prescribed by Möbius
inversion. Each resulting coefficient is bounded by the total absolute mass. -/
public theorem upper_divisor_inversion {P : ℕ} (hP : 0 < P) (y : ℕ → ℝ) :
    ∃ v : ℕ → ℝ,
      (∀ l ∈ P.divisors, (∑ d ∈ P.divisors, if l ∣ d then v d else 0) = y l) ∧
      (∀ d ∈ P.divisors, |v d| ≤ ∑ k ∈ P.divisors.filter (d ∣ ·), |y k|) ∧
      v 1 = ∑ k ∈ P.divisors, (μ k : ℝ) * y k := by
  classical
  let g (n : ℕ) := y (P / n)
  let f (n : ℕ) := ∑ x ∈ n.divisorsAntidiagonal, (μ x.1 : ℝ) * g x.2
  have hf := (sum_eq_iff_sum_mul_moebius_eq (f := f) (g := g)).2 (by intros; rfl)
  refine ⟨fun d ↦ f (P / d), ?_, ?_, ?_⟩
  · intro l hl
    rw [reverse_divisor_sum hP hl f, hf _ (Nat.div_pos
      (Nat.le_of_dvd hP (dvd_of_mem_divisors hl)) (pos_of_mem_divisors hl))]
    exact congrArg y (complement_complement hP (dvd_of_mem_divisors hl))
  · intro d hd
    have hm (a : ℕ) : |(μ a : ℝ)| ≤ 1 := by
      rw [← Int.cast_abs]
      exact_mod_cast (abs_moebius_le_one (n := a))
    calc
      |f (P / d)| ≤ ∑ x ∈ (P / d).divisorsAntidiagonal, |(μ x.1 : ℝ) * g x.2| :=
        abs_sum_le_sum_abs _ _
      _ ≤ ∑ x ∈ (P / d).divisorsAntidiagonal, |g x.2| := by
        refine sum_le_sum fun x _ ↦ ?_
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (hm _)
      _ = ∑ k ∈ P.divisors.filter (d ∣ ·), |y k| := by
        rw [Nat.sum_divisorsAntidiagonal' (f := fun _ e ↦ |g e|), sum_filter]
        rw [← reverse_divisor_sum hP hd (fun e ↦ |g e|)]
        refine sum_congr rfl fun e he ↦ ?_
        dsimp only [g]
        rw [complement_complement hP (dvd_of_mem_divisors he)]
  · simp only [Nat.div_one, f]
    rw [Nat.sum_divisorsAntidiagonal (f := fun a b ↦ (μ a : ℝ) * g b)]
    refine sum_congr rfl fun d hd ↦ ?_
    simp only [g, complement_complement hP (dvd_of_mem_divisors hd)]

private theorem totient_diagonal {P : ℕ} (hP : 0 < P) (v : ℕ → ℝ) :
    (∑ d ∈ P.divisors, ∑ e ∈ P.divisors, (d : ℝ) * v d * ((e : ℝ) * v e) /
      (d.lcm e : ℝ)) =
      ∑ l ∈ P.divisors, (l.totient : ℝ) *
        (∑ d ∈ P.divisors, if l ∣ d then v d else 0) ^ 2 := by
  classical
  calc
    _ = ∑ d ∈ P.divisors, ∑ e ∈ P.divisors, (d.gcd e : ℝ) * (v d * v e) := by
      refine sum_congr rfl fun d hd ↦ sum_congr rfl fun e he ↦ ?_
      have hl : 0 < d.lcm e := Nat.lcm_pos (pos_of_mem_divisors hd) (pos_of_mem_divisors he)
      have h := congrArg (fun n : ℕ ↦ (n : ℝ)) (Nat.gcd_mul_lcm d e)
      push_cast at h
      field_simp
      calc
        _ = ((d : ℝ) * e) * (v d * v e) := by ring
        _ = ((d.gcd e : ℕ) : ℝ) * (d.lcm e : ℝ) * (v d * v e) := by rw [h]
        _ = _ := by ring
    _ = ∑ d ∈ P.divisors, ∑ e ∈ P.divisors, ∑ l ∈ P.divisors,
          if l ∣ d ∧ l ∣ e then (l.totient : ℝ) * (v d * v e) else 0 := by
      refine sum_congr rfl fun d hd ↦ sum_congr rfl fun e he ↦ ?_
      simp_rw [← Nat.dvd_gcd_iff, ← sum_filter, ← sum_mul]
      rw [Nat.divisors_filter_dvd_of_dvd hP.ne'
        ((Nat.gcd_dvd_left d e).trans (dvd_of_mem_divisors hd))]
      rw [← Nat.cast_sum, Nat.sum_totient]
    _ = _ := by
      rw [show (∑ d ∈ P.divisors, ∑ e ∈ P.divisors, ∑ l ∈ P.divisors,
          if l ∣ d ∧ l ∣ e then (l.totient : ℝ) * (v d * v e) else 0) =
          ∑ l ∈ P.divisors, ∑ d ∈ P.divisors, ∑ e ∈ P.divisors,
            if l ∣ d ∧ l ∣ e then (l.totient : ℝ) * (v d * v e) else 0 by
        rw [sum_congr rfl (fun d _ ↦ sum_comm), sum_comm]]
      refine sum_congr rfl fun l _ ↦ ?_
      simp_rw [sq, mul_sum, sum_mul, mul_sum, mul_ite, ite_mul, mul_zero, zero_mul]
      refine sum_congr rfl fun d _ ↦ sum_congr rfl fun e _ ↦ ?_
      by_cases hd : l ∣ d <;> by_cases he : l ∣ e <;> simp [hd, he, mul_comm (v d) (v e)]

/-- Selberg weights on the divisors of a squarefree integer, truncated at `z`.
They have unit coefficient at one and main term the reciprocal of the totient sum. -/
public theorem exists_selberg_weights {P z : ℕ} (hP : Squarefree P) (hz : 1 ≤ z) :
    let D := P.divisors.filter (· ≤ z)
    let G := ∑ d ∈ D, (d.totient : ℝ)⁻¹
    ∃ w : ℕ → ℝ, w 1 = 1 ∧ (∀ d ∈ D, |w d| ≤ d) ∧
      (∑ d ∈ D, ∑ e ∈ D, w d * w e / (d.lcm e : ℝ)) = G⁻¹ := by
  classical
  intro D G
  have hPpos := Nat.pos_of_ne_zero hP.ne_zero
  have hD (d : ℕ) : d ∈ D ↔ d ∈ P.divisors ∧ d ≤ z := mem_filter
  have h1P : 1 ∈ P.divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hP.ne_zero⟩
  have h1D := (hD 1).2 ⟨h1P, hz⟩
  have hphi {d : ℕ} (hd : d ∈ P.divisors) : 0 < (d.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_mem_divisors hd)
  have hG : 0 < G := by
    have h := single_le_sum (s := D) (f := fun d : ℕ ↦ (d.totient : ℝ)⁻¹)
      (fun _ _ ↦ by positivity) h1D
    simp at h
    linarith
  let y (d : ℕ) : ℝ := if d ≤ z then (μ d : ℝ) * ((d.totient : ℝ)⁻¹ / G) else 0
  obtain ⟨v, hv, hvabs, hcoef⟩ := upper_divisor_inversion hPpos y
  have hvzero {d : ℕ} (hd : d ∈ P.divisors) (hdz : ¬d ≤ z) : v d = 0 := by
    have h := hvabs d hd
    have hsum : (∑ k ∈ P.divisors.filter (d ∣ ·), |y k|) = 0 := by
      apply sum_eq_zero
      intro k hk
      obtain ⟨hk, hdk⟩ := mem_filter.mp hk
      have hkle : ¬k ≤ z :=
        fun hkz ↦ hdz ((Nat.le_of_dvd (pos_of_mem_divisors hk) hdk).trans hkz)
      simp [y, hkle]
    rw [hsum] at h
    exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
  have hmass : (∑ d ∈ P.divisors, |y d|) = 1 := by
    calc
      _ = ∑ d ∈ P.divisors, if d ≤ z then (d.totient : ℝ)⁻¹ / G else 0 := by
        refine sum_congr rfl fun d hd ↦ ?_
        have hmu : |(μ d : ℝ)| = 1 := by
          rw [← Int.cast_abs, abs_moebius_eq_one_of_squarefree
            (Squarefree.squarefree_of_dvd (dvd_of_mem_divisors hd) hP)]
          norm_num
        by_cases hdz : d ≤ z
        · dsimp only [y]
          rw [ite_eq_left hdz, abs_mul, hmu, one_mul,
            abs_of_nonneg (by positivity), ite_eq_left hdz]
        · simp [y, hdz]
      _ = G / G := by rw [← sum_filter, ← sum_div]
      _ = 1 := div_self hG.ne'
  let w (d : ℕ) := (d : ℝ) * v d
  refine ⟨w, ?_, ?_, ?_⟩
  · dsimp only [w]
    rw [Nat.cast_one, one_mul, hcoef]
    calc
      _ = ∑ l ∈ P.divisors, if l ≤ z then (l.totient : ℝ)⁻¹ / G else 0 := by
        refine sum_congr rfl fun l hl ↦ ?_
        by_cases hlz : l ≤ z
        · have hmu : (μ l : ℝ) ^ 2 = 1 := by
            exact_mod_cast moebius_sq_eq_one_of_squarefree
              (Squarefree.squarefree_of_dvd (dvd_of_mem_divisors hl) hP)
          dsimp only [y]
          rw [ite_eq_left hlz, ite_eq_left hlz, ← mul_assoc, ← sq, hmu, one_mul]
        · simp [y, hlz]
      _ = G / G := by rw [← sum_filter, ← sum_div]
      _ = 1 := div_self hG.ne'
  · intro d hd
    have h := hvabs d ((hD d).1 hd).1
    have hv' : |v d| ≤ 1 :=
      h.trans ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ abs_nonneg _)).trans_eq hmass)
    dsimp only [w]
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) hv'
  · have hfull :
        (∑ d ∈ D, ∑ e ∈ D, w d * w e / (d.lcm e : ℝ)) =
          ∑ d ∈ P.divisors, ∑ e ∈ P.divisors, w d * w e / (d.lcm e : ℝ) := by
      rw [show D = P.divisors.filter (· ≤ z) from rfl]
      simp_rw [sum_filter]
      refine sum_congr rfl fun d hd ↦ ?_
      by_cases hdz : d ≤ z
      · rw [ite_eq_left hdz]
        refine sum_congr rfl fun e he ↦ ?_
        by_cases hez : e ≤ z
        · simp [hez]
        · simp [hez, w, hvzero he hez]
      · simp [hdz, w, hvzero hd hdz]
    rw [hfull, totient_diagonal hPpos v]
    simp_rw [sum_congr rfl (fun l hl ↦ congrArg (fun a : ℝ ↦ (l.totient : ℝ) * a ^ 2) (hv l hl))]
    calc
      _ = ∑ l ∈ P.divisors, if l ≤ z then (l.totient : ℝ)⁻¹ / G ^ 2 else 0 := by
        refine sum_congr rfl fun l hl ↦ ?_
        by_cases hlz : l ≤ z
        · have hmu : (μ l : ℝ) ^ 2 = 1 := by
            exact_mod_cast moebius_sq_eq_one_of_squarefree
              (Squarefree.squarefree_of_dvd (dvd_of_mem_divisors hl) hP)
          dsimp only [y]
          rw [ite_eq_left hlz, ite_eq_left hlz, mul_pow, hmu, one_mul]
          have h := (hphi hl).ne'
          field_simp
        · simp [y, hlz]
      _ = G / G ^ 2 := by rw [← sum_filter, ← sum_div]
      _ = G⁻¹ := by field_simp

end PetojevicTamura
