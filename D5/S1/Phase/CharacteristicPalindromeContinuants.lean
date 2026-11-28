/- GID: D5/S1/Phase/CharacteristicPalindromeContinuants
   generality: I
   mirror-B: D5/B/S1/Phase/CharacteristicPalindromeContinuants
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Derive the denominator growth and approximation bounds for the pinned continued fractions. -/

import D5.S1.Phase.CharacteristicPalindromeScoreCore
import OmegaBuild.Commands
import Mathlib.Algebra.ContinuedFractions.Computation.Approximations
import Mathlib.Algebra.ContinuedFractions.Computation.TerminatesIffRat
import Mathlib.NumberTheory.Real.Irrational

/-!
# Pinned continued-fraction estimates for the characteristic palindrome score

The natural and integer floor readouts recover the real continuants exactly.
The exact error formula and unimodular determinant supply the estimates used
in finite averaging and the rotation-cell mesh bound.
-/

compile_only_with_mathlib

namespace D5.S1.Phase.CharacteristicPalindromeScore

open D5.S1.Phase.CharacteristicPalindromeScoreCore
open GenContFract

noncomputable section

def convergentDenominator (α : ℝ) (k : ℕ) : ℕ :=
  Nat.floor ((GenContFract.of α).dens k)

def convergentNumerator (α : ℝ) (k : ℕ) : ℤ :=
  Int.floor ((GenContFract.of α).nums k)

/-- Stream index `k` records the positive coefficient `a_(k+1)`. -/
def BoundedPartialQuotients (α : ℝ) (B : ℕ) : Prop :=
  ∀ k : ℕ, ∃ a : ℕ, 1 ≤ a ∧ a ≤ B ∧
    (GenContFract.of α).s.get? k = some (⟨1, (a : ℝ)⟩ : Pair ℝ)

private theorem not_terminated {α : ℝ} (hα : Irrational α) (k : ℕ) :
    ¬(GenContFract.of α).TerminatedAt k := by
  intro ht
  obtain ⟨a, ha⟩ := (terminates_iff_rat α).mp ⟨k, ht⟩
  exact hα.ne_rat a ha

private theorem pair_exists {α : ℝ} (hα : Irrational α) (k : ℕ) :
    ∃ gp, (GenContFract.of α).s.get? k = some gp := by
  apply Option.ne_none_iff_exists'.mp
  exact fun h => not_terminated hα k (terminatedAt_iff_s_none.mpr h)

private theorem contsAux_integral {α : ℝ} (hα : Irrational α) (k : ℕ) :
    ∃ a b : ℤ, (GenContFract.of α).contsAux k = ⟨(a : ℝ), (b : ℝ)⟩ := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | _ | k
    · exact ⟨1, 0, by simp⟩
    · refine ⟨⌊α⌋, 1, ?_⟩
      change (GenContFract.of α).contsAux 1 = _
      simp only [first_contAux_eq_h_one, of_h_eq_floor, Int.cast_one]
    · obtain ⟨gp, hgp⟩ := pair_exists hα k
      obtain ⟨ha, z, hz⟩ := of_partNum_eq_one_and_exists_int_partDen_eq hgp
      obtain ⟨a₀, b₀, h₀⟩ := ih k (by omega)
      obtain ⟨a₁, b₁, h₁⟩ := ih (k + 1) (by omega)
      refine ⟨z * a₁ + a₀, z * b₁ + b₀, ?_⟩
      simp [contsAux_recurrence hgp h₀ h₁, ha, hz, Int.cast_add, Int.cast_mul]

private theorem convergent_casts {α : ℝ} (hα : Irrational α) (k : ℕ) :
    (convergentNumerator α k : ℝ) = (GenContFract.of α).nums k ∧
    (convergentDenominator α k : ℝ) = (GenContFract.of α).dens k := by
  obtain ⟨a, b, hab⟩ := contsAux_integral hα (k + 1)
  have hn : (GenContFract.of α).nums k = (a : ℝ) := by
    rw [num_eq_conts_a, nth_cont_eq_succ_nth_contAux, hab]
  have hd : (GenContFract.of α).dens k = (b : ℝ) := by
    rw [den_eq_conts_b, nth_cont_eq_succ_nth_contAux, hab]
  exact ⟨by simp [convergentNumerator, hn],
    by rw [convergentDenominator, natCast_floor_eq_intCast_floor zero_le_of_den, hd,
      Int.floor_intCast]⟩

private theorem den_aux_recurrence {α : ℝ} {k : ℕ} {gp : Pair ℝ}
    (hgp : (GenContFract.of α).s.get? k = some gp) :
    (GenContFract.of α).dens (k + 1) =
      gp.b * (GenContFract.of α).dens k + ((GenContFract.of α).contsAux k).b := by
  change ((GenContFract.of α).contsAux (k + 2)).b =
    gp.b * ((GenContFract.of α).contsAux (k + 1)).b + ((GenContFract.of α).contsAux k).b
  simp only [contsAux_recurrence hgp rfl rfl,
    (of_partNum_eq_one_and_exists_int_partDen_eq hgp).1, one_mul]

/-- A bound on the computed partial quotients gives an exponential denominator bound. -/
theorem pinned_denominator_le_pow {α : ℝ} {B : ℕ} (hα : Irrational α)
    (hB : BoundedPartialQuotients α B) (k : ℕ) :
    convergentDenominator α k ≤ (B + 1) ^ k := by
  let g := GenContFract.of α
  have step (j : ℕ) : g.dens (j + 1) ≤ ((B : ℝ) + 1) * g.dens j := by
    obtain ⟨a, _, haB, ha⟩ := hB j
    have hcoef : (a : ℝ) ≤ B := by exact_mod_cast haB
    have hprev : (g.contsAux j).b ≤ g.dens j := by
      cases j with
      | zero => simp [g]
      | succ j =>
        rw [← nth_cont_eq_succ_nth_contAux, ← den_eq_conts_b]
        exact of_den_mono
    calc
      g.dens (j + 1) = (a : ℝ) * g.dens j + (g.contsAux j).b := den_aux_recurrence ha
      _ ≤ (B : ℝ) * g.dens j + g.dens j :=
        add_le_add (mul_le_mul_of_nonneg_right hcoef zero_le_of_den) hprev
      _ = ((B : ℝ) + 1) * g.dens j := by ring
  have hpow : g.dens k ≤ ((B : ℝ) + 1) ^ k := by
    induction k with
    | zero => simp [g]
    | succ j ih =>
      calc
        g.dens (j + 1) ≤ ((B : ℝ) + 1) * g.dens j := step j
        _ ≤ ((B : ℝ) + 1) * ((B : ℝ) + 1) ^ j :=
          mul_le_mul_of_nonneg_left ih (by positivity)
        _ = ((B : ℝ) + 1) ^ (j + 1) := by rw [pow_succ, mul_comm]
  rw [← (convergent_casts hα k).2] at hpow
  exact_mod_cast hpow

/-- All six estimates used by the finite score, for the computed readouts. -/
theorem pinned_convergent_bounds {α : ℝ} (hα : Irrational α) :
    ConvergentBounds α (convergentNumerator α) (convergentDenominator α) := by
  let g := GenContFract.of α
  have castDen (k : ℕ) : (convergentDenominator α k : ℝ) = g.dens k :=
    (convergent_casts hα k).2
  have denMono : Monotone g.dens := monotone_nat_of_le_succ fun _ => of_den_mono
  have denPos (k : ℕ) : 0 < g.dens k := by
    have hle := denMono (Nat.zero_le k)
    rw [zeroth_den_eq_one] at hle
    exact zero_lt_one.trans_le hle
  have errors (k : ℕ) :
      1 / (g.dens k + g.dens (k + 1)) ≤
          error α (convergentNumerator α) (convergentDenominator α) k ∧
        error α (convergentNumerator α) (convergentDenominator α) k ≤
          1 / g.dens (k + 1) := by
    obtain ⟨gp, hgp⟩ := pair_exists hα k
    obtain ⟨tail, htail, hb⟩ := IntFractPair.exists_succ_get?_stream_of_gcf_of_get?_eq_some hgp
    obtain ⟨f, hf, hf0, hnext⟩ := IntFractPair.succ_nth_stream_eq_some_iff.mp htail
    have hround : (⌊f.fr⁻¹⌋ : ℝ) = gp.b := by
      rw [← hb, ← hnext]
      rfl
    let D : ℝ := f.fr⁻¹ * g.dens k + (g.contsAux k).b
    have hDlow : g.dens (k + 1) ≤ D := by
      rw [den_aux_recurrence hgp]
      have hfloor := Int.floor_le f.fr⁻¹
      rw [hround] at hfloor
      exact add_le_add (mul_le_mul_of_nonneg_right hfloor (denPos k).le) le_rfl
    have hDpos : 0 < D := (denPos (k + 1)).trans_le hDlow
    have hDhigh : D ≤ g.dens k + g.dens (k + 1) := by
      rw [den_aux_recurrence hgp]
      have hfloor : f.fr⁻¹ ≤ gp.b + 1 := by
        rw [← hround]
        exact (Int.lt_floor_add_one _).le
      have hmul := mul_le_mul_of_nonneg_right hfloor (denPos k).le
      dsimp only [D]
      nlinarith
    have hsigned := sub_convs_eq hf
    simp only [hf0, ite_false] at hsigned
    change α - g.convs k = (-1) ^ k / (g.dens k * D) at hsigned
    have hscale : g.dens k * α - g.nums k = (-1 : ℝ) ^ k / D := by
      have hg := denPos k
      rw [conv_eq_num_div_den] at hsigned
      calc
        g.dens k * α - g.nums k = g.dens k * (α - g.nums k / g.dens k) := by
          field_simp [hg.ne'] <;> ring
        _ = (-1 : ℝ) ^ k / D := by
          rw [hsigned]
          field_simp [hg.ne', hDpos.ne'] <;> ring
    have herr : error α (convergentNumerator α) (convergentDenominator α) k = 1 / D := by
      rw [error, castDen, (convergent_casts hα k).1, hscale, abs_div,
        abs_neg_one_pow, abs_of_pos hDpos]
    rw [herr]
    exact ⟨one_div_le_one_div_of_le hDpos hDhigh,
      one_div_le_one_div_of_le (denPos (k + 1)) hDlow⟩
  refine ⟨by simp [convergentDenominator], ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    have he := denMono hab
    rw [← castDen, ← castDen] at he
    exact_mod_cast he
  · intro k
    obtain ⟨gp, hgp⟩ := pair_exists hα (k + 1)
    have hgp1 := of_one_le_get?_partDen (partDen_eq_s_b hgp)
    have hmono := denMono (Nat.le_succ k)
    have hdouble : 2 * g.dens k ≤ g.dens (k + 2) := by
      calc
        2 * g.dens k ≤ gp.b * g.dens (k + 1) + g.dens k := by
          have hm := mul_le_mul_of_nonneg_right hgp1 (denPos (k + 1)).le
          simp only [one_mul] at hm
          linarith
        _ = g.dens (k + 2) := (den_aux_recurrence hgp).symm
    rw [← castDen, ← castDen] at hdouble
    exact_mod_cast hdouble
  · have h6 : (13 : ℝ) ≤ g.dens 6 := by
      have hfib : Nat.fib (6 + 1) = 13 := by decide
      simpa only [hfib, Nat.cast_ofNat] using
        (succ_nth_fib_le_of_nth_den (v := α) (n := 6)
          (Or.inr (not_terminated hα (6 - 1))))
    rw [← castDen] at h6
    exact_mod_cast h6
  · intro k
    rw [castDen]
    exact (errors k).2
  · intro k
    rw [castDen, castDen]
    exact (errors k).1

/-- Bézout witnesses for the negative convergent numerator and its denominator. -/
theorem pinned_convergent_bezout {α : ℝ} (hα : Irrational α) (k : ℕ) :
    ∃ u v : ℤ, u * (-convergentNumerator α k) + v * (convergentDenominator α k : ℤ) = 1 := by
  let p := convergentNumerator α
  let q := fun n => (convergentDenominator α n : ℤ)
  have hdetR := SimpContFract.determinant (s := SimpContFract.of α) (not_terminated hα k)
  change (GenContFract.of α).nums k * (GenContFract.of α).dens (k + 1) -
    (GenContFract.of α).dens k * (GenContFract.of α).nums (k + 1) = (-1 : ℝ) ^ (k + 1) at hdetR
  rw [← (convergent_casts hα k).1, ← (convergent_casts hα k).2,
    ← (convergent_casts hα (k + 1)).1, ← (convergent_casts hα (k + 1)).2] at hdetR
  have hdet : p k * q (k + 1) - q k * p (k + 1) = (-1 : ℤ) ^ (k + 1) := by
    dsimp [p, q]
    exact_mod_cast hdetR
  rcases neg_one_pow_eq_or ℤ (k + 1) with he | he
  · refine ⟨-q (k + 1), -p (k + 1), ?_⟩
    change -q (k + 1) * (-p k) + -p (k + 1) * q k = 1
    rw [he] at hdet
    nlinarith only [hdet]
  · refine ⟨q (k + 1), p (k + 1), ?_⟩
    change q (k + 1) * (-p k) + p (k + 1) * q k = 1
    rw [he] at hdet
    nlinarith only [hdet]

end

end D5.S1.Phase.CharacteristicPalindromeScore
