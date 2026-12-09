/- GID: D5/S3/Analytic/Asymptotics/StrongDecayHalfHoldBand
   generality: G
   mirror-B: D5/B/S3/Analytic/Asymptotics/StrongDecayHalfHoldBand
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The strong-decay two-hold spectrum has an exact minimum phase radius. -/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Minimum phase radius for two strongly decayed returns

A secant bounds the second harmonic of every supported spectrum. A spectrum
supported at the phase center and its two edges attains the exact threshold.
-/

open scoped BigOperators

namespace StrongDecayHalfHoldBand

/-- The squared modulus of the finite spectral amplitude at phase multiplier k. -/
noncomputable def phaseReturn {ι : Type*} [Fintype ι] (w f : ι → ℝ) (k : ℝ) : ℝ :=
  (∑ i, w i * Real.cos (k * f i))^2 + (∑ i, w i * Real.sin (k * f i))^2

/-- For first amplitude modulus s, the two probabilities s² and s⁴ are possible
at phase radius h precisely when its cosine is at most the stated threshold.
Necessity allows any finite law. Sufficiency uses three slots. -/
theorem strong_decay_half_hold_band (s h : ℝ) (hs : 0 < s) (hfast : 3*s^2 ≤ 1)
    (hh : 0 ≤ h) (hhpi : h ≤ Real.pi) :
    let c := Real.cos h
    let edge := (s^2+2*s-1)/(2*(1-s))
    (∀ {ι : Type u} [Fintype ι] (w f : ι → ℝ), (∀ i, 0 ≤ w i) →
      (∑ i, w i = 1) → (∀ i, |f i| ≤ h) →
      phaseReturn w f 1 = s^2 → phaseReturn w f 2 = s^4 →
      c ≤ edge ∧ (c = edge →
        (∑ i, w i * Real.cos (f i)) = s ∧ (∑ i, w i * Real.sin (f i)) = 0 ∧
        (∑ i, w i * Real.cos (2*f i)) = -s^2 ∧ (∑ i, w i * Real.sin (2*f i)) = 0 ∧
        ∀ i, 0 < w i → Real.cos (f i) = 1 ∨ Real.cos (f i) = c)) ∧
    (c ≤ edge → ∃ w f : Fin 3 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
      (∀ i, |f i| ≤ h) ∧ phaseReturn w f 1 = s^2 ∧ phaseReturn w f 2 = s^4) := by
  let c := Real.cos h
  let edge := (s^2+2*s-1)/(2*(1-s))
  have hs1 : s < 1 := by nlinarith only [hfast, sq_nonneg (s-1)]
  have hden : 0 < 2*(1-s) := by linarith
  have hc1 : -1 ≤ c := Real.neg_one_le_cos _
  have hedge0 : -1 < edge := by
    apply (lt_div_iff₀ hden).2
    nlinarith only [sq_nonneg s]
  have hedges : edge ≤ s := by
    apply (div_le_iff₀ hden).2
    nlinarith only [hfast]
  constructor
  · intro ι _ w f hw hw1 hf hp1 hp2
    let x := ∑ i, w i * Real.cos (f i)
    let y := ∑ i, w i * Real.cos (2*f i)
    have hx : x ≤ s := by
      have hsq : x^2 ≤ s^2 := by
        simp only [phaseReturn, one_mul] at hp1
        dsimp only [x]
        linarith only [hp1, sq_nonneg (∑ i, w i * Real.sin (f i))]
      exact le_of_abs_le (abs_le_of_sq_le_sq hsq hs.le)
    have hy : -s^2 ≤ y := by
      have hsq : y^2 ≤ (s^2)^2 := by
        dsimp only [phaseReturn] at hp2
        dsimp only [y]
        nlinarith only [hp2, sq_nonneg (∑ i, w i * Real.sin (2*f i))]
      exact (abs_le_of_sq_le_sq' hsq (sq_nonneg s)).1
    have hlower (i : ι) : c ≤ Real.cos (f i) := by
      rw [← Real.cos_abs (f i)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hhpi (hf i)
    let chord (i : ι) := 2*(1+c)*Real.cos (f i) - (1+2*c)
    have hpoint (i : ι) : Real.cos (2*f i) ≤ chord i := by
      dsimp only [chord]
      rw [Real.cos_two_mul]
      nlinarith only [mul_nonneg (sub_nonneg.mpr (Real.cos_le_one (f i)))
        (sub_nonneg.mpr (hlower i))]
    have hsum : (∑ i, w i * chord i) = 2*(1+c)*x - (1+2*c) := by
      dsimp only [chord]
      simp_rw [mul_sub, Finset.sum_sub_distrib, mul_left_comm (w _), ← Finset.mul_sum]
      rw [← Finset.sum_mul, hw1, one_mul]
    have hsec : y ≤ 2*(1+c)*x - (1+2*c) :=
      (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpoint i) (hw i)).trans_eq hsum
    have hcx := mul_le_mul_of_nonneg_left hx (show 0 ≤ 2*(1+c) by linarith)
    refine ⟨(le_div_iff₀ hden).2 (by nlinarith only [hsec, hcx, hy]), ?_⟩
    intro heq
    change c = edge at heq
    have hcpos : 0 < 2*(1+c) := by rw [heq]; linarith only [hedge0]
    have hcal : c*(2*(1-s)) = s^2+2*s-1 := by
      rw [heq]
      exact div_mul_cancel₀ _ hden.ne'
    have hcharge : 2*(1+c)*s - (1+2*c) = -s^2 := by nlinarith only [hcal]
    have hx_eq : x = s := by
      apply le_antisymm hx
      apply le_of_mul_le_mul_of_pos_left _ hcpos
      linarith only [hy,hsec,hcharge]
    have hy_eq : y = -s^2 := by
      rw [hx_eq,hcharge] at hsec
      exact le_antisymm hsec hy
    have hsine1 : (∑ i, w i * Real.sin (f i)) = 0 := by
      simp only [phaseReturn, one_mul] at hp1
      change x^2 + (∑ i, w i * Real.sin (f i))^2 = s^2 at hp1
      rw [hx_eq] at hp1
      apply sq_eq_zero_iff.mp
      linarith only [hp1]
    have hsine2 : (∑ i, w i * Real.sin (2*f i)) = 0 := by
      change y^2 + (∑ i, w i * Real.sin (2*f i))^2 = s^4 at hp2
      rw [hy_eq] at hp2
      apply sq_eq_zero_iff.mp
      nlinarith only [hp2]
    refine ⟨hx_eq, hsine1, hy_eq, hsine2, ?_⟩
    intro i hwi
    have htotal : ∑ k, w k * (chord k - Real.cos (2*f k)) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      change (∑ k, w k * chord k) - y = 0
      rw [hsum, hx_eq, hcharge, hy_eq, sub_self]
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ => mul_nonneg (hw k) (sub_nonneg.mpr (hpoint k)))).mp
      htotal i (Finset.mem_univ _)
    have hpoint_eq := (mul_eq_zero.mp hi).resolve_left hwi.ne'
    dsimp only [chord] at hpoint_eq
    rw [Real.cos_two_mul] at hpoint_eq
    have hprod : (1-Real.cos (f i))*(Real.cos (f i)-c) = 0 := by
      nlinarith only [hpoint_eq]
    exact (mul_eq_zero.mp hprod).imp (fun h => by linarith) sub_eq_zero.mp
  · intro hfit
    change c ≤ edge at hfit
    let u := Real.arccos edge
    let p := (1-s)/(1-edge)
    have hu0 : 0 ≤ u := Real.arccos_nonneg _
    have huh : u ≤ h := by
      have hu := Real.arccos_le_arccos hfit
      rwa [Real.arccos_cos hh hhpi] at hu
    have hcos : Real.cos u = edge := Real.cos_arccos hedge0.le (hedges.trans hs1.le)
    have hpos : 0 < 1-edge := by linarith
    have hp0 : 0 ≤ p := div_nonneg (by linarith) hpos.le
    have hp1 : p ≤ 1 := (div_le_iff₀ hpos).2 (by linarith)
    have hcal : p*(1-edge) = 1-s := (div_mul_cancel₀ _ hpos.ne')
    have hedge : edge*(2*(1-s)) = s^2+2*s-1 := div_mul_cancel₀ _ hden.ne'
    let w : Fin 3 → ℝ := ![1-p, p/2, p/2]
    let f : Fin 3 → ℝ := ![0, u, -u]
    have hw : ∀ i, 0 ≤ w i := by
      intro i
      fin_cases i
      · exact sub_nonneg.mpr hp1
      · exact div_nonneg hp0 (by norm_num)
      · exact div_nonneg hp0 (by norm_num)
    have hw1 : ∑ i, w i = 1 := by
      simp [Fin.sum_univ_three,w]
      ring
    have hf : ∀ i, |f i| ≤ h := by
      intro i
      fin_cases i
      · simpa [f] using hh
      · simpa [f, abs_of_nonneg hu0] using huh
      · simpa [f, abs_of_nonneg hu0] using huh
    have hcos1 : ∑ i, w i * Real.cos (1*f i) = s := by
      simp [Fin.sum_univ_three,w,f,hcos]
      linarith only [hcal]
    have hsin1 : ∑ i, w i * Real.sin (1*f i) = 0 := by
      simp [Fin.sum_univ_three,w,f]
    have hcos2 : ∑ i, w i * Real.cos (2*f i) = -s^2 := by
      have hangle : Real.cos (2*u) = 2*edge^2-1 := by rw [Real.cos_two_mul,hcos]
      simp [Fin.sum_univ_three,w,f,mul_neg,hangle]
      calc
        _ = 1 - 2*(p*(1-edge))*(1+edge) := by ring
        _ = -s^2 := by rw [hcal]; nlinarith only [hedge]
    have hsin2 : ∑ i, w i * Real.sin (2*f i) = 0 := by
      simp [Fin.sum_univ_three,w,f,mul_neg]
    refine ⟨w, f, hw, hw1, hf, ?_, ?_⟩
    · rw [phaseReturn,hcos1,hsin1]
      ring
    · rw [phaseReturn,hcos2,hsin2]
      ring

end StrongDecayHalfHoldBand
