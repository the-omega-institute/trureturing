/- GID: D5/S3/Estimation/WinnersBiasDeterministicArm
   generality: G
   mirror-B: D5/B/S3/Estimation/WinnersBiasDeterministicArm
   mirror-E: none(waiver:analytic-proof)
   anchors: []
   utility: none
   digest: Strict winner's bias for centered two-point arms and exact replacement by finite marginals. -/

import OmegaBuild.Commands
import D5.S3.Analytic.Convexity.MeasurableFiniteMoments
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic

compile_only_with_mathlib

/-! # Strictness for centered two-point arms

The survival estimate uses the sum-of-squares identity in Appendix E of
Viakhirev, Borodin and Mkrtchian, arXiv:2610.31948v1. Its positive mixed term
gives strictness when the pivot has a nonempty tail. A pivot at the last arm
makes no contribution to the score but still contributes positive variance.

For general independent real arms, coordinatewise applications of exact finite
moment cubature preserve the expected maximum and the two marginal moments.
The cubature input is Bayer and Teichmann, The proof of Tchakaloff's theorem,
Corollary 2, as formalized in `MeasurableFiniteMoments`.
-/

namespace D5.Probability.Extremal.WinnersBiasDeterministicArm

open scoped BigOperators

noncomputable section

private def G (t : ℕ) : ℝ := t / (2 * ((t : ℝ) + 1))

private def survival : {n : ℕ} → (Fin n → ℝ) → ℝ
  | 0, _ => 1
  | _ + 1, p => (1 - p 0) * survival (fun i => p i.succ)

private def energy : {n : ℕ} → (Fin n → ℝ) → ℝ
  | 0, _ => 0
  | _ + 1, p => p 0 * (1 - p 0) + (1 - p 0)^2 * energy (fun i => p i.succ)

private def positiveScore : {n : ℕ} → (Fin n → ℝ) → (Fin n → ℝ) → ℝ
  | 0, _, _ => 0
  | _ + 1, p, u => p 0 * u 0 +
      (1 - p 0) * positiveScore (fun i => p i.succ) (fun i => u i.succ)

private def armVariance (p u : ℝ) : ℝ := p * u^2 / (1 - p)

private def varianceSum {n : ℕ} (p u : Fin n → ℝ) : ℝ :=
  ∑ i, armVariance (p i) (u i)

private def branchScore : {n : ℕ} → (p u : Fin n → ℝ) → Fin n → ℝ
  | 0, _, _, k => k.elim0
  | _ + 1, p, u, k => Fin.cases
      (p 0 * u 0 * (1 - survival (fun i => p i.succ)) +
        (1 - p 0) * positiveScore (fun i => p i.succ) (fun i => u i.succ))
      (fun j => p 0 * u 0 + (1 - p 0) *
        branchScore (fun i => p i.succ) (fun i => u i.succ) j) k

private theorem survival_pos_le_one {n : ℕ} (p : Fin n → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, p i < 1) :
    0 < survival p ∧ survival p ≤ 1 := by
  induction n with
  | zero => simp [survival]
  | succ n ih =>
    have ⟨hpos, hle⟩ := ih (fun i => p i.succ) (fun i => hp i.succ) (fun i => hq i.succ)
    rw [survival]
    constructor
    · exact mul_pos (sub_pos.mpr (hq 0)) hpos
    · exact (mul_le_of_le_one_right (sub_nonneg.mpr (hq 0).le) hle).trans
        (by linarith [hp 0])

private theorem survival_lt_one {n : ℕ} (p : Fin (n + 1) → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, p i < 1) :
    survival p < 1 := by
  rw [survival]
  exact (mul_le_of_le_one_right (sub_nonneg.mpr (hq 0).le)
    (survival_pos_le_one _ (fun i => hp i.succ) (fun i => hq i.succ)).2).trans_lt
      (by linarith [hp 0])

private theorem energy_nonneg {n : ℕ} (p : Fin n → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, p i < 1) : 0 ≤ energy p := by
  induction n with
  | zero => simp [energy]
  | succ n ih =>
    rw [energy]
    exact add_nonneg (mul_nonneg (hp 0).le (sub_nonneg.mpr (hq 0).le))
      (mul_nonneg (sq_nonneg _) (ih _ (fun i => hp i.succ) (fun i => hq i.succ)))

private def tailEnvelope (t P : ℝ) : ℝ :=
  (1 - P^2 - (1 - P)^2 / t) / 2

private theorem energy_le_tailEnvelope {n : ℕ} (p : Fin (n + 1) → ℝ) :
    energy p ≤ tailEnvelope (n + 1) (survival p) := by
  induction n with
  | zero =>
    norm_num [energy, survival, tailEnvelope]
    ring_nf
    exact le_rfl
  | succ n ih =>
    let t : ℝ := (n : ℝ) + 1
    have ht : 0 < t := by dsimp [t]; positivity
    let P := survival (fun i : Fin (n + 1) => p i.succ)
    let x := p 0
    let q := 1 - x
    have htail := ih (fun i => p i.succ)
    change energy (fun i : Fin (n + 1) => p i.succ) ≤ tailEnvelope t P at htail
    rw [energy, survival]
    change x * q + q^2 * energy (fun i : Fin (n + 1) => p i.succ) ≤
      tailEnvelope ((↑(n + 1) : ℝ) + 1) (q * P)
    rw [Nat.cast_add, Nat.cast_one]
    change _ ≤ tailEnvelope (t + 1) (q * P)
    refine (add_le_add_right (mul_le_mul_of_nonneg_left htail (sq_nonneg q)) (x * q)).trans ?_
    have ht' : 0 < t + 1 := by positivity
    have hd : 0 < 2 * t * (t + 1) := by positivity
    apply (mul_le_mul_iff_right₀ hd).mp
    have hid :
        2 * t * (t + 1) * (tailEnvelope (t + 1) (q * P) -
          (x * q + q^2 * tailEnvelope t P)) = (t * x - q * (1 - P))^2 := by
      dsimp only [tailEnvelope, q]
      field_simp [ht.ne', ht'.ne']
      ring
    rw [mul_sub] at hid
    linarith [sq_nonneg (t * x - q * (1 - P))]

private theorem pivot_energy_lt {n : ℕ} (x : ℝ) (p : Fin (n + 1) → ℝ)
    (hx : 0 < x) (hx' : x < 1)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, p i < 1) :
    x * (1 - x) * (1 - survival p)^2 + (1 - x)^2 * energy p < G (n + 1) := by
  let t : ℝ := (n : ℝ) + 1
  let P := survival p
  let q := 1 - x
  have ht : 0 < t := by dsimp [t]; positivity
  have ht' : 0 < t + 1 := by positivity
  have hP : 0 < P := (survival_pos_le_one p hp hq).1
  have hP' : 0 < 1 - P := sub_pos.mpr (survival_lt_one p hp hq)
  have hq' : 0 < q := sub_pos.mpr hx'
  have hd : 0 < 2 * t * (t + 1) := by positivity
  have he := energy_le_tailEnvelope p
  change energy p ≤ tailEnvelope t P at he
  change x * q * (1 - P)^2 + q^2 * energy p < _
  refine (add_le_add_right (mul_le_mul_of_nonneg_left he (sq_nonneg q)) _).trans_lt ?_
  -- Appendix E of arXiv:2610.31948v1.
  have hid :
      2 * t * (t + 1) * (t / (2 * (t + 1)) -
        (x * q * (1 - P)^2 + q^2 * tailEnvelope t P)) =
      (t - (t + 1) * q * (1 - P))^2 + 2 * t * (t + 1) * x * P * q * (1 - P) := by
    dsimp only [tailEnvelope, q]
    field_simp [ht.ne', ht'.ne']
    ring
  change _ < (↑(n + 1) : ℝ) / (2 * ((↑(n + 1) : ℝ) + 1))
  rw [Nat.cast_add, Nat.cast_one]
  change _ < t / (2 * (t + 1))
  apply (mul_lt_mul_iff_right₀ hd).mp
  rw [mul_sub] at hid
  linarith [sq_nonneg (t - (t + 1) * q * (1 - P)),
    show 0 < 2 * t * (t + 1) * x * P * q * (1 - P) by positivity]

private theorem prepend_energy_le (n : ℕ) (x : ℝ) :
    x * (1 - x) + (1 - x)^2 * G n ≤ G (n + 1) := by
  unfold G
  rw [Nat.cast_add, Nat.cast_one]
  let t : ℝ := (n : ℝ) + 1
  change x * (1 - x) + (1 - x)^2 * ((n : ℝ) / (2 * t)) ≤ t / (2 * (t + 1))
  have ht : 0 < t := by dsimp [t]; positivity
  have ht' : 0 < t + 1 := by positivity
  have hd : 0 < 2 * t * (t + 1) := by positivity
  apply (mul_le_mul_iff_right₀ hd).mp
  have hid : 2 * t * (t + 1) *
      (t / (2 * (t + 1)) - (x * (1 - x) + (1 - x)^2 * ((n : ℝ) / (2 * t)))) =
      ((t + 1) * (1 - x) - t)^2 := by
    field_simp [ht.ne', ht'.ne']
    dsimp [t]
    ring
  rw [mul_sub] at hid
  linarith [sq_nonneg ((t + 1) * (1 - x) - t)]

private theorem armVariance_pos {p u : ℝ} (hp : 0 < p) (hq : p < 1) (hu : 0 < u) :
    0 < armVariance p u :=
  div_pos (mul_pos hp (sq_pos_of_pos hu)) (sub_pos.mpr hq)

private theorem varianceSum_nonneg {n : ℕ} (p u : Fin n → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, p i < 1) (hu : ∀ i, 0 < u i) :
    0 ≤ varianceSum p u :=
  Finset.sum_nonneg fun i _ => (armVariance_pos (hp i) (hq i) (hu i)).le

private theorem varianceSum_pos {n : ℕ} (p u : Fin (n + 1) → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, p i < 1) (hu : ∀ i, 0 < u i) :
    0 < varianceSum p u := by
  rw [varianceSum, Fin.sum_univ_succ]
  exact add_pos_of_pos_of_nonneg (armVariance_pos (hp 0) (hq 0) (hu 0))
    (varianceSum_nonneg _ _ (fun i => hp i.succ) (fun i => hq i.succ) (fun i => hu i.succ))

private theorem sqrt_armVariance_mul {p u : ℝ} (hp : 0 < p) (hq : p < 1) (hu : 0 ≤ u) :
    Real.sqrt (armVariance p u) * Real.sqrt (p * (1 - p)) = p * u := by
  have hV : 0 ≤ armVariance p u :=
    div_nonneg (mul_nonneg hp.le (sq_nonneg u)) (sub_pos.mpr hq).le
  rw [← Real.sqrt_mul hV]
  have hid : armVariance p u * (p * (1 - p)) = (p * u)^2 := by
    unfold armVariance
    field_simp [(sub_pos.mpr hq).ne']
  rw [hid, Real.sqrt_sq (mul_nonneg hp.le hu)]

private theorem sqrt_step {a b c d q r : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    r * (Real.sqrt a * Real.sqrt c) + q * (Real.sqrt b * Real.sqrt d) ≤
      Real.sqrt ((a + b) * (r^2 * c + q^2 * d)) := by
  apply Real.le_sqrt_of_sq_le
  have ha' := Real.sq_sqrt ha
  have hb' := Real.sq_sqrt hb
  have hc' := Real.sq_sqrt hc
  have hd' := Real.sq_sqrt hd
  conv_rhs => rw [← ha', ← hb', ← hc', ← hd']
  nlinarith only [sq_nonneg (q * Real.sqrt a * Real.sqrt d - r * Real.sqrt b * Real.sqrt c)]

private theorem positiveScore_le {n : ℕ} (p u : Fin n → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, p i < 1) (hu : ∀ i, 0 ≤ u i) :
    positiveScore p u ≤ Real.sqrt (varianceSum p u * energy p) := by
  induction n with
  | zero => simp [positiveScore, varianceSum, energy]
  | succ n ih =>
    let p' := fun i : Fin n => p i.succ
    let u' := fun i : Fin n => u i.succ
    have hp' : ∀ i, 0 < p' i := fun i => hp i.succ
    have hq' : ∀ i, p' i < 1 := fun i => hq i.succ
    have hu' : ∀ i, 0 ≤ u' i := fun i => hu i.succ
    have he := energy_nonneg p' hp' hq'
    have hv : 0 ≤ varianceSum p' u' := Finset.sum_nonneg fun i _ =>
      div_nonneg (mul_nonneg (hp' i).le (sq_nonneg (u' i))) (sub_pos.mpr (hq' i)).le
    rw [positiveScore, varianceSum, Fin.sum_univ_succ, energy]
    change p 0 * u 0 + (1 - p 0) * positiveScore p' u' ≤
      Real.sqrt ((armVariance (p 0) (u 0) + varianceSum p' u') *
        (p 0 * (1 - p 0) + (1 - p 0)^2 * energy p'))
    rw [← sqrt_armVariance_mul (hp 0) (hq 0) (hu 0)]
    refine (add_le_add_right (mul_le_mul_of_nonneg_left (ih p' u' hp' hq' hu')
      (sub_nonneg.mpr (hq 0).le)) _).trans ?_
    rw [Real.sqrt_mul hv]
    have hhead : 0 ≤ armVariance (p 0) (u 0) :=
      div_nonneg (mul_nonneg (hp 0).le (sq_nonneg (u 0))) (sub_pos.mpr (hq 0)).le
    simpa only [one_mul, one_pow, add_comm] using
      (sqrt_step (r := 1) (q := 1 - p 0) hhead hv
        (mul_nonneg (hp 0).le (sub_nonneg.mpr (hq 0).le)) he)

private theorem branchScore_single (p u : Fin 1 → ℝ) (k : Fin 1) :
    branchScore p u k = 0 := by
  fin_cases k
  simp [branchScore, survival, positiveScore]

private theorem branchScore_lt {n : ℕ} (p u : Fin (n + 2) → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, p i < 1) (hu : ∀ i, 0 < u i)
    (k : Fin (n + 2)) :
    branchScore p u k < Real.sqrt (varianceSum p u * G (n + 1)) := by
  induction n with
  | zero =>
    let p' : Fin 1 → ℝ := fun i => p i.succ
    let u' : Fin 1 → ℝ := fun i => u i.succ
    have hv := varianceSum_pos p' u' (fun i => hp i.succ) (fun i => hq i.succ)
      (fun i => hu i.succ)
    have hhead := armVariance_pos (hp 0) (hq 0) (hu 0)
    have hG : G 1 = 1 / 4 := by norm_num [G]
    have hV : varianceSum p u = armVariance (p 0) (u 0) + varianceSum p' u' := by
      simp only [varianceSum, Fin.sum_univ_succ (n := 1), p', u']
    refine Fin.cases ?_ (fun j => ?_) k
    · have he := pivot_energy_lt (p 0) p' (hp 0) (hq 0)
        (fun i => hp i.succ) (fun i => hq i.succ)
      have he' := energy_nonneg p' (fun i => hp i.succ) (fun i => hq i.succ)
      have hs := positiveScore_le p' u' (fun i => hp i.succ) (fun i => hq i.succ)
        (fun i => (hu i.succ).le)
      change p 0 * u 0 * (1 - survival p') + (1 - p 0) * positiveScore p' u' < _
      rw [← sqrt_armVariance_mul (hp 0) (hq 0) (hu 0).le, mul_comm _ (1 - survival p')]
      refine (add_le_add_right (mul_le_mul_of_nonneg_left hs
        (sub_pos.mpr (hq 0)).le) _).trans_lt ?_
      rw [Real.sqrt_mul hv.le, hV]
      refine (sqrt_step hhead.le hv.le (mul_nonneg (hp 0).le (sub_pos.mpr (hq 0)).le)
        he').trans_lt (Real.sqrt_lt_sqrt ?_ ?_)
      · exact mul_nonneg (add_nonneg hhead.le hv.le)
          (add_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (hp 0).le (sub_pos.mpr (hq 0)).le))
            (mul_nonneg (sq_nonneg _) he'))
      · exact mul_lt_mul_of_pos_left (by simpa only [mul_comm] using he) (by positivity)
    · change p 0 * u 0 + (1 - p 0) * branchScore p' u' j < _
      rw [branchScore_single, mul_zero, add_zero, hV, hG]
      have hs : p 0 * u 0 ≤ Real.sqrt (armVariance (p 0) (u 0) * (1 / 4)) := by
        rw [← sqrt_armVariance_mul (hp 0) (hq 0) (hu 0).le, Real.sqrt_mul hhead.le]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
          (by nlinarith only [sq_nonneg (p 0 - 1 / 2)])) (Real.sqrt_nonneg _)
      exact hs.trans_lt (Real.sqrt_lt_sqrt (by positivity) (by linarith))
  | succ n ih =>
    let p' : Fin (n + 2) → ℝ := fun i => p i.succ
    let u' : Fin (n + 2) → ℝ := fun i => u i.succ
    have hp' : ∀ i, 0 < p' i := fun i => hp i.succ
    have hq' : ∀ i, p' i < 1 := fun i => hq i.succ
    have hu' : ∀ i, 0 < u' i := fun i => hu i.succ
    have hv := varianceSum_pos p' u' hp' hq' hu'
    have hhead := armVariance_pos (hp 0) (hq 0) (hu 0)
    have hq0 := sub_pos.mpr (hq 0)
    have hc := mul_pos (hp 0) hq0
    have hV : varianceSum p u = armVariance (p 0) (u 0) + varianceSum p' u' := by
      simp only [varianceSum, Fin.sum_univ_succ (n := n + 2), p', u']
    refine Fin.cases ?_ (fun j => ?_) k
    · have he := pivot_energy_lt (p 0) p' (hp 0) (hq 0) hp' hq'
      have he' := energy_nonneg p' hp' hq'
      have hs := positiveScore_le p' u' hp' hq' (fun i => (hu' i).le)
      change p 0 * u 0 * (1 - survival p') + (1 - p 0) * positiveScore p' u' < _
      rw [← sqrt_armVariance_mul (hp 0) (hq 0) (hu 0).le, mul_comm _ (1 - survival p')]
      refine (add_le_add_right (mul_le_mul_of_nonneg_left hs hq0.le) _).trans_lt ?_
      rw [Real.sqrt_mul hv.le, hV]
      refine (sqrt_step hhead.le hv.le hc.le he').trans_lt (Real.sqrt_lt_sqrt ?_ ?_)
      · positivity
      · exact mul_lt_mul_of_pos_left (by simpa only [mul_comm] using he) (by positivity)
    · change p 0 * u 0 + (1 - p 0) * branchScore p' u' j < _
      have hs := ih p' u' hp' hq' hu' j
      rw [← sqrt_armVariance_mul (hp 0) (hq 0) (hu 0).le]
      refine (add_lt_add_right (mul_lt_mul_of_pos_left hs hq0) _).trans_le ?_
      rw [Real.sqrt_mul hv.le, hV]
      have hG : 0 ≤ G (n + 1) := by unfold G; positivity
      have hstep := sqrt_step (r := 1) (q := 1 - p 0) hhead.le hv.le hc.le hG
      simp only [one_mul, one_pow] at hstep
      exact hstep.trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
        (prepend_energy_le (n + 1) (p 0)) (by positivity)))

private def mass {n : ℕ} (p : Fin n → ℝ) (b : Fin n → Bool) : ℝ :=
  ∏ i, if b i then p i else 1 - p i

private def payoff : {n : ℕ} → (Fin n → ℝ) → ℝ → (Fin n → Bool) → ℝ
  | 0, _, d, _ => d
  | _ + 1, u, d, b =>
    if b 0 then u 0 else payoff (fun i => u i.succ) d (fun i => b i.succ)

private theorem payoff_ge_fallback {n : ℕ} (u : Fin n → ℝ) {d : ℝ}
    (hd : ∀ i, d ≤ u i) (b : Fin n → Bool) : d ≤ payoff u d b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [payoff]
    split
    · exact hd 0
    · exact ih _ (fun i => hd i.succ) _

private theorem value_le_payoff {n : ℕ} (u v : Fin n → ℝ)
    (hs : Antitone u) (hd : ∀ i j, v i ≤ u j) {d : ℝ}
    (hv : ∀ i, v i ≤ d) (hu : ∀ i, d ≤ u i)
    (b : Fin n → Bool) (i : Fin n) : (if b i then u i else v i) ≤ payoff u d b := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [payoff]
    by_cases hb : b 0 = true
    · rw [ite_eq_left hb]
      split
      · exact hs (Fin.zero_le i)
      · exact hd i 0
    · rw [ite_eq_right hb]
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [ite_eq_right hb]
        exact (hv 0).trans (payoff_ge_fallback _ (fun j => hu j.succ) _)
      · exact ih _ _ (fun _ _ hij => hs (Fin.succ_le_succ_iff.mpr hij))
          (fun i j => hd i.succ j.succ) (fun j => hv j.succ) (fun j => hu j.succ) (fun j => b j.succ) j

private theorem sum_mass {n : ℕ} (p : Fin n → ℝ) :
    ∑ b : Fin n → Bool, mass p b = 1 := by
  classical
  unfold mass
  rw [← Fintype.prod_sum (fun i (b : Bool) => if b then p i else 1 - p i)]
  simp [Fintype.univ_bool]

private theorem expected_payoff {n : ℕ} (p u : Fin n → ℝ) (d : ℝ) :
    ∑ b : Fin n → Bool, mass p b * payoff u d b = positiveScore p u + survival p * d := by
  classical
  induction n with
  | zero =>
    simp [mass, payoff, positiveScore, survival]
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n + 1) => Bool)
    have he : ∀ (b : Bool) (f : Fin n → Bool), e (b, f) = Fin.cons b f := fun _ _ => rfl
    rw [← e.sum_comp (fun b => mass p b * payoff u d b), Fintype.sum_prod_type]
    simp [he, mass, Fin.prod_univ_succ, payoff, Fintype.univ_bool]
    let p' : Fin n → ℝ := fun i => p i.succ
    let u' : Fin n → ℝ := fun i => u i.succ
    change (∑ f : Fin n → Bool, (p 0 * mass p' f) * u 0) +
      (∑ f : Fin n → Bool, ((1 - p 0) * mass p' f) * payoff u' d f) = _
    calc
      _ = (p 0 * u 0) * (∑ f, mass p' f) +
          (1 - p 0) * (∑ f, mass p' f * payoff u' d f) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        congr 1
        · apply Finset.sum_congr rfl
          intro f _
          ring
        · apply Finset.sum_congr rfl
          intro f _
          ring
      _ = _ := by
        rw [sum_mass, mul_one, ih p' u', positiveScore, survival]
        change p 0 * u 0 + (1 - p 0) * (positiveScore p' u' + survival p' * d) =
          p 0 * u 0 + (1 - p 0) * positiveScore p' u' + ((1 - p 0) * survival p') * d
        ring

private def down (p u : ℝ) : ℝ := -(p * u / (1 - p))

private theorem expected_pivot_eq_branch {n : ℕ} (p u : Fin n → ℝ)
    (k : Fin n) (hq : ∀ i, p i < 1) :
    positiveScore p u + survival p * down (p k) (u k) = branchScore p u k := by
  induction n with
  | zero => exact k.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) k
    · simp only [branchScore, Fin.cases_zero, positiveScore, survival, down]
      field_simp [(sub_pos.mpr (hq 0)).ne']
      ring
    · simp only [branchScore, Fin.cases_succ, positiveScore, survival]
      rw [← ih (fun i => p i.succ) (fun i => u i.succ) j (fun i => hq i.succ)]
      ring

private def outcome {n : ℕ} (p u : Fin n → ℝ) (b : Fin n → Bool) (i : Fin n) : ℝ :=
  if b i then u i else down (p i) (u i)

private def productMeanMax {n : ℕ} [NeZero n] (p u : Fin n → ℝ) : ℝ :=
  ∑ b : Fin n → Bool, mass p b * Finset.univ.sup' Finset.univ_nonempty (outcome p u b)

private theorem productMeanMax_lt_of_antitone {n : ℕ} (p u : Fin (n + 2) → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, p i < 1) (hu : ∀ i, 0 < u i) (hs : Antitone u) :
    productMeanMax p u < Real.sqrt (varianceSum p u * G (n + 1)) := by
  classical
  let v := fun i => down (p i) (u i)
  have hv (i : Fin (n + 2)) : v i < 0 :=
    neg_neg_of_pos (div_pos (mul_pos (hp i) (hu i)) (sub_pos.mpr (hq i)))
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty v
  have hd (i : Fin (n + 2)) : v i ≤ v k := by
    rw [← hk]
    exact Finset.le_sup' v (Finset.mem_univ i)
  have hbound (b : Fin (n + 2) → Bool) :
      Finset.univ.sup' Finset.univ_nonempty (outcome p u b) ≤ payoff u (v k) b := by
    refine Finset.sup'_le _ _ fun i _ => ?_
    exact value_le_payoff u v hs (fun i j => (hv i).le.trans (hu j).le) hd
      (fun i => (hv k).le.trans (hu i).le) b i
  have hmass (b : Fin (n + 2) → Bool) : 0 ≤ mass p b := by
    refine Finset.prod_nonneg fun i _ => ?_
    split
    · exact (hp i).le
    · exact (sub_pos.mpr (hq i)).le
  unfold productMeanMax
  refine (Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hbound b) (hmass b)).trans_lt ?_
  rw [expected_payoff, expected_pivot_eq_branch p u k hq]
  exact branchScore_lt p u hp hq hu k

private theorem productMeanMax_comp {n : ℕ} [NeZero n] (p u : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    productMeanMax (p ∘ σ) (u ∘ σ) = productMeanMax p u := by
  classical
  let e := Equiv.arrowCongr σ.symm (Equiv.refl Bool)
  unfold productMeanMax
  rw [← e.sum_comp (fun b => mass (p ∘ σ) b *
    Finset.univ.sup' Finset.univ_nonempty (outcome (p ∘ σ) (u ∘ σ) b))]
  refine Finset.sum_congr rfl fun b _ => congrArg₂ (· * ·) ?_ ?_
  · unfold mass
    exact Equiv.prod_comp σ (fun i => if b i then p i else 1 - p i)
  · change Finset.univ.sup' Finset.univ_nonempty (outcome p u b ∘ σ) =
      Finset.univ.sup' Finset.univ_nonempty (outcome p u b)
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun i _ => Finset.le_sup' _ (Finset.mem_univ (σ i))
    · refine Finset.sup'_le _ _ fun i _ => ?_
      change outcome p u b i ≤ Finset.univ.sup' Finset.univ_nonempty (outcome p u b ∘ σ)
      calc
        outcome p u b i = (outcome p u b ∘ σ) (σ.symm i) := by
          rw [Function.comp_apply, σ.apply_symm_apply]
        _ ≤ _ := Finset.le_sup' _ (Finset.mem_univ (σ.symm i))

/-- For at least two independent nondegenerate centered two-point arms, the expectation
on the finite product space is strictly below the sharp bound. The up value of arm
`i` is `u i`, its up probability is `p i`, and centeredness determines its down value. -/
theorem two_point_product_mean_max_lt {n : ℕ} (p u : Fin (n + 2) → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, p i < 1) (hu : ∀ i, 0 < u i) :
    (∑ b : Fin (n + 2) → Bool,
      (∏ i, if b i then p i else 1 - p i) *
        Finset.univ.sup' Finset.univ_nonempty
          (fun i => if b i then u i else -(p i * u i / (1 - p i)))) <
      Real.sqrt (((n : ℝ) + 1) / (2 * ((n : ℝ) + 2))) *
        Real.sqrt (∑ i, p i * (u i)^2 / (1 - p i)) := by
  let σ := Tuple.sort (fun i => -u i)
  have hs : Antitone (u ∘ σ) := fun _ _ hij =>
    neg_le_neg_iff.mp (Tuple.monotone_sort (fun i => -u i) hij)
  have hb := productMeanMax_lt_of_antitone (p ∘ σ) (u ∘ σ)
    (fun i => hp (σ i)) (fun i => hq (σ i)) (fun i => hu (σ i)) hs
  rw [productMeanMax_comp] at hb
  have hv : varianceSum (p ∘ σ) (u ∘ σ) = varianceSum p u := by
    exact Equiv.sum_comp σ (fun i => armVariance (p i) (u i))
  rw [hv, Real.sqrt_mul (varianceSum_nonneg p u hp hq hu), mul_comm,
    G, Nat.cast_add, Nat.cast_one] at hb
  change productMeanMax p u < _ * Real.sqrt (varianceSum p u)
  convert hb using 3
  ring

/-- A finite centered law with positive second moment has a positive mixture of centered
two-point laws and a possible zero atom. The same weights reconstruct every test function. -/
theorem finite_centered_two_point_mixture {ι : Type*} [Fintype ι] (w z : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hz : ∑ i, w i * z i = 0)
    (hV : 0 < ∑ i, w i * (z i)^2) :
    ∃ (r : ℝ) (s : Finset ι) (t : Finset ι) (a : ι → ι → ℝ),
      0 ≤ r ∧ (∀ i ∈ s, z i < 0) ∧ (∀ j ∈ t, 0 < z j) ∧
      (∀ i ∈ s, ∀ j ∈ t, 0 ≤ a i j) ∧
      0 < (∑ i ∈ s, ∑ j ∈ t, a i j) ∧ r + (∑ i ∈ s, ∑ j ∈ t, a i j) = 1 ∧
      ∀ f : ℝ → ℝ, (∑ i, w i * f (z i)) =
        r * f 0 + ∑ i ∈ s, ∑ j ∈ t,
          a i j * ((z j * f (z i) - z i * f (z j)) / (z j - z i)) := by
  classical
  let s := Finset.univ.filter fun i => z i < 0
  let t := Finset.univ.filter fun i => 0 < z i
  let e := Finset.univ.filter fun i => z i = 0
  let b := ∑ j ∈ t, w j * z j
  let r := ∑ i ∈ e, w i
  have hs (i) (hi : i ∈ s) : z i < 0 := (Finset.mem_filter.mp hi).2
  have ht (j) (hj : j ∈ t) : 0 < z j := (Finset.mem_filter.mp hj).2
  have he (i) (hi : i ∈ e) : z i = 0 := (Finset.mem_filter.mp hi).2
  have hsplit (g : ι → ℝ) :
      (∑ i, g i) = (∑ i ∈ s, g i) + (∑ i ∈ e, g i) + ∑ i ∈ t, g i := by
    simp only [s, e, t, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rcases lt_trichotomy (z i) 0 with hi | hi | hi
    · simp [hi, hi.ne, not_lt.mpr hi.le]
    · simp [hi]
    · simp [hi, hi.ne', not_lt.mpr hi.le]
  have hs_moment : (∑ i ∈ s, w i * z i) = -b := by
    have h0 : (∑ i ∈ e, w i * z i) = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [he i hi, mul_zero]
    rw [hsplit (fun i => w i * z i), h0, add_zero] at hz
    change (∑ i ∈ s, w i * z i) + b = 0 at hz
    linarith
  have hsp (i) (hi : i ∈ s) : 0 ≤ -(w i * z i) :=
    neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hw i) (hs i hi).le)
  have htp (j) (hj : j ∈ t) : 0 ≤ w j * z j := mul_nonneg (hw j) (ht j hj).le
  have hsm : (∑ i ∈ s, -(w i * z i)) = b := by rw [Finset.sum_neg_distrib, hs_moment, neg_neg]
  have hb : 0 < b := by
    have hwitness : ∃ i, 0 < w i * (z i)^2 := by
      by_contra! h
      exact hV.not_ge (Finset.sum_nonpos fun i _ => h i)
    obtain ⟨i, hi⟩ := hwitness
    have hwi : 0 < w i := by
      by_contra! h
      exact hi.not_ge (mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg _))
    have hzi : z i ≠ 0 := by
      intro h
      simp [h] at hi
    rcases hzi.lt_or_gt with h | h
    · rw [← hsm]
      exact (neg_pos.mpr (mul_neg_of_pos_of_neg hwi h)).trans_le
        (Finset.single_le_sum hsp (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
    · exact (mul_pos hwi h).trans_le
        (Finset.single_le_sum htp (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
  let a := fun i j => (z j - z i) * w i * w j / b
  have ha (i) (hi : i ∈ s) (j) (hj : j ∈ t) : 0 ≤ a i j :=
    div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr ((hs i hi).le.trans (ht j hj).le))
      (hw i)) (hw j)) hb.le
  have hrep (f : ℝ → ℝ) : (∑ i, w i * f (z i)) =
      r * f 0 + ∑ i ∈ s, ∑ j ∈ t, a i j * ((z j * f (z i) - z i * f (z j)) / (z j - z i)) := by
    have hzero : (∑ i ∈ e, w i * f (z i)) = r * f 0 := by
      unfold r
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i hi => by rw [he i hi]
    have hcell (i) (hi : i ∈ s) (j) (hj : j ∈ t) :
        a i j * ((z j * f (z i) - z i * f (z j)) / (z j - z i)) =
        (w i * f (z i) / b) * (w j * z j) + (-(w i * z i) / b) * (w j * f (z j)) := by
      have hgap := sub_pos.mpr ((hs i hi).trans (ht j hj))
      dsimp [a]
      field_simp [hb.ne', hgap.ne']
      ring
    have hpair : (∑ i ∈ s, ∑ j ∈ t,
        a i j * ((z j * f (z i) - z i * f (z j)) / (z j - z i))) =
        (∑ i ∈ s, w i * f (z i)) + ∑ j ∈ t, w j * f (z j) := by
      calc
        _ = ∑ i ∈ s, ∑ j ∈ t,
            ((w i * f (z i) / b) * (w j * z j) + (-(w i * z i) / b) * (w j * f (z j))) := by
          exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl (hcell i hi)
        _ = _ := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          change (∑ i ∈ s, w i * f (z i) / b * b) +
            (∑ i ∈ s, (-(w i * z i) / b) * (∑ j ∈ t, w j * f (z j))) = _
          have hsum : (∑ i ∈ s, -(w i * z i) / b) = 1 := by
            rw [← Finset.sum_div, hsm, div_self hb.ne']
          rw [← Finset.sum_mul s (fun i => -(w i * z i) / b) (∑ j ∈ t, w j * f (z j)),
            hsum, one_mul]
          simp_rw [div_mul_cancel₀ _ hb.ne']
    rw [hsplit (fun i => w i * f (z i)), hzero, hpair]
    ring
  have hnorm : r + (∑ i ∈ s, ∑ j ∈ t, a i j) = 1 := by
    have h := hrep (fun _ => 1)
    simp only [mul_one] at h
    rw [hw1] at h
    have hcell (i) (hi : i ∈ s) (j) (hj : j ∈ t) :
        a i j * ((z j - z i) / (z j - z i)) = a i j := by
      rw [div_self (sub_pos.mpr ((hs i hi).trans (ht j hj))).ne', mul_one]
    rw [Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (hcell i hi))] at h
    exact h.symm
  have hpos : 0 < ∑ i ∈ s, ∑ j ∈ t, a i j := by
    have h := hrep (fun x => x^2)
    by_contra! hn
    have hzcell (i) (hi : i ∈ s) (j) (hj : j ∈ t) : a i j = 0 := by
      have hrow := Finset.single_le_sum (ha i hi) hj
      have hall := Finset.single_le_sum (fun i hi => Finset.sum_nonneg (ha i hi)) hi
      exact le_antisymm (hrow.trans (hall.trans hn)) (ha i hi j hj)
    have hsum : (∑ i ∈ s, ∑ j ∈ t, a i j *
        ((z j * (z i)^2 - z i * (z j)^2) / (z j - z i))) = 0 :=
      Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => by
        rw [hzcell i hi j hj, zero_mul]
    simp only [hsum, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at h
    exact hV.ne' h
  exact ⟨r, s, t, a, Finset.sum_nonneg fun i _ => hw i, hs, ht, ha, hpos, hnorm, hrep⟩

private theorem energy_le_G {n : ℕ} (p : Fin n → ℝ) : energy p ≤ G n := by
  induction n with
  | zero => simp [energy, G]
  | succ n ih =>
    rw [energy]
    exact (add_le_add_right
      (mul_le_mul_of_nonneg_left (ih _) (sq_nonneg (1 - p 0))) _).trans
      (prepend_energy_le n (p 0))

variable {n : ℕ} in
private def outcomeWithZero (p u : Fin n → ℝ) (bits : Fin n → Bool) :
    Option (Fin n) → ℝ :=
  fun a => a.elim 0 (outcome p u bits)

private def productMeanMaxWithZero {n : ℕ} (p u : Fin n → ℝ) : ℝ :=
  ∑ b : Fin n → Bool, mass p b * Finset.univ.sup' Finset.univ_nonempty (outcomeWithZero p u b)

private theorem productMeanMaxWithZero_comp {n : ℕ} (p u : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    productMeanMaxWithZero (p ∘ σ) (u ∘ σ) = productMeanMaxWithZero p u := by
  classical
  let e := Equiv.arrowCongr σ.symm (Equiv.refl Bool)
  let τ := Equiv.optionCongr σ
  unfold productMeanMaxWithZero
  rw [← e.sum_comp (fun b => mass (p ∘ σ) b *
    Finset.univ.sup' Finset.univ_nonempty (outcomeWithZero (p ∘ σ) (u ∘ σ) b))]
  refine Finset.sum_congr rfl fun b _ => congrArg₂ (· * ·) ?_ ?_
  · exact Equiv.prod_comp σ (fun i => if b i then p i else 1 - p i)
  · have heq : outcomeWithZero (p ∘ σ) (u ∘ σ) (e b) =
        outcomeWithZero p u b ∘ τ := by
      funext a
      cases a <;> rfl
    rw [heq]
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun i _ => Finset.le_sup' _ (Finset.mem_univ (τ i))
    · refine Finset.sup'_le _ _ fun i _ => ?_
      change outcomeWithZero p u b i ≤
        Finset.univ.sup' Finset.univ_nonempty (outcomeWithZero p u b ∘ τ)
      calc
        outcomeWithZero p u b i = (outcomeWithZero p u b ∘ τ) (τ.symm i) := by
          rw [Function.comp_apply, τ.apply_symm_apply]
        _ ≤ _ := Finset.le_sup' _ (Finset.mem_univ (τ.symm i))

private theorem productMeanMaxWithZero_le {n : ℕ} (p u : Fin n → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, p i < 1) (hu : ∀ i, 0 ≤ u i) :
    productMeanMaxWithZero p u ≤ Real.sqrt (G n) * Real.sqrt (varianceSum p u) := by
  classical
  let σ := Tuple.sort (fun i => -u i)
  have hs : Antitone (u ∘ σ) := fun _ _ hij =>
    neg_le_neg_iff.mp (Tuple.monotone_sort (fun i => -u i) hij)
  let p' := p ∘ σ
  let u' := u ∘ σ
  have hp' : ∀ i, 0 < p' i := fun i => hp (σ i)
  have hq' : ∀ i, p' i < 1 := fun i => hq (σ i)
  have hu' : ∀ i, 0 ≤ u' i := fun i => hu (σ i)
  have hv' (i : Fin n) : down (p' i) (u' i) ≤ 0 :=
    neg_nonpos.mpr (div_nonneg (mul_nonneg (hp' i).le (hu' i)) (sub_pos.mpr (hq' i)).le)
  have hbound (b : Fin n → Bool) :
      Finset.univ.sup' Finset.univ_nonempty (outcomeWithZero p' u' b) ≤ payoff u' 0 b := by
    refine Finset.sup'_le _ _ fun i _ => ?_
    cases i with
    | none => exact payoff_ge_fallback u' (fun j => hu' j) b
    | some i =>
      exact value_le_payoff u' (fun j => down (p' j) (u' j)) hs
        (fun j k => (hv' j).trans (hu' k)) hv' (fun j => hu' j) b i
  have hmass (b : Fin n → Bool) : 0 ≤ mass p' b := by
    refine Finset.prod_nonneg fun i _ => ?_
    split
    · exact (hp' i).le
    · exact (sub_pos.mpr (hq' i)).le
  have hmean : productMeanMaxWithZero p' u' ≤ positiveScore p' u' := by
    refine (Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hbound b) (hmass b)).trans ?_
    rw [expected_payoff, mul_zero, add_zero]
  change productMeanMaxWithZero p u ≤ Real.sqrt (G n) * Real.sqrt (varianceSum p u)
  have hvar : varianceSum p' u' = varianceSum p u :=
    Equiv.sum_comp σ (fun i => armVariance (p i) (u i))
  have hnonneg : 0 ≤ varianceSum p' u' := Finset.sum_nonneg fun i _ =>
    div_nonneg (mul_nonneg (hp' i).le (sq_nonneg (u' i))) (sub_pos.mpr (hq' i)).le
  rw [← hvar, mul_comm, ← Real.sqrt_mul hnonneg, ← productMeanMaxWithZero_comp p u σ]
  exact hmean.trans ((positiveScore_le p' u' hp' hq' hu').trans (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left (energy_le_G p') hnonneg)))

/-- With a deterministic zero arm present, the independent two-point arms contribute at most
the sharp constant for their number plus one. The empty family has expectation zero. -/
theorem two_point_product_mean_max_with_zero_le {n : ℕ} (p u : Fin n → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, p i < 1) (hu : ∀ i, 0 < u i) :
    (∑ b : Fin n → Bool,
      (∏ i, if b i then p i else 1 - p i) *
        Finset.univ.sup' Finset.univ_nonempty
          (fun a : Option (Fin n) =>
            a.elim 0 (fun i => if b i then u i else -(p i * u i / (1 - p i))))) ≤
      Real.sqrt ((n : ℝ) / (2 * ((n : ℝ) + 1))) *
        Real.sqrt (∑ i, p i * (u i)^2 / (1 - p i)) :=
  productMeanMaxWithZero_le p u hp hq (fun i => (hu i).le)

open MeasureTheory in
/-- Replace one marginal by finitely many evaluations, preserving its first and second
moments and its expected maximum against an integrable independent competitor. -/
theorem finite_max_marginal_moments {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (P : Measure Ω) (Q : Measure Ξ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (X : Ω → ℝ) (Y : Ξ → ℝ) (hX : MemLp X 2 P) (hY : Integrable Y Q) :
    ∃ (k : ℕ) (w : Fin k → ℝ) (a : Fin k → Ω), (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
      (∑ i, w i * X (a i)) = ∫ ω, X ω ∂P ∧
      (∑ i, w i * (X (a i))^2) = ∫ ω, (X ω)^2 ∂P ∧
      (∑ i, w i * (∫ y, max (X (a i)) (Y y) ∂Q)) =
        ∫ ω, (∫ y, max (X ω) (Y y) ∂Q) ∂P := by
  let g : ℝ → ℝ := fun x => ∫ y, max x (Y y) ∂Q
  have hmax (x : ℝ) : Integrable (fun y => max x (Y y)) Q :=
    (integrable_const x).sup hY
  have hlip : LipschitzWith 1 g := by
    apply LipschitzWith.of_dist_le_mul
    intro x x'
    simp only [NNReal.coe_one, one_mul, dist_eq_norm]
    change ‖(∫ y, max x (Y y) ∂Q) - (∫ y, max x' (Y y) ∂Q)‖ ≤ ‖x - x'‖
    rw [← integral_sub (hmax x) (hmax x')]
    have h := norm_integral_le_of_norm_le_const (μ := Q)
      (f := fun y => max x (Y y) - max x' (Y y)) (C := ‖x - x'‖)
      (Filter.Eventually.of_forall fun y => by
        simpa only [Real.norm_eq_abs] using abs_max_sub_max_le_abs x x' (Y y))
    simpa using h
  have h1 : Integrable X P := hX.integrable (by norm_num)
  have h2 : Integrable (fun ω => (X ω)^2) P := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (MemLp.integrable_norm_pow' (p := 2) hX)
  have h3 : Integrable (fun ω => g (X ω)) P := by
    refine (h1.norm.add (integrable_const ‖g 0‖)).mono'
      (hlip.continuous.measurable.comp_aemeasurable hX.aemeasurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    have h := hlip.dist_le_mul (X ω) 0
    simp only [NNReal.coe_one, one_mul, dist_eq_norm, sub_zero] at h
    calc
      ‖g (X ω)‖ = ‖(g (X ω) - g 0) + g 0‖ := by rw [sub_add_cancel]
      _ ≤ ‖g (X ω) - g 0‖ + ‖g 0‖ := norm_add_le _ _
      _ ≤ ‖X ω‖ + ‖g 0‖ := add_le_add_left h _
  obtain ⟨k, w, a, hw, hw1, _, he⟩ :=
    D5.S3.Analytic.Convexity.MeasurableFiniteMoments.finite_moments_probability
      P (h1.prodMk (h2.prodMk h3)) (s := Set.univ) (by simp)
  rw [integral_pair h1 (h2.prodMk h3), integral_pair h2 h3] at he
  refine ⟨k, w, a, hw, hw1, ?_, ?_, ?_⟩
  · have h := congrArg Prod.fst he
    change (∑ i, w i • (X (a i), (X (a i))^2, g (X (a i)))).1 = _ at h
    rw [Prod.fst_sum] at h
    exact h
  · have h := congrArg (fun b : ℝ × ℝ × ℝ => b.2.1) he
    change (∑ i, w i • (X (a i), (X (a i))^2, g (X (a i)))).2.1 = _ at h
    rw [Prod.snd_sum, Prod.fst_sum] at h
    exact h
  · have h := congrArg (fun b : ℝ × ℝ × ℝ => b.2.2) he
    change (∑ i, w i • (X (a i), (X (a i))^2, g (X (a i)))).2.2 = _ at h
    rw [Prod.snd_sum, Prod.snd_sum] at h
    exact h

/-- A finite product mixture preserves the strict bound when each marginal gives positive
mass to nondegenerate components, every branch has the nonstrict bound, and the bound
is strict on branches whose components are all nondegenerate. -/
theorem strictness_transfer_centered_product_mixture
    {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (w : ∀ i, κ i → ℝ) (binary : ∀ i, Finset (κ i))
    (hw : ∀ i j, 0 ≤ w i j) (hw1 : ∀ i, ∑ j, w i j = 1)
    (hbinary : ∀ i, 0 < ∑ j ∈ binary i, w i j)
    (F V : (∀ i, κ i) → ℝ) (hV : ∀ a, 0 ≤ V a) (c : ℝ) (hc : 0 ≤ c)
    (hbound : ∀ a, F a ≤ c * Real.sqrt (V a))
    (hstrict : ∀ a, (∀ i, a i ∈ binary i) → F a < c * Real.sqrt (V a)) :
    (∑ a : ∀ i, κ i, (∏ i, w i (a i)) * F a) <
      c * Real.sqrt (∑ a : ∀ i, κ i, (∏ i, w i (a i)) * V a) := by
  classical
  let W := fun a : ∀ i, κ i => ∏ i, w i (a i)
  have hW (a : ∀ i, κ i) : 0 ≤ W a := Finset.prod_nonneg fun i _ => hw i (a i)
  have hW1 : ∑ a, W a = 1 := by
    change (∑ a : ∀ i, κ i, ∏ i, w i (a i)) = 1
    rw [← Fintype.prod_sum w]
    simp [hw1]
  have hex (i : ι) : ∃ j ∈ binary i, 0 < w i j := by
    by_contra! h
    exact (hbinary i).not_ge (Finset.sum_nonpos (h))
  choose a ha hwa using hex
  have hWa : 0 < W a := Finset.prod_pos fun i _ => hwa i
  change (∑ a, W a * F a) < c * Real.sqrt (∑ a, W a * V a)
  calc
    _ < ∑ a, W a * (c * Real.sqrt (V a)) := by
      apply Finset.sum_lt_sum
      · exact fun b _ => mul_le_mul_of_nonneg_left (hbound b) (hW b)
      · exact ⟨a, Finset.mem_univ _, mul_lt_mul_of_pos_left (hstrict a ha) hWa⟩
    _ = c * (∑ a, W a * Real.sqrt (V a)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hc
      have hcs := Real.sum_sqrt_mul_sqrt_le Finset.univ hW
        (fun a => mul_nonneg (hW a) (hV a))
      simp_rw [Real.sqrt_mul (hW _), ← mul_assoc, Real.mul_self_sqrt (hW _)] at hcs
      simpa only [hW1, Real.sqrt_one, one_mul] using hcs

private theorem sum_product_marginal_eq_sum_branches
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α κ : ι → Type*} [∀ i, Fintype (α i)] [∀ i, Fintype (κ i)]
    (m : ∀ i, α i → ℝ) (w : ∀ i, κ i → ℝ) (K : ∀ i, κ i → α i → ℝ)
    (hm : ∀ i x, m i x = ∑ a, w i a * K i a x) (f : (∀ i, α i) → ℝ) :
    (∑ x : ∀ i, α i, (∏ i, m i (x i)) * f x) =
      ∑ a : ∀ i, κ i, (∏ i, w i (a i)) *
        (∑ x : ∀ i, α i, (∏ i, K i (a i) (x i)) * f x) := by
  calc
    _ = ∑ x : ∀ i, α i, (∑ a : ∀ i, κ i, ∏ i, w i (a i) * K i (a i) (x i)) * f x := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Fintype.prod_sum (fun i (a : κ i) => w i a * K i a (x i))]
      simp only [hm]
    _ = _ := by
      simp_rw [Finset.sum_mul, Finset.prod_mul_distrib]
      rw [Finset.sum_comm]
      simp_rw [mul_assoc, ← Finset.mul_sum]

/-- When finite marginal laws are given by mixtures, the original product inherits
the strict bound from its branch expectations and second moments. -/
theorem finite_product_mean_lt_of_centered_mixture
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α κ : ι → Type*} [∀ i, Fintype (α i)] [∀ i, Fintype (κ i)]
    (m : ∀ i, α i → ℝ) (w : ∀ i, κ i → ℝ) (K : ∀ i, κ i → α i → ℝ)
    (hm : ∀ i x, m i x = ∑ a, w i a * K i a x)
    (binary : ∀ i, Finset (κ i))
    (hw : ∀ i j, 0 ≤ w i j) (hw1 : ∀ i, ∑ j, w i j = 1)
    (hbinary : ∀ i, 0 < ∑ j ∈ binary i, w i j)
    (f v : (∀ i, α i) → ℝ) (hK : ∀ i a x, 0 ≤ K i a x) (hv : ∀ x, 0 ≤ v x)
    (c : ℝ) (hc : 0 ≤ c)
    (hbound : ∀ a : ∀ i, κ i,
      (∑ x : ∀ i, α i, (∏ i, K i (a i) (x i)) * f x) ≤
        c * Real.sqrt (∑ x : ∀ i, α i, (∏ i, K i (a i) (x i)) * v x))
    (hstrict : ∀ a : ∀ i, κ i, (∀ i, a i ∈ binary i) →
      (∑ x : ∀ i, α i, (∏ i, K i (a i) (x i)) * f x) <
        c * Real.sqrt (∑ x : ∀ i, α i, (∏ i, K i (a i) (x i)) * v x)) :
    (∑ x : ∀ i, α i, (∏ i, m i (x i)) * f x) <
      c * Real.sqrt (∑ x : ∀ i, α i, (∏ i, m i (x i)) * v x) := by
  rw [sum_product_marginal_eq_sum_branches m w K hm f,
      sum_product_marginal_eq_sum_branches m w K hm v]
  refine strictness_transfer_centered_product_mixture w binary hw hw1 hbinary
    _ _ (fun a => ?_) c hc hbound hstrict
  exact Finset.sum_nonneg fun x _ =>
    mul_nonneg (Finset.prod_nonneg fun i _ => hK i (a i) (x i)) (hv x)

open MeasureTheory ProbabilityTheory

private theorem measurable_coordinateMaximum {M : ℕ} :
    Measurable (fun x : Fin M → ℝ => sSup (Set.range x)) :=
  Measurable.iSup fun i => measurable_pi_apply i

private theorem integrable_coordinateMaximum {M : ℕ} [NeZero M]
    (μ : Fin M → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (hμ : ∀ i, Integrable id (μ i)) :
    Integrable (fun x : Fin M → ℝ => sSup (Set.range x)) (Measure.pi μ) := by
  classical
  have hcoord (i : Fin M) : Integrable (fun x : Fin M → ℝ => x i) (Measure.pi μ) :=
    (measurePreserving_eval (μ := μ) i).integrable_comp_of_integrable (hμ i)
  have hsum : Integrable (fun x : Fin M → ℝ => ∑ i, ‖x i‖) (Measure.pi μ) :=
    integrable_finsetSum _ fun i _ => (hcoord i).norm
  refine hsum.mono' measurable_coordinateMaximum.aestronglyMeasurable (.of_forall fun x => ?_)
  have hle (i : Fin M) : ‖x i‖ ≤ ∑ j, ‖x j‖ :=
    Finset.single_le_sum (fun j _ => norm_nonneg (x j)) (Finset.mem_univ i)
  rw [Real.norm_eq_abs, abs_le]
  refine ⟨?_, ciSup_le fun i => (le_abs_self _).trans (hle i)⟩
  exact (neg_le_of_abs_le (hle (0 : Fin M))).trans
    (le_ciSup (Set.finite_range x).bddAbove 0)

private theorem coordinateMaximum_insertNth {n : ℕ} (i : Fin (n + 2))
    (x : ℝ) (y : Fin (n + 1) → ℝ) :
    sSup (Set.range (i.insertNth x y)) = max x (sSup (Set.range y)) := by
  change (⨆ j, i.insertNth x y j) = max x (⨆ j, y j)
  have hb := (Set.finite_range (i.insertNth x y)).bddAbove
  apply le_antisymm
  · refine ciSup_le (i.forall_iff_succAbove.2 ⟨?_, fun j => ?_⟩)
    · simpa only [Fin.insertNth_apply_same] using le_max_left x (⨆ j, y j)
    · rw [Fin.insertNth_apply_succAbove]
      exact (le_ciSup (Set.finite_range y).bddAbove j).trans (le_max_right _ _)
  · refine max_le ?_ (ciSup_le fun j => ?_)
    · simpa only [Fin.insertNth_apply_same] using le_ciSup hb i
    · simpa only [Fin.insertNth_apply_succAbove] using le_ciSup hb (i.succAbove j)

private theorem integral_coordinateMaximum_split {n : ℕ}
    (μ : Fin (n + 2) → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (hμ : ∀ i, Integrable id (μ i)) (i : Fin (n + 2)) :
    (∫ x : Fin (n + 2) → ℝ, sSup (Set.range x) ∂Measure.pi μ) =
      ∫ x, (∫ y : Fin (n + 1) → ℝ, max x (sSup (Set.range y))
        ∂Measure.pi (fun j => μ (i.succAbove j))) ∂μ i := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => ℝ) i).symm
  have he := (measurePreserving_piFinSuccAbove μ i).symm
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => ℝ) i)
  have hcomp : (fun z => sSup (Set.range (e z))) =
      fun z => max z.1 (sSup (Set.range z.2)) := by
    funext z
    exact coordinateMaximum_insertNth i z.1 z.2
  have hF := he.integrable_comp_of_integrable (integrable_coordinateMaximum μ hμ)
  calc
    _ = ∫ z, sSup (Set.range (e z)) ∂(μ i).prod (Measure.pi (fun j => μ (i.succAbove j))) :=
      (he.integral_comp e.measurableEmbedding _).symm
    _ = _ := by
      rw [hcomp, integral_prod]
      exact hcomp ▸ hF

private theorem integral_coordinateMaximum_map {Ω : Type*} [MeasurableSpace Ω] {M : ℕ}
    (P : Measure Ω) (Z : Fin M → Ω → ℝ) (hZ : ∀ i, AEMeasurable (Z i) P)
    (hind : iIndepFun Z P) :
    (∫ ω, sSup (Set.range (fun i => Z i ω)) ∂P) =
      ∫ x : Fin M → ℝ, sSup (Set.range x) ∂Measure.pi (fun i => P.map (Z i)) := by
  rw [← hind.map_fun_eq_pi_map hZ,
    integral_map (.of_eval hZ) measurable_coordinateMaximum.aestronglyMeasurable]

private def weightMeasure {k : ℕ} (w : Fin k → ℝ) : Measure (Fin k) :=
  Measure.sum fun j => ENNReal.ofReal (w j) • Measure.dirac j

private theorem weightMeasure_singleton {k : ℕ} (w : Fin k → ℝ) (j : Fin k) :
    weightMeasure w {j} = ENNReal.ofReal (w j) := by
  rw [weightMeasure, Measure.sum_apply _ (measurableSet_singleton _), tsum_fintype]
  refine Finset.sum_eq_single j (fun a _ h => ?_) (by simp) |>.trans ?_
  · simp [Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _), h]
  · simp [Measure.smul_apply]

private theorem weightMeasure_probability {k : ℕ} (w : Fin k → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1) :
    IsProbabilityMeasure (weightMeasure w) := by
  constructor
  rw [weightMeasure, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => hw j), hw1, ENNReal.ofReal_one]

private theorem memLp_of_finite_label {k : ℕ} (ν : Measure (Fin k)) [IsFiniteMeasure ν]
    (f : Fin k → ℝ) : MemLp f 2 ν := by
  have hf := (measurable_of_finite f).aestronglyMeasurable (μ := ν)
  refine (memLp_top_of_bound hf (∑ j, ‖f j‖) (.of_forall fun i => ?_)).mono_exponent (by norm_num)
  exact Finset.single_le_sum (fun j _ => norm_nonneg (f j)) (Finset.mem_univ i)

private theorem integral_weightMeasure_map {k : ℕ} (w z : Fin k → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1) (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ x, f x ∂(weightMeasure w).map z) = ∑ j, w j * f (z j) := by
  let := weightMeasure_probability w hw hw1
  rw [integral_map (measurable_of_finite z).aemeasurable hf.aestronglyMeasurable,
    integral_fintype ((memLp_of_finite_label _ _).integrable (by norm_num))]
  simp [measureReal_def, weightMeasure_singleton, ENNReal.toReal_ofReal, hw]


private theorem replace_maximum_marginal {n : ℕ}
    (μ : Fin (n + 2) → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (hμ : ∀ i, MemLp id 2 (μ i)) (i : Fin (n + 2)) :
    ∃ (k : ℕ) (w z : Fin k → ℝ), (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧
      (∑ j, w j * z j) = (∫ x, x ∂μ i) ∧
      (∑ j, w j * (z j)^2) = (∫ x : ℝ, x^2 ∂μ i) ∧
      (∫ x : Fin (n + 2) → ℝ, sSup (Set.range x)
        ∂Measure.pi (Function.update μ i ((weightMeasure w).map z))) =
        ∫ x : Fin (n + 2) → ℝ, sSup (Set.range x) ∂Measure.pi μ := by
  let Q := Measure.pi (fun j => μ (i.succAbove j))
  let Y := fun y : Fin (n + 1) → ℝ => sSup (Set.range y)
  have hμ₁ (j) : Integrable id (μ j) := (hμ j).integrable (by norm_num)
  have hY : Integrable Y Q := integrable_coordinateMaximum _ (fun j => hμ₁ (i.succAbove j))
  obtain ⟨k, w, z, hw, hw1, hfirst, hsecond, hmax⟩ :=
    finite_max_marginal_moments (μ i) Q id Y (hμ i) hY
  let := weightMeasure_probability w hw hw1
  have hz : Measurable z := measurable_of_finite _
  let ν := Function.update μ i ((weightMeasure w).map z)
  have hνeq : ν i = (weightMeasure w).map z := Function.update_self i _ μ
  have hνrest (j : Fin (n + 1)) : ν (i.succAbove j) = μ (i.succAbove j) :=
    Function.update_of_ne (Fin.succAbove_ne i j) _ _
  let (j : Fin (n + 2)) : IsProbabilityMeasure (ν j) := by
    by_cases h : j = i
    · subst j
      rw [hνeq]
      infer_instance
    · rw [show ν j = μ j from Function.update_of_ne h _ _]
      infer_instance
  have hν₁ (j : Fin (n + 2)) : Integrable id (ν j) := by
    by_cases h : j = i
    · subst j
      rw [hνeq]
      exact (integrable_map_measure measurable_id.aestronglyMeasurable hz.aemeasurable).2
        ((memLp_of_finite_label _ z).integrable (by norm_num))
    · rw [show ν j = μ j from Function.update_of_ne h _ _]
      exact hμ₁ j
  have hQ : Measure.pi (fun j => ν (i.succAbove j)) = Q := by
    congr 1
    exact funext hνrest
  have hg : Measurable (fun x : ℝ => ∫ y, max x (Y y) ∂Q) :=
    (show Measurable (fun z : ℝ × (Fin (n + 1) → ℝ) => max z.1 (Y z.2)) from
      measurable_fst.max (measurable_coordinateMaximum.comp measurable_snd)).stronglyMeasurable
      |>.integral_prod_right' |>.measurable
  refine ⟨k, w, z, hw, hw1, hfirst, hsecond, ?_⟩
  change (∫ x : Fin (n + 2) → ℝ, sSup (Set.range x) ∂Measure.pi ν) = _
  rw [integral_coordinateMaximum_split ν hν₁ i,
    integral_coordinateMaximum_split μ hμ₁ i, hνeq, hQ]
  exact (integral_weightMeasure_map w z hw hw1 _ hg).trans hmax

private theorem integral_finite_product {M : ℕ} {k : Fin M → ℕ}
    (w z : (i : Fin M) → Fin (k i) → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (hw1 : ∀ i, ∑ j, w i j = 1)
    (f : (Fin M → ℝ) → ℝ) (hf : Measurable f) :
    (∫ x, f x ∂Measure.pi (fun i => (weightMeasure (w i)).map (z i))) =
      ∑ b : (i : Fin M) → Fin (k i), (∏ i, w i (b i)) * f (fun i => z i (b i)) := by
  classical
  let ρ (i : Fin M) := weightMeasure (w i)
  let (i : Fin M) : IsProbabilityMeasure (ρ i) := weightMeasure_probability _ (hw i) (hw1 i)
  have hz (i : Fin M) : Measurable (z i) := measurable_of_finite _
  let (i : Fin M) : IsProbabilityMeasure ((ρ i).map (z i)) :=
    inferInstance
  have htuple : Measurable (fun b : (i : Fin M) → Fin (k i) => fun i => z i (b i)) :=
    measurable_pi_iff.mpr fun i => (hz i).comp (measurable_pi_apply i)
  let g := fun b : (i : Fin M) → Fin (k i) => f (fun i => z i (b i))
  have hg : Integrable g (Measure.pi ρ) := by
    have hbound (b) : ‖g b‖ ≤ ∑ a, ‖g a‖ :=
      Finset.single_le_sum (fun a _ => norm_nonneg (g a)) (Finset.mem_univ b)
    exact ((memLp_top_of_bound (hf.comp htuple).aestronglyMeasurable _
      (.of_forall hbound)).mono_exponent (p := 1) le_top).integrable le_rfl
  change (∫ x, f x ∂Measure.pi (fun i => (ρ i).map (z i))) = _
  rw [← Measure.pi_map_pi (μ := ρ) (fun i => (hz i).aemeasurable),
    integral_map htuple.aemeasurable hf.aestronglyMeasurable, integral_fintype hg]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hs : ({b} : Set ((i : Fin M) → Fin (k i))) = Set.univ.pi (fun i => {b i}) := by
    ext a
    simp [funext_iff]
  rw [measureReal_def, hs, Measure.pi_pi, ENNReal.toReal_prod]
  simp [ρ, g, weightMeasure_singleton, ENNReal.toReal_ofReal, hw]

private theorem finite_product_maximum_moments {n : ℕ}
    (μ : Fin (n + 2) → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (hμ : ∀ i, MemLp id 2 (μ i)) :
    ∃ (k : Fin (n + 2) → ℕ) (w z : (i : Fin (n + 2)) → Fin (k i) → ℝ),
      (∀ i j, 0 ≤ w i j) ∧ (∀ i, ∑ j, w i j = 1) ∧
      (∀ i, (∑ j, w i j * z i j) = ∫ x, x ∂μ i) ∧
      (∀ i, (∑ j, w i j * (z i j)^2) = ∫ x : ℝ, x^2 ∂μ i) ∧
      (∑ b : (i : Fin (n + 2)) → Fin (k i),
        (∏ i, w i (b i)) * sSup (Set.range (fun i => z i (b i)))) =
        ∫ x : Fin (n + 2) → ℝ, sSup (Set.range x) ∂Measure.pi μ := by
  classical
  have hpartial (s : Finset (Fin (n + 2))) :
      ∃ ν : Fin (n + 2) → Measure ℝ, (∀ i, IsProbabilityMeasure (ν i)) ∧
        (∀ i, MemLp id 2 (ν i)) ∧ (∀ i ∉ s, ν i = μ i) ∧
        (∀ i ∈ s, ∃ (k : ℕ) (w z : Fin k → ℝ),
          (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧
          (∑ j, w j * z j) = (∫ x, x ∂μ i) ∧
          (∑ j, w j * (z j)^2) = (∫ x : ℝ, x^2 ∂μ i) ∧
          ν i = (weightMeasure w).map z) ∧
        (∫ x : Fin (n + 2) → ℝ, sSup (Set.range x) ∂Measure.pi ν) =
          ∫ x : Fin (n + 2) → ℝ, sSup (Set.range x) ∂Measure.pi μ := by
    induction s using Finset.induction_on with
    | empty => exact ⟨μ, inferInstance, hμ, by simp, by simp, rfl⟩
    | @insert i s hi ih =>
      obtain ⟨ν, hprob, hν, hinactive, hactive, hmax⟩ := ih
      let (j : Fin (n + 2)) : IsProbabilityMeasure (ν j) := hprob j
      obtain ⟨k, w, z, hw, hw1, hfirst, hsecond, hstep⟩ := replace_maximum_marginal ν hν i
      let := weightMeasure_probability w hw hw1
      have hz : Measurable z := measurable_of_finite _
      let ν' := Function.update ν i ((weightMeasure w).map z)
      refine ⟨ν', ?_, ?_, ?_, ?_, hstep.trans hmax⟩
      · intro j
        by_cases h : j = i
        · subst j
          rw [show ν' i = (weightMeasure w).map z from Function.update_self i _ ν]
          infer_instance
        · simpa [ν', Function.update_of_ne h] using hprob j
      · intro j
        by_cases h : j = i
        · subst j
          rw [show ν' i = (weightMeasure w).map z from Function.update_self i _ ν]
          exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable hz.aemeasurable).2
            (memLp_of_finite_label _ z)
        · simpa [ν', Function.update_of_ne h] using hν j
      · intro j hj
        have h : j ≠ i ∧ j ∉ s := by simpa using hj
        exact (Function.update_of_ne h.1 _ _).trans (hinactive j h.2)
      · intro j hj
        rcases Finset.mem_insert.mp hj with h | hj
        · subst j
          rw [hinactive i hi] at hfirst hsecond
          exact ⟨k, w, z, hw, hw1, hfirst, hsecond, Function.update_self i _ ν⟩
        · obtain ⟨l, v, a, hv, hv1, ha₁, ha₂, ha⟩ := hactive j hj
          have hne : j ≠ i := fun h => hi (h ▸ hj)
          exact ⟨l, v, a, hv, hv1, ha₁, ha₂, (Function.update_of_ne hne _ _).trans ha⟩
  obtain ⟨ν, _, _, _, hactive, hmax⟩ := hpartial Finset.univ
  choose k w z hw hw1 hfirst hsecond hν using fun i => hactive i (Finset.mem_univ i)
  refine ⟨k, w, z, hw, hw1, hfirst, hsecond, ?_⟩
  rw [show ν = fun i => (weightMeasure (w i)).map (z i) from funext hν] at hmax
  exact (integral_finite_product w z hw hw1 _ measurable_coordinateMaximum).symm.trans hmax

/-- Exact finite replacement of an independent centered square-integrable family.
The weighted product keeps the expected maximum, each mean, and each variance.
A replaced arm has zero second moment precisely when the original arm is almost surely zero. -/
theorem finite_independent_max_moments {Ω : Type*} [MeasurableSpace Ω] {M : ℕ}
    (hM : 2 ≤ M) (P : Measure Ω) [IsProbabilityMeasure P] (Z : Fin M → Ω → ℝ)
    (hZ : ∀ i, MemLp (Z i) 2 P) (hcenter : ∀ i, (∫ ω, Z i ω ∂P) = 0)
    (hind : iIndepFun Z P) :
    ∃ (k : Fin M → ℕ) (w z : (i : Fin M) → Fin (k i) → ℝ),
      (∀ i j, 0 ≤ w i j) ∧ (∀ i, ∑ j, w i j = 1) ∧
      (∀ i, ∑ j, w i j * z i j = 0) ∧
      (∀ i, ∑ j, w i j * (z i j)^2 = ProbabilityTheory.variance (Z i) P) ∧
      (∀ i, (∑ j, w i j * (z i j)^2) = 0 ↔ ∀ᵐ ω ∂P, Z i ω = 0) ∧
      (∑ b : (i : Fin M) → Fin (k i),
        (∏ i, w i (b i)) * sSup (Set.range (fun i => z i (b i)))) =
        ∫ ω, sSup (Set.range (fun i => Z i ω)) ∂P := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hM
  let μ (i) := P.map (Z i)
  have hmeas (i) : AEMeasurable (Z i) P := (hZ i).aemeasurable
  let (i : Fin (n + 2)) : IsProbabilityMeasure (μ i) :=
    inferInstance
  have hμ (i) : MemLp id 2 (μ i) :=
    (memLp_map_measure_iff measurable_id.aestronglyMeasurable (hmeas i)).2 (hZ i)
  obtain ⟨k, w, z, hw, hw1, hfirst, hsecond, hmax⟩ := finite_product_maximum_moments μ hμ
  have hvar (i) : (∑ j, w i j * (z i j)^2) = ProbabilityTheory.variance (Z i) P := by
    rw [hsecond i, ProbabilityTheory.variance_of_integral_eq_zero (hmeas i) (hcenter i)]
    exact integral_map (hmeas i) (measurable_id.pow_const 2).aestronglyMeasurable
  refine ⟨k, w, z, hw, hw1, ?_, hvar, ?_, hmax.trans
    (integral_coordinateMaximum_map P Z hmeas hind).symm⟩
  · intro i
    rw [hfirst i]
    exact (integral_map (hmeas i) measurable_id.aestronglyMeasurable).trans (hcenter i)
  · intro i
    rw [hvar i]
    constructor
    · intro hi
      simpa only [hcenter i] using ProbabilityTheory.ae_eq_integral_of_variance_eq_zero (hZ i) hi
    · intro hi
      rw [ProbabilityTheory.variance_of_integral_eq_zero (hmeas i) (hcenter i)]
      have hzero : (fun ω => (Z i ω)^2) =ᵐ[P] fun _ => (0 : ℝ) :=
        hi.mono fun ω hω => by simp [hω]
      rw [integral_congr_ae hzero, integral_zero]

private theorem productMeanMax_of_zero {n : ℕ} (p u : Fin (n + 1) → ℝ)
    (j : Fin (n + 1)) (hj : u j = 0) :
    productMeanMax p u = productMeanMaxWithZero (p ∘ j.succAbove) (u ∘ j.succAbove) := by
  classical
  let e := Fin.insertNthEquiv (fun _ : Fin (n + 1) => Bool) j
  have hmax (v : Bool) (b : Fin n → Bool) :
      Finset.univ.sup' Finset.univ_nonempty (outcome p u (e (v, b))) =
        Finset.univ.sup' Finset.univ_nonempty
          (outcomeWithZero (p ∘ j.succAbove) (u ∘ j.succAbove) b) := by
    have hzero : outcome p u (e (v, b)) j = 0 := by simp [outcome, down, hj]
    have hrest (i : Fin n) :
        outcome p u (e (v, b)) (j.succAbove i) =
          outcomeWithZero (p ∘ j.succAbove) (u ∘ j.succAbove) b (some i) := by
      simp [outcomeWithZero, outcome, e]
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun i _ => ?_
      by_cases hi : i = j
      · subst i
        rw [hzero]
        exact Finset.le_sup' (outcomeWithZero (p ∘ j.succAbove) (u ∘ j.succAbove) b)
          (Finset.mem_univ (none : Option (Fin n)))
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi
        rw [hrest]
        exact Finset.le_sup' _ (Finset.mem_univ (some k))
    · refine Finset.sup'_le _ _ fun i _ => ?_
      cases i with
      | none =>
        change 0 ≤ _
        rw [← hzero]
        exact Finset.le_sup' _ (Finset.mem_univ j)
      | some i =>
        rw [← hrest]
        exact Finset.le_sup' _ (Finset.mem_univ (j.succAbove i))
  unfold productMeanMax productMeanMaxWithZero
  rw [← e.sum_comp, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hmass (v : Bool) :
      mass p (e (v, b)) =
        (if v then p j else 1 - p j) * mass (p ∘ j.succAbove) b := by
    unfold mass
    rw [Fin.prod_univ_succAbove _ j]
    simp [e, Function.comp_apply]
  simp_rw [hmass, hmax, mul_assoc]
  rw [← Finset.sum_mul]
  simp [Fintype.univ_bool]

private theorem productMeanMax_le_of_zero {n : ℕ} (p u : Fin (n + 1) → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, p i < 1) (hu : ∀ i, 0 ≤ u i)
    (j : Fin (n + 1)) (hj : u j = 0) :
    productMeanMax p u ≤ Real.sqrt (G n) * Real.sqrt (varianceSum p u) := by
  have hvar : varianceSum p u = varianceSum (p ∘ j.succAbove) (u ∘ j.succAbove) := by
    unfold varianceSum
    rw [Fin.sum_univ_succAbove _ j]
    simp [armVariance, hj, Function.comp_apply]
  rw [productMeanMax_of_zero p u j hj, hvar]
  exact productMeanMaxWithZero_le _ _ (fun i => hp (j.succAbove i))
    (fun i => hq (j.succAbove i)) (fun i => hu (j.succAbove i))

private noncomputable def pushWeight {α β : Type*} [Fintype α] [DecidableEq β]
    (w : α → ℝ) (g : α → β) (y : β) : ℝ :=
  ∑ x, if g x = y then w x else 0

private theorem sum_pushWeight {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (w : α → ℝ) (g : α → β) (f : β → ℝ) :
    (∑ y, pushWeight w g y * f y) = ∑ x, w x * f (g x) := by
  unfold pushWeight
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

private theorem pushWeight_nonneg {α β : Type*} [Fintype α] [DecidableEq β]
    {w : α → ℝ} (hw : ∀ x, 0 ≤ w x) (g : α → β) (y : β) :
    0 ≤ pushWeight w g y :=
  Finset.sum_nonneg fun x _ => by split <;> simp [hw]

private theorem sum_product_pushWeight {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α β : ι → Type*} [∀ i, Fintype (α i)] [∀ i, Fintype (β i)]
    [∀ i, DecidableEq (β i)] (w : ∀ i, α i → ℝ) (g : ∀ i, α i → β i)
    (f : (∀ i, β i) → ℝ) :
    (∑ y : ∀ i, β i, (∏ i, pushWeight (w i) (g i) (y i)) * f y) =
      ∑ x : ∀ i, α i, (∏ i, w i (x i)) * f (fun i => g i (x i)) := by
  classical
  let K (i) (x : α i) (y : β i) : ℝ := if g i x = y then 1 else 0
  have hpush (i : ι) (y : β i) : pushWeight (w i) (g i) y = ∑ x, w i x * K i x y := by
    exact Finset.sum_congr rfl fun x _ => by simp [K, mul_ite]
  rw [sum_product_marginal_eq_sum_branches _ w K hpush f]
  refine Finset.sum_congr rfl fun x _ => congrArg (_ * ·) ?_
  simp only [K, Fintype.prod_ite_zero, Finset.prod_const_one, ite_mul, one_mul, zero_mul]
  simp_rw [← funext_iff]
  simp

private theorem sum_product_coordinate {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (w : ∀ i, α i → ℝ) (hw : ∀ i, ∑ x, w i x = 1) (j : ι) (f : α j → ℝ) :
    (∑ x : ∀ i, α i, (∏ i, w i (x i)) * f (x j)) = ∑ y, w j y * f y := by
  let g (i : ι) (x : α i) := if h : i = j then f (h ▸ x) else 1
  have hg (x : ∀ i, α i) : (∏ i, g i (x i)) = f (x j) := by
    rw [Finset.prod_eq_single j]
    · simp [g]
    · intro i _ hij
      simp [g, hij]
    · simp
  simp_rw [← hg, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i x => w i x * g i x)]
  rw [Finset.prod_eq_single j]
  · simp [g]
  · intro i _ hij
    simp [g, hij, hw]
  · simp

private theorem sum_product_squares {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (w : ∀ i, α i → ℝ) (hw : ∀ i, ∑ x, w i x = 1) (z : ∀ i, α i → ℝ) :
    (∑ x : ∀ i, α i, (∏ i, w i (x i)) * ∑ i, (z i (x i))^2) =
      ∑ i, ∑ y, w i y * (z i y)^2 := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => sum_product_coordinate w hw i (fun y => (z i y)^2)

private def bernoulliWeight (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

private theorem bernoulli_second_moment {p u : ℝ} (hq : p < 1) :
    (∑ b : Bool, bernoulliWeight p b * (if b then u else down p u)^2) =
      armVariance p u := by
  simp [Fintype.univ_bool, bernoulliWeight, armVariance, down]
  field_simp [(sub_pos.mpr hq).ne']
  ring

private theorem product_bernoulli_squares {n : ℕ} (p u : Fin n → ℝ)
    (hq : ∀ i, p i < 1) :
    (∑ b : Fin n → Bool, mass p b * ∑ i, (outcome p u b i)^2) = varianceSum p u := by
  have hnorm (i : Fin n) : ∑ b, bernoulliWeight (p i) b = 1 := by
    simp [bernoulliWeight, Fintype.univ_bool]
  exact (sum_product_squares (fun i => bernoulliWeight (p i)) hnorm
    (fun i b => if b then u i else down (p i) (u i))).trans
    (Finset.sum_congr rfl fun i _ => bernoulli_second_moment (hq i))

private theorem productMeanMax_eq_sSup {n : ℕ} [NeZero n] (p u : Fin n → ℝ) :
    productMeanMax p u = ∑ b : Fin n → Bool, mass p b *
      sSup (Set.range (outcome p u b)) := by
  refine Finset.sum_congr rfl fun b _ => congrArg (_ * ·) ?_
  rw [Finset.sup'_eq_csSup_image, Finset.coe_univ, Set.image_univ]

private theorem finite_centered_product_mean_lt {n : ℕ} {k : Fin (n + 2) → ℕ}
    (w z : ∀ i, Fin (k i) → ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (hw1 : ∀ i, ∑ j, w i j = 1) (hz : ∀ i, ∑ j, w i j * z i j = 0)
    (hV : ∀ i, 0 < ∑ j, w i j * (z i j)^2) :
    (∑ x : ∀ i, Fin (k i), (∏ i, w i (x i)) * sSup (Set.range (fun i => z i (x i)))) <
      Real.sqrt (G (n + 1)) * Real.sqrt (∑ i, ∑ j, w i j * (z i j)^2) := by
  classical
  choose r s t a hr hs ht ha hpos hnorm hrep using
    fun i => finite_centered_two_point_mixture (w i) (z i) (hw i) (hw1 i) (hz i) (hV i)
  let S : Finset ℝ := insert 0 (Finset.univ.biUnion fun i => Finset.univ.image (z i))
  let zero : S := ⟨0, Finset.mem_insert_self _ _⟩
  let point (i : Fin (n + 2)) (j : Fin (k i)) : S :=
    ⟨z i j, Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)⟩
  let C (i : Fin (n + 2)) := Option (↥(s i) × ↥(t i))
  let weight (i : Fin (n + 2)) (c : C i) : ℝ :=
    c.elim (r i) (fun j => a i j.1 j.2)
  let binary (i : Fin (n + 2)) : Finset (C i) := Finset.univ.filter fun c => c.isSome
  let prob (i : Fin (n + 2)) (c : C i) : ℝ := c.elim (1 / 2) fun j =>
    -z i j.1 / (z i j.2 - z i j.1)
  let value (i : Fin (n + 2)) (c : C i) (b : Bool) : S :=
    c.elim zero fun j => if b then point i j.2 else point i j.1
  have hp (i) (c : C i) : 0 < prob i c := by
    cases c with
    | none => norm_num [prob]
    | some j =>
      exact div_pos (neg_pos.mpr (hs i j.1 j.1.property))
        (sub_pos.mpr ((hs i j.1 j.1.property).trans (ht i j.2 j.2.property)))
  have hq (i) (c : C i) : prob i c < 1 := by
    cases c with
    | none => norm_num [prob]
    | some j =>
      have hd := sub_pos.mpr ((hs i j.1 j.1.property).trans (ht i j.2 j.2.property))
      exact (div_lt_one hd).mpr (by linarith [ht i j.2 j.2.property])
  have hweight (i) (c : C i) : 0 ≤ weight i c := by
    cases c with
    | none => exact hr i
    | some j => exact ha i j.1 j.1.property j.2 j.2.property
  have hpair (i) (g : Fin (k i) → Fin (k i) → ℝ) :
      (∑ j : ↥(s i) × ↥(t i), g j.1 j.2) = ∑ j ∈ s i, ∑ l ∈ t i, g j l := by
    rw [Fintype.sum_prod_type]
    simp_rw [Finset.sum_coe_sort (s := t i)]
    exact Finset.sum_coe_sort (s := s i) (fun j => ∑ l ∈ t i, g j l)
  have hweight1 (i) : ∑ c, weight i c = 1 := by
    rw [Fintype.sum_option]
    change r i + (∑ j : ↥(s i) × ↥(t i), a i j.1 j.2) = 1
    rw [hpair, hnorm]
  have hbinary (i) : 0 < ∑ c ∈ binary i, weight i c := by
    rw [Finset.sum_filter, Fintype.sum_option]
    change 0 < 0 + ∑ j : ↥(s i) × ↥(t i), a i j.1 j.2
    rw [zero_add, hpair]
    exact hpos i
  let m (i : Fin (n + 2)) (x : S) := pushWeight (w i) (point i) x
  let K (i : Fin (n + 2)) (c : C i) (x : S) :=
    pushWeight (bernoulliWeight (prob i c)) (value i c) x
  have hK (i) (c : C i) (x : S) : 0 ≤ K i c x := by
    exact pushWeight_nonneg (fun b => by
      cases b
      · exact (sub_pos.mpr (hq i c)).le
      · exact (hp i c).le) _ _
  have hmix (i) (x : S) : m i x = ∑ c, weight i c * K i c x := by
    let f (y : ℝ) : ℝ := if y = x.val then 1 else 0
    have hf (y : S) : f y.val = if y = x then 1 else 0 := by
      by_cases h : y = x
      · simp [f, h]
      · have hval : y.val ≠ x.val := fun he => h (Subtype.ext he)
        simp [f, h, hval]
    have hmass (c : C i) : K i c x =
        ∑ b, bernoulliWeight (prob i c) b * f (value i c b).val := by
      exact Finset.sum_congr rfl fun b _ => by
        rw [hf, mul_ite, mul_one, mul_zero]
    have hzero : K i none x = f 0 := by
      rw [hmass]
      simp [Fintype.univ_bool, prob, value, zero, bernoulliWeight]
      ring
    have htwo (j : ↥(s i) × ↥(t i)) :
        K i (some j) x =
          (z i j.2 * f (z i j.1) - z i j.1 * f (z i j.2)) / (z i j.2 - z i j.1) := by
      have hd := sub_pos.mpr ((hs i j.1 j.1.property).trans (ht i j.2 j.2.property))
      rw [hmass]
      simp [Fintype.univ_bool, bernoulliWeight, prob, value, point]
      field_simp [hd.ne']
      ring
    have hm : m i x = ∑ j, w i j * f (z i j) := by
      exact Finset.sum_congr rfl fun j _ => by
        change (if point i j = x then w i j else 0) = w i j * f (point i j).val
        rw [hf, mul_ite, mul_one, mul_zero]
    rw [hm, hrep i f, Fintype.sum_option]
    change _ = r i * K i none x + ∑ j : ↥(s i) × ↥(t i), a i j.1 j.2 * K i (some j) x
    simp_rw [hzero, htwo]
    exact congrArg (r i * f 0 + ·) (hpair i (fun j l =>
      a i j l * ((z i l * f (z i j) - z i j * f (z i l)) / (z i l - z i j)))).symm
  let f (x : Fin (n + 2) → S) : ℝ := sSup (Set.range (fun i => (x i).val))
  let v (x : Fin (n + 2) → S) : ℝ := ∑ i, (x i).val ^ 2
  let c := Real.sqrt (G (n + 1))
  have hbranch (choice : ∀ i, C i) :
      let p i := prob i (choice i)
      let u i := (value i (choice i) true).val
      ((∑ x : Fin (n + 2) → S, (∏ i, K i (choice i) (x i)) * f x) = productMeanMax p u) ∧
      ((∑ x : Fin (n + 2) → S, (∏ i, K i (choice i) (x i)) * v x) = varianceSum p u) := by
    dsimp only
    let p i := prob i (choice i)
    let u i := (value i (choice i) true).val
    have hout (i) (b : Bool) :
        (value i (choice i) b).val = if b then u i else down (p i) (u i) := by
      cases b with
      | true => rfl
      | false =>
        cases hch : choice i with
        | none => simp [hch, u, p, value, zero, down]
        | some j =>
          have hd := sub_pos.mpr ((hs i j.1 j.1.property).trans (ht i j.2 j.2.property))
          have hright := (ht i j.2 j.2.property).ne'
          simp only [p, u, hch, Bool.false_eq_true, ite_false]
          change z i j.1 = -((-z i j.1 / (z i j.2 - z i j.1)) * z i j.2 /
            (1 - (-z i j.1 / (z i j.2 - z i j.1))))
          rw [show 1 - (-z i j.1 / (z i j.2 - z i j.1)) = z i j.2 / (z i j.2 - z i j.1) by
            field_simp [hd.ne']
            ring]
          field_simp [hd.ne', hright]
    change ((∑ x, (∏ i, K i (choice i) (x i)) * f x) = productMeanMax p u) ∧
      ((∑ x, (∏ i, K i (choice i) (x i)) * v x) = varianceSum p u)
    constructor
    · rw [productMeanMax_eq_sSup p u]
      rw [show (∑ x, (∏ i, K i (choice i) (x i)) * f x) = _ from
        sum_product_pushWeight (fun i => bernoulliWeight (p i)) (fun i => value i (choice i)) f]
      change (∑ b : Fin (n + 2) → Bool, mass p b *
          sSup (Set.range (fun i => (value i (choice i) (b i)).val))) = _
      simp only [hout]
      rfl
    · rw [show (∑ x, (∏ i, K i (choice i) (x i)) * v x) = _ from
        sum_product_pushWeight (fun i => bernoulliWeight (p i)) (fun i => value i (choice i)) v]
      change (∑ b : Fin (n + 2) → Bool, mass p b *
          ∑ i, (value i (choice i) (b i)).val ^ 2) = _
      simp only [hout]
      exact product_bernoulli_squares p u (fun i => hq i (choice i))
  have hconstant : G (n + 1) = ((n : ℝ) + 1) / (2 * ((n : ℝ) + 2)) := by
    unfold G
    push_cast
    congr 1
    ring
  have hstrict (choice : ∀ i, C i) (hchoice : ∀ i, choice i ∈ binary i) :
      productMeanMax (fun i => prob i (choice i)) (fun i => (value i (choice i) true).val) <
        c * Real.sqrt (varianceSum (fun i => prob i (choice i))
          (fun i => (value i (choice i) true).val)) := by
    have hu (i) : 0 < (value i (choice i) true).val := by
      have hi := hchoice i
      cases h : choice i with
      | none => simp [binary, h] at hi
      | some j => exact ht i j.2 j.2.property
    dsimp only [c]
    rw [hconstant]
    exact two_point_product_mean_max_lt _ _ (fun i => hp i (choice i))
      (fun i => hq i (choice i)) hu
  have hbound (choice : ∀ i, C i) :
      productMeanMax (fun i => prob i (choice i)) (fun i => (value i (choice i) true).val) ≤
        c * Real.sqrt (varianceSum (fun i => prob i (choice i))
          (fun i => (value i (choice i) true).val)) := by
    by_cases hall : ∀ i, choice i ∈ binary i
    · exact (hstrict choice hall).le
    · push Not at hall
      obtain ⟨j, hj⟩ := hall
      have hu (i) : 0 ≤ (value i (choice i) true).val := by
        cases h : choice i with
        | none => simp [value, zero]
        | some l => exact (ht i l.2 l.2.property).le
      have hjzero : (value j (choice j) true).val = 0 := by
        cases h : choice j with
        | none => simp [value, zero]
        | some l => simp [binary, h] at hj
      exact productMeanMax_le_of_zero _ _ (fun i => hp i (choice i))
        (fun i => hq i (choice i)) hu j hjzero
  have hmixed := finite_product_mean_lt_of_centered_mixture m weight K hmix binary
    hweight hweight1 hbinary f v hK (fun x => Finset.sum_nonneg fun i _ => sq_nonneg _)
    c (Real.sqrt_nonneg _)
    (fun choice => by rw [(hbranch choice).1, (hbranch choice).2]; exact hbound choice)
    (fun choice hchoice => by rw [(hbranch choice).1, (hbranch choice).2]; exact hstrict choice hchoice)
  rw [show (∑ x, (∏ i, m i (x i)) * f x) = _ from sum_product_pushWeight w point f,
    show (∑ x, (∏ i, m i (x i)) * v x) = _ from sum_product_pushWeight w point v] at hmixed
  exact hmixed.trans_le (by
    dsimp only [v, point, c]
    rw [sum_product_squares w hw1 z])

/-- The sum of the arm variances in the winner's bias bound. -/
noncomputable def totalVariance {Ω : Type} [MeasurableSpace Ω] {M : ℕ}
    (P : Measure Ω) (Z : Fin M → Ω → ℝ) : ℝ :=
  ∑ i : Fin M, ProbabilityTheory.variance (Z i) P

/-- The expected pointwise maximum of the real arms. -/
noncomputable def winnerBias {Ω : Type} [MeasurableSpace Ω] {M : ℕ}
    (P : Measure Ω) (Z : Fin M → Ω → ℝ) : ℝ :=
  ∫ ω, sSup (Set.range (fun i : Fin M => Z i ω)) ∂P

/-- The sharp independent-arm constant in Theorem 3. -/
noncomputable def sharpConstant (M : ℕ) : ℝ :=
  Real.sqrt (((M : ℝ) - 1) / (2 * (M : ℝ)))

/-- The deterministic-arm necessity question of Viakhirev, Borodin and Mkrtchian,
Section 7 and Appendix D.5, with positive total variance. -/
def claim : Prop :=
  ∀ (M : ℕ), 2 ≤ M →
    ∀ (Ω : Type) [_mΩ : MeasurableSpace Ω] (P : Measure Ω),
      IsProbabilityMeasure P →
      ∀ (Z : Fin M → Ω → ℝ),
        (∀ i : Fin M, MemLp (Z i) 2 P) →
        (∀ i : Fin M, (∫ ω, Z i ω ∂P) = 0) →
        iIndepFun Z P →
        0 < totalVariance P Z →
        winnerBias P Z = sharpConstant M * Real.sqrt (totalVariance P Z) →
        ∃ i : Fin M, ∀ᵐ ω ∂P, Z i ω = 0

/-- Equality in the sharp independent winner's bias bound forces an almost surely zero arm. -/
theorem result : claim := by
  intro M hM Ω _ P hP Z hZ hcenter hind _hV heq
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hM
  obtain ⟨k, w, z, hw, hw1, hz, hvar, hzero, hmax⟩ :=
    finite_independent_max_moments hM P Z hZ hcenter hind
  classical
  by_contra hnone
  have hpos (i : Fin (n + 2)) : 0 < ∑ j, w i j * (z i j)^2 :=
    lt_of_le_of_ne (Finset.sum_nonneg fun j _ => mul_nonneg (hw i j) (sq_nonneg _))
      (Ne.symm fun h => hnone ⟨i, (hzero i).mp h⟩)
  have hstrict := finite_centered_product_mean_lt w z hw hw1 hz hpos
  have hc : Real.sqrt (G (n + 1)) = sharpConstant (n + 2) := by
    unfold G sharpConstant
    push_cast
    congr 2 <;> ring
  rw [hmax, hc] at hstrict
  simp_rw [hvar] at hstrict
  exact hstrict.ne heq

#print axioms result

#print axioms finite_independent_max_moments


#print axioms strictness_transfer_centered_product_mixture
#print axioms finite_product_mean_lt_of_centered_mixture
#print axioms finite_max_marginal_moments
#print axioms two_point_product_mean_max_lt
#print axioms two_point_product_mean_max_with_zero_le
#print axioms finite_centered_two_point_mixture

end
end D5.Probability.Extremal.WinnersBiasDeterministicArm
