/- GID: D5/S3/Estimation/WinnersBiasDeterministicArm
   generality: G
   mirror-B: D5/B/S3/Estimation/WinnersBiasDeterministicArm
   mirror-E: none(waiver:analytic-proof)
   anchors: []
   utility: none
   digest: Strict winner's bias bound for independent nondegenerate centered two-point arms. -/

import OmegaBuild.Commands
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic

compile_only_with_mathlib

/-! # Strictness for centered two-point arms

The survival estimate uses the sum-of-squares identity in Appendix E of
Viakhirev, Borodin and Mkrtchian, arXiv:2610.31948v1. Its positive mixed term
gives strictness when the pivot has a nonempty tail. A pivot at the last arm
makes no contribution to the score but still contributes positive variance.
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

private theorem sqrt_armVariance_mul {p u : ℝ} (hp : 0 < p) (hq : p < 1) (hu : 0 < u) :
    Real.sqrt (armVariance p u) * Real.sqrt (p * (1 - p)) = p * u := by
  rw [← Real.sqrt_mul (armVariance_pos hp hq hu).le]
  have hid : armVariance p u * (p * (1 - p)) = (p * u)^2 := by
    unfold armVariance
    field_simp [(sub_pos.mpr hq).ne']
  rw [hid, Real.sqrt_sq (mul_nonneg hp.le hu.le)]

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
    (hp : ∀ i, 0 < p i) (hq : ∀ i, p i < 1) (hu : ∀ i, 0 < u i) :
    positiveScore p u ≤ Real.sqrt (varianceSum p u * energy p) := by
  induction n with
  | zero => simp [positiveScore, varianceSum, energy]
  | succ n ih =>
    let p' := fun i : Fin n => p i.succ
    let u' := fun i : Fin n => u i.succ
    have hp' : ∀ i, 0 < p' i := fun i => hp i.succ
    have hq' : ∀ i, p' i < 1 := fun i => hq i.succ
    have hu' : ∀ i, 0 < u' i := fun i => hu i.succ
    have he := energy_nonneg p' hp' hq'
    have hv := varianceSum_nonneg p' u' hp' hq' hu'
    rw [positiveScore, varianceSum, Fin.sum_univ_succ, energy]
    change p 0 * u 0 + (1 - p 0) * positiveScore p' u' ≤
      Real.sqrt ((armVariance (p 0) (u 0) + varianceSum p' u') *
        (p 0 * (1 - p 0) + (1 - p 0)^2 * energy p'))
    rw [← sqrt_armVariance_mul (hp 0) (hq 0) (hu 0)]
    refine (add_le_add_right (mul_le_mul_of_nonneg_left (ih p' u' hp' hq' hu')
      (sub_nonneg.mpr (hq 0).le)) _).trans ?_
    rw [Real.sqrt_mul hv]
    simpa only [one_mul, one_pow, add_comm] using
      (sqrt_step (r := 1) (q := 1 - p 0)
        (armVariance_pos (hp 0) (hq 0) (hu 0)).le hv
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
        (fun i => hu i.succ)
      change p 0 * u 0 * (1 - survival p') + (1 - p 0) * positiveScore p' u' < _
      rw [← sqrt_armVariance_mul (hp 0) (hq 0) (hu 0), mul_comm _ (1 - survival p')]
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
        rw [← sqrt_armVariance_mul (hp 0) (hq 0) (hu 0), Real.sqrt_mul hhead.le]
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
      have hs := positiveScore_le p' u' hp' hq' hu'
      change p 0 * u 0 * (1 - survival p') + (1 - p 0) * positiveScore p' u' < _
      rw [← sqrt_armVariance_mul (hp 0) (hq 0) (hu 0), mul_comm _ (1 - survival p')]
      refine (add_le_add_right (mul_le_mul_of_nonneg_left hs hq0.le) _).trans_lt ?_
      rw [Real.sqrt_mul hv.le, hV]
      refine (sqrt_step hhead.le hv.le hc.le he').trans_lt (Real.sqrt_lt_sqrt ?_ ?_)
      · positivity
      · exact mul_lt_mul_of_pos_left (by simpa only [mul_comm] using he) (by positivity)
    · change p 0 * u 0 + (1 - p 0) * branchScore p' u' j < _
      have hs := ih p' u' hp' hq' hu' j
      rw [← sqrt_armVariance_mul (hp 0) (hq 0) (hu 0)]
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
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
        (Finset.le_sup' (outcome p u b ∘ σ) (Finset.mem_univ (σ.symm i)))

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
  convert hb using 3 <;> ring

#print axioms two_point_product_mean_max_lt

end
end D5.Probability.Extremal.WinnersBiasDeterministicArm
