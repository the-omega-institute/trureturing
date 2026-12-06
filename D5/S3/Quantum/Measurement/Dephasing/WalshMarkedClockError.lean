/- GID: D5/S3/Quantum/Measurement/Dephasing/WalshMarkedClockError
   generality: G
   mirror-B: D5/B/S3/Quantum/Measurement/Dephasing/WalshMarkedClockError
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp conditional Walsh clock whitening with an independent binary mark. -/

import D5.S3.Quantum.Measurement.Dephasing.WalshClockChannelGap

/-! Conditioning on a successful operation selected by a noisy spin mark. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix
open scoped Matrix BigOperators ComplexOrder
open D5.S3.Quantum.Foundation.FiniteTraceDistance (traceNorm traceNorm_nonneg traceNorm_eq_max_re_tr_U traceNorm_sub_orthogonal)
open D5.S3.Quantum.Foundation.FiniteKrausChannel (finite_kraus_quantum_channel)
open D5.S3.Quantum.Foundation.FiniteStateChannel (QuantumChannel)
open D5.S3.Quantum.Measurement.Dephasing.WalshClockChannelGap (pinched target wrongWeight)

namespace D5.S3.Quantum.Measurement.Dephasing.WalshMarkedClockError

noncomputable section

private abbrev Spin := Fin 2
private abbrev Label := Spin × Fin 4
private abbrev Op := Matrix Label Label ℂ
private abbrev Branch := Op →ₗ[ℂ] Op

private def labelProjector (a : Label) : Op := diagonal fun i => if i = a then 1 else 0

private def markProbability (k : ℝ) (s m : Spin) : ℝ :=
  if s = m then (1 + k) / 2 else (1 - k) / 2

private def inputMass (η : ℝ) (a x : Label) : ℝ :=
  η / 8 + if a = x then 1 - η else 0

/-- The sum of successful branches, weighted by the independent mark probabilities. -/
def markedOutput (η k : ℝ) (Φ : Spin → Branch) (a : Label) : Op :=
  ∑ m, ((markProbability k a.1 m : ℝ) : ℂ) • Φ m (pinched η a)

/-- The minimum worst-label conditional trace distance. -/
def markedGap (η k : ℝ) : ℝ :=
  3 * (η / 8) * max (1 - η - k) 0 / ((2 - η) * (1 + k))

private def opp (a y : Label) : Prop := a.1 ≠ y.1
private instance (a y : Label) : Decidable (opp a y) := by unfold opp; infer_instance

private def miss (a y : Label) : Prop := a.1 = y.1 ∧ a.2 ≠ y.2
private instance (a y : Label) : Decidable (miss a y) := by unfold miss; infer_instance

private def effect (c : ℝ) (a y : Label) : ℝ :=
  (if miss a y then 1 else 0) + (if opp a y then c else 0)

private def coeff (η k : ℝ) : ℝ := 6 * (η / 8) * k / (1 + k)

private def readout (c : ℝ) (a : Label) (A : Op) : ℝ :=
  ∑ y, effect c a y * (A y y).re

private theorem event_le_half_traceNorm (event : Label → Prop) [DecidablePred event]
    (A : Op) (hA : (trace A).re = 0) :
    (∑ y, if event y then (A y y).re else 0) ≤ traceNorm A / 2 := by
  let reflection : Op := diagonal fun i => if event i then 1 else -1
  have hu : reflection ∈ unitaryGroup Label ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
    simp only [reflection, diagonal_conjTranspose, diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst j
      by_cases he : event i <;> simp [he]
    · simp [h]
  have ht : (trace (reflection * A)).re =
      2 * (∑ y, if event y then (A y y).re else 0) - (trace A).re := by
    simp only [reflection, trace, diag, diagonal_mul, Complex.re_sum]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : event i <;> simp [hi]
    ring
  have h := (traceNorm_eq_max_re_tr_U A).2 ⟨⟨reflection, hu⟩, rfl⟩
  change (trace (reflection * A)).re ≤ traceNorm A at h
  rw [ht, hA, sub_zero] at h
  linarith

private theorem readout_le_half_traceNorm (c : ℝ) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    (a : Label) (A : Op) (hA : (trace A).re = 0) :
    readout c a A ≤ traceNorm A / 2 := by
  have h₀ := event_le_half_traceNorm (miss a) A hA
  have h₁ := event_le_half_traceNorm (fun y => miss a y ∨ opp a y) A hA
  have heq : readout c a A =
      (1 - c) * (∑ y, if miss a y then (A y y).re else 0) +
      c * (∑ y, if miss a y ∨ opp a y then (A y y).re else 0) := by
    unfold readout
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hm : miss a y
    · have ho : ¬ opp a y := by intro h; exact h hm.1
      simp [effect, hm, ho]
      ring
    · by_cases ho : opp a y <;> simp [effect, hm, ho]
  rw [heq]
  nlinarith [mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hc₁),
    mul_le_mul_of_nonneg_left h₁ hc₀]

private theorem pinched_as_sum (η : ℝ) (a : Label) :
    pinched η a = ∑ x, ((inputMass η a x : ℝ) : ℂ) • labelProjector x := by
  change (1 - (η : ℂ)) • labelProjector a + ((η : ℂ) / 8) • 1 = _
  ext i j
  by_cases hij : i = j
  · subst j
    rw [Matrix.sum_apply]
    simp [labelProjector, inputMass, Matrix.smul_apply, smul_eq_mul, eq_comm]
    split <;> push_cast <;> ring
  · simp [labelProjector, Matrix.sum_apply, Matrix.smul_apply, hij]

private theorem diagonal_output (η k : ℝ) (Φ : Spin → Branch) (a y : Label) :
    (markedOutput η k Φ a y y).re =
      ∑ m, ∑ x, markProbability k a.1 m * inputMass η a x *
        (Φ m (labelProjector x) y y).re := by
  unfold markedOutput
  simp only [Matrix.sum_apply, Complex.re_sum, Matrix.smul_apply, smul_eq_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  apply Finset.sum_congr rfl
  intro m _
  rw [pinched_as_sum]
  simp only [map_sum, map_smul, Matrix.sum_apply, Complex.re_sum, Matrix.smul_apply,
    smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

private theorem mark_effect_support (η k : ℝ) (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1)
    (hk₀ : 0 ≤ k) (hk₁ : k ≤ 1) (m : Spin) (x y : Label) :
    0 ≤ ∑ a, (effect (coeff η k) a y - (3 * wrongWeight η + coeff η k / 2 +
        3 * (η / 8) * (1 - η - k) / ((2 - η) * (1 + k)))) *
      (markProbability k a.1 m * inputMass η a x) := by
  have hη₂ : 0 < 2 - η := by linarith
  have hk₂ : 0 < 1 + k := by linarith
  have hb (a : Label) : 0 ≤ markProbability k a.1 m := by
    unfold markProbability
    split <;> linarith
  have hcoeff : 3 * wrongWeight η + coeff η k / 2 +
        3 * (η / 8) * (1 - η - k) / ((2 - η) * (1 + k)) = 3 * (η / 8) := by
    unfold wrongWeight coeff
    field_simp
    ring
  rw [hcoeff]
  let r := markProbability k x.1 m
  let p := markProbability k y.1 m
  have hps : (∑ a : Label, markProbability k a.1 m) = 4 := by
    fin_cases m <;> simp [markProbability, Fintype.sum_prod_type, Fin.sum_univ_succ] <;> ring
  have hwhite : (∑ a : Label, effect (coeff η k) a y * markProbability k a.1 m) =
      3 * p + 4 * (1 - p) * coeff η k := by
    rcases y with ⟨s, v⟩
    fin_cases m <;> fin_cases s <;> fin_cases v <;>
      simp [p, effect, miss, opp, markProbability, Fintype.sum_prod_type, Fin.sum_univ_succ] <;> ring
  have hsplit : (∑ a : Label, (effect (coeff η k) a y - 3 * (η / 8)) *
        (markProbability k a.1 m * inputMass η a x)) =
      (η / 8) * (3 * p + 4 * (1 - p) * coeff η k - 3 * (η / 8) * 4) +
      (effect (coeff η k) x y - 3 * (η / 8)) * r * (1 - η) := by
    rw [← hwhite, ← hps]
    simp only [inputMass]
    have hpoint (a : Label) :
        (effect (coeff η k) a y - 3 * (η / 8)) *
            (markProbability k a.1 m * (η / 8 + if a = x then 1 - η else 0)) =
        (η / 8) * (effect (coeff η k) a y * markProbability k a.1 m -
          3 * (η / 8) * markProbability k a.1 m) +
        if a = x then (effect (coeff η k) x y - 3 * (η / 8)) * r * (1 - η) else 0 := by
      by_cases ha : a = x
      · subst a
        simp [r]
        ring
      · simp [ha]
        ring
    simp only [hpoint, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    simp
  rw [hsplit]
  have hfloor : (if opp x y then coeff η k else 0) ≤ effect (coeff η k) x y := by
    unfold effect
    by_cases hm : miss x y <;> simp [hm]
  refine le_trans (b := (η / 8) * (3 * p + 4 * (1 - p) * coeff η k - 3 * (η / 8) * 4) +
    ((if opp x y then coeff η k else 0) - 3 * (η / 8)) * r * (1 - η)) ?_ ?_
  swap
  · exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (sub_le_sub_right hfloor _) (hb x)) (sub_nonneg.mpr hη₁))
  rcases x with ⟨s, t⟩
  rcases y with ⟨u, v⟩
  have hmul (z : ℝ) (hz : 0 ≤ z) : 0 ≤ η * k * z :=
    mul_nonneg (mul_nonneg hη₀ hk₀) hz
  fin_cases m <;> fin_cases s <;> fin_cases u <;>
    simp [p, r, opp, coeff, markProbability] <;>
      (field_simp; nlinarith [hmul η hη₀, hmul (2 - η) hη₂.le])


private theorem target_readouts (η : ℝ) (hη : η < 1) (c : ℝ) (a : Label) :
    (trace (target η a)).re = 1 ∧ readout c a (target η a) = 3 * wrongWeight η + c / 2 := by
  have hden : 2 - η ≠ 0 := by linarith
  have hdiag (y : Label) : (target η a y y).re =
      if y = a then (8 - 7 * η) / (8 * (2 - η))
      else if miss a y then wrongWeight η else 1 / 8 := by
    rw [target, diagonal_apply_eq]
    change (if y = a then (((8 - 7 * η) / (8 * (2 - η)) : ℝ) : ℂ)
      else if miss a y then (wrongWeight η : ℂ) else 1 / 8).re = _
    by_cases he : y = a
    · rw [ite_eq_left he, ite_eq_left he, Complex.ofReal_re]
    · by_cases hm : miss a y <;> norm_num [he, hm, Complex.div_re]
  constructor
  · simp only [trace, diag, Complex.re_sum, hdiag]
    rcases a with ⟨s, t⟩
    fin_cases s <;> fin_cases t <;>
      simp [miss, wrongWeight, Fintype.sum_prod_type, Fin.sum_univ_succ] <;>
      (field_simp; ring)
  · unfold readout
    simp only [hdiag]
    rcases a with ⟨s, t⟩
    fin_cases s <;> fin_cases t <;>
      simp [effect, miss, opp, Fintype.sum_prod_type, Fin.sum_univ_succ] <;> ring

private theorem summed_readout_nonneg (η k : ℝ) (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1)
    (hk₀ : 0 ≤ k) (hk₁ : k ≤ 1) (Φ : Spin → Branch)
    (hpos : ∀ m (A : Op), A.PosSemidef → (Φ m A).PosSemidef) :
    0 ≤ ∑ a, ∑ y, (effect (coeff η k) a y - (3 * wrongWeight η + coeff η k / 2 +
        3 * (η / 8) * (1 - η - k) / ((2 - η) * (1 + k)))) * (markedOutput η k Φ a y y).re := by
  let f := fun (a y : Label) (m : Spin) (x : Label) =>
    (effect (coeff η k) a y - (3 * wrongWeight η + coeff η k / 2 +
        3 * (η / 8) * (1 - η - k) / ((2 - η) * (1 + k)))) *
      (markProbability k a.1 m * inputMass η a x * (Φ m (labelProjector x) y y).re)
  simp only [diagonal_output, Finset.mul_sum]
  change 0 ≤ ∑ a, ∑ y, ∑ m, ∑ x, f a y m x
  have hreorder : (∑ a, ∑ y, ∑ m, ∑ x, f a y m x) =
      ∑ y, ∑ m, ∑ x, ∑ a, f a y m x := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro m _
    exact Finset.sum_comm
  rw [hreorder]
  apply Finset.sum_nonneg
  intro y _
  apply Finset.sum_nonneg
  intro m _
  apply Finset.sum_nonneg
  intro x _
  have hx : (labelProjector x).PosSemidef := by
    apply PosSemidef.diagonal
    intro i
    by_cases hi : i = x <;> simp [hi]
  have hy : 0 ≤ (Φ m (labelProjector x) y y).re := (hpos m _ hx).diag_nonneg.1
  have hf (a : Label) : f a y m x =
      ((effect (coeff η k) a y - (3 * wrongWeight η + coeff η k / 2 +
        3 * (η / 8) * (1 - η - k) / ((2 - η) * (1 + k)))) *
        (markProbability k a.1 m * inputMass η a x)) * (Φ m (labelProjector x) y y).re := by
    unfold f
    ring
  simp only [hf, ← Finset.sum_mul]
  exact mul_nonneg (mark_effect_support η k hη₀ hη₁ hk₀ hk₁ m x y) hy

/-- Mark-conditioned positive branches obey the sharp success-weighted error bound. -/
theorem walsh_marked_clock_lower (η k : ℝ) (hη₀ : 0 < η) (hη₁ : η < 1)
    (hk₀ : 0 ≤ k) (hk₁ : k ≤ 1) (Φ : Spin → Branch)
    (hpos : ∀ m (A : Op), A.PosSemidef → (Φ m A).PosSemidef) :
    markedGap η k * (∑ a, (trace (markedOutput η k Φ a)).re) ≤
      ∑ a, traceNorm (markedOutput η k Φ a -
        ((trace (markedOutput η k Φ a)).re : ℂ) • target η a) / 2 := by
  by_cases hbelow : 0 < 1 - η - k
  · let gap := 3 * (η / 8) * (1 - η - k) / ((2 - η) * (1 + k))
    have hgap : markedGap η k = gap := by simp [markedGap, gap, max_eq_left hbelow.le]
    have hc₀ : 0 ≤ coeff η k := by unfold coeff; positivity
    have hc₁ : coeff η k ≤ 1 := by
      unfold coeff
      apply (div_le_iff₀ (by linarith : 0 < 1 + k)).mpr
      nlinarith [mul_nonneg hk₀ (sub_nonneg.mpr hη₁.le)]
    let targetWeight := 3 * wrongWeight η + coeff η k / 2
    let out := markedOutput η k Φ
    have hread (a : Label) :
        (∑ y, (effect (coeff η k) a y - (targetWeight + gap)) * (out a y y).re) =
          readout (coeff η k) a (out a) - (trace (out a)).re * targetWeight -
            gap * (trace (out a)).re := by
      simp only [readout, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, trace, diag,
        Complex.re_sum]
      ring
    have hsum := summed_readout_nonneg η k hη₀.le hη₁.le hk₀ hk₁ Φ hpos
    change 0 ≤ ∑ a, ∑ y, (effect (coeff η k) a y - (targetWeight + gap)) * (out a y y).re at hsum
    simp only [hread, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
    have hrow (a : Label) : readout (coeff η k) a (out a) - (trace (out a)).re * targetWeight ≤
        traceNorm (out a - ((trace (out a)).re : ℂ) • target η a) / 2 := by
      obtain ⟨ht, hd⟩ := target_readouts η hη₁ (coeff η k) a
      let success := (trace (out a)).re
      let error := out a - (success : ℂ) • target η a
      have htrace : (trace error).re = 0 := by
        simp [error, trace_sub, trace_smul, Complex.mul_re, ht, success]
      have he : readout (coeff η k) a error = readout (coeff η k) a (out a) - success * targetWeight := by
        unfold error
        simp only [readout, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.sub_re,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_sub,
          Finset.sum_sub_distrib]
        have hs : (∑ y, effect (coeff η k) a y * (success * (target η a y y).re)) =
            success * readout (coeff η k) a (target η a) := by
          rw [readout, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro y _
          ring
        rw [hs, hd]
      have hl := readout_le_half_traceNorm (coeff η k) hc₀ hc₁ a error htrace
      rw [he] at hl
      exact hl
    rw [hgap]
    change gap * (∑ a, (trace (out a)).re) ≤ _
    refine le_trans ?_ (Finset.sum_le_sum fun a _ => hrow a)
    rw [Finset.sum_sub_distrib]
    linarith
  · have hgap : markedGap η k = 0 := by simp [markedGap, max_eq_right (le_of_not_gt hbelow)]
    rw [hgap, zero_mul]
    exact Finset.sum_nonneg fun a _ => div_nonneg (traceNorm_nonneg _) (by norm_num)


end
end D5.S3.Quantum.Measurement.Dephasing.WalshMarkedClockError
