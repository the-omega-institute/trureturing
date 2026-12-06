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

/-- Total half trace-norm error weighted by each label's success trace. -/
def weightedMarkedError (η k : ℝ) (Φ : Spin → Branch) : ℝ :=
  ∑ a, traceNorm (markedOutput η k Φ a -
    ((trace (markedOutput η k Φ a)).re : ℂ) • target η a) / 2

/-- Mark-conditioned positive branches obey the sharp success-weighted error bound. -/
theorem walsh_marked_clock_lower (rates : ℝ × ℝ) (hη₀ : 0 < rates.1) (hη₁ : rates.1 < 1)
    (hk₀ : 0 ≤ rates.2) (hk₁ : rates.2 ≤ 1) (Φ : Spin → Branch)
    (hpos : ∀ m (A : Op), A.PosSemidef → (Φ m A).PosSemidef) :
    markedGap rates.1 rates.2 * (∑ a, (trace (markedOutput rates.1 rates.2 Φ a)).re) ≤
      weightedMarkedError rates.1 rates.2 Φ := by
  rcases rates with ⟨η, k⟩
  change 0 < η at hη₀
  change η < 1 at hη₁
  change 0 ≤ k at hk₀
  change k ≤ 1 at hk₁
  change markedGap η k * (∑ a, (trace (markedOutput η k Φ a)).re) ≤ weightedMarkedError η k Φ
  unfold weightedMarkedError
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

/-- A branch represented by Walsh outcome transitions. -/
private def measurePrepare (w : Label → Label → ℝ) : Branch :=
  ∑ x, ∑ y, (entryLinearMap ℂ ℂ x x).smulRight ((w x y : ℂ) • single y y 1)

private theorem measurePrepare_entry (w : Label → Label → ℝ) (A : Op) (y z : Label) :
    measurePrepare w A y z = if y = z then ∑ x, (w x y : ℂ) * A x x else 0 := by
  by_cases h : y = z
  · subst z
    simp [measurePrepare, Matrix.sum_apply, LinearMap.sum_apply, single, smul_eq_mul, mul_comm]
  · have hn (x : Label) : ¬ (x = y ∧ x = z) := fun ⟨hy, hz⟩ => h (hy.symm.trans hz)
    simp [measurePrepare, Matrix.sum_apply, LinearMap.sum_apply, single, smul_eq_mul, hn, h]

private theorem measure_prepare_instrument (w : Label → Label → ℝ)
    (hw₀ : ∀ x y, 0 ≤ w x y) (hw₁ : ∀ x, ∑ y, w x y ≤ 1) :
    ∃ C : QuantumChannel Label (Option Label), ∀ (A : Op) y z,
      CStarMatrix.ofMatrix.symm (C.toCompletelyPositiveMap (CStarMatrix.ofMatrix A))
        (some y) (some z) = measurePrepare w A y z := by
  let complete : Label → Option Label → ℝ := fun x y => y.elim (1 - ∑ z, w x z) (w x)
  have hnonneg (x : Label) (y : Option Label) : 0 ≤ complete x y := by
    cases y with
    | none => exact sub_nonneg.mpr (hw₁ x)
    | some y => exact hw₀ x y
  have hcomplete (x : Label) : ∑ y, complete x y = 1 := by
    simp [Fintype.sum_option, complete]
  let K : Label × Option Label → Matrix (Option Label) Label ℂ := fun xy =>
    single xy.2 xy.1 (Real.sqrt (complete xy.1 xy.2) : ℂ)
  have hweight (x : Label) (y : Option Label) :
      (Real.sqrt (complete x y) : ℂ) * (Real.sqrt (complete x y) : ℂ) =
        (complete x y : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hnonneg x y)]
  have hgram : (∑ xy, (K xy)ᴴ * K xy) = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [K, conjTranspose_single, Complex.star_def, Complex.conj_ofReal,
      single_mul_single_same, hweight]
    calc
      _ = ∑ x : Label, single x x (1 : ℂ) := by
        apply Finset.sum_congr rfl
        intro x _
        ext i j
        by_cases hi : x = i ∧ x = j
        · simp only [Matrix.sum_apply, single, of_apply, ite_eq_left hi,
            ← Complex.ofReal_sum, hcomplete, Complex.ofReal_one]
        · simp [single, Matrix.sum_apply, hi]
      _ = _ := Matrix.sum_single_one
  obtain ⟨C, hC⟩ := finite_kraus_quantum_channel K hgram
  refine ⟨C, ?_⟩
  intro A y z
  rw [hC, measurePrepare_entry]
  have hK (x : Label) (j : Option Label) :
      K (x, j) * A * (K (x, j))ᴴ = single j j ((complete x j : ℂ) * A x x) := by
    simp only [K, conjTranspose_single, Complex.star_def, Complex.conj_ofReal,
      single_mul_mul_single]
    have hs : (Real.sqrt (complete x j) : ℂ) * A x x *
        (Real.sqrt (complete x j) : ℂ) = (complete x j : ℂ) * A x x := by
      rw [mul_right_comm, hweight]
    rw [hs]
  rw [Fintype.sum_prod_type]
  simp only [hK, Matrix.sum_apply]
  by_cases h : y = z
  · subst z
    simp [single, complete]
  · have hn (x : Label) : ¬ (x = y ∧ x = z) := fun ⟨hy, hz⟩ => h (hy.symm.trans hz)
    simp [single, hn, h]

private def retainProb (η k : ℝ) : ℝ := |1 - η - k| / (1 - η + k)

private def successWeights (η k : ℝ) (m : Spin) (x y : Label) : ℝ :=
  if x.1 ≠ m then
    if y = x then 1 else 0
  else if k < 1 - η then
    if x.1 ≠ y.1 then retainProb η k / 4 else 0
  else if y = x then retainProb η k else 0

private theorem retainProb_bounds (η k : ℝ) (hη : η < 1) (hk : 0 ≤ k) :
    0 ≤ retainProb η k ∧ retainProb η k ≤ 1 := by
  have h : 0 < 1 - η + k := by linarith
  constructor
  · exact div_nonneg (abs_nonneg _) h.le
  · unfold retainProb
    rw [div_le_one h, abs_le]
    constructor <;> linarith

private theorem successWeights_nonneg (η k : ℝ) (hη : η < 1) (hk : 0 ≤ k)
    (m : Spin) (x y : Label) : 0 ≤ successWeights η k m x y := by
  have ha := (retainProb_bounds η k hη hk).1
  unfold successWeights
  split_ifs <;> positivity

private theorem successWeights_total (η k : ℝ) (hη : η < 1) (hk : 0 ≤ k)
    (m : Spin) (x : Label) : ∑ y, successWeights η k m x y ≤ 1 := by
  have ha := (retainProb_bounds η k hη hk).2
  by_cases hm : x.1 ≠ m
  · simp [successWeights, hm]
  · by_cases hflip : k < 1 - η
    · have he : x.1 = m := not_ne_iff.mp hm
      subst m
      rcases x with ⟨s, t⟩
      fin_cases s <;> simp [successWeights, hflip, Fintype.sum_prod_type, Fin.sum_univ_succ] <;>
        linarith
    · simp [successWeights, hm, hflip, ha]

/-- Read the Walsh basis and condition on accepting the prepared output. -/
def attainingBranch (η k : ℝ) (m : Spin) : Branch := measurePrepare (successWeights η k m)

private theorem input_spin_mass (η : ℝ) (a : Label) (s : Spin) :
    ∑ t : Fin 4, inputMass η a (s, t) = η / 2 + if a.1 = s then 1 - η else 0 := by
  rcases a with ⟨u, v⟩
  by_cases h : u = s
  · subst u
    simp [inputMass, Finset.sum_add_distrib, eq_comm]
    ring
  · simp [inputMass, h, Prod.ext_iff]
    ring

private def acceptedMass (η k : ℝ) (a y : Label) : ℝ :=
  ∑ m : Spin, markProbability k a.1 m * ∑ x : Label,
    inputMass η a x * successWeights η k m x y

private theorem attainer_entry (η k : ℝ) (a y z : Label) :
    markedOutput η k (attainingBranch η k) a y z =
      if y = z then (acceptedMass η k a y : ℂ) else 0 := by
  have hentry (x : Label) : pinched η a x x = (inputMass η a x : ℂ) := by
    change ((1 - (η : ℂ)) • labelProjector a + ((η : ℂ) / 8) • (1 : Op)) x x = _
    by_cases hx : x = a
    · subst x
      simp [labelProjector, inputMass, add_comm]
    · simp [labelProjector, inputMass, hx, Ne.symm hx]
  by_cases hz : y = z
  · subst z
    simp [markedOutput, attainingBranch, Matrix.sum_apply, measurePrepare_entry, hentry,
      acceptedMass, Complex.ofReal_sum, Complex.ofReal_mul, mul_comm]
  · simp [markedOutput, attainingBranch, Matrix.sum_apply, measurePrepare_entry, hz]

private theorem branch_mass_formula (η k : ℝ) (a y : Label) (m : Spin) :
    (∑ x : Label, inputMass η a x * successWeights η k m x y) =
      (if y.1 ≠ m then inputMass η a y else 0) +
      (if k < 1 - η then
        if y.1 ≠ m then retainProb η k / 4 *
          (η / 2 + if a.1 = m then 1 - η else 0) else 0
      else if y.1 = m then retainProb η k * inputMass η a y else 0) := by
  rw [Fintype.sum_prod_type]
  rcases y with ⟨u, v⟩
  have htotal (s : Spin) :
      ∑ t : Fin 4, inputMass η a (s, t) * (retainProb η k / 4) =
        (η / 2 + if a.1 = s then 1 - η else 0) * (retainProb η k / 4) := by
    rw [← Finset.sum_mul, input_spin_mass]
  by_cases hflip : k < 1 - η
  · fin_cases m <;> fin_cases u <;>
      simp [successWeights, hflip, Fin.sum_univ_two, mul_ite, htotal] <;> ring
  · fin_cases m <;> fin_cases u <;>
      simp [successWeights, hflip, Fin.sum_univ_two, mul_ite] <;> ring

private theorem accepted_mass_formula (η k : ℝ) (a y : Label) :
    acceptedMass η k a y =
      if k < 1 - η then
        if y.1 = a.1 then
          (1 - k) / 2 * (inputMass η a y + retainProb η k * (η / 8))
        else (1 + k) / 2 * (η / 8 + retainProb η k / 4 * (1 - η / 2))
      else if y.1 = a.1 then
        ((1 - k) / 2 + (1 + k) / 2 * retainProb η k) * inputMass η a y
      else ((1 + k) / 2 + (1 - k) / 2 * retainProb η k) * (η / 8) := by
  unfold acceptedMass
  simp only [branch_mass_formula]
  rcases a with ⟨s, t⟩
  rcases y with ⟨u, v⟩
  fin_cases s <;> fin_cases u <;> by_cases hflip : k < 1 - η <;>
    simp [hflip, markProbability, Fin.sum_univ_two, inputMass] <;> ring_nf <;> simp

/-- Uniform success of the explicit attaining protocol. -/
def attainingWeight (η k : ℝ) : ℝ :=
  if k < 1 - η then (1 - η) * (1 - k ^ 2) / (1 - η + k)
  else k * (1 - (1 - η) ^ 2) / (1 - η + k)

private def targetMass (η : ℝ) (a y : Label) : ℝ :=
  if y = a then (8 - 7 * η) / (8 * (2 - η))
  else if miss a y then wrongWeight η else 1 / 8

private theorem target_entry (η : ℝ) (a y z : Label) :
    target η a y z = if y = z then (targetMass η a y : ℂ) else 0 := by
  by_cases h : y = z
  · subst z
    simp only [ite_true, target, diagonal_apply_eq]
    change (if y = a then (((8 - 7 * η) / (8 * (2 - η)) : ℝ) : ℂ)
      else if miss a y then (wrongWeight η : ℂ) else 1 / 8) = _
    by_cases he : y = a
    · simp [targetMass, he]
    · by_cases hm : miss a y <;> simp [targetMass, he, hm]
  · simp [target, diagonal_apply_ne, h]

private def missExcess (η k : ℝ) : ℝ := attainingWeight η k * markedGap η k / 3

private theorem accepted_mass_deviation (η k : ℝ) (hη : η < 1) (hk : 0 ≤ k)
    (a y : Label) :
    acceptedMass η k a y = attainingWeight η k * targetMass η a y +
      (if miss a y then missExcess η k else if y = a then -3 * missExcess η k else 0) := by
  have hden : 1 - η + k ≠ 0 := by linarith
  have hden' : 2 - η ≠ 0 := by linarith
  have hden'' : 1 + k ≠ 0 := by linarith
  rw [accepted_mass_formula]
  by_cases he : y = a
  · subst y
    by_cases hflip : k < 1 - η
    · have h : 0 < 1 - η - k := by linarith
      simp [hflip, miss, targetMass, missExcess, attainingWeight, markedGap, retainProb,
        abs_of_pos h, max_eq_left h.le, inputMass]
      field_simp
      ring
    · have h : 1 - η - k ≤ 0 := by linarith
      simp [hflip, miss, targetMass, missExcess, attainingWeight, markedGap, retainProb,
        abs_of_nonpos h, max_eq_right h, inputMass]
      field_simp
      ring
  · have he' : a ≠ y := Ne.symm he
    by_cases hs : y.1 = a.1
    · have hm : miss a y := ⟨hs.symm, fun h => he (Prod.ext hs h.symm)⟩
      by_cases hflip : k < 1 - η
      · have h : 0 < 1 - η - k := by linarith
        simp [hflip, hm, hs, targetMass, missExcess, attainingWeight, markedGap, retainProb,
          abs_of_pos h, max_eq_left h.le, inputMass, he, he', wrongWeight]
        field_simp
        ring
      · have h : 1 - η - k ≤ 0 := by linarith
        simp [hflip, hm, hs, targetMass, missExcess, attainingWeight, markedGap, retainProb,
          abs_of_nonpos h, max_eq_right h, inputMass, he, he', wrongWeight]
        field_simp
        ring
    · have hm : ¬ miss a y := fun h => hs h.1.symm
      by_cases hflip : k < 1 - η
      · have h : 0 < 1 - η - k := by linarith
        simp [hflip, hm, hs, targetMass, attainingWeight, retainProb, abs_of_pos h, he]
        field_simp
        ring
      · have h : 1 - η - k ≤ 0 := by linarith
        simp [hflip, hm, hs, targetMass, attainingWeight, retainProb, abs_of_nonpos h, he]
        field_simp
        ring

private theorem attainingWeight_pos (η k : ℝ) (hη₀ : 0 < η) (hη₁ : η < 1)
    (hk₀ : 0 ≤ k) : 0 < attainingWeight η k := by
  have hden : 0 < 1 - η + k := by linarith
  unfold attainingWeight
  split
  · apply div_pos _ hden
    apply mul_pos (by linarith)
    have h₁ : 0 < 1 - k := by linarith
    have h₂ : 0 < 1 + k := by linarith
    nlinarith [mul_pos h₁ h₂]
  · apply div_pos _ hden
    apply mul_pos (by linarith [le_of_not_gt ‹¬ k < 1 - η›])
    nlinarith [mul_pos hη₀ (by linarith : 0 < 2 - η)]

/-- Success-weighted error of the attaining branch on the chosen Walsh input. -/
def attainingError (η k : ℝ) (a : Label) : ℝ :=
  let Y := markedOutput η k (attainingBranch η k) a
  traceNorm (Y - ((trace Y).re : ℂ) • target η a) / 2

/-- The explicit instrument attains the marked error with positive uniform success. -/
theorem walsh_marked_clock_attained (η k : ℝ) (hη₀ : 0 < η) (hη₁ : η < 1)
    (hk₀ : 0 ≤ k) :
    (∀ m : Spin, ∃ C : QuantumChannel Label (Option Label), ∀ (A : Op) y z,
      CStarMatrix.ofMatrix.symm (C.toCompletelyPositiveMap (CStarMatrix.ofMatrix A))
        (some y) (some z) = attainingBranch η k m A y z) ∧
    0 < attainingWeight η k ∧
    (∀ a : Label, (trace (markedOutput η k (attainingBranch η k) a)).re = attainingWeight η k) ∧
    attainingError η k = fun _ => attainingWeight η k * markedGap η k := by
  have hrows (a : Label) :
      (trace (markedOutput η k (attainingBranch η k) a)).re = attainingWeight η k ∧
      attainingError η k a = attainingWeight η k * markedGap η k := by
    let Y := markedOutput η k (attainingBranch η k) a
    let p := attainingWeight η k
    let d := missExcess η k
    have hgap : 0 ≤ markedGap η k := by
      unfold markedGap
      exact div_nonneg (mul_nonneg (by positivity) (le_max_right _ _))
        (mul_nonneg (by linarith) (by positivity))
    have hd : 0 ≤ d := div_nonneg
      (mul_nonneg (attainingWeight_pos η k hη₀ hη₁ hk₀).le hgap) (by norm_num)
    let P : Op := diagonal fun y => if miss a y then (d : ℂ) else 0
    let N : Op := diagonal fun y => if y = a then ((3 * d : ℝ) : ℂ) else 0
    have hp : P.PosSemidef := by
      apply PosSemidef.diagonal
      intro i
      by_cases h : miss a i <;> simp [h, hd]
    have hn : N.PosSemidef := by
      apply PosSemidef.diagonal
      intro i
      have hnd : (0 : ℂ) ≤ ((3 * d : ℝ) : ℂ) := by
        exact_mod_cast (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hd)
      by_cases h : i = a
      · change (0 : ℂ) ≤ if i = a then ((3 * d : ℝ) : ℂ) else 0
        simpa only [ite_eq_left h] using hnd
      · simp [h]
    have horth : P * N = 0 := by
      change (diagonal fun y => if miss a y then (d : ℂ) else 0) *
        (diagonal fun y => if y = a then ((3 * d : ℝ) : ℂ) else 0) = 0
      rw [diagonal_mul_diagonal]
      ext i j
      by_cases he : i = j
      · subst j
        by_cases h : i = a
        · subst i
          simp [miss]
        · simp [h]
      · simp [he]
    have htraceP : (trace P).re = 3 * d := by
      simp only [P, trace_diagonal, Complex.re_sum]
      rcases a with ⟨s, t⟩
      fin_cases s <;> fin_cases t <;>
        simp [miss, Fintype.sum_prod_type, Fin.sum_univ_succ] <;> ring
    have htraceN : (trace N).re = 3 * d := by
      simp [N, trace_diagonal]
    have hY : Y = (p : ℂ) • target η a + (P - N) := by
      ext i j
      change markedOutput η k (attainingBranch η k) a i j = _
      rw [attainer_entry]
      by_cases he : i = j
      · subst j
        simp only [ite_true, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
          smul_eq_mul, target_entry, P, N, diagonal_apply_eq]
        have h := accepted_mass_deviation η k hη₁ hk₀ a i
        rw [h]
        by_cases hi : i = a
        · subst i
          simp [miss, p, d]
        · by_cases hm : miss a i <;> simp [hi, hm, p, d]
      · simp [P, N, he, target_entry]
    have ht := (target_readouts η hη₁ 0 a).1
    have htrace : (trace Y).re = p := by
      rw [hY, trace_add, trace_sub, trace_smul]
      simp [Complex.mul_re, ht, htraceP, htraceN]
    change (trace Y).re = p ∧ traceNorm (Y - ((trace Y).re : ℂ) • target η a) / 2 = _
    refine ⟨htrace, ?_⟩
    rw [htrace, hY, add_sub_cancel_left, traceNorm_sub_orthogonal P N hp hn horth,
      htraceP, htraceN]
    unfold d missExcess
    ring
  refine ⟨?_, attainingWeight_pos η k hη₀ hη₁ hk₀, fun a => (hrows a).1, ?_⟩
  · intro m
    exact measure_prepare_instrument (successWeights η k m)
      (successWeights_nonneg η k hη₁ hk₀ m) (successWeights_total η k hη₁ hk₀ m)
  · funext a
    exact (hrows a).2

end
end D5.S3.Quantum.Measurement.Dephasing.WalshMarkedClockError
