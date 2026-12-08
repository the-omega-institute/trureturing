/- GID: D5/S3/Quantum/QPECircularTailThreshold
   generality: G
   mirror-B: D5/B/S3/Quantum/QPECircularTailThreshold
   mirror-E: none(waiver:analytic-finite-register-proof)
   anchors: [mathlib/module/Mathlib.Analysis.Normed.Group.AddCircle]
   utility: none
   digest: Exact inclusive circular QPE thresholds for small windows and degenerate grids. -/

import D5.S3.Quantum.QPECircularTail
import Mathlib.Analysis.Normed.Group.AddCircle

/-! # Exact inclusive circular thresholds -/

noncomputable section
open scoped BigOperators
namespace QuantumPhaseEstimationGeneral

/-- Circular phase error for the specified inverse Fourier outcome. -/
def circularDistance (Q : ℕ) (θ : ℝ) (j : Fin Q) : ℝ :=
  ‖((θ - (j.val : ℝ) / Q : ℝ) : UnitAddCircle)‖

/-- Mass of the inclusive bad event from Appendix K.1. -/
def circularTail (n : ℕ) (θ ε : ℝ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ n) => ε ≤ circularDistance (2 ^ n) θ j),
    probability (2 ^ n) θ j

/-- Distance in grid units from the phase to the nearest grid point. -/
def foldedOffset (Q : ℕ) (θ : ℝ) : ℝ := ‖(((Q : ℝ) * θ : ℝ) : UnitAddCircle)‖

private lemma circle_int (z : ℤ) : ((z : ℝ) : UnitAddCircle) = 0 := by
  apply norm_eq_zero.mp
  simp [UnitAddCircle.norm_eq]

private lemma circle_sub_int (x : ℝ) (z : ℤ) :
    ((x - z : ℝ) : UnitAddCircle) = (x : UnitAddCircle) := by
  rw [AddCircle.coe_sub, circle_int, sub_zero]

private lemma mul_abs_of_nonneg {q x : ℝ} (hq : 0 ≤ q) :
    q * |x| = |q * x| := by rw [abs_mul, abs_of_nonneg hq]

private lemma scaled_distance (Q : ℕ) (hQ : 0 < Q) (θ : ℝ) (j : Fin Q) :
    (Q : ℝ) * circularDistance Q θ j =
      |(Q : ℝ) * θ - ((j.val : ℤ) + (Q : ℤ) * round (θ - (j.val : ℝ) / Q) : ℤ)| := by
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  rw [circularDistance, UnitAddCircle.norm_eq, mul_abs_of_nonneg hQ'.le]
  congr 1
  push_cast
  field_simp [hQ'.ne']
  ring

private lemma folded_le_scaled (Q : ℕ) (hQ : 0 < Q) (θ : ℝ) (j : Fin Q) :
    foldedOffset Q θ ≤ (Q : ℝ) * circularDistance Q θ j := by
  rw [foldedOffset, UnitAddCircle.norm_eq, scaled_distance Q hQ]
  exact round_le _ _

private lemma exists_nearest_scaled (Q : ℕ) (hQ : 0 < Q) (θ : ℝ) :
    ∃ j : Fin Q, (Q : ℝ) * circularDistance Q θ j = foldedOffset Q θ := by
  let k : ℤ := round ((Q : ℝ) * θ)
  let z : ℤ := k / Q
  have hQi : (0 : ℤ) < Q := by exact_mod_cast hQ
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hrem := Int.emod_nonneg k hQi.ne'
  have hlt := Int.emod_lt_of_pos k hQi
  let j : Fin Q := ⟨(k % Q).toNat, by omega⟩
  have hj : (j.val : ℤ) + (Q : ℤ) * z = k := by
    change ((k % Q).toNat : ℤ) + (Q : ℤ) * z = k
    rw [Int.toNat_of_nonneg hrem]
    exact Int.emod_add_mul_ediv k Q
  have hjr : (j.val : ℝ) + (Q : ℝ) * z = k := by exact_mod_cast hj
  have he : (Q : ℝ) * (θ - (j.val : ℝ) / Q - z) = (Q : ℝ) * θ - k := by
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ hQr.ne']
    linarith
  refine ⟨j, le_antisymm ?_ (folded_le_scaled Q hQ θ j)⟩
  rw [circularDistance, UnitAddCircle.norm_eq, foldedOffset, UnitAddCircle.norm_eq]
  calc
    (Q : ℝ) * |θ - (j.val : ℝ) / Q - round (θ - (j.val : ℝ) / Q)| ≤
        (Q : ℝ) * |θ - (j.val : ℝ) / Q - z| :=
      mul_le_mul_of_nonneg_left (round_le _ _) hQr.le
    _ = |(Q : ℝ) * θ - k| := by rw [mul_abs_of_nonneg hQr.le, he]

private lemma tail_add_good (n : ℕ) (θ ε : ℝ) :
    circularTail n θ ε +
      (∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ n) => ¬ ε ≤ circularDistance (2 ^ n) θ j),
        probability (2 ^ n) θ j) = 1 := by
  rw [circularTail, Finset.sum_filter_add_sum_filter_not]
  exact qpe_probability_normalized (by positivity) θ

/-- The inclusive tail has unit mass exactly when the nearest grid label lies in it. -/
theorem circularTail_eq_one_iff (n : ℕ) (θ ε : ℝ) :
    circularTail n θ ε = 1 ↔ (2 : ℝ) ^ n * ε ≤ foldedOffset (2 ^ n) θ := by
  have hQ : 0 < (2 : ℕ) ^ n := by positivity
  have hQr : 0 < (2 : ℝ) ^ n := by positivity
  have hfold : foldedOffset (2 ^ n) θ ≤ 1 / 2 := by
    rw [foldedOffset, UnitAddCircle.norm_eq]
    exact abs_sub_round _
  constructor
  · intro ht
    by_contra! he
    obtain ⟨j, hj⟩ := exists_nearest_scaled (2 ^ n) hQ θ
    push_cast at hj
    have hnear : Nearest (2 ^ n) θ j := by
      refine ⟨round (θ - (j.val : ℝ) / (↑((2 : ℕ) ^ n) : ℝ)), ?_⟩
      push_cast
      rw [le_div_iff₀ (by positivity)]
      have h := hj.le.trans hfold
      rw [circularDistance, UnitAddCircle.norm_eq] at h
      push_cast at h
      linarith
    have hp := qpe_arbitrary_phase_lower_bound (2 ^ n) hQ θ j hnear
    have hjgood : ¬ ε ≤ circularDistance (2 ^ n) θ j := by
      intro h
      exact he.not_ge (hj ▸ mul_le_mul_of_nonneg_left h hQr.le)
    have hmem : j ∈ Finset.univ.filter
        (fun k : Fin (2 ^ n) => ¬ ε ≤ circularDistance (2 ^ n) θ k) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjgood⟩
    have hsum := Finset.single_le_sum
      (f := fun j => probability (2 ^ n) θ j)
      (fun k _ => sq_nonneg ‖amplitude (2 ^ n) θ k‖)
      hmem
    have hpos : 0 < 4 / Real.pi ^ 2 := by positivity
    linarith [tail_add_good n θ ε]
  · intro he
    have hall (j : Fin (2 ^ n)) : ε ≤ circularDistance (2 ^ n) θ j := by
      have h := he.trans (folded_le_scaled (2 ^ n) hQ θ j)
      push_cast at h
      exact (mul_le_mul_iff_right₀ hQr).mp (by simpa only [mul_comm] using h)
    simpa [circularTail, hall] using
      (qpe_probability_normalized (N := 2 ^ n) hQ θ)

private lemma norm_circle_eq_abs {x : ℝ} (hx : |x| ≤ 1 / 2) :
    ‖(x : UnitAddCircle)‖ = |x| :=
  (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2 (by simpa using hx)

private lemma abs_sin_pi_sub_int (x : ℝ) (z : ℤ) :
    |Real.sin (Real.pi * (x - z))| = |Real.sin (Real.pi * x)| := by
  rw [show Real.pi * (x - z) = Real.pi * x - (z : ℝ) * Real.pi by ring,
    Real.sin_sub_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]

private lemma abs_sin_pi_circle (x : ℝ) :
    |Real.sin (Real.pi * x)| = Real.sin (Real.pi * ‖(x : UnitAddCircle)‖) := by
  rw [← abs_sin_pi_sub_int x (round x), UnitAddCircle.norm_eq]
  let y := x - (round x : ℝ)
  change |Real.sin (Real.pi * y)| = Real.sin (Real.pi * |y|)
  have hy : |y| ≤ 1 / 2 := abs_sub_round x
  have hsin : 0 ≤ Real.sin (Real.pi * |y|) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
  rcases le_total 0 y with h | h
  · rw [abs_of_nonneg h] at hsin ⊢
    exact abs_of_nonneg hsin
  · rw [abs_of_nonpos h, mul_neg, Real.sin_neg] at hsin ⊢
    exact abs_of_nonpos (by linarith)

/-- The existing inverse Fourier probability in terms of actual circular distance. -/
theorem probability_circular_kernel (n : ℕ) (θ : ℝ) (j : Fin (2 ^ n)) :
    probability (2 ^ n) θ j =
      if circularDistance (2 ^ n) θ j = 0 then 1
      else (Real.sin (Real.pi * foldedOffset (2 ^ n) θ) /
        ((2 : ℝ) ^ n * Real.sin (Real.pi * circularDistance (2 ^ n) θ j))) ^ 2 := by
  have hQ : 0 < (2 : ℕ) ^ n := by positivity
  let δ := θ - (j.val : ℝ) / (↑((2 : ℕ) ^ n) : ℝ)
  have hd : circularDistance (2 ^ n) θ j = ‖(δ : UnitAddCircle)‖ := rfl
  split_ifs with hz
  · rw [probability, amplitude_of_integral _ hQ]
    · simp
    · apply (phase_eq_one_iff _).mpr
      refine ⟨round δ, ?_⟩
      rw [hd, UnitAddCircle.norm_eq, abs_eq_zero, sub_eq_zero] at hz
      exact hz
  · have hδ : ¬ ∃ z : ℤ, δ = z := by
      rintro ⟨z, hz'⟩
      exact hz (by rw [hd, hz', circle_int, norm_zero])
    rw [probability, qpe_geometric_sum_closed_form _ hQ _ _ hδ]
    change (|Real.sin (Real.pi * (↑((2 : ℕ) ^ n) : ℝ) * δ)| /
      ((↑((2 : ℕ) ^ n) : ℝ) * |Real.sin (Real.pi * δ)|)) ^ 2 = _
    have he : Real.pi * (↑((2 : ℕ) ^ n) : ℝ) * δ =
        Real.pi * ((↑((2 : ℕ) ^ n) : ℝ) * θ - ((j.val : ℤ) : ℝ)) := by
      dsimp [δ]
      have hQr : (0 : ℝ) < (↑((2 : ℕ) ^ n) : ℝ) := by positivity
      push_cast
      field_simp
    rw [he, abs_sin_pi_sub_int, abs_sin_pi_circle, abs_sin_pi_circle]
    simp only [foldedOffset, hd, Nat.cast_pow, Nat.cast_ofNat]

private lemma two_amplitude (θ : ℝ) (j : Fin 2) :
    amplitude 2 θ j = (2 : ℂ)⁻¹ * (1 + phase (θ - (j.val : ℝ) / 2)) := by
  simp [amplitude, Fin.sum_univ_two]

private lemma phase_neg_half : phase (- (1 / 2 : ℝ)) = -1 := by
  rw [phase, show Complex.I * ((2 * Real.pi * -(1 / 2 : ℝ) : ℝ) : ℂ) =
    -(Real.pi * Complex.I) by push_cast; ring, Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

private lemma prob_two_far (θ : ℝ) :
    probability 2 θ 1 = Real.sin (Real.pi * circularDistance 2 θ 0) ^ 2 := by
  have hδ : θ - ((1 : Fin 2).val : ℝ) / 2 = θ + -(1 / 2 : ℝ) := by norm_num; ring
  rw [probability, two_amplitude, hδ, phase_add, phase_neg_half]
  rw [show 1 + phase θ * (-1) = -(phase θ - 1) by ring,
    norm_mul, norm_neg, phase_sub_one_norm, norm_inv]
  simp only [Complex.norm_ofNat]
  rw [abs_sin_pi_circle]
  change (_ * (2 * Real.sin (Real.pi * ‖(θ : UnitAddCircle)‖))) ^ 2 = _
  have hc : circularDistance 2 θ 0 = ‖(θ : UnitAddCircle)‖ := by
    simp [circularDistance]
  rw [hc]
  ring

private lemma two_distances (θ : ℝ) :
    circularDistance 2 θ 0 + circularDistance 2 θ 1 = 1 / 2 := by
  let z := round θ
  let x := θ - (z : ℝ)
  have hx : |x| ≤ 1 / 2 := abs_sub_round θ
  have d₀ : circularDistance 2 θ 0 = |x| := by
    simpa [circularDistance, z, x] using (UnitAddCircle.norm_eq (x := θ))
  have d₁ : circularDistance 2 θ 1 = ‖((x - (1 / 2 : ℝ) : ℝ) : UnitAddCircle)‖ := by
    simp only [circularDistance, Fin.val_one, Nat.cast_one, Nat.cast_ofNat]
    rw [show x - (1 / 2 : ℝ) = (θ - 1 / 2) - z by dsimp [x]; ring, circle_sub_int]
  obtain ⟨hl, hu⟩ := abs_le.mp hx
  rw [d₀, d₁]
  rcases le_total 0 x with hp | hn
  · rw [norm_circle_eq_abs (abs_le.mpr ⟨by linarith, by linarith⟩),
      abs_of_nonneg hp, abs_of_nonpos (by linarith : x - 1 / 2 ≤ 0)]
    ring
  · rw [show x - (1 / 2 : ℝ) = (x + 1 / 2) - ((1 : ℤ) : ℝ) by norm_num; ring,
      circle_sub_int, norm_circle_eq_abs (abs_le.mpr ⟨by linarith, by linarith⟩),
      abs_of_nonpos hn, abs_of_nonneg (by linarith : 0 ≤ x + 1 / 2)]
    ring

private lemma two_folded (θ : ℝ) :
    foldedOffset 2 θ = 2 * min (circularDistance 2 θ 0) (circularDistance 2 θ 1) := by
  have h₀ := folded_le_scaled 2 (by decide) θ 0
  have h₁ := folded_le_scaled 2 (by decide) θ 1
  obtain ⟨j, hj⟩ := exists_nearest_scaled 2 (by decide) θ
  norm_num at h₀ h₁ hj
  fin_cases j
  · change 2 * circularDistance 2 θ 0 = foldedOffset 2 θ at hj
    rw [min_eq_left (by linarith)]
    linarith
  · change 2 * circularDistance 2 θ 1 = foldedOffset 2 θ at hj
    rw [min_eq_right (by linarith)]
    linarith

/-- Complete two-outcome tail, with the farther label included at equality. -/
theorem circularTail_two (θ ε : ℝ) :
    circularTail 1 θ ε =
      if 2 * ε ≤ foldedOffset 2 θ then 1
      else if 2 * ε ≤ 1 - foldedOffset 2 θ then
        Real.sin (Real.pi * (foldedOffset 2 θ / 2)) ^ 2
      else 0 := by
  split_ifs with ha hb
  · exact (circularTail_eq_one_iff 1 θ ε).2 (by simpa using ha)
  all_goals
    rw [two_folded θ] at *
    have hdist := two_distances θ
    have hp₁ := prob_two_far θ
    have hn := qpe_probability_normalized (N := 2) (by decide) θ
    rw [Fin.sum_univ_two] at hn
    have hp₀ : probability 2 θ 0 = Real.sin (Real.pi * circularDistance 2 θ 1) ^ 2 := by
      rw [show Real.pi * circularDistance 2 θ 1 =
        Real.pi / 2 - Real.pi * circularDistance 2 θ 0 by linarith [congrArg (Real.pi * ·) hdist],
        Real.sin_pi_div_two_sub]
      linarith [Real.sin_sq_add_cos_sq (Real.pi * circularDistance 2 θ 0)]
    change (∑ j ∈ Finset.univ.filter (fun j : Fin 2 => ε ≤ circularDistance 2 θ j),
      probability 2 θ j) = _
    rw [Finset.sum_filter, Fin.sum_univ_two]
    rcases le_total (circularDistance 2 θ 0) (circularDistance 2 θ 1) with h | h
    · rw [min_eq_left h] at *
      simp only [ite_eq_right (show ¬ ε ≤ circularDistance 2 θ 0 by linarith)]
      try rw [ite_eq_left (show ε ≤ circularDistance 2 θ 1 by linarith), zero_add, hp₁,
        mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
      try rw [ite_eq_right (show ¬ ε ≤ circularDistance 2 θ 1 by linarith), add_zero]
    · rw [min_eq_right h] at *
      simp only [ite_eq_right (show ¬ ε ≤ circularDistance 2 θ 1 by linarith)]
      try rw [ite_eq_left (show ε ≤ circularDistance 2 θ 0 by linarith), add_zero, hp₀,
        mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
      try rw [ite_eq_right (show ¬ ε ≤ circularDistance 2 θ 0 by linarith), add_zero]

private lemma sin_sq_pi_strictMono :
    StrictMonoOn (fun x : ℝ => Real.sin (Real.pi * x) ^ 2) (Set.Icc 0 (1 / 2)) := by
  intro x hx y hy hxy
  have hmem (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) (1 / 2)) :
      Real.pi * z ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    obtain ⟨hl, hu⟩ := hz
    exact ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hs := Real.strictMonoOn_sin (hmem x hx) (hmem y hy)
    (mul_lt_mul_of_pos_left hxy Real.pi_pos)
  have hpos := Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg Real.pi_pos.le hx.1) ((hmem x hx).2.trans (by linarith [Real.pi_pos]))
  exact (sq_lt_sq₀ hpos (hpos.trans hs.le)).2 hs

/-- The two-label maximum at intermediate radii, and its complete equality condition. -/
theorem circularTail_two_middle (θ ε : ℝ) (hl : 1 / 4 < ε) (hu : ε < 1 / 2) :
    circularTail 1 θ ε ≤ Real.sin (Real.pi * (1 / 2 - ε)) ^ 2 ∧
    (circularTail 1 θ ε = Real.sin (Real.pi * (1 / 2 - ε)) ^ 2 ↔
      foldedOffset 2 θ = 1 - 2 * ε) := by
  rw [circularTail_two]
  have ha : foldedOffset 2 θ ≤ 1 / 2 := by
    rw [foldedOffset, UnitAddCircle.norm_eq]
    exact abs_sub_round _
  have hnon : 0 ≤ foldedOffset 2 θ := norm_nonneg _
  rw [ite_eq_right (show ¬ 2 * ε ≤ foldedOffset 2 θ by linarith)]
  have hx : foldedOffset 2 θ / 2 ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith, by linarith⟩
  have hy : 1 / 2 - ε ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith, by linarith⟩
  split_ifs with hb
  · refine ⟨sin_sq_pi_strictMono.monotoneOn hx hy (by linarith), ?_⟩
    constructor
    · intro he
      have := sin_sq_pi_strictMono.injOn hx hy he
      linarith
    · intro he
      rw [show foldedOffset 2 θ / 2 = 1 / 2 - ε by linarith]
  · have h : 0 < Real.sin (Real.pi * (1 / 2 - ε)) ^ 2 := by
      simpa using sin_sq_pi_strictMono
        (show (0 : ℝ) ∈ Set.Icc 0 (1 / 2) by constructor <;> norm_num)
        hy (show 0 < 1 / 2 - ε by linarith)
    exact ⟨h.le, iff_of_false h.ne (by intro he; apply hb; linarith)⟩

open scoped ComplexConjugate

private lemma phase_mul_shift (m : ℕ) (x : ℝ) (z : ℤ) :
    phase ((m : ℝ) * (x + z)) = phase ((m : ℝ) * x) := by
  rw [mul_add]
  simpa only [Int.cast_mul, Int.cast_natCast] using
    phase_shift_int ((m : ℝ) * x) ((m : ℤ) * z)

private lemma finEquiv_eq_cast (Q : ℕ) [NeZero Q] (i : Fin Q) :
    ZMod.finEquiv Q i = (i.val : ZMod Q) := by
  cases Q with
  | zero => exact (NeZero.ne (0 : ℕ) rfl).elim
  | succ n =>
    exact (ZMod.natCast_zmod_val (ZMod.finEquiv (n + 1) i)).symm

private def gridAffine (Q : ℕ) [NeZero Q] (k : ℤ) (reflect : Bool) : Equiv.Perm (Fin Q) :=
  (ZMod.finEquiv Q).toEquiv.trans
    (((if reflect then Equiv.neg (ZMod Q) else Equiv.refl (ZMod Q)).trans
      (Equiv.addRight (k : ZMod Q))).trans (ZMod.finEquiv Q).symm.toEquiv)

private lemma gridAffine_error (Q : ℕ) [NeZero Q] (k : ℤ) (reflect : Bool) (φ : ℝ)
    (i : Fin Q) :
    let θ := (k : ℝ) / Q + (if reflect then -φ else φ)
    let j := gridAffine Q k reflect i
    ∃ z : ℤ, θ - (j.val : ℝ) / Q =
      (if reflect then -(φ - (i.val : ℝ) / Q) else φ - (i.val : ℝ) / Q) + z := by
  dsimp only
  let j := gridAffine Q k reflect i
  let a : ℤ := (if reflect then -(i.val : ℤ) else i.val) + k
  have hc : ((j.val : ℤ) : ZMod Q) = (a : ZMod Q) := by
    rw [Int.cast_natCast, ← finEquiv_eq_cast]
    change (ZMod.finEquiv Q) ((ZMod.finEquiv Q).symm _) = _
    rw [RingEquiv.apply_symm_apply]
    cases reflect <;> simp [a, finEquiv_eq_cast, Equiv.addRight, Equiv.neg]
  obtain ⟨z, hz⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ Q).mp hc
  have hr : (a : ℝ) - (j.val : ℝ) = Q * (z : ℝ) := by exact_mod_cast hz
  have hQ : (Q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne Q
  refine ⟨z, ?_⟩
  cases reflect <;> simp [a] at hr ⊢ <;> field_simp <;>
    linarith [hr]

private lemma gridAffine_preserves (Q : ℕ) [NeZero Q] (k : ℤ) (reflect : Bool) (φ : ℝ)
    (i : Fin Q) :
    let θ := (k : ℝ) / Q + (if reflect then -φ else φ)
    let j := gridAffine Q k reflect i
    circularDistance Q θ j = circularDistance Q φ i ∧
      amplitude Q θ j = if reflect then conj (amplitude Q φ i) else amplitude Q φ i := by
  obtain ⟨z, hz⟩ := gridAffine_error Q k reflect φ i
  dsimp only at hz ⊢
  constructor
  · rw [circularDistance, hz, AddCircle.coe_add, circle_int, add_zero, circularDistance]
    cases reflect
    · rfl
    · rw [ite_eq_left rfl, AddCircle.coe_neg, norm_neg]
  · cases reflect <;> simp only [Bool.false_eq_true, ↓reduceIte] at hz ⊢
    · simp only [amplitude, hz, phase_mul_shift]
    · simp only [amplitude, hz, phase_mul_shift, map_mul, map_inv₀, map_natCast, map_sum,
        phase_conj, mul_neg]

/-- A rank in the even grid corresponds to residue zero, a positive residue at an odd
rank, or a negative residue at a nonzero even rank. The last rank uses the antipode. -/
private def evenGridLabel (M : ℕ) (i : Fin (2 * M)) : Fin (2 * M) :=
  have hi := i.isLt
  if h0 : i.val = 0 then ⟨0, by omega⟩
  else if hodd : i.val % 2 = 1 then ⟨(i.val + 1) / 2, by omega⟩
  else ⟨2 * M - i.val / 2, by omega⟩

/-- The bijection from interlaced distance ranks to their residues. -/
def evenGridOrder (M : ℕ) : Equiv.Perm (Fin (2 * M)) :=
  Equiv.ofBijective (evenGridLabel M) <| by
    have hi : Function.Injective (evenGridLabel M) := by
      intro i j hij
      apply Fin.ext
      have hv := congrArg Fin.val hij
      have hi := i.isLt
      have hj := j.isLt
      simp only [evenGridLabel] at hv
      split_ifs at hv <;> simp only at hv <;> omega
    exact ⟨hi, Finite.injective_iff_surjective.mp hi⟩

/-- The circular distance in grid units at rank `i`, with ties retained. -/
def evenGridDistance (M : ℕ) (a : ℝ) (i : Fin (2 * M)) : ℝ :=
  if i.val % 2 = 1 then (((i.val + 1) / 2 : ℕ) : ℝ) - a
  else ((i.val / 2 : ℕ) : ℝ) + a

private lemma half_error_distance {Q : ℕ} {φ : ℝ} {i : Fin Q} {x : ℝ}
    (hQ : 0 < Q) (hx : |x| ≤ (Q : ℝ) / 2) (z : ℤ)
    (h : φ - (i.val : ℝ) / Q = x / Q + z) :
    (Q : ℝ) * circularDistance Q φ i = |x| := by
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hx' : |x / (Q : ℝ)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hQr, div_le_iff₀ hQr]
    linarith
  rw [circularDistance, h, AddCircle.coe_add, circle_int, add_zero, norm_circle_eq_abs hx',
    abs_div, abs_of_pos hQr, mul_div_cancel₀ _ hQr.ne']

private lemma evenGridOrder_distance (M : ℕ) {a : ℝ} (ha : a ∈ Set.Icc 0 (1 / 2))
    (i : Fin (2 * M)) :
    (2 * M : ℕ) * circularDistance (2 * M) (a / (↑(2 * M : ℕ) : ℝ)) (evenGridOrder M i) =
      evenGridDistance M a i := by
  have hi := i.isLt
  have hM : 0 < M := by omega
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hQ : 0 < 2 * M := by omega
  have hQr : (↑(2 * M : ℕ) : ℝ) ≠ 0 := by positivity
  obtain ⟨hl, hu⟩ := ha
  change (↑(2 * M : ℕ) : ℝ) * circularDistance (2 * M) (a / (↑(2 * M : ℕ) : ℝ))
    (evenGridLabel M i) = _
  unfold evenGridLabel evenGridDistance
  split_ifs with h0 hodd
  · omega
  · rw [half_error_distance hQ (x := a) (z := 0)]
    · simp [h0, abs_of_nonneg hl]
    · rw [abs_of_nonneg hl, Nat.cast_mul]
      push_cast
      linarith
    · simp
  · have hj : 1 ≤ (i.val + 1) / 2 ∧ (i.val + 1) / 2 ≤ M := by omega
    have hjl : (1 : ℝ) ≤ ↑((i.val + 1) / 2) := by exact_mod_cast hj.1
    have hju : (↑((i.val + 1) / 2) : ℝ) ≤ M := by exact_mod_cast hj.2
    rw [half_error_distance hQ (x := a - ↑((i.val + 1) / 2)) (z := 0)]
    · rw [abs_of_nonpos (by linarith)]
      ring
    · rw [abs_le, Nat.cast_mul]
      push_cast
      constructor <;> linarith
    · simp [sub_div]
  · have hj : i.val / 2 < M := by omega
    have hjr : (↑(i.val / 2) : ℝ) < M := by exact_mod_cast hj
    rw [half_error_distance hQ (x := a + ↑(i.val / 2)) (z := -1)]
    · rw [abs_of_nonneg (by positivity)]
      ring
    · rw [abs_of_nonneg (by positivity), Nat.cast_mul]
      push_cast
      have hstep : i.val / 2 + 1 ≤ M := hj
      have hstep' : (↑(i.val / 2) : ℝ) + 1 ≤ M := by exact_mod_cast hstep
      linarith
    · dsimp only
      rw [Nat.cast_sub (show i.val / 2 ≤ 2 * M by omega)]
      push_cast
      field_simp
      ring

private lemma evenGridDistance_order (M : ℕ) {a : ℝ} (ha : a ∈ Set.Icc 0 (1 / 2))
    (i j : Fin (2 * M)) (hij : i < j) :
    evenGridDistance M a i ≤ evenGridDistance M a j ∧
    (evenGridDistance M a i = evenGridDistance M a j ↔
      j.val = i.val + 1 ∧ (if i.val % 2 = 1 then a = 0 else a = 1 / 2)) := by
  obtain ⟨hl, hu⟩ := ha
  have hv : i.val < j.val := hij
  unfold evenGridDistance
  split_ifs with hi hj hj
  · have h : (i.val + 1) / 2 < (j.val + 1) / 2 := by omega
    have hr : (↑((i.val + 1) / 2) : ℝ) < ↑((j.val + 1) / 2) := by exact_mod_cast h
    exact ⟨by linarith, iff_of_false (by linarith) (by omega)⟩
  · have h : (i.val + 1) / 2 ≤ j.val / 2 := by omega
    have hr : (↑((i.val + 1) / 2) : ℝ) ≤ ↑(j.val / 2) := by exact_mod_cast h
    refine ⟨by linarith, ?_⟩
    constructor
    · intro he
      have hc : (↑((i.val + 1) / 2) : ℝ) = ↑(j.val / 2) := by linarith
      have hn : (i.val + 1) / 2 = j.val / 2 := by exact_mod_cast hc
      exact ⟨by omega, by linarith⟩
    · rintro ⟨hs, rfl⟩
      rw [hs]
      ring
  · have h : i.val / 2 + 1 ≤ (j.val + 1) / 2 := by omega
    have hr : (↑(i.val / 2) : ℝ) + 1 ≤ ↑((j.val + 1) / 2) := by exact_mod_cast h
    refine ⟨by linarith, ?_⟩
    constructor
    · intro he
      have hc : (↑(i.val / 2) : ℝ) + 1 = ↑((j.val + 1) / 2) := by linarith
      have hn : i.val / 2 + 1 = (j.val + 1) / 2 := by exact_mod_cast hc
      exact ⟨by omega, by linarith⟩
    · rintro ⟨hs, rfl⟩
      have hn : i.val / 2 + 1 = (j.val + 1) / 2 := by omega
      have hr' : (↑(i.val / 2) : ℝ) + 1 = ↑((j.val + 1) / 2) := by exact_mod_cast hn
      linarith
  · have h : i.val / 2 < j.val / 2 := by omega
    have hr : (↑(i.val / 2) : ℝ) < ↑(j.val / 2) := by exact_mod_cast h
    exact ⟨by linarith, iff_of_false (by linarith) (by omega)⟩

/-- Sort the actual labels by distance after a grid translation and, when needed,
reflection. Reflection conjugates the Fourier amplitudes. Distinct ranks tie only
at adjacent pairs, with the parity of the first rank selecting the endpoint. -/
theorem evenGrid_fold (M : ℕ) (hM : 0 < M) (θ : ℝ) :
    let Q := 2 * M
    let a := foldedOffset Q θ
    ∃ (p : Equiv.Perm (Fin Q)) (reflect : Bool),
      a ∈ Set.Icc 0 (1 / 2) ∧
      (∀ i, (Q : ℝ) * circularDistance Q θ (p i) = evenGridDistance M a i ∧
        amplitude Q θ (p i) = if reflect then
          conj (amplitude Q (a / Q) (evenGridOrder M i))
          else amplitude Q (a / Q) (evenGridOrder M i)) ∧
      (∀ i j, i < j → evenGridDistance M a i ≤ evenGridDistance M a j ∧
        (evenGridDistance M a i = evenGridDistance M a j ↔
          j.val = i.val + 1 ∧ (if i.val % 2 = 1 then a = 0 else a = 1 / 2))) := by
  dsimp only
  let Q := 2 * M
  have hQ : 0 < Q := by dsimp [Q]; omega
  let : NeZero Q := ⟨hQ.ne'⟩
  have hQr : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  let k := round ((Q : ℝ) * θ)
  let u := (Q : ℝ) * θ - k
  let a := foldedOffset Q θ
  have ha : a = |u| := UnitAddCircle.norm_eq
  have hb : a ∈ Set.Icc 0 (1 / 2) := by
    rw [ha]
    exact ⟨abs_nonneg u, abs_sub_round _⟩
  let reflect := decide (u < 0)
  have hsign : (if reflect then -(a / Q) else a / Q) = u / Q := by
    rcases lt_or_ge u 0 with hn | hp
    · simp [reflect, ha, hn, abs_of_neg hn, neg_div]
    · simp [reflect, ha, hp.not_gt, abs_of_nonneg hp]
  have hθ : (k : ℝ) / Q + (if reflect then -(a / Q) else a / Q) = θ := by
    rw [hsign, ← add_div]
    dsimp [u]
    field_simp
    ring
  refine ⟨(evenGridOrder M).trans (gridAffine Q k reflect), reflect, hb, ?_, ?_⟩
  · intro i
    have h := gridAffine_preserves Q k reflect (a / Q) (evenGridOrder M i)
    dsimp only at h
    rw [hθ] at h
    exact ⟨h.1 ▸ evenGridOrder_distance M hb i, h.2⟩
  · exact fun i j => evenGridDistance_order M hb i j

/-- The mass after discarding the first `N` ranks, using the actual Fourier weights. -/
def evenGridFixedTail (M N : ℕ) (a : ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * M) => N ≤ i.val),
    probability (2 * M) (a / (↑(2 * M : ℕ) : ℝ)) (evenGridOrder M i)

private lemma distance_lt_iff_lt_count (M : ℕ) {a : ℝ} (ha : a ∈ Set.Icc 0 (1 / 2))
    (r : ℝ) (i : Fin (2 * M)) :
    let good := Finset.univ.filter (fun j => evenGridDistance M a j < r)
    evenGridDistance M a i < r ↔ i.val < good.card := by
  let good := Finset.univ.filter (fun j => evenGridDistance M a j < r)
  have hmono : Monotone (evenGridDistance M a) := by
    intro j k hjk
    rcases lt_or_eq_of_le hjk with h | rfl
    · exact (evenGridDistance_order M ha j k h).1
    · rfl
  change _ ↔ i.val < good.card
  constructor
  · intro hi
    have hsub : Finset.Iic i ⊆ good := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmono (Finset.mem_Iic.mp hj)).trans_lt hi⟩
    have hc := Finset.card_le_card hsub
    rw [Fin.card_Iic] at hc
    omega
  · contrapose!
    intro hi
    have hsub : good ⊆ Finset.Iio i := by
      intro j hj
      apply Finset.mem_Iio.mpr
      by_contra! hji
      exact ((hmono hji).trans_lt (Finset.mem_filter.mp hj).2).not_ge hi
    simpa only [Fin.card_Iio] using Finset.card_le_card hsub

/-- The inclusive window is the fixed-count tail with the count of strictly good ranks. -/
theorem circularTail_eq_evenGridFixedTail (n : ℕ) (θ ε : ℝ) :
    let M := 2 ^ n
    let a := foldedOffset (2 * M) θ
    let r := (↑(2 * M : ℕ) : ℝ) * ε
    let N := (Finset.univ.filter (fun i : Fin (2 * M) => evenGridDistance M a i < r)).card
    circularTail (n + 1) θ ε = evenGridFixedTail M N a := by
  dsimp only
  let M := 2 ^ n
  have hM : 0 < M := by dsimp [M]; positivity
  let a := foldedOffset (2 * M) θ
  let r := (↑(2 * M : ℕ) : ℝ) * ε
  let N := (Finset.univ.filter (fun i : Fin (2 * M) => evenGridDistance M a i < r)).card
  have hQ : 2 ^ (n + 1) = 2 * M := pow_succ' 2 n
  obtain ⟨p, reflect, ha, hp, _⟩ := evenGrid_fold M hM θ
  let tail (Q : ℕ) : ℝ :=
    ∑ j ∈ Finset.univ.filter (fun j : Fin Q => ε ≤ circularDistance Q θ j), probability Q θ j
  change tail (2 ^ (n + 1)) = evenGridFixedTail M N a
  rw [hQ]
  dsimp only [tail]
  unfold evenGridFixedTail
  apply Finset.sum_equiv p.symm
  · intro j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hd := (hp (p.symm j)).1
    rw [Equiv.apply_symm_apply] at hd
    have hr : 0 < (↑(2 * M : ℕ) : ℝ) := by positivity
    have he := not_congr (distance_lt_iff_lt_count M ha r (p.symm j))
    rw [not_lt, not_lt, ← hd] at he
    change (↑(2 * M : ℕ) : ℝ) * ε ≤ _ ↔ N ≤ _ at he
    rwa [mul_le_mul_iff_right₀ hr] at he
  · intro j _
    have he := (hp (p.symm j)).2
    rw [Equiv.apply_symm_apply] at he
    cases reflect <;> simp [probability, a, he]

/-- Sine-kernel expression for the fixed-count mass, with the coincident grid label handled
at zero distance. -/
theorem evenGridFixedTail_eq_kernel (n N : ℕ) {a : ℝ} (ha : a ∈ Set.Icc 0 (1 / 2)) :
    let M := 2 ^ n
    let Q := (↑(2 * M : ℕ) : ℝ)
    evenGridFixedTail M N a =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * M) => N ≤ i.val),
        let d := evenGridDistance M a i / Q
        if d = 0 then 1 else (Real.sin (Real.pi * a) / (Q * Real.sin (Real.pi * d))) ^ 2 := by
  dsimp only
  let M := 2 ^ n
  let Q := (↑(2 * M : ℕ) : ℝ)
  have hQ : Q ≠ 0 := by dsimp [Q, M]; positivity
  have hQr : (2 : ℝ) ^ (n + 1) = Q := by simp [Q, M, pow_succ']
  have hf : foldedOffset (2 * M) (a / Q) = a := by
    have habs : |a| = a := abs_of_nonneg ha.1
    have hhalf : |a| ≤ 1 / 2 := by rw [habs]; exact ha.2
    rw [foldedOffset, mul_div_cancel₀ _ hQ, norm_circle_eq_abs hhalf, habs]
  unfold evenGridFixedTail
  apply Finset.sum_congr rfl
  intro i _
  have hd : circularDistance (2 * M) (a / Q) (evenGridOrder M i) =
      evenGridDistance M a i / Q := by
    rw [eq_div_iff hQ, mul_comm]
    exact evenGridOrder_distance M ha i
  let p (q : ℕ) (j : Fin q) (v : ℝ) : Prop :=
    probability q (a / Q) j =
      if circularDistance q (a / Q) j = 0 then 1 else
      (Real.sin (Real.pi * foldedOffset q (a / Q)) /
        (v * Real.sin (Real.pi * circularDistance q (a / Q) j))) ^ 2
  have hp : p (2 * M) (evenGridOrder M i) Q := by
    rw [← hQr]
    have hk (j : Fin (2 ^ (n + 1))) : p (2 ^ (n + 1)) j ((2 : ℝ) ^ (n + 1)) :=
      probability_circular_kernel (n + 1) (a / Q) j
    rw [show 2 ^ (n + 1) = 2 * M from pow_succ' 2 n] at hk
    exact hk (evenGridOrder M i)
  simpa only [p, hf, hd] using hp

end QuantumPhaseEstimationGeneral
