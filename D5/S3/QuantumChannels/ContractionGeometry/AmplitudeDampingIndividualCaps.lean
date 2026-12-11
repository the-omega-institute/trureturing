/- GID: D5/S3/QuantumChannels/ContractionGeometry/AmplitudeDampingIndividualCaps
   generality: G
   mirror-B: D5/B/S3/QuantumChannels/ContractionGeometry/AmplitudeDampingIndividualCaps
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Amplitude-damping chord orientations and distances under individual caps. -/

import D5.S3.QuantumChannels.ContractionGeometry.AmplitudeDampingDistanceInterval

/-! # Amplitude damping under individual excitation caps -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.QuantumChannels.ContractionGeometry.AmplitudeDampingIndividualCaps

open AmplitudeDampingDistanceInterval
open D5.S3.Quantum.Foundation.FiniteStateChannel (DensityState)
open D5.S3.Quantum.Foundation.FiniteTraceDistance
open D5.S3.Quantum.Information.ActualPureQubitCostInfimum (bloch)

noncomputable section

private abbrev Qubit := DensityState (Fin 2)

/-- The two labeled individual excitation caps in the standard basis. -/
def Prepared (c₁ c₂ : ℝ) (r s : Qubit) : Prop :=
  (r.val 1 1).re ≤ (1 - c₁) / 2 ∧ (s.val 1 1).re ≤ (1 - c₂) / 2

private theorem axial_population (r s : Qubit) :
    axialHalfChord r s = |(r.val 1 1).re - (s.val 1 1).re| := by
  have trace (v : Qubit) : (v.val 0 0).re + (v.val 1 1).re = 1 := by
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using congrArg Complex.re v.2.2
  change |(((r.val 0 0).re - (r.val 1 1).re) -
      ((s.val 0 0).re - (s.val 1 1).re)) / 2| = _
  rw [← abs_neg ((r.val 1 1).re - (s.val 1 1).re)]
  congr 1
  linarith [trace r, trace s]

private theorem axial_scalar {d C t : ℝ} (hd : 0 ≤ d) (hd₁ : d ≤ 1)
    (hc : 0 ≤ C) (ht : 0 ≤ t) (htd : t ≤ d) :
    (d ^ 2 + C ^ 2 ≤ 1 ∧ t ≤ axialLimit d C) ↔
      C ≤ 1 - t ∧ (t ≤ d ^ 2 → d ^ 2 * C ^ 2 ≤ (1 - d ^ 2) * (d ^ 2 - t ^ 2)) := by
  by_cases hz : d = 0
  · subst d
    have htZ : t = 0 := le_antisymm htd ht
    subst t
    have hlimit : axialLimit 0 C = 0 := by unfold axialLimit; split_ifs <;> first | rfl | linarith
    rw [hlimit]
    have he : C ^ 2 ≤ 1 ↔ C ≤ 1 := by
      simpa only [one_pow] using (sq_le_sq₀ hc (by norm_num : (0 : ℝ) ≤ 1))
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add, le_refl, and_true,
      sub_zero, zero_mul, mul_zero, implies_true] using he
  have hdq : d ^ 2 ≤ d := by nlinarith [mul_nonneg hd (sub_nonneg.mpr hd₁)]
  have hρ : 0 ≤ 1 - d ^ 2 := by nlinarith [sq_nonneg C]
  by_cases hC : C ≤ 1 - d ^ 2
  · have hf : d ^ 2 + C ^ 2 ≤ 1 := by
      nlinarith only [(sq_le_sq₀ hc hρ).2 hC, mul_nonneg hρ (sq_nonneg d)]
    have hpoly : t ≤ d ^ 2 → d ^ 2 * C ^ 2 ≤ (1 - d ^ 2) * (d ^ 2 - t ^ 2) := by
      intro h
      have h₁ := mul_le_mul_of_nonneg_right ((sq_le_sq₀ hc hρ).2 hC) (sq_nonneg d)
      have h₂ := mul_le_mul_of_nonneg_left ((sq_le_sq₀ ht (sq_nonneg d)).2 h) hρ
      nlinarith only [h₁, h₂]
    by_cases hfirst : C ≤ 1 - d
    · simp only [axialLimit, ite_eq_left hfirst, hf, htd, and_self, true_iff]
      exact ⟨by linarith, hpoly⟩
    · simp only [axialLimit, ite_eq_right hfirst, ite_eq_left hC, hf, true_and]
      exact ⟨fun h => ⟨by linarith, hpoly⟩, fun h => by linarith [h.1]⟩
  · have hfirst : ¬ C ≤ 1 - d := by linarith
    have convert (hf : d ^ 2 + C ^ 2 ≤ 1) :
        t ≤ axialLimit d C ↔ d ^ 2 * C ^ 2 ≤ (1 - d ^ 2) * (d ^ 2 - t ^ 2) := by
      have hρ' : 0 < 1 - d ^ 2 := by
        have : 0 < C := hρ.trans_lt (lt_of_not_ge hC)
        nlinarith [sq_pos_of_pos this]
      have hx : 0 ≤ 1 - C ^ 2 / (1 - d ^ 2) :=
        sub_nonneg.mpr ((div_le_iff₀ hρ').2 (by linarith))
      simp only [axialLimit, ite_eq_right hfirst, ite_eq_right hC]
      rw [← sq_le_sq₀ ht (by positivity : 0 ≤ d * Real.sqrt _), mul_pow, Real.sq_sqrt hx,
        ← mul_le_mul_iff_of_pos_right hρ']
      have he := congrArg (fun x : ℝ => d ^ 2 * x) (div_mul_cancel₀ (C ^ 2) hρ'.ne')
      constructor <;> intro h <;> nlinarith only [he, h]
    constructor
    · rintro ⟨hf, ha⟩
      have hp := (convert hf).mp ha
      have hid : d ^ 2 * (1 - t) ^ 2 - (1 - d ^ 2) * (d ^ 2 - t ^ 2) =
          (d ^ 2 - t) ^ 2 := by ring
      have hcap : C ≤ 1 - t := by
        apply (sq_le_sq₀ hc (by linarith)).1
        apply (mul_le_mul_iff_of_pos_left (sq_pos_of_ne_zero hz)).1
        nlinarith only [hp, hid, sq_nonneg (d ^ 2 - t)]
      exact ⟨hcap, fun _ => hp⟩
    · rintro ⟨hcap, hp⟩
      have htq : t ≤ d ^ 2 := by linarith
      have h := hp htq
      have hdq' := sq_pos_of_ne_zero hz
      have hh := mul_nonneg hρ (sq_nonneg t)
      have hf : d ^ 2 + C ^ 2 ≤ 1 := by
        have hc' : d ^ 2 * C ^ 2 ≤ d ^ 2 * (1 - d ^ 2) := by nlinarith only [h, hh]
        linarith [(mul_le_mul_iff_of_pos_left hdq').1 hc']
      exact ⟨hf, (convert hf).2 h⟩

/-- Division-free joint attainability for separate caps on two labeled preparations. -/
theorem amplitude_damping_individual_joint_iff (a d c₁ c₂ t D : ℝ)
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    (∃ r s : DensityState (Fin 2), traceDistance r s = d ∧ Prepared c₁ c₂ r s ∧
      axialHalfChord r s = t ∧
      traceDistance (dampedState a ha₀ ha₁ r) (dampedState a ha₀ ha₁ s) = D) ↔
    0 ≤ d ∧ d ≤ 1 ∧ 0 ≤ t ∧ t ≤ d ∧
      max (max c₁ c₂ - t) (min c₁ c₂ + t) ≤ 1 - t ∧
      (t ≤ d ^ 2 → d ^ 2 * max (max c₁ c₂ - t) (min c₁ c₂ + t) ^ 2 ≤
        (1 - d ^ 2) * (d ^ 2 - t ^ 2)) ∧ D = chordOutput a d t := by
  let C := max (max c₁ c₂ - t) (min c₁ c₂ + t)
  have hc (ht : 0 ≤ t) : 0 ≤ C :=
    (add_nonneg (le_min hc₁ hc₂) ht).trans (le_max_right _ _)
  have sort (x y : ℝ) (hxy : 0 ≤ x - y) (ht : x - y = t) :
      (x ≤ (1 - c₁) / 2 ∧ y ≤ (1 - c₂) / 2 ∨
        y ≤ (1 - c₁) / 2 ∧ x ≤ (1 - c₂) / 2) ↔ (x + y) / 2 ≤ (1 - C) / 2 := by
    dsimp only [C]
    rw [show (x + y) / 2 ≤ (1 - max (max c₁ c₂ - t) (min c₁ c₂ + t)) / 2 ↔
        max (max c₁ c₂ - t) (min c₁ c₂ + t) ≤ 1 - x - y by
      constructor <;> intro h <;> linarith, max_le_iff]
    rcases le_total c₁ c₂ with h | h
    · rw [max_eq_right h, min_eq_left h]
      constructor
      · rintro (h' | h') <;> exact ⟨by linarith [h'.1, h'.2], by linarith [h'.1, h'.2]⟩
      · exact fun h' => Or.inl ⟨by linarith [h'.2], by linarith [h'.1]⟩
    · rw [max_eq_left h, min_eq_right h]
      constructor
      · rintro (h' | h') <;> exact ⟨by linarith [h'.1, h'.2], by linarith [h'.1, h'.2]⟩
      · exact fun h' => Or.inr ⟨by linarith [h'.1], by linarith [h'.2]⟩
  have caps (r s : Qubit) (ht : axialHalfChord r s = t) :
      (Prepared c₁ c₂ r s ∨ Prepared c₁ c₂ s r) ↔
        pairAverageExcitation r s ≤ (1 - C) / 2 := by
    rw [axial_population] at ht
    rcases le_total (s.val 1 1).re (r.val 1 1).re with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)] at ht
      exact sort _ _ (sub_nonneg.mpr h) ht
    · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub] at ht
      simpa only [Prepared, or_comm, pairAverageExcitation, add_comm] using
        sort _ _ (sub_nonneg.mpr h) ht
  constructor
  · rintro ⟨r, s, hd, hp, ht, hD⟩
    have ht₀ : 0 ≤ t := ht ▸ abs_nonneg _
    obtain ⟨hd₀, hf, -, hT, hval⟩ := (amplitude_damping_chord_iff a d C t D ha₀ ha₁ (hc ht₀)).1
      ⟨r, s, hd, (caps r s ht).1 (Or.inl hp), ht, hD⟩
    have hd₁ : d ≤ 1 := by nlinarith [sq_nonneg C]
    have htd : t ≤ d := hT.trans (by
      unfold axialLimit
      split_ifs with h₁ h₂
      · exact le_rfl
      · linarith
      · have hρ : 0 ≤ 1 - d ^ 2 := by nlinarith [sq_nonneg C]
        have hs : Real.sqrt (1 - C ^ 2 / (1 - d ^ 2)) ≤ 1 :=
          (Real.sqrt_le_iff).2 ⟨by norm_num, by linarith [div_nonneg (sq_nonneg C) hρ]⟩
        simpa using mul_le_mul_of_nonneg_left hs hd₀)
    obtain ⟨hcap, hpoly⟩ := (axial_scalar hd₀ hd₁ (hc ht₀) ht₀ htd).1 ⟨hf, hT⟩
    exact ⟨hd₀, hd₁, ht₀, htd, hcap, hpoly, hval⟩
  · rintro ⟨hd₀, hd₁, ht₀, htd, hcap, hpoly, hval⟩
    obtain ⟨hf, hT⟩ := (axial_scalar hd₀ hd₁ (hc ht₀) ht₀ htd).2 ⟨hcap, hpoly⟩
    obtain ⟨r, s, hd, he, ht, hD⟩ := (amplitude_damping_chord_iff a d C t D ha₀ ha₁ (hc ht₀)).2
      ⟨hd₀, hf, ht₀, hT, hval⟩
    rcases (caps r s ht).2 he with hp | hp
    · exact ⟨r, s, hd, hp, ht, hD⟩
    · exact ⟨s, r, (traceDistance_symm _ _).trans hd, hp,
        (by rw [axial_population, abs_sub_comm, ← axial_population]; exact ht),
        (traceDistance_symm _ _).trans hD⟩

/-- The radius of the transverse Bloch slice at height `x`. -/
def radius (x : ℝ) : ℝ := Real.sqrt (1 - x ^ 2)

/-- The exact distance feasibility condition for the two preparation floors. -/
def Feasible (c₁ c₂ d : ℝ) : Prop :=
  0 ≤ d ∧ 2 * d ^ 2 ≤ 1 - c₁ * c₂ + radius c₁ * radius c₂

/-- The smallest attained axial magnitude at a feasible distance. -/
def lowerTilt (c₁ c₂ d : ℝ) : ℝ :=
  max 0 (d ^ 2 * max c₁ c₂ - d * radius d * radius (max c₁ c₂))

/-- The largest attained axial magnitude at a feasible distance. -/
def upperTilt (c₁ c₂ d : ℝ) : ℝ :=
  let b := min c₁ c₂
  if b + 2 * d ^ 2 ≤ 1 then min d ((1 - b) / 2)
  else d * radius d * radius b - d ^ 2 * b

private theorem radius_data {x : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 1) :
    0 ≤ radius x ∧ radius x ≤ 1 ∧ radius x ^ 2 = 1 - x ^ 2 := by
  have hr := Real.sqrt_nonneg (1 - x ^ 2)
  have he := Real.sq_sqrt (show 0 ≤ 1 - x ^ 2 by nlinarith [mul_nonneg hx (sub_nonneg.mpr hx₁)])
  exact ⟨hr, by unfold radius; nlinarith, he⟩

private theorem low_endpoints {q h b B t : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1)
    (hh : 0 ≤ h) (hh₁ : h ≤ 1) (hb : 0 ≤ b) (hb₁ : b ≤ 1)
    (hB : 0 ≤ B) (hBs : B ^ 2 = q * (1 - q)) (ht : 0 ≤ t) (htq : t ≤ q) :
    q * max (h - t) (b + t) ^ 2 ≤ (1 - q) * (q - t ^ 2) ↔
      q * h - B * radius h ≤ t ∧ t ≤ B * radius b - q * b := by
  obtain ⟨hrh, _, hrhs⟩ := radius_data hh hh₁
  obtain ⟨hrb, _, hrbs⟩ := radius_data hb hb₁
  have product (x : ℝ) (hr : radius x ^ 2 = 1 - x ^ 2) :
      (B * radius x) ^ 2 = q * (1 - q) * (1 - x ^ 2) := by
    rw [mul_pow, hBs, hr]
  have low (hpos : 0 ≤ h - t) :
      q * (h - t) ^ 2 ≤ (1 - q) * (q - t ^ 2) ↔ q * h - B * radius h ≤ t := by
    have he := product h hrhs
    have hhup : t - q * h ≤ B * radius h := by
      by_cases hl : t - q * h ≤ 0
      · exact hl.trans (mul_nonneg hB hrh)
      · have hp : 0 ≤ t - q * h := le_of_lt (lt_of_not_ge hl)
        apply (sq_le_sq₀ hp (mul_nonneg hB hrh)).1
        have hm₁ : t - q * h ≤ (1 - q) * h := by linarith
        have hm₂ : t - q * h ≤ q * (1 - h) := by linarith
        have hm := mul_le_mul hm₁ hm₂ hp (mul_nonneg (sub_nonneg.mpr hq₁) hh)
        have hh' := mul_le_mul_of_nonneg_left
          (show h * (1 - h) ≤ 1 - h ^ 2 by linarith)
          (mul_nonneg hq.le (sub_nonneg.mpr hq₁))
        calc
          (t - q * h) ^ 2 ≤ (1 - q) * h * (q * (1 - h)) := by simpa [pow_two] using hm
          _ = q * (1 - q) * (h * (1 - h)) := by ring
          _ ≤ q * (1 - q) * (1 - h ^ 2) := hh'
          _ = (B * radius h) ^ 2 := he.symm
    have hequiv : q * (h - t) ^ 2 ≤ (1 - q) * (q - t ^ 2) ↔
        (t - q * h) ^ 2 ≤ (B * radius h) ^ 2 := by
      constructor <;> intro H <;> nlinarith only [H, he]
    rw [hequiv, ← sq_abs (t - q * h), sq_le_sq₀ (abs_nonneg _) (mul_nonneg hB hrh), abs_le]
    exact ⟨fun H => by linarith [H.1], fun H => ⟨by linarith, hhup⟩⟩
  have high : q * (b + t) ^ 2 ≤ (1 - q) * (q - t ^ 2) ↔ t ≤ B * radius b - q * b := by
    have he := product b hrbs
    have hequiv : q * (b + t) ^ 2 ≤ (1 - q) * (q - t ^ 2) ↔
        (t + q * b) ^ 2 ≤ (B * radius b) ^ 2 := by
      constructor <;> intro H <;> nlinarith only [H, he]
    rw [hequiv, sq_le_sq₀ (add_nonneg ht (mul_nonneg hq.le hb)) (mul_nonneg hB hrb)]
    constructor <;> intro H <;> linarith
  have hbt := add_nonneg hb ht
  by_cases hs : h - t ≤ b + t
  · rw [max_eq_right hs, high]
    refine ⟨fun H => ⟨?_, H⟩, And.right⟩
    by_cases hpos : 0 ≤ h - t
    · apply (low hpos).1
      exact (mul_le_mul_of_nonneg_left ((sq_le_sq₀ hpos hbt).2 hs) hq.le).trans (high.2 H)
    · linarith [mul_nonneg (sub_nonneg.mpr hq₁) hh, mul_nonneg hB hrh]
  · have hs' := le_of_lt (lt_of_not_ge hs)
    have hpos := hbt.trans hs'
    rw [max_eq_left hs', low hpos]
    constructor
    · intro H
      exact ⟨H, high.1 ((mul_le_mul_of_nonneg_left ((sq_le_sq₀ hbt hpos).2 hs') hq.le).trans
        ((low hpos).2 H))⟩
    · exact And.left

private theorem floor_to_interval {h b d t : ℝ} (hh : 0 ≤ h) (hh₁ : h ≤ 1)
    (hb : 0 ≤ b) (hbh : b ≤ h) (hd : 0 ≤ d) (hd₁ : d ≤ 1) (ht : 0 ≤ t) (htd : t ≤ d) :
    (max (h - t) (b + t) ≤ 1 - t ∧
      (t ≤ d ^ 2 → d ^ 2 * max (h - t) (b + t) ^ 2 ≤ (1 - d ^ 2) * (d ^ 2 - t ^ 2))) ↔
      lowerTilt h b d ≤ t ∧ t ≤ upperTilt h b d := by
  let q := d ^ 2
  let B := d * radius d
  obtain ⟨hrd, _, hrds⟩ := radius_data hd hd₁
  obtain ⟨hrb, _, hrbs⟩ := radius_data hb (hbh.trans hh₁)
  obtain ⟨hrh, _, _⟩ := radius_data hh hh₁
  have hq : q ≤ 1 := (sq_le_sq₀ hd (by norm_num)).2 hd₁ |>.trans_eq (one_pow 2)
  have hqd : q ≤ d := by dsimp [q]; nlinarith [mul_nonneg hd (sub_nonneg.mpr hd₁)]
  have hB : 0 ≤ B := mul_nonneg hd hrd
  have hBs : B ^ 2 = q * (1 - q) := by simp [B, q, mul_pow, hrds]
  have hL : q * h - B * radius h ≤ q := by
    linarith [mul_nonneg hB hrh, mul_le_mul_of_nonneg_left hh₁ (show 0 ≤ q by positivity)]
  simp only [lowerTilt, upperTilt, max_eq_left hbh, min_eq_right hbh, max_le_iff, ht,
    true_and]
  change ((h - t ≤ 1 - t ∧ b + t ≤ 1 - t) ∧
    (t ≤ q → q * max (h - t) (b + t) ^ 2 ≤ (1 - q) * (q - t ^ 2))) ↔
      q * h - B * radius h ≤ t ∧
        t ≤ (if b + 2 * q ≤ 1 then min d ((1 - b) / 2) else B * radius b - q * b)
  have cap : (h - t ≤ 1 - t ∧ b + t ≤ 1 - t) ↔ t ≤ (1 - b) / 2 := by
    constructor
    · intro H
      linarith [H.2]
    · intro H
      exact ⟨by linarith, by linarith⟩
  rw [cap]
  by_cases he : d = 0
  · subst d
    have htZ : t = 0 := le_antisymm htd ht
    subst t
    have hb' : b ≤ 1 := hbh.trans hh₁
    simp [q, B, hb']
  have hq₀ : 0 < q := sq_pos_of_ne_zero he
  have rootq : q ≤ B * radius b - q * b ↔ b + 2 * q ≤ 1 := by
    have hr := low_endpoints hq₀ hq hh hh₁ hb (hbh.trans hh₁) hB hBs hq₀.le le_rfl
    simp only [hL, true_and] at hr
    have hbq : 0 ≤ 1 - q := sub_nonneg.mpr hq
    have hmax : 0 ≤ max (h - q) (b + q) :=
      (add_nonneg hb hq₀.le).trans (le_max_right _ _)
    rw [← hr, show (1 - q) * (q - q ^ 2) = q * (1 - q) ^ 2 by ring,
      mul_le_mul_iff_of_pos_left hq₀, sq_le_sq₀ hmax hbq, max_le_iff]
    constructor
    · intro H
      linarith [H.2]
    · intro H
      exact ⟨by linarith, by linarith⟩
  by_cases htq : t ≤ q
  · simp only [htq, true_implies]
    rw [low_endpoints hq₀ hq hh hh₁ hb (hbh.trans hh₁) hB hBs ht htq]
    by_cases H : b + 2 * q ≤ 1
    · have hU := htq.trans (rootq.2 H)
      have hc : t ≤ (1 - b) / 2 := by linarith
      simp [H, htd, hc, hU]
    · have hc (h : t ≤ B * radius b - q * b) : t ≤ (1 - b) / 2 := by
          -- The completed square bounds the lower state's height.
        have hsq : (t + q * b) ^ 2 ≤ (B * radius b) ^ 2 :=
          (sq_le_sq₀ (add_nonneg ht (mul_nonneg hq₀.le hb)) (mul_nonneg hB hrb)).2 (by linarith)
        rw [mul_pow, hBs, hrbs] at hsq
        have hpoly : q * (b + t) ^ 2 ≤ (1 - q) * (q - t ^ 2) := by nlinarith only [hsq]
        have hcmp : q * (b + t) ^ 2 ≤ q * (1 - t) ^ 2 :=
          hpoly.trans (by nlinarith only [sq_nonneg (q - t)])
        have hab := (sq_le_sq₀ (add_nonneg hb ht) (by linarith : 0 ≤ 1 - t)).1
          ((mul_le_mul_iff_of_pos_left hq₀).1 hcmp)
        linarith
      simp only [ite_eq_right H]
      exact ⟨And.right, fun h => ⟨hc h.2, h⟩⟩
  · simp only [htq, false_implies, and_true]
    have hlt := lt_of_not_ge htq
    have hlo := hL.trans hlt.le
    by_cases H : b + 2 * q ≤ 1
    · simp [H, hlo, htd]
    · have hu := lt_of_not_ge (mt rootq.1 H)
      simp [H, hlo, not_le.mpr (hu.trans hlt), show ¬ t ≤ (1 - b) / 2 by linarith]

private theorem feasibility_bounds {h b d : ℝ} (hh : 0 ≤ h) (hh₁ : h ≤ 1)
    (hb : 0 ≤ b) (hbh : b ≤ h) (hd : 0 ≤ d) (hd₁ : d ≤ 1) :
    Feasible h b d ↔ 0 ≤ lowerTilt h b d ∧ lowerTilt h b d ≤ upperTilt h b d ∧
      upperTilt h b d ≤ d := by
  let q := d ^ 2
  let B := d * radius d
  have hB : 0 ≤ B := by unfold B radius; positivity
  obtain ⟨hrd, hrd₁, hrds⟩ := radius_data hd hd₁
  obtain ⟨hrb, hrb₁, hrbs⟩ := radius_data hb (hbh.trans hh₁)
  obtain ⟨hrh, _, hrhs⟩ := radius_data hh hh₁
  have hBs : B ^ 2 = q * (1 - q) := by simp [q, B, mul_pow, hrds]
  have hq₀ : 0 ≤ q := sq_nonneg _
  have hsum : 0 ≤ B * (radius b + radius h) := mul_nonneg hB (add_nonneg hrb hrh)
  have hqd : q ≤ d := by dsimp [q]; nlinarith [mul_nonneg hd (sub_nonneg.mpr hd₁)]
  have hL : q * h - B * radius h ≤ q := by
    linarith [mul_nonneg hB hrh, mul_le_mul_of_nonneg_left hh₁ hq₀]
  simp only [Feasible, hd, true_and, lowerTilt, upperTilt, min_eq_right hbh, max_eq_left hbh]
  simp only [le_max_left, true_and]
  change 2 * q ≤ 1 - h * b + radius h * radius b ↔
    max 0 (q * h - B * radius h) ≤
        (if b + 2 * q ≤ 1 then min d ((1 - b) / 2) else B * radius b - q * b) ∧
      (if b + 2 * q ≤ 1 then min d ((1 - b) / 2) else B * radius b - q * b) ≤ d
  split_ifs with he
  · have hcap : q ≤ (1 - b) / 2 := by linarith
    have hf : 2 * q ≤ 1 - h * b + radius h * radius b := by
      linarith [mul_nonneg hrh hrb, mul_le_mul_of_nonneg_right hh₁ hb]
    exact iff_of_true hf
      ⟨max_le (hq₀.trans (le_min hqd hcap)) (hL.trans (le_min hqd hcap)), min_le_left _ _⟩
  · have hq : 0 < q := by
      by_contra! hn
      linarith [hbh.trans hh₁]
    have hupper : B * radius b - q * b ≤ d := by
      linarith [mul_le_mul_of_nonneg_left hrd₁ hd,
        mul_le_mul_of_nonneg_left hrb₁ hB, mul_nonneg hq₀ hb]
    simp only [max_le_iff, hupper, and_true]
    have hcombined : q * h - B * radius h ≤ B * radius b - q * b ↔
        2 * q ≤ 1 - h * b + radius h * radius b := by
      have hp : 0 < 1 + h * b + radius h * radius b := by
        linarith [mul_nonneg hh hb, mul_nonneg hrh hrb]
      have he₁ : (h + b) ^ 2 =
          (1 + h * b + radius h * radius b) * (1 + h * b - radius h * radius b) := by
        linear_combination (radius b ^ 2) * hrhs + (1 - h ^ 2) * hrbs
      have he₂ : (h + b) ^ 2 + (radius b + radius h) ^ 2 =
          2 * (1 + h * b + radius h * radius b) := by
        linear_combination hrbs + hrhs
      have hrewrite : q * h - B * radius h ≤ B * radius b - q * b ↔
          q * (h + b) ≤ B * (radius b + radius h) := by
        constructor <;> intro H <;> nlinarith only [H]
      rw [hrewrite, ← sq_le_sq₀ (mul_nonneg hq₀ (add_nonneg hh hb)) hsum,
        mul_pow, mul_pow, hBs]
      have hcancel : q ^ 2 * (h + b) ^ 2 ≤ q * (1 - q) * (radius b + radius h) ^ 2 ↔
          q * (h + b) ^ 2 ≤ (1 - q) * (radius b + radius h) ^ 2 := by
        rw [show q ^ 2 * (h + b) ^ 2 = q * (q * (h + b) ^ 2) by ring,
          mul_assoc, mul_le_mul_iff_of_pos_left hq]
      rw [hcancel]
      conv_rhs => rw [← mul_le_mul_iff_of_pos_right hp]
      have heq : q * (h + b) ^ 2 - (1 - q) * (radius b + radius h) ^ 2 =
          (2 * q - (1 - h * b + radius h * radius b)) *
            (1 + h * b + radius h * radius b) := by
        linear_combination he₁ - (1 - q) * he₂
      constructor <;> intro H <;> nlinarith only [H, heq]
    rw [hcombined]
    refine ⟨fun hf => ⟨?_, hf⟩, And.right⟩
    have hrad : radius h ≤ radius b := by
      apply (sq_le_sq₀ hrh hrb).1
      rw [hrhs, hrbs]
      linarith [(sq_le_sq₀ hb hh).2 hbh]
    have hqb : q ≤ 1 - b ^ 2 := by
      linarith [mul_le_mul_of_nonneg_right hbh hb, mul_le_mul_of_nonneg_right hrad hrb]
    have hsq : (q * b) ^ 2 ≤ (B * radius b) ^ 2 := by
      rw [mul_pow, mul_pow, hBs, hrbs]
      have hx := mul_le_mul_of_nonneg_left hqb hq₀
      nlinarith only [hx]
    linarith [(sq_le_sq₀ (mul_nonneg hq₀ hb) (mul_nonneg hB hrb)).1 hsq]

private theorem feasible_unit {c₁ c₂ d : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hc₁' : c₁ ≤ 1) (hc₂' : c₂ ≤ 1) (h : Feasible c₁ c₂ d) : d ≤ 1 := by
  obtain ⟨_, hr₁, _⟩ := radius_data hc₁ hc₁'
  obtain ⟨hr₂, hr₂', _⟩ := radius_data hc₂ hc₂'
  exact (sq_le_sq₀ h.1 (by norm_num : (0 : ℝ) ≤ 1)).1 (by
    simp only [one_pow]
    nlinarith only [h.2, mul_le_mul_of_nonneg_right hr₁ hr₂, hr₂', mul_nonneg hc₁ hc₂])

/-- The exact attained graph for two individual caps, including distance feasibility. -/
theorem amplitude_damping_individual_chord_iff (a d c₁ c₂ t D : ℝ)
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hc₁' : c₁ ≤ 1) (hc₂' : c₂ ≤ 1) :
    (∃ r s : DensityState (Fin 2), traceDistance r s = d ∧ Prepared c₁ c₂ r s ∧
      axialHalfChord r s = t ∧
      traceDistance (dampedState a ha₀ ha₁ r) (dampedState a ha₀ ha₁ s) = D) ↔
    Feasible c₁ c₂ d ∧ lowerTilt c₁ c₂ d ≤ t ∧ t ≤ upperTilt c₁ c₂ d ∧
      D = chordOutput a d t := by
  let h := max c₁ c₂
  let b := min c₁ c₂
  have hh : 0 ≤ h := hc₁.trans (le_max_left _ _)
  have hh₁ : h ≤ 1 := max_le hc₁' hc₂'
  have hb : 0 ≤ b := le_min hc₁ hc₂
  have hbh : b ≤ h := (min_le_left _ _).trans (le_max_left _ _)
  have eL : lowerTilt c₁ c₂ d = lowerTilt h b d := by
    simp [lowerTilt, h, b]
  have eU : upperTilt c₁ c₂ d = upperTilt h b d := by
    simp [upperTilt, h, b]
  have eF : Feasible c₁ c₂ d ↔ Feasible h b d := by
    rcases le_total c₁ c₂ with hle | hle
    · simp [Feasible, h, b, max_eq_right hle, min_eq_left hle, mul_comm]
    · simp [h, b, max_eq_left hle, min_eq_right hle]
  rw [amplitude_damping_individual_joint_iff a d c₁ c₂ t D ha₀ ha₁ hc₁ hc₂, eL, eU]
  constructor
  · rintro ⟨hd, hd₁, ht, htd, hcap, hpoly, hval⟩
    obtain ⟨hl, hu⟩ := (floor_to_interval hh hh₁ hb hbh hd hd₁ ht htd).1 ⟨hcap, hpoly⟩
    have hU : upperTilt h b d ≤ d := by
      obtain ⟨_, hr₁, _⟩ := radius_data hd hd₁
      obtain ⟨_, hr₂, _⟩ := radius_data hb (hbh.trans hh₁)
      have hprod := mul_le_mul hr₁ hr₂ (Real.sqrt_nonneg _) zero_le_one
      have hscaled := mul_le_mul_of_nonneg_left hprod hd
      simp only [upperTilt, min_eq_right hbh]
      split_ifs
      · exact min_le_left _ _
      · nlinarith only [hscaled, mul_nonneg (sq_nonneg d) hb]
    exact ⟨eF.2 ((feasibility_bounds hh hh₁ hb hbh hd hd₁).2
      ⟨le_max_left _ _, hl.trans hu, hU⟩), hl, hu, hval⟩
  · rintro ⟨hf, hl, hu, hval⟩
    have hd₁ := feasible_unit hc₁ hc₂ hc₁' hc₂' hf
    obtain ⟨hL, _, hU⟩ := (feasibility_bounds hh hh₁ hb hbh hf.1 hd₁).1 (eF.1 hf)
    have ht := hL.trans hl
    have htd := hu.trans hU
    obtain ⟨hcap, hpoly⟩ := (floor_to_interval hh hh₁ hb hbh hf.1 hd₁ ht htd).2 ⟨hl, hu⟩
    exact ⟨hf.1, hd₁, ht, htd, hcap, hpoly, hval⟩

private theorem output_le {a d x y : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h : y ≤ x) :
    chordOutput a d x ≤ chordOutput a d y := by
  apply Real.sqrt_le_sqrt
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left ((sq_le_sq₀ hy hx).2 h)
    (mul_nonneg ha₀ (sub_nonneg.mpr ha₁))) _

private theorem output_eq {a d x y : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxd : x ≤ d) (hyd : y ≤ d) :
    chordOutput a d x = chordOutput a d y ↔ x = y := by
  have hs {t : ℝ} (ht : 0 ≤ t) (htd : t ≤ d) :
      0 ≤ a * d ^ 2 - a * (1 - a) * t ^ 2 := by
    have ht' := (sq_le_sq₀ ht (ht.trans htd)).2 htd
    nlinarith only [mul_nonneg ha₀.le (sub_nonneg.mpr ht'), mul_nonneg (sq_nonneg a) (sq_nonneg t)]
  refine ⟨fun H => ?_, fun H => H ▸ rfl⟩
  have he := congrArg (fun z : ℝ => z ^ 2) H
  simp only [chordOutput, Real.sq_sqrt (hs hx hxd), Real.sq_sqrt (hs hy hyd)] at he
  have hz : a * (1 - a) * x ^ 2 = a * (1 - a) * y ^ 2 := by linarith
  have heq := mul_left_cancel₀ (mul_pos ha₀ (sub_pos.mpr ha₁)).ne' hz
  exact le_antisymm ((sq_le_sq₀ hx hy).1 heq.le) ((sq_le_sq₀ hy hx).1 heq.ge)

/-- Every output distance in the sharp interval occurs. With partial damping the two
endpoint equalities hold exactly at the corresponding extremal tilts. With full or
zero damping the output distance is constant over all preparations at fixed distance. -/
theorem amplitude_damping_individual_distance_interval (a d c₁ c₂ D : ℝ)
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hc₁' : c₁ ≤ 1) (hc₂' : c₂ ≤ 1) :
    ((∃ r s : DensityState (Fin 2), traceDistance r s = d ∧ Prepared c₁ c₂ r s ∧
      traceDistance (dampedState a ha₀ ha₁ r) (dampedState a ha₀ ha₁ s) = D) ↔
      Feasible c₁ c₂ d ∧ chordOutput a d (upperTilt c₁ c₂ d) ≤ D ∧
        D ≤ chordOutput a d (lowerTilt c₁ c₂ d)) ∧
    (∀ r s : DensityState (Fin 2), traceDistance r s = d → Prepared c₁ c₂ r s →
      let out := traceDistance (dampedState a ha₀ ha₁ r) (dampedState a ha₀ ha₁ s)
      (0 < a → a < 1 →
        ((out = chordOutput a d (upperTilt c₁ c₂ d) ↔ axialHalfChord r s = upperTilt c₁ c₂ d) ∧
         (out = chordOutput a d (lowerTilt c₁ c₂ d) ↔ axialHalfChord r s = lowerTilt c₁ c₂ d))) ∧
      (a = 0 → out = 0) ∧ (a = 1 → out = d)) := by
  let L := lowerTilt c₁ c₂ d
  let U := upperTilt c₁ c₂ d
  have bounds (hf : Feasible c₁ c₂ d) : 0 ≤ L ∧ L ≤ U ∧ U ≤ d := by
    have hd₁ := feasible_unit hc₁ hc₂ hc₁' hc₂' hf
    rcases le_total c₁ c₂ with h | h
    · have hf' : Feasible c₂ c₁ d := by
        unfold Feasible at hf ⊢
        rwa [mul_comm c₂ c₁, mul_comm (radius c₂) (radius c₁)]
      simpa only [L, U, lowerTilt, upperTilt, max_eq_right h, max_eq_left h, min_eq_right h,
        min_eq_left h] using (feasibility_bounds hc₂ hc₂' hc₁ h hf.1 hd₁).1 hf'
    · exact (feasibility_bounds hc₁ hc₁' hc₂ h hf.1 hd₁).1 hf
  have graph := fun t E => amplitude_damping_individual_chord_iff a d c₁ c₂ t E
    ha₀ ha₁ hc₁ hc₂ hc₁' hc₂'
  constructor
  · constructor
    · rintro ⟨r, s, hd, hp, hD⟩
      obtain ⟨hf, hL, hU, rfl⟩ := (graph _ D).1 ⟨r, s, hd, hp, rfl, hD⟩
      have h₀ := (bounds hf).1
      exact ⟨hf, output_le ha₀ ha₁ (h₀.trans (hL.trans hU)) (h₀.trans hL) hU,
        output_le ha₀ ha₁ (h₀.trans hL) h₀ hL⟩
    · rintro ⟨hf, hD₁, hD₂⟩
      have hcont : Continuous (chordOutput a d) := by unfold chordOutput; fun_prop
      obtain ⟨t, ht, he⟩ := intermediate_value_Icc' (bounds hf).2.1 hcont.continuousOn
        (show D ∈ Set.Icc (chordOutput a d U) (chordOutput a d L) from ⟨hD₁, hD₂⟩)
      obtain ⟨r, s, hd, hp, -, hD⟩ := (graph t D).2 ⟨hf, ht.1, ht.2, he.symm⟩
      exact ⟨r, s, hd, hp, hD⟩
  · intro r s hd hp
    dsimp only
    obtain ⟨hf, hL, hU, hout⟩ := (graph _ _).1 ⟨r, s, hd, hp, rfl, rfl⟩
    obtain ⟨h₀, hLU, hUd⟩ := bounds hf
    rw [hout]
    refine ⟨?_, ?_, ?_⟩
    · intro ha hb
      exact ⟨output_eq ha hb (h₀.trans hL) (h₀.trans hLU) (hU.trans hUd) hUd,
        output_eq ha hb (h₀.trans hL) h₀ (hU.trans hUd) (hLU.trans hUd)⟩
    · intro he
      simp [he, chordOutput]
    · intro he
      simp [he, chordOutput, Real.sqrt_sq hf.1]

end

end D5.S3.QuantumChannels.ContractionGeometry.AmplitudeDampingIndividualCaps
