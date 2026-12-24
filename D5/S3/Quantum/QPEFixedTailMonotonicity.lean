/- GID: D5/S3/Quantum/QPEFixedTailMonotonicity
   generality: G
   mirror-B: D5/B/S3/Quantum/QPEFixedTailMonotonicity
   mirror-E: none(waiver:analytic-finite-register-proof)
   anchors: [mathlib/module/Mathlib.Analysis.Calculus.Deriv.MeanValue]
   utility: none
   digest: Strict increase of the fixed-count circular QPE tail from a grid point to a midpoint. -/

import D5.S3.Quantum.QPECircularTailThreshold
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The folded Fourier weights increase in retained pairs, with a singleton at an odd cutoff. -/

noncomputable section

open Set
open scoped BigOperators
namespace QuantumPhaseEstimationGeneral

private def cosecantSq (x : ℝ) : ℝ := (Real.sin x ^ 2)⁻¹

private def cosecantSlope (x : ℝ) : ℝ := -2 * Real.cos x / Real.sin x ^ 3

private lemma hasDerivAt_cosecantSq {x : ℝ} (hx : Real.sin x ≠ 0) :
    HasDerivAt cosecantSq (cosecantSlope x) x := by
  unfold cosecantSq cosecantSlope
  convert ((Real.hasDerivAt_sin x).pow 2).inv (pow_ne_zero _ hx) using 1
  simp only [Pi.pow_apply]
  field_simp
  ring

private lemma hasDerivAt_cosecantSlope {x : ℝ} (hx : Real.sin x ≠ 0) :
    HasDerivAt cosecantSlope ((2 + 6 * (Real.cos x / Real.sin x) ^ 2) * cosecantSq x) x := by
  unfold cosecantSlope cosecantSq
  convert (((Real.hasDerivAt_cos x).const_mul (-2)).div
    ((Real.hasDerivAt_sin x).pow 3) (pow_ne_zero _ hx)) using 1
  simp only [Pi.pow_apply]
  field_simp
  ring

private lemma sine_pos {x : ℝ} (hx : 0 < x) (hu : x ≤ Real.pi / 2) :
    0 < Real.sin x :=
  Real.sin_pos_of_pos_of_lt_pi hx (by linarith [Real.pi_pos])

private lemma cosecantSq_pos {x : ℝ} (hx : 0 < x) (hu : x ≤ Real.pi / 2) :
    0 < cosecantSq x := by
  unfold cosecantSq
  exact inv_pos.mpr (pow_pos (sine_pos hx hu) _)

private lemma cosecantSlope_mono {b : ℝ} (hb : 0 < b) :
    MonotoneOn cosecantSlope (Icc b (Real.pi / 2)) := by
  have hdiff (x : ℝ) (hx : x ∈ Icc b (Real.pi / 2)) := hasDerivAt_cosecantSlope
    (sine_pos (hb.trans_le hx.1) hx.2).ne'
  apply monotoneOn_of_deriv_nonneg (convex_Icc ..)
  · exact fun x hx => (hdiff x hx).continuousAt.continuousWithinAt
  · exact fun x hx => (hdiff x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    have h := interior_subset (s := Icc b (Real.pi / 2)) hx
    rw [(hdiff x h).deriv]
    exact mul_nonneg (by positivity) (cosecantSq_pos (hb.trans_le h.1) h.2).le

private def pairedCosecant (c t : ℝ) : ℝ := cosecantSq (c - t) + cosecantSq (c + t)

private def pairedSlope (c t : ℝ) : ℝ := -cosecantSlope (c - t) + cosecantSlope (c + t)

private lemma paired_deriv {c t : ℝ} (hl : Real.sin (c - t) ≠ 0) (hr : Real.sin (c + t) ≠ 0) :
    HasDerivAt (pairedCosecant c) (pairedSlope c t) t := by
  change HasDerivAt (fun u => cosecantSq (c - u) + cosecantSq (c + u)) _ t
  simpa only [pairedSlope, Function.comp_def, Pi.add_def, id_eq, mul_neg, mul_one] using
    ((hasDerivAt_cosecantSq hl).comp t ((hasDerivAt_id t).const_sub c)).add
      ((hasDerivAt_cosecantSq hr).comp t ((hasDerivAt_id t).const_add c))

private lemma paired_mono {b c T : ℝ} (hb : 0 < b)
    (hl : b ≤ c - T) (hu : c + T ≤ Real.pi / 2) :
    MonotoneOn (pairedCosecant c) (Icc 0 T) := by
  have hbounds (t : ℝ) (ht : t ∈ Icc 0 T) :
      c - t ∈ Icc b (Real.pi / 2) ∧ c + t ∈ Icc b (Real.pi / 2) := by
    obtain ⟨ht₀, ht₁⟩ := ht
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hdiff (t : ℝ) (ht : t ∈ Icc 0 T) := paired_deriv
    (sine_pos (hb.trans_le (hbounds t ht).1.1) (hbounds t ht).1.2).ne'
    (sine_pos (hb.trans_le (hbounds t ht).2.1) (hbounds t ht).2.2).ne'
  apply monotoneOn_of_deriv_nonneg (convex_Icc ..)
  · exact fun t ht => (hdiff t ht).continuousAt.continuousWithinAt
  · exact fun t ht => (hdiff t (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    have h : t ∈ Icc 0 T := interior_subset ht
    rw [(hdiff t h).deriv, pairedSlope]
    have hm := cosecantSlope_mono hb (hbounds t h).1 (hbounds t h).2
      (show c - t ≤ c + t by linarith [h.1])
    linarith

private lemma cot_le_inv {x : ℝ} (hx : 0 < x) (hu : x ≤ Real.pi / 2) :
    Real.cos x / Real.sin x ≤ x⁻¹ := by
  rw [div_le_iff₀ (sine_pos hx hu), ← div_eq_inv_mul, le_div_iff₀ hx]
  rcases hu.lt_or_eq with h | rfl
  · have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h⟩
    have ht := Real.le_tan hx.le h
    rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hc] at ht
    simpa [mul_comm] using ht
  · simp

private lemma pairedSlope_bound {b c T t : ℝ} (hb : 0 < b)
    (hl : b ≤ c - T) (hu : c + T ≤ Real.pi / 2) (ht : t ∈ Icc 0 T) :
    pairedSlope c t ≤ (2 + 6 * (b⁻¹)^2) * t * pairedCosecant c t := by
  rcases ht.1.eq_or_lt with h | h
  · subst t
    simp [pairedSlope]
  have hbounds (u : ℝ) (hu' : u ∈ Icc 0 t) :
      c - u ∈ Icc b (Real.pi / 2) ∧ c + u ∈ Icc b (Real.pi / 2) := by
    obtain ⟨h₀, h₁⟩ := hu'
    exact ⟨⟨by linarith [ht.2], by linarith [ht.2]⟩,
      ⟨by linarith [ht.2], by linarith [ht.2]⟩⟩
  let curvature := fun x : ℝ => (2 + 6 * (Real.cos x / Real.sin x) ^ 2) * cosecantSq x
  have hder (u : ℝ) (hu' : u ∈ Icc 0 t) :
      HasDerivAt (pairedSlope c) (curvature (c - u) + curvature (c + u)) u := by
    obtain ⟨h₁, h₂⟩ := hbounds u hu'
    have hd₁ := hasDerivAt_cosecantSlope (sine_pos (hb.trans_le h₁.1) h₁.2).ne'
    have hd₂ := hasDerivAt_cosecantSlope (sine_pos (hb.trans_le h₂.1) h₂.2).ne'
    change HasDerivAt (fun v => -cosecantSlope (c - v) + cosecantSlope (c + v)) _ u
    simpa only [curvature, Function.comp_def, Pi.add_def, Pi.neg_def, id_eq, mul_neg,
      mul_one, neg_neg] using
      ((hd₁.comp u ((hasDerivAt_id u).const_sub c)).neg).add
        (hd₂.comp u ((hasDerivAt_id u).const_add c))
  obtain ⟨u, hu', hmv⟩ :=
    exists_deriv_eq_slope (pairedSlope c) h
      (fun u hu' => (hder u hu').continuousAt.continuousWithinAt)
      (fun u hu' => (hder u (Ioo_subset_Icc_self hu')).differentiableAt.differentiableWithinAt)
  have hcurv (x : ℝ) (hx : x ∈ Icc b (Real.pi / 2)) :
      curvature x ≤ (2 + 6 * (b⁻¹)^2) * cosecantSq x := by
    have hx₀ := hb.trans_le hx.1
    have hc := (cot_le_inv hx₀ hx.2).trans (inv_anti₀ hb hx.1)
    have hcos := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hx.2⟩
    have hc₀ := div_nonneg hcos (sine_pos hx₀ hx.2).le
    have hs := pow_le_pow_left₀ hc₀ hc 2
    exact mul_le_mul_of_nonneg_right (by linarith) (cosecantSq_pos hx₀ hx.2).le
  have hu'' := Ioo_subset_Icc_self hu'
  obtain ⟨h₁, h₂⟩ := hbounds u hu''
  have hzero : pairedSlope c 0 = 0 := by simp [pairedSlope]
  rw [(hder u hu'').deriv, hzero, sub_zero, sub_zero] at hmv
  have hsum := add_le_add (hcurv _ h₁) (hcurv _ h₂)
  have hm := paired_mono hb hl hu ⟨hu'.1.le, hu'.2.le.trans ht.2⟩ ht hu'.2.le
  rw [← mul_add] at hsum
  have h' := hsum.trans (mul_le_mul_of_nonneg_left hm (by positivity))
  rw [hmv] at h'
  have h'' := (div_le_iff₀ h).mp h'
  simpa only [pairedSlope, mul_right_comm] using h''

private lemma even_pair_decreases {Q c : ℝ} (hQ : 2 ≤ Q)
    (hl : Real.pi / Q ≤ c - Real.pi / (2 * Q))
    (hu : c + Real.pi / (2 * Q) ≤ Real.pi / 2) :
    StrictAntiOn (fun t => Real.cos (Q * t) ^ 2 * pairedCosecant c t)
      (Icc 0 (Real.pi / (2 * Q))) := by
  let b := Real.pi / Q
  let T := Real.pi / (2 * Q)
  have hQ₀ : 0 < Q := by linarith
  have hb : 0 < b := div_pos Real.pi_pos hQ₀
  have hT : 0 < T := by dsimp [T]; positivity
  have hbounds (t : ℝ) (ht : t ∈ Icc 0 T) :
      c - t ∈ Icc b (Real.pi / 2) ∧ c + t ∈ Icc b (Real.pi / 2) := by
    obtain ⟨h₀, h₁⟩ := ht
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hdiff (t : ℝ) (ht : t ∈ Icc 0 T) := paired_deriv
    (sine_pos (hb.trans_le (hbounds t ht).1.1) (hbounds t ht).1.2).ne'
    (sine_pos (hb.trans_le (hbounds t ht).2.1) (hbounds t ht).2.2).ne'
  apply strictAntiOn_of_deriv_neg (convex_Icc ..)
  · exact (by fun_prop : Continuous (fun t : ℝ => Real.cos (Q * t) ^ 2)).continuousOn.mul
      (fun t ht => (hdiff t ht).continuousAt.continuousWithinAt)
  · intro t ht
    rw [interior_Icc] at ht
    have hdt := (((hasDerivAt_id t).const_mul Q).cos.pow 2).mul
      (hdiff t (Ioo_subset_Icc_self ht))
    change deriv ((fun x => Real.cos (Q * id x)) ^ 2 * pairedCosecant c) t < 0
    rw [hdt.deriv]
    change 2 * Real.cos (Q * t) ^ 1 * (-Real.sin (Q * t) * (Q * 1)) *
      pairedCosecant c t + Real.cos (Q * t) ^ 2 * pairedSlope c t < 0
    have hQt : Q * t < Real.pi / 2 := by
      have he : Q * T = Real.pi / 2 := by dsimp [T]; field_simp
      rw [← he]
      exact mul_lt_mul_of_pos_left ht.2 hQ₀
    have hc := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [mul_pos hQ₀ ht.1, Real.pi_pos], hQt⟩
    have htan := Real.le_tan (mul_nonneg hQ₀.le ht.1.le) hQt
    rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hc] at htan
    have hG : 0 < pairedCosecant c t := by
      obtain ⟨h₁, h₂⟩ := hbounds t (Ioo_subset_Icc_self ht)
      exact add_pos (cosecantSq_pos (hb.trans_le h₁.1) h₁.2)
        (cosecantSq_pos (hb.trans_le h₂.1) h₂.2)
    have hconstant : 2 + 6 * (b⁻¹)^2 < 2 * Q^2 := by
      have hp := Real.pi_gt_three
      have hh : b⁻¹ = Q / Real.pi := inv_div _ _
      rw [hh, div_pow]
      have hpi : (9 : ℝ) < Real.pi^2 := by nlinarith [sq_nonneg (Real.pi - 3)]
      have hbound : (Q^2 / Real.pi^2) < Q^2 / 9 := by
        apply div_lt_div_of_pos_left (sq_pos_of_pos hQ₀) (by norm_num) hpi
      nlinarith [sq_nonneg (Q - 2)]
    have hS := (pairedSlope_bound hb hl hu (Ioo_subset_Icc_self ht)).trans_lt
      (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hconstant ht.1) hG)
    have hS' := mul_lt_mul_of_pos_left hS (pow_pos hc 2)
    have htan' := mul_le_mul_of_nonneg_left htan
      (show 0 ≤ 2 * Real.cos (Q * t) * Q * pairedCosecant c t by positivity)
    simp only [pow_one, mul_one] at *
    linarith only [hS', htan']

private lemma sineSq_strictMonoOn :
    StrictMonoOn (fun a : ℝ => Real.sin (Real.pi * a)^2) (Icc 0 (1 / 2)) := by
  intro a ha b hb hab
  have h₁ : 0 ≤ Real.pi * a := mul_nonneg Real.pi_pos.le ha.1
  have h₂ : Real.pi * b ≤ Real.pi / 2 := by
    linarith [mul_le_mul_of_nonneg_left hb.2 Real.pi_pos.le]
  have hs := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos, h₁])
    h₂ (mul_lt_mul_of_pos_left hab Real.pi_pos)
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi h₁ (by
    linarith [mul_le_mul_of_nonneg_left ha.2 Real.pi_pos.le, Real.pi_pos])
  exact (sq_lt_sq₀ hsin (hsin.trans hs.le)).mpr hs

private lemma positive_product_strictMonoOn {G : ℝ → ℝ}
    (hG : MonotoneOn G (Icc 0 (1 / 2))) (hp : ∀ a ∈ Icc 0 (1 / 2), 0 < G a) :
    StrictMonoOn (fun a => Real.sin (Real.pi * a)^2 * G a) (Icc 0 (1 / 2)) := by
  intro a ha b hb hab
  exact (mul_lt_mul_of_pos_right (sineSq_strictMonoOn ha hb hab) (hp a ha)).trans_le
    (mul_le_mul_of_nonneg_left (hG ha hb hab.le) (sq_nonneg _))

private lemma odd_pair_increases {M j : ℕ} (hj : 1 ≤ j) (hM : j < M) :
    let b := Real.pi / (2 * M)
    StrictMonoOn (fun a => Real.sin (Real.pi * a)^2 * pairedCosecant (b * j) (b * a))
      (Icc 0 (1 / 2)) := by
  dsimp only
  let b := Real.pi / (2 * (M : ℝ))
  have hM₀ : 0 < M := by omega
  have hb : 0 < b := by dsimp [b]; positivity
  have hm : b * M = Real.pi / 2 := by
    have : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
    dsimp [b]
    field_simp
  have hj₀ : 1 ≤ (j : ℝ) := by exact_mod_cast hj
  have hj₁ : (j : ℝ) + 1 ≤ M := by exact_mod_cast (show j + 1 ≤ M by omega)
  have hl : b / 2 ≤ b * j - b / 2 := by nlinarith
  have hu : b * j + b / 2 ≤ Real.pi / 2 := by nlinarith
  have hmem (a : ℝ) (ha : a ∈ Icc 0 (1 / 2)) : b * a ∈ Icc 0 (b / 2) :=
    ⟨mul_nonneg hb.le ha.1, by nlinarith [ha.2]⟩
  apply positive_product_strictMonoOn
  · intro a ha d hd had
    exact paired_mono (half_pos hb) hl hu (hmem a ha) (hmem d hd)
      (mul_le_mul_of_nonneg_left had hb.le)
  · intro a ha
    obtain ⟨h₀, h₁⟩ := hmem a ha
    exact add_pos (cosecantSq_pos (by linarith) (by linarith))
      (cosecantSq_pos (by linarith) (by linarith))

private lemma even_pair_increases {M j : ℕ} (hj : 1 ≤ j) (hM : j < M) :
    let b := Real.pi / (2 * M)
    StrictMonoOn (fun a => Real.sin (Real.pi * a)^2 *
      (cosecantSq (b * (j + a)) + cosecantSq (b * (j + 1 - a)))) (Icc 0 (1 / 2)) := by
  dsimp only
  let Q : ℝ := 2 * M
  let b := Real.pi / Q
  have hQ : 2 ≤ Q := by
    have hm : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
    dsimp [Q]; linarith
  have hQ₀ : 0 < Q := by linarith
  have hb : 0 < b := div_pos Real.pi_pos hQ₀
  have hm : b * M = Real.pi / 2 := by
    have hh := div_mul_cancel₀ Real.pi hQ₀.ne'
    change b * Q = Real.pi at hh
    dsimp [Q] at hh
    linarith
  have hT : Real.pi / (2 * Q) = b / 2 := by dsimp [b]; ring
  have hj₀ : 1 ≤ (j : ℝ) := by exact_mod_cast hj
  have hj₁ : (j : ℝ) + 1 ≤ M := by exact_mod_cast (show j + 1 ≤ M by omega)
  let c := b * ((j : ℝ) + 1 / 2)
  have hl : b ≤ c - Real.pi / (2 * Q) := by rw [hT]; dsimp [c]; nlinarith
  have hu : c + Real.pi / (2 * Q) ≤ Real.pi / 2 := by rw [hT]; dsimp [c]; nlinarith
  let t := fun a : ℝ => b * (1 / 2 - a)
  have hmem (a : ℝ) (ha : a ∈ Icc 0 (1 / 2)) : t a ∈ Icc 0 (Real.pi / (2 * Q)) := by
    rw [hT]
    exact ⟨mul_nonneg hb.le (sub_nonneg.mpr ha.2), by dsimp [t]; nlinarith [ha.1]⟩
  have he (a : ℝ) :
      Real.cos (Q * t a)^2 * pairedCosecant c (t a) =
        Real.sin (Real.pi * a)^2 *
          (cosecantSq (b * (j + a)) + cosecantSq (b * (j + 1 - a))) := by
    have h : Q * b = Real.pi := mul_div_cancel₀ _ hQ₀.ne'
    have h' : Q * t a = Real.pi / 2 - Real.pi * a := by
      dsimp [t]
      rw [← mul_assoc, h]
      ring
    rw [h', Real.cos_pi_div_two_sub]
    unfold pairedCosecant
    rw [show c - t a = b * (j + a) by dsimp [c, t]; ring,
      show c + t a = b * (j + 1 - a) by dsimp [c, t]; ring]
  intro a ha d hd had
  change Real.sin (Real.pi * a)^2 * _ < Real.sin (Real.pi * d)^2 * _
  rw [← he a, ← he d]
  exact even_pair_decreases hQ hl hu (hmem d hd) (hmem a ha)
    (mul_lt_mul_of_pos_left (show 1 / 2 - d < 1 / 2 - a by linarith) hb)

private def fixedRankWeight (M : ℕ) (i : Fin (2 * M)) (a : ℝ) : ℝ :=
  Real.sin (Real.pi * a)^2 *
    cosecantSq (Real.pi / (2 * M) * evenGridDistance M a i)

private lemma rank_distance_bounds {M : ℕ} {i : Fin (2 * M)} (hi : 0 < i.val)
    {a : ℝ} (ha : a ∈ Icc 0 (1 / 2)) :
    0 < evenGridDistance M a i ∧ evenGridDistance M a i ≤ M := by
  obtain ⟨ha₀, ha₁⟩ := ha
  have hlt := i.isLt
  unfold evenGridDistance
  split_ifs with h
  · have hj : 1 ≤ ((i.val + 1) / 2 : ℕ) ∧ (i.val + 1) / 2 ≤ M := by omega
    have h₀ : (1 : ℝ) ≤ ↑((i.val + 1) / 2) := by exact_mod_cast hj.1
    have h₁ : (↑((i.val + 1) / 2) : ℝ) ≤ M := by exact_mod_cast hj.2
    constructor <;> linarith
  · have hj : 1 ≤ (i.val / 2 : ℕ) ∧ i.val / 2 + 1 ≤ M := by omega
    have h₀ : (1 : ℝ) ≤ ↑(i.val / 2) := by exact_mod_cast hj.1
    have h₁ : (↑(i.val / 2) : ℝ) + 1 ≤ M := by exact_mod_cast hj.2
    constructor <;> linarith

private lemma fixedRankWeight_pair {M N : ℕ} (hN : 0 < N) (hnext : N + 1 < 2 * M) :
    StrictMonoOn (fun a => fixedRankWeight M ⟨N, by omega⟩ a +
      fixedRankWeight M ⟨N + 1, hnext⟩ a) (Icc 0 (1 / 2)) := by
  let j := (N + 1) / 2
  have hj : 1 ≤ j := by dsimp [j]; omega
  have hM : j < M := by dsimp [j]; omega
  by_cases hodd : N % 2 = 1
  · have hnext_even : (N + 1) % 2 ≠ 1 := by omega
    simpa [fixedRankWeight, evenGridDistance, hodd, hnext_even, pairedCosecant, j,
      mul_sub, mul_add] using odd_pair_increases hj hM
  · have hnext_odd : (N + 1) % 2 = 1 := by omega
    have h₁ : N / 2 = j := by dsimp [j]; omega
    have h₂ : (N + 1 + 1) / 2 = j + 1 := by dsimp [j]; omega
    simpa [fixedRankWeight, evenGridDistance, hodd, hnext_odd, h₁, h₂, mul_add] using
      even_pair_increases hj hM

private lemma fixedRankWeight_last {M N : ℕ} (hN : N + 1 = 2 * M) :
    StrictMonoOn (fixedRankWeight M ⟨N, by omega⟩) (Icc 0 (1 / 2)) := by
  have hM : 0 < M := by omega
  have hm : (1 : ℝ) ≤ M := by exact_mod_cast hM
  let b := Real.pi / (2 * (M : ℝ))
  have hb : 0 < b := by dsimp [b]; positivity
  have heb : b * M = Real.pi / 2 := by
    have h₀ : (M : ℝ) ≠ 0 := by positivity
    dsimp [b]
    field_simp
  have hd (a : ℝ) :
      evenGridDistance M a ⟨N, by omega⟩ = (M : ℝ) - a := by
    have hodd : N % 2 = 1 := by omega
    simp [evenGridDistance, hodd, hN]
  change StrictMonoOn (fun a => Real.sin (Real.pi * a)^2 *
    cosecantSq (b * evenGridDistance M a ⟨N, by omega⟩)) _
  simp_rw [hd]
  have hbounds (a : ℝ) (ha : a ∈ Icc 0 (1 / 2)) :
      0 < b * ((M : ℝ) - a) ∧ b * ((M : ℝ) - a) ≤ Real.pi / 2 := by
    exact ⟨mul_pos hb (by linarith [ha.2]), by nlinarith [ha.1]⟩
  apply positive_product_strictMonoOn
  · intro a ha d hd had
    obtain ⟨hₐ, hₐ'⟩ := hbounds a ha
    obtain ⟨h_d, h_d'⟩ := hbounds d hd
    have hs := Real.monotoneOn_sin
      (show b * ((M : ℝ) - d) ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) from
        ⟨by linarith [Real.pi_pos], h_d'⟩)
      (show b * ((M : ℝ) - a) ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) from
        ⟨by linarith [Real.pi_pos], hₐ'⟩)
      (mul_le_mul_of_nonneg_left (by linarith) hb.le)
    have hs₀ := sine_pos h_d h_d'
    exact inv_anti₀ (pow_pos hs₀ _) (pow_le_pow_left₀ hs₀.le hs _)
  · intro a ha
    exact cosecantSq_pos (hbounds a ha).1 (hbounds a ha).2

private lemma sum_retained_succ {M N : ℕ} (hN : N < 2 * M) (f : Fin (2 * M) → ℝ) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * M) => N ≤ i.val), f i) =
      f ⟨N, hN⟩ +
        ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * M) => N + 1 ≤ i.val), f i := by
  have hf : Finset.univ.filter (fun i : Fin (2 * M) => N ≤ i.val) =
      insert (⟨N, hN⟩ : Fin (2 * M)) (Finset.univ.filter (fun i => N + 1 ≤ i.val)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hf, Finset.sum_insert]
  simp

private lemma sum_retained_empty {M N : ℕ} (hN : 2 * M ≤ N) (f : Fin (2 * M) → ℝ) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * M) => N ≤ i.val), f i) = 0 := by
  have hf : Finset.univ.filter (fun i : Fin (2 * M) => N ≤ i.val) = ∅ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    have := i.isLt
    omega
  rw [hf, Finset.sum_empty]

private lemma fixedRankWeight_sum_strict {M N : ℕ} (hN : 0 < N) (hQ : N < 2 * M) :
    StrictMonoOn (fun a => ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * M) => N ≤ i.val),
      fixedRankWeight M i a) (Icc 0 (1 / 2)) := by
  intro a ha d hd had
  dsimp only
  rw [sum_retained_succ hQ, sum_retained_succ hQ]
  by_cases hnext : N + 1 < 2 * M
  · rw [sum_retained_succ hnext, sum_retained_succ hnext, ← add_assoc, ← add_assoc]
    have hp := fixedRankWeight_pair hN hnext ha hd had
    by_cases hremain : N + 2 < 2 * M
    · exact add_lt_add hp (fixedRankWeight_sum_strict (N := N + 2) (by omega) hremain ha hd had)
    · simpa only [sum_retained_empty (Nat.le_of_not_gt hremain), add_zero] using hp
  · have hlast : N + 1 = 2 * M := by omega
    simpa only [sum_retained_empty hlast.ge, add_zero] using fixedRankWeight_last hlast ha hd had
termination_by 2 * M - N

private lemma fixedTail_eq_scaled_sum (n N : ℕ) (hN : 0 < N) {a : ℝ}
    (ha : a ∈ Icc 0 (1 / 2)) :
    let M := 2 ^ n
    evenGridFixedTail M N a =
      ((2 * (M : ℝ))^2)⁻¹ *
        ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * M) => N ≤ i.val),
          fixedRankWeight M i a := by
  dsimp only
  rw [evenGridFixedTail_eq_kernel n N ha, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  let M := 2 ^ n
  have hM : 0 < M := by dsimp [M]; positivity
  have hQ : (0 : ℝ) < ↑(2 * M : ℕ) := by positivity
  have hiN := (Finset.mem_filter.mp hi).2
  have hd := (rank_distance_bounds (hN.trans_le hiN) ha).1
  rw [ite_eq_right (div_pos hd hQ).ne']
  unfold fixedRankWeight cosecantSq
  push_cast
  rw [show Real.pi * (evenGridDistance (2 ^ n) a i / (2 * (2 : ℝ)^n)) =
    Real.pi / (2 * (2 : ℝ)^n) * evenGridDistance (2 ^ n) a i by ring, div_pow, mul_pow]
  ring

/-- Every nonempty proper retained tail strictly increases from the grid point to the midpoint
and is continuous on the full closed interval. -/
theorem evenGridFixedTail_strictMonoOn_and_continuousOn (n N : ℕ) (hN : 0 < N)
    (hQ : N < 2 * 2 ^ n) :
    StrictMonoOn (evenGridFixedTail (2 ^ n) N) (Icc 0 (1 / 2)) ∧
      ContinuousOn (evenGridFixedTail (2 ^ n) N) (Icc 0 (1 / 2)) := by
  constructor
  · intro a ha d hd had
    rw [fixedTail_eq_scaled_sum n N hN ha, fixedTail_eq_scaled_sum n N hN hd]
    exact mul_lt_mul_of_pos_left (fixedRankWeight_sum_strict hN hQ ha hd had) (by positivity)
  · apply Continuous.continuousOn
    unfold evenGridFixedTail
    apply continuous_finsetSum _ fun i _ => ?_
    unfold probability amplitude
    apply Continuous.pow (Continuous.norm (continuous_const.mul ?_)) _
    apply continuous_finsetSum _ fun k _ => ?_
    unfold phase
    fun_prop

end QuantumPhaseEstimationGeneral
