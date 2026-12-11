/- GID: D5/S3/Quantum/Dynamics/PulseControl/RepeatedTwoPulseOrder
   generality: I
   mirror-B: D5/B/S3/Quantum/Dynamics/PulseControl/RepeatedTwoPulseOrder
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Sharp Bloch-sphere comparison and phase law for repeated orders of two pulses. -/

import D5.S3.Quantum.Dynamics.TwoPulseOrder
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import D5.S3.Quantum.AURICOmega.UnitQuaternionPolar
import Mathlib.Tactic.LinearCombination

/-! # Quaternion geometry of repeated pulse orders -/

namespace D5.S3.Quantum.Dynamics.PulseControl.RepeatedTwoPulseOrder

open Quaternion TwoPulseOrder D5.S3.Quantum.AURICOmega.UnitQuaternionPolar

noncomputable section

/-- The squared separation of the outputs obtained by conjugation by two lifts. -/
def outputChordSq (P Q x : ℍ[ℝ]) : ℝ :=
  normSq (Q * x * star Q - P * x * star P)

/-- A quarter of the squared distance between the lifted orders after (n) rounds. -/
def repeatedParameter (P Q : ℍ[ℝ]) (n : ℕ) : ℝ :=
  normSq (Q ^ n - P ^ n) / 4

private theorem axis_im_unit {u : ℍ[ℝ]} (hu : IsUnitPure u) : normSq u.im = 1 := by
  simpa [normSq_def', hu.1] using hu.2

private theorem normSq_sub_units {P Q : ℍ[ℝ]} (hP : normSq P = 1) (hQ : normSq Q = 1) :
    normSq (Q - P) = 2 - 2 * (star P * Q).re := by
  rw [sub_eq_add_neg, normSq_add, normSq_neg, hP, hQ, star_neg, mul_neg, re_neg]
  have hre : (Q * star P).re = (star P * Q).re := by simp only [re_mul]; ring
  rw [hre]
  ring

private theorem norm_eq_one {q : ℍ[ℝ]} (hq : normSq q = 1) : ‖q‖ = 1 := by
  rw [normSq_eq_norm_mul_self] at hq
  nlinarith [norm_nonneg q]

private theorem unit_as_pulse (C : ℍ[ℝ]) (hC : normSq C = 1) :
    ∃ w : ℍ[ℝ], IsUnitPure w ∧ C = pulse w (2 * Real.arccos C.re) := by
  obtain ⟨w, hwre, hwn, heq⟩ := exists_eq_cos_arccos_add_sin_smul C (norm_eq_one hC)
  have hw : IsUnitPure w := ⟨hwre, by rw [normSq_eq_norm_mul_self, hwn, one_mul]⟩
  have him : w.im = w := by simpa [hwre] using w.re_add_im
  refine ⟨w, hw, heq.trans ?_⟩
  rw [pulse, him, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]

/-- The signed relative lift gives the exact pointwise chord, a sharp bound with a
unit pure witness, and the two phases of agreement at every natural horizon. -/
theorem repeated_order_geometry {u v : ℍ[ℝ]} (hu : IsUnitPure u) (hv : IsUnitPure v)
    (α β : ℝ) (n : ℕ) :
    let P := pulse v β * pulse u α
    let Q := pulse u α * pulse v β
    let C := star (P ^ n) * Q ^ n
    let τ := repeatedParameter P Q n
    0 ≤ τ ∧ τ ≤ 1 ∧ C.re = 1 - 2 * τ ∧ normSq C.im = 4 * τ * (1 - τ) ∧
    (C = 1 ↔ τ = 0) ∧ (C = -1 ↔ τ = 1) ∧
    (∃ x, IsUnitPure x ∧ outputChordSq (P ^ n) (Q ^ n) x = 16 * τ * (1 - τ)) ∧
    (∀ x, IsUnitPure x →
      outputChordSq (P ^ n) (Q ^ n) x = 4 * (normSq C.im - axisDot C.im x ^ 2) ∧
      outputChordSq (P ^ n) (Q ^ n) x ≤ 16 * τ * (1 - τ) ∧
      (outputChordSq (P ^ n) (Q ^ n) x = 16 * τ * (1 - τ) ↔ axisDot C.im x = 0) ∧
      (outputChordSq (P ^ n) (Q ^ n) x = 0 ↔
        C.im = 0 ∨ x = (Real.sqrt (normSq C.im))⁻¹ • C.im ∨
          x = -(Real.sqrt (normSq C.im))⁻¹ • C.im)) ∧
    ((∀ x, IsUnitPure x → Q ^ n * x * star (Q ^ n) = P ^ n * x * star (P ^ n)) ↔
      τ = 0 ∨ τ = 1) := by
  let A := pulse u α
  let B := pulse v β
  let P := B * A
  let Q := A * B
  have huim := axis_im_unit hu
  have hvim := axis_im_unit hv
  have hA : normSq A = 1 := pulse_unit huim α
  have hB : normSq B = 1 := pulse_unit hvim β
  have hP : normSq (P ^ n) = 1 := by simp [P, map_pow, map_mul, hA, hB]
  have hQ : normSq (Q ^ n) = 1 := by simp [Q, map_pow, map_mul, hA, hB]
  have hAstar : A * star A = 1 := by rw [self_mul_star, hA, coe_one]
  have hstarA : star A * A = 1 := by rw [star_mul_self, hA, coe_one]
  let Bn := P ^ n * star A
  have hBn : normSq Bn = 1 := by simp [Bn, map_mul, hP, hA]
  have hBnA : Bn * A = P ^ n := by
    change P ^ n * star A * A = P ^ n
    rw [mul_assoc, hstarA, mul_one]
  have hAP : SemiconjBy A P Q := mul_assoc A B A |>.symm
  have hABn : A * Bn = Q ^ n := by
    have h := (hAP.pow_right n).eq
    change A * (P ^ n * star A) = Q ^ n
    rw [← mul_assoc, h, mul_assoc, hAstar, mul_one]
  obtain ⟨w, hw, hpolar⟩ := unit_as_pulse Bn hBn
  let δ := 2 * Real.arccos Bn.re
  have hl : pulse w δ * A = P ^ n := by rw [← hpolar, hBnA]
  have hr : A * pulse w δ = Q ^ n := by rw [← hpolar, hABn]
  have hC : relative u w α δ = star (P ^ n) * Q ^ n := by
    unfold relative
    change star (pulse w δ * A) * (A * pulse w δ) = _
    rw [hl, hr]
  have hch (x : ℍ[ℝ]) : chordSq u w α δ x = outputChordSq (P ^ n) (Q ^ n) x := by
    change outputChordSq (pulse w δ * A) (A * pulse w δ) x = _
    rw [hl, hr]
  have hgeom := order_geometry huim (axis_im_unit hw) α δ
  dsimp only at hgeom
  simp only [hC, hch] at hgeom
  have ht : orderParameter u w α δ = repeatedParameter P Q n := by
    unfold repeatedParameter
    rw [normSq_sub_units hP hQ, hgeom.2.2.1]
    ring
  rw [ht] at hgeom
  obtain ⟨ht0, ht1, hre, him, hpos, hneg, _, _, hattain, hpoint⟩ := hgeom
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
    ((∀ x, IsUnitPure x → Q ^ n * x * star (Q ^ n) = P ^ n * x * star (P ^ n)) ↔
      repeatedParameter P Q n = 0 ∨ repeatedParameter P Q n = 1)
  refine ⟨ht0, ht1, hre, him, hpos, hneg, hattain, hpoint, ?_⟩
  constructor
  · intro heq
    obtain ⟨x, hx, hmax⟩ := hattain
    have hz : outputChordSq (P ^ n) (Q ^ n) x = 0 := by
      unfold outputChordSq
      rw [heq x hx, sub_self, map_zero]
    rw [hz, eq_comm, mul_eq_zero, mul_eq_zero] at hmax
    rcases hmax with (h | h) | h
    · norm_num at h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  · intro hend x hx
    apply sub_eq_zero.mp
    apply normSq_eq_zero.mp
    have hle := (hpoint x hx).2.1
    have hzero : 16 * repeatedParameter P Q n * (1 - repeatedParameter P Q n) = 0 := by
      rcases hend with h | h <;> rw [h] <;> norm_num
    rw [hzero] at hle
    exact le_antisymm hle normSq_nonneg

private theorem normSq_sub_add_im {P Q : ℍ[ℝ]} (hP : normSq P = 1)
    (hQ : normSq Q = 1) (hre : Q.re = P.re) :
    normSq (Q - P) + normSq (P.im + Q.im) = 4 * (1 - P.re ^ 2) := by
  simp only [normSq_def', re_sub, imI_sub, imJ_sub, imK_sub, re_add, imI_add, imJ_add,
    imK_add, re_im, imI_im, imJ_im, imK_im, hre] at hP hQ ⊢
  linear_combination 2 * hP + 2 * hQ

private theorem pulse_order_parameter {u v : ℍ[ℝ]} (hu : IsUnitPure u) (hv : IsUnitPure v)
    (α β : ℝ) :
    normSq (pulse u α * pulse v β - pulse v β * pulse u α) = 4 * orderParameter u v α β := by
  have hA := pulse_unit (axis_im_unit hu) α
  have hB := pulse_unit (axis_im_unit hv) β
  have hP : normSq (pulse v β * pulse u α) = 1 := by simp [map_mul, hA, hB]
  have hQ : normSq (pulse u α * pulse v β) = 1 := by simp [map_mul, hA, hB]
  have hre := (order_geometry (axis_im_unit hu) (axis_im_unit hv) α β).2.2.1
  rw [normSq_sub_units hP hQ]
  change 2 - 2 * (relative u v α β).re = _
  rw [hre]
  ring

private theorem equal_re_pow_sub {P Q : ℍ[ℝ]} (hP : normSq P = 1) (hQ : normSq Q = 1)
    (hre : Q.re = P.re) (n : ℕ) :
    let θ := Real.arccos P.re
    Real.sin θ • (Q ^ n - P ^ n) = Real.sin (n * θ) • (Q - P) := by
  obtain ⟨p, hpre, hp, hPpolar⟩ := exists_eq_cos_arccos_add_sin_smul P (norm_eq_one hP)
  obtain ⟨q, hqre, hq, hQpolar⟩ := exists_eq_cos_arccos_add_sin_smul Q (norm_eq_one hQ)
  rw [hre] at hQpolar
  let θ := Real.arccos P.re
  have hPn : P ^ n = (Real.cos (n * θ) : ℍ[ℝ]) + Real.sin (n * θ) • p :=
    (congrArg (· ^ n) hPpolar).trans (cos_add_sin_smul_pow p hpre hp θ n)
  have hQn : Q ^ n = (Real.cos (n * θ) : ℍ[ℝ]) + Real.sin (n * θ) • q :=
    (congrArg (· ^ n) hQpolar).trans (cos_add_sin_smul_pow q hqre hq θ n)
  have hsub : Q - P = Real.sin θ • q - Real.sin θ • p := by
    change Q = (Real.cos θ : ℍ[ℝ]) + Real.sin θ • q at hQpolar
    change P = (Real.cos θ : ℍ[ℝ]) + Real.sin θ • p at hPpolar
    rw [hQpolar, hPpolar, add_sub_add_left_eq_sub]
  change Real.sin θ • (Q ^ n - P ^ n) = Real.sin (n * θ) • (Q - P)
  rw [hQn, hPn, add_sub_add_left_eq_sub, hsub, ← smul_sub, ← smul_sub,
    smul_smul, smul_smul, mul_comm (Real.sin θ)]

/-- The common real coordinate of the two lifts gives the phase. The law includes
both scalar endpoints, and the noncentral expression applies at every natural horizon. -/
theorem repeated_order_phase {u v : ℍ[ℝ]} (hu : IsUnitPure u) (hv : IsUnitPure v)
    (α β : ℝ) (n : ℕ) :
    let P := pulse v β * pulse u α
    let Q := pulse u α * pulse v β
    let a := P.re
    let t := orderParameter u v α β
    Q.re = a ∧
    a = Real.cos (α / 2) * Real.cos (β / 2) -
      Real.sin (α / 2) * Real.sin (β / 2) * axisDot u v ∧
    -1 ≤ a ∧ a ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 - a ^ 2 ∧
    ((a = -1 ∨ a = 1) → P = Q ∧ repeatedParameter P Q n = 0) ∧
    (-1 < a → a < 1 →
      repeatedParameter P Q n = t / (1 - a ^ 2) * Real.sin (n * Real.arccos a) ^ 2) := by
  let P := pulse v β * pulse u α
  let Q := pulse u α * pulse v β
  let a := P.re
  let t := orderParameter u v α β
  have hA := pulse_unit (axis_im_unit hu) α
  have hB := pulse_unit (axis_im_unit hv) β
  have hP : normSq P = 1 := by simp [P, map_mul, hA, hB]
  have hQ : normSq Q = 1 := by simp [Q, map_mul, hA, hB]
  have hre : Q.re = a := by simp only [P, Q, a, re_mul]; ring
  have hscalar : a = Real.cos (α / 2) * Real.cos (β / 2) -
      Real.sin (α / 2) * Real.sin (β / 2) * axisDot u v := by
    simp [a, P, pulse, axisDot]
    ring
  have ht : normSq (Q - P) = 4 * t := pulse_order_parameter hu hv α β
  have hpar := normSq_sub_add_im hP hQ hre
  rw [ht] at hpar
  have ht0 : 0 ≤ t := by linarith [normSq_nonneg (a := Q - P)]
  have hbound : t ≤ 1 - a ^ 2 := by linarith [normSq_nonneg (a := P.im + Q.im)]
  have ha : a ^ 2 ≤ 1 := by linarith
  refine ⟨hre, hscalar, by nlinarith [sq_nonneg (a + 1)], by nlinarith [sq_nonneg (a - 1)],
    ht0, hbound, ?_, ?_⟩
  · intro hend
    change a = -1 ∨ a = 1 at hend
    have ha2 : a ^ 2 = 1 := by rcases hend with h | h <;> norm_num [h]
    have htzero : t = 0 := by linarith
    have hpq : P = Q := (sub_eq_zero.mp (normSq_eq_zero.mp (by rw [ht, htzero, mul_zero]))).symm
    refine ⟨hpq, ?_⟩
    change repeatedParameter P Q n = 0
    simp [repeatedParameter, hpq]
  · intro hleft hright
    have hden : 0 < 1 - a ^ 2 := by
      nlinarith [mul_pos (show 0 < 1 + a by linarith) (show 0 < 1 - a by linarith)]
    have hpow := congrArg normSq (equal_re_pow_sub hP hQ hre n)
    rw [normSq_smul, normSq_smul, ht, Real.sin_arccos, Real.sq_sqrt hden.le] at hpow
    change normSq (Q ^ n - P ^ n) / 4 = t / (1 - a ^ 2) * Real.sin (n * Real.arccos a) ^ 2
    rw [div_mul_eq_mul_div, eq_div_iff hden.ne']
    linear_combination hpow / 4

private theorem halfTurn_axes_sum {u v : ℍ[ℝ]} (hu : u.re = 0) (hv : v.re = 0)
    (α β : ℝ) :
    (pulse v β * pulse u α).im + (pulse u α * pulse v β).im =
      (2 * (Real.cos (β / 2) * Real.sin (α / 2))) • u +
      (2 * (Real.cos (α / 2) * Real.sin (β / 2))) • v := by
  ext <;> simp [pulse, hu, hv] <;> ring

private theorem axis_coefficients_zero {u v : ℍ[ℝ]} (hu : IsUnitPure u)
    (hv : IsUnitPure v) (hd : axisDot u v ^ 2 < 1) {r s : ℝ} (h : r • u + s • v = 0) :
    r = 0 ∧ s = 0 := by
  let d := axisDot u v
  have huu : axisDot u u = 1 := by
    have hunit := hu.2
    simp only [normSq_def', hu.1, axisDot] at hunit ⊢
    linear_combination hunit
  have hvv : axisDot v v = 1 := by
    have hunit := hv.2
    simp only [normSq_def', hv.1, axisDot] at hunit ⊢
    linear_combination hunit
  have hvu : axisDot v u = d := by simp only [axisDot, d]; ring
  have hlinear (w : ℍ[ℝ]) :
      axisDot (r • u + s • v) w = r * axisDot u w + s * axisDot v w := by
    simp only [axisDot, imI_add, imJ_add, imK_add, imI_smul, imJ_smul, imK_smul, smul_eq_mul]
    ring
  have hru := hlinear u
  have hsv := hlinear v
  rw [h, huu, hvu, show axisDot 0 u = 0 by simp [axisDot]] at hru
  rw [h, hvv, show axisDot u v = d from rfl, show axisDot 0 v = 0 by simp [axisDot]] at hsv
  have hr : r * (1 - d ^ 2) = 0 := by linear_combination d * hsv - hru
  have hr0 := (mul_eq_zero.mp hr).resolve_right (sub_pos.mpr hd).ne'
  exact ⟨hr0, by simpa [hr0] using hsv.symm⟩

/-- The phase amplitude saturates exactly for two half-turns on nonparallel unit axes. -/
theorem phase_amplitude_eq_one_iff {u v : ℍ[ℝ]} (hu : IsUnitPure u) (hv : IsUnitPure v)
    (α β : ℝ) :
    let a := (pulse v β * pulse u α).re
    (-1 < a → a < 1 →
      (orderParameter u v α β / (1 - a ^ 2) = 1 ↔
        Real.cos (α / 2) = 0 ∧ Real.cos (β / 2) = 0 ∧ axisDot u v ^ 2 < 1)) := by
  let P := pulse v β * pulse u α
  let Q := pulse u α * pulse v β
  let a := P.re
  let t := orderParameter u v α β
  change -1 < a → a < 1 → (t / (1 - a ^ 2) = 1 ↔ _)
  intro hleft hright
  have hden : 0 < 1 - a ^ 2 := by
    nlinarith [mul_pos (show 0 < 1 + a by linarith) (show 0 < 1 - a by linarith)]
  have hA := pulse_unit (axis_im_unit hu) α
  have hB := pulse_unit (axis_im_unit hv) β
  have hP : normSq P = 1 := by simp [P, map_mul, hA, hB]
  have hQ : normSq Q = 1 := by simp [Q, map_mul, hA, hB]
  have hre : Q.re = P.re := (repeated_order_phase hu hv α β 1).1
  have hpar := normSq_sub_add_im hP hQ hre
  rw [show normSq (Q - P) = 4 * t from pulse_order_parameter hu hv α β] at hpar
  have hsum := halfTurn_axes_sum hu.1 hv.1 α β
  change P.im + Q.im = _ at hsum
  rw [div_eq_iff hden.ne', one_mul]
  constructor
  · intro heq
    have hnorm : normSq (P.im + Q.im) = 0 := by linarith
    have hz := normSq_eq_zero.mp hnorm
    rw [hsum] at hz
    have ht : 0 < t := heq ▸ hden
    have hfactor : 0 < Real.sin (α / 2) ^ 2 * Real.sin (β / 2) ^ 2 *
        (1 - axisDot u v ^ 2) := ht
    have hd := pos_of_mul_pos_right hfactor (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    have hsinα : Real.sin (α / 2) ≠ 0 := by
      intro h
      simp [h] at hfactor
    have hsinβ : Real.sin (β / 2) ≠ 0 := by
      intro h
      simp [h] at hfactor
    obtain ⟨hβ, hα⟩ := axis_coefficients_zero hu hv (sub_pos.mp hd) hz
    have cancel (c s : ℝ) (hs : s ≠ 0) (h : 2 * (c * s) = 0) : c = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by norm_num))).resolve_right hs
    exact ⟨cancel _ _ hsinβ hα, cancel _ _ hsinα hβ, sub_pos.mp hd⟩
  · rintro ⟨hα, hβ, _⟩
    have hz : P.im + Q.im = 0 := by simp [hsum, hα, hβ]
    rw [hz, map_zero, add_zero] at hpar
    linarith

end

end D5.S3.Quantum.Dynamics.PulseControl.RepeatedTwoPulseOrder
