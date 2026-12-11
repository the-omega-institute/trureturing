/- GID: D5/S3/Quantum/Dynamics/PulseControl/RepeatedTwoPulseOrder
   generality: I
   mirror-B: D5/B/S3/Quantum/Dynamics/PulseControl/RepeatedTwoPulseOrder
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Sharp Bloch-sphere comparison and phase law for repeated orders of two pulses. -/

import D5.S3.Quantum.Dynamics.TwoPulseOrder
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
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

section HorizonArithmetic

open Set

/-- Agreement on every pure unit probe at the given horizon. -/
def agreesAt (P Q : ℍ[ℝ]) (n : ℕ) : Prop :=
  ∀ x, IsUnitPure x → Q ^ n * x * star (Q ^ n) = P ^ n * x * star (P ^ n)

/-- The supremum of squared chords over pure unit probes at the given horizon. -/
def maximalChordSq (P Q : ℍ[ℝ]) (n : ℕ) : ℝ :=
  sSup (outputChordSq (P ^ n) (Q ^ n) '' {x | IsUnitPure x})

private def phaseWeight (z : Real.Angle) : ℝ :=
  (1 - z.cos) / 2

private theorem phaseWeight_coe (x : ℝ) :
    phaseWeight (↑(2 * x) : Real.Angle) = Real.sin x ^ 2 := by
  rw [phaseWeight, Real.Angle.cos_coe, Real.cos_two_mul']
  ring

private theorem horizon_phase (θ : ℝ) (n : ℕ) :
    n • (↑(2 * θ) : Real.Angle) = ↑(2 * (n * θ)) := by
  rw [← Real.Angle.coe_nsmul, nsmul_eq_mul]
  ring_nf

private theorem phaseWeight_bounds (z : Real.Angle) :
    0 ≤ phaseWeight z ∧ phaseWeight z ≤ 1 := by
  induction z using Real.Angle.induction_on with
  | h x =>
    exact ⟨by unfold phaseWeight; simp only [Real.Angle.cos_coe]; linarith [Real.cos_le_one x],
      by unfold phaseWeight; simp only [Real.Angle.cos_coe]; linarith [Real.neg_one_le_cos x]⟩

private theorem phaseWeight_eq_zero {z : Real.Angle} : phaseWeight z = 0 ↔ z = 0 := by
  rw [phaseWeight, div_eq_zero_iff, sub_eq_zero]
  norm_num only [OfNat.ofNat_ne_zero, or_false]
  rw [eq_comm, ← Real.Angle.cos_zero, Real.Angle.cos_eq_iff_eq_or_eq_neg, neg_zero, or_self]

private theorem phaseWeight_eq_one {z : Real.Angle} :
    phaseWeight z = 1 ↔ z = (↑Real.pi : Real.Angle) := by
  have hc : phaseWeight z = 1 ↔ z.cos = -1 := by unfold phaseWeight; constructor <;> intro h <;> linarith
  rw [hc, ← Real.Angle.cos_coe_pi, Real.Angle.cos_eq_iff_eq_or_eq_neg]
  simp

private def phaseChordSq (γ : ℝ) (z : Real.Angle) : ℝ :=
  let τ := γ * phaseWeight z
  16 * τ * (1 - τ)

private theorem phase_agreement {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (z : Real.Angle) :
    γ * phaseWeight z = 0 ∨ γ * phaseWeight z = 1 ↔
      γ = 0 ∨ (if γ = 1 then (2 : ℕ) • z = 0 else z = 0) := by
  by_cases hz : γ = 0
  · simp [hz]
  by_cases ho : γ = 1
  · simp [ho, phaseWeight_eq_zero, phaseWeight_eq_one, Real.Angle.two_nsmul_eq_zero_iff]
  have hlt : γ * phaseWeight z < 1 := calc
    γ * phaseWeight z ≤ γ * 1 := mul_le_mul_of_nonneg_left (phaseWeight_bounds z).2 hγ₀
    _ < 1 := by simpa using lt_of_le_of_ne hγ₁ ho
  simp [hz, ho, hlt.ne, mul_eq_zero, phaseWeight_eq_zero]

private theorem pulse_horizon_phase {u v : ℍ[ℝ]} (hu : IsUnitPure u) (hv : IsUnitPure v)
    (α β : ℝ) :
    let P := pulse v β * pulse u α
    let Q := pulse u α * pulse v β
    let a := P.re
    let γ := orderParameter u v α β / (1 - a ^ 2)
    let z : Real.Angle := ↑(2 * Real.arccos a)
    -1 < a → a < 1 → 0 ≤ γ ∧ γ ≤ 1 ∧
      ∀ n, maximalChordSq P Q n = phaseChordSq γ (n • z) ∧
        (agreesAt P Q n ↔ γ = 0 ∨ (if γ = 1 then (2 : ℕ) • (n • z) = 0 else n • z = 0)) := by
  dsimp only
  intro ha₀ ha₁
  have hden : 0 < 1 - (pulse v β * pulse u α).re ^ 2 := by
    nlinarith [mul_pos (show 0 < 1 + (pulse v β * pulse u α).re by linarith)
      (show 0 < 1 - (pulse v β * pulse u α).re by linarith)]
  have hphase := repeated_order_phase hu hv α β 0
  dsimp only at hphase
  have hγ₀ := div_nonneg hphase.2.2.2.2.1 hden.le
  have hγ₁ := (div_le_one hden).mpr hphase.2.2.2.2.2.1
  refine ⟨hγ₀, hγ₁, fun n => ?_⟩
  have hgeom := repeated_order_geometry hu hv α β n
  have hparam := (repeated_order_phase hu hv α β n).2.2.2.2.2.2.2 ha₀ ha₁
  dsimp only at hgeom hparam
  obtain ⟨_, _, _, _, _, _, ⟨x, hx, hmax⟩, hbound, hagree⟩ := hgeom
  have hgreatest : IsGreatest (outputChordSq _ _ '' {x | IsUnitPure x}) _ :=
    ⟨⟨x, hx, hmax⟩, by rintro _ ⟨y, hy, rfl⟩; exact (hbound y hy).2.1⟩
  refine ⟨?_, ?_⟩
  · rw [maximalChordSq, hgreatest.csSup_eq, hparam, phaseChordSq, horizon_phase, phaseWeight_coe]
  · unfold agreesAt
    rw [hagree, hparam]
    simpa only [horizon_phase, phaseWeight_coe] using
      (phase_agreement hγ₀ hγ₁ (n • (↑(2 * Real.arccos (pulse v β * pulse u α).re) : Real.Angle)))

private theorem phase_order {θ : ℝ} {r : ℚ} (hr : θ / Real.pi = (r : ℝ)) :
    addOrderOf (↑(2 * θ) : Real.Angle) = r.den := by
  have h : 2 * θ = (r : ℝ) * (2 * Real.pi) := by
    have heq := (div_eq_iff Real.pi_ne_zero).mp hr
    linarith
  rw [h]
  exact AddCircle.addOrderOf_coe_rat

/-- All rational agreement horizons and the first positive one, with a separate
period of one for zero amplitude. The denominator of a rational is reduced. -/
theorem rational_agreement_horizons {u v : ℍ[ℝ]} (hu : IsUnitPure u) (hv : IsUnitPure v)
    (α β : ℝ) (r : ℚ) :
    let P := pulse v β * pulse u α
    let Q := pulse u α * pulse v β
    let a := P.re
    let γ := orderParameter u v α β / (1 - a ^ 2)
    let q := r.den
    let period := if γ = 0 then 1 else if γ = 1 then q / q.gcd 2 else q
    -1 < a → a < 1 → Real.arccos a / Real.pi = (r : ℝ) →
      (∀ n, agreesAt P Q n ↔ period ∣ n) ∧
        IsLeast {n | 0 < n ∧ agreesAt P Q n} period := by
  dsimp only
  intro ha₀ ha₁ hr
  let P := pulse v β * pulse u α
  let Q := pulse u α * pulse v β
  let γ := orderParameter u v α β / (1 - P.re ^ 2)
  let z : Real.Angle := ↑(2 * Real.arccos P.re)
  let q := r.den
  let period := if γ = 0 then 1 else if γ = 1 then q / q.gcd 2 else q
  have hz : addOrderOf z = q := phase_order hr
  have hz₂ : addOrderOf ((2 : ℕ) • z) = q / q.gcd 2 := by
    rw [addOrderOf_nsmul', hz]
    decide
  have hagree (n : ℕ) : agreesAt P Q n ↔ period ∣ n := by
    rw [((pulse_horizon_phase hu hv α β ha₀ ha₁).2.2 n).2]
    change (γ = 0 ∨ (if γ = 1 then (2 : ℕ) • (n • z) = 0 else n • z = 0)) ↔ _
    by_cases hzero : γ = 0
    · simp [period, hzero]
    by_cases hone : γ = 1
    · simp only [period, hzero, hone, if_true, if_false, false_or]
      rw [smul_comm, ← addOrderOf_dvd_iff_nsmul_eq_zero, hz₂]
    · simp [period, hzero, hone, ← addOrderOf_dvd_iff_nsmul_eq_zero, hz]
  have hpos : 0 < period := by
    by_cases hzero : γ = 0
    · simp [period, hzero]
    by_cases hone : γ = 1
    · simp only [period, hzero, hone, if_true, if_false]
      exact Nat.div_pos (Nat.gcd_le_left 2 r.pos) (Nat.gcd_pos_of_pos_left 2 r.pos)
    · simpa [period, hzero, hone] using r.pos
  exact ⟨hagree, ⟨hpos, (hagree period).mpr dvd_rfl⟩,
    fun n hn => Nat.le_of_dvd hn.1 ((hagree n).mp hn.2)⟩

private theorem phase_grid {z : Real.Angle} {q : ℕ} (hq : 0 < q) (hz : addOrderOf z = q) :
    range (fun n : ℕ => n • z) =
      range (fun k : Fin q => (↑((k : ℕ) / (q : ℝ) * (2 * Real.pi)) : Real.Angle)) := by
  have htorsion (w : Real.Angle) : q • w = 0 ↔
      w ∈ range (fun k : Fin q => (↑((k : ℕ) / (q : ℝ) * (2 * Real.pi)) : Real.Angle)) := by
    rw [AddCircle.nsmul_eq_zero_iff hq]
    exact ⟨fun ⟨k, hk, heq⟩ => ⟨⟨k, hk⟩, heq⟩, fun ⟨k, heq⟩ => ⟨k, k.isLt, heq⟩⟩
  ext w
  constructor
  · rintro ⟨n, rfl⟩
    apply (htorsion _).mp
    rw [smul_comm, ← addOrderOf_dvd_iff_nsmul_eq_zero, hz]
    exact dvd_rfl
  · rintro ⟨k, rfl⟩
    obtain ⟨p, _, hp, hpz⟩ := (AddCircle.addOrderOf_eq_pos_iff hq).mp hz
    let g : Real.Angle := ↑((2 * Real.pi) / (q : ℝ))
    have hg : addOrderOf g = q := AddCircle.addOrderOf_period_div hq
    have hp' : p • g = z := by
      rw [← hpz]
      exact (AddCircle.natCast_div_mul_eq_nsmul _ _).symm
    obtain ⟨n, _, hn⟩ := Nat.exists_mul_mod_eq_of_coprime (k : ℕ) hp hq.ne'
    refine ⟨n, ?_⟩
    rw [← hp', smul_smul, mul_comm n p, ← mod_addOrderOf_nsmul, hg, hn,
      ← hg, mod_addOrderOf_nsmul]
    exact (AddCircle.natCast_div_mul_eq_nsmul _ _).symm

/-- The rational set of squared-chord maxima comprises exactly the values at the
equally spaced phases indexed by the reduced denominator. -/
theorem rational_maximal_chord_range {u v : ℍ[ℝ]} (hu : IsUnitPure u) (hv : IsUnitPure v)
    (α β : ℝ) (r : ℚ) :
    let P := pulse v β * pulse u α
    let Q := pulse u α * pulse v β
    let a := P.re
    let γ := orderParameter u v α β / (1 - a ^ 2)
    -1 < a → a < 1 → Real.arccos a / Real.pi = (r : ℝ) →
      range (maximalChordSq P Q) = range (fun k : Fin r.den =>
        let τ := γ * Real.sin ((k : ℕ) * Real.pi / (r.den : ℝ)) ^ 2
        16 * τ * (1 - τ)) := by
  dsimp only
  intro ha₀ ha₁ hr
  let γ := orderParameter u v α β / (1 - (pulse v β * pulse u α).re ^ 2)
  let z : Real.Angle := ↑(2 * Real.arccos (pulse v β * pulse u α).re)
  have hfun : maximalChordSq (pulse v β * pulse u α) (pulse u α * pulse v β) =
      phaseChordSq γ ∘ (fun n : ℕ => n • z) :=
    funext fun n => ((pulse_horizon_phase hu hv α β ha₀ ha₁).2.2 n).1
  rw [hfun, range_comp, phase_grid r.pos (phase_order hr), ← range_comp]
  congr 1
  funext k
  simp only [Function.comp_apply, phaseChordSq]
  rw [show (k : ℕ) / (r.den : ℝ) * (2 * Real.pi) =
      2 * ((k : ℕ) * Real.pi / (r.den : ℝ)) by ring, phaseWeight_coe]

end HorizonArithmetic

end

end D5.S3.Quantum.Dynamics.PulseControl.RepeatedTwoPulseOrder
