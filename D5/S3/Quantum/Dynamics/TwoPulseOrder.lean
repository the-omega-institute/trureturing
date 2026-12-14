/- GID: D5/S3/Quantum/Dynamics/TwoPulseOrder
   generality: G
   mirror-B: D5/B/S3/Quantum/Dynamics/TwoPulseOrder
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Exact Bloch chords and joint axis and probe optima for two swapped pulses. -/

module

public import Mathlib.Algebra.Quaternion
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith

/-! # Comparing two pulse orders on the pure Bloch sphere -/

namespace D5.S3.Quantum.Dynamics.TwoPulseOrder

open Quaternion

noncomputable section

@[expose] public section

/-- The Euclidean dot product of the imaginary coordinates. -/
def axisDot (u v : ℍ[ℝ]) : ℝ :=
  u.imI * v.imI + u.imJ * v.imJ + u.imK * v.imK

/-- A point on the unit sphere of pure Hamilton quaternions. -/
def IsUnitPure (x : ℍ[ℝ]) : Prop := x.re = 0 ∧ normSq x = 1

/-- The Hamilton lift of a right-handed rotation by the given angle. -/
def pulse (u : ℍ[ℝ]) (α : ℝ) : ℍ[ℝ] :=
  (Real.cos (α / 2) : ℍ[ℝ]) + Real.sin (α / 2) • u.im

/-- With `P = B * A` and `Q = A * B`, the signed relative lift in the input frame. -/
def relative (u v : ℍ[ℝ]) (α β : ℝ) : ℍ[ℝ] :=
  star (pulse v β * pulse u α) * (pulse u α * pulse v β)

/-- Squared Euclidean separation of the two conjugated outputs. -/
def chordSq (u v : ℍ[ℝ]) (α β : ℝ) (x : ℍ[ℝ]) : ℝ :=
  let A := pulse u α
  let B := pulse v β
  let P := B * A
  let Q := A * B
  normSq (Q * x * star Q - P * x * star P)

/-- The angle-dependent factor of the commutator parameter. -/
def areaFactor (α β : ℝ) : ℝ := Real.sin (α / 2) ^ 2 * Real.sin (β / 2) ^ 2

/-- The parameter determining the scalar part of the relative lift. -/
def orderParameter (u v : ℍ[ℝ]) (α β : ℝ) : ℝ :=
  areaFactor α β * (1 - axisDot u v ^ 2)

private theorem im_normSq (q : ℍ[ℝ]) : normSq q = q.re ^ 2 + normSq q.im := by
  simp [normSq_def', add_assoc]

/-- A pure unit quaternion has squared imaginary norm one. -/
theorem IsUnitPure.normSq_im {q : ℍ[ℝ]} (hq : IsUnitPure q) : normSq q.im = 1 := by
  simpa [im_normSq q, hq.1] using hq.2

private theorem dot_self_of_pure {q : ℍ[ℝ]} (hq : q.re = 0) : axisDot q q = normSq q := by
  rw [normSq_def', hq]
  unfold axisDot
  ring

private theorem residual_normSq {w x : ℍ[ℝ]} (hw : w.re = 0) (hx : IsUnitPure x) :
    normSq (w - axisDot w x • x) = normSq w - axisDot w x ^ 2 := by
  set d := axisDot w x with hd
  have hdot : w.imI * x.imI + w.imJ * x.imJ + w.imK * x.imK = d := hd.symm
  have hunit := hx.2
  simp only [normSq_def', hx.1, zero_pow (by decide : 2 ≠ 0), zero_add] at hunit
  simp only [normSq_def', re_sub, re_smul, imI_sub, imJ_sub, imK_sub, imI_smul, imJ_smul,
    imK_smul, smul_eq_mul, hw, hx.1, mul_zero, sub_zero, zero_pow (by decide : 2 ≠ 0), zero_add]
  linear_combination d ^ 2 * hunit - 2 * d * hdot

private theorem commutator_normSq (p q : ℍ[ℝ]) :
    normSq (p * q - q * p) =
      4 * (normSq p.im * normSq q.im - axisDot p q ^ 2) := by
  simp only [normSq_def', re_sub, imI_sub, imJ_sub, imK_sub, re_mul, imI_mul, imJ_mul,
    imK_mul, re_im, imI_im, imJ_im, imK_im, axisDot]
  ring

theorem pulse_unit {u : ℍ[ℝ]} (hu : normSq u.im = 1) (α : ℝ) :
    normSq (pulse u α) = 1 := by
  rw [pulse, normSq_add, normSq_coe, normSq_smul, hu]
  simp [Real.cos_sq_add_sin_sq]

private theorem relative_unit {u v : ℍ[ℝ]} (hu : normSq u.im = 1) (hv : normSq v.im = 1)
    (α β : ℝ) : normSq (relative u v α β) = 1 := by
  simp [relative, map_mul, pulse_unit hu, pulse_unit hv]

private theorem axisDot_pulse (u v : ℍ[ℝ]) (α β : ℝ) :
    axisDot (pulse u α) (pulse v β) = Real.sin (α / 2) * Real.sin (β / 2) * axisDot u v := by
  simp [axisDot, pulse]
  ring

private theorem pulse_im_normSq {u : ℍ[ℝ]} (hu : normSq u.im = 1) (α : ℝ) :
    normSq (pulse u α).im = Real.sin (α / 2) ^ 2 := by
  have hi : (pulse u α).im = Real.sin (α / 2) • u.im := by ext <;> simp [pulse]
  rw [hi, normSq_smul, hu, mul_one]

private theorem relative_re {u v : ℍ[ℝ]} (hu : normSq u.im = 1) (hv : normSq v.im = 1)
    (α β : ℝ) : (relative u v α β).re = 1 - 2 * orderParameter u v α β := by
  set A := pulse u α
  set B := pulse v β
  set C := relative u v α β
  have hp : star (B * A) * (B * A) = 1 := by
    rw [star_mul_self, map_mul, show normSq B = 1 from pulse_unit hv β,
      show normSq A = 1 from pulse_unit hu α, one_mul, coe_one]
  have hdist : normSq (C - 1) = normSq (A * B - B * A) := by
    have h : C - 1 = star (B * A) * (A * B - B * A) := by
      rw [mul_sub, hp]
      rfl
    rw [h]
    simp [map_mul, A, B, pulse_unit hu, pulse_unit hv]
  rw [commutator_normSq, axisDot_pulse, pulse_im_normSq hu, pulse_im_normSq hv] at hdist
  have hC := relative_unit hu hv α β
  change normSq C = 1 at hC
  rw [sub_eq_add_neg, normSq_add, normSq_neg, map_one, star_neg, star_one, mul_neg,
    mul_one, re_neg, hC] at hdist
  unfold orderParameter areaFactor
  linear_combination -hdist / 2

private theorem chord_eq_commutator {u v : ℍ[ℝ]} (hu : normSq u.im = 1) (hv : normSq v.im = 1)
    (α β : ℝ) (x : ℍ[ℝ]) :
    chordSq u v α β x = normSq (relative u v α β * x - x * relative u v α β) := by
  let P := pulse v β * pulse u α
  let Q := pulse u α * pulse v β
  let C := relative u v α β
  have hP : normSq P = 1 := by simp [P, map_mul, pulse_unit hu, pulse_unit hv]
  have hQ : normSq Q = 1 := by simp [Q, map_mul, pulse_unit hu, pulse_unit hv]
  have hp : star P * P = 1 := by rw [star_mul_self, hP, coe_one]
  have hq : star Q * Q = 1 := by rw [star_mul_self, hQ, coe_one]
  change normSq (Q * x * star Q - P * x * star P) = normSq (C * x - x * C)
  calc
    _ = normSq (star P * (Q * x * star Q - P * x * star P) * Q) := by
      simp [map_mul, hP, hQ]
    _ = normSq (C * x - x * C) := by
      congr 1
      calc
        _ = (star P * Q) * x * (star Q * Q) - (star P * P) * x * (star P * Q) := by
          rw [mul_sub, sub_mul]
          simp only [mul_assoc]
        _ = _ := by rw [hp, hq, one_mul, mul_one]; rfl

theorem perpendicular_unit (w : ℍ[ℝ]) :
    ∃ x : ℍ[ℝ], IsUnitPure x ∧ axisDot w x = 0 := by
  by_cases h : w.imI ^ 2 + w.imJ ^ 2 = 0
  · have hi : w.imI = 0 := by nlinarith [sq_nonneg w.imJ]
    exact ⟨⟨0, 1, 0, 0⟩, ⟨rfl, by norm_num [normSq_def']⟩, by simp [axisDot, hi]⟩
  · have hp : 0 < w.imI ^ 2 + w.imJ ^ 2 :=
      lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm h)
    let z : ℍ[ℝ] := ⟨0, -w.imJ, w.imI, 0⟩
    let r := Real.sqrt (w.imI ^ 2 + w.imJ ^ 2)
    have hr : r ^ 2 = w.imI ^ 2 + w.imJ ^ 2 := Real.sq_sqrt hp.le
    have hr0 : r ≠ 0 := (Real.sqrt_pos.2 hp).ne'
    have hz : normSq z = r ^ 2 := by
      simp [z, normSq_def', hr, add_comm]
    refine ⟨r⁻¹ • z, ⟨by simp [z], ?_⟩, ?_⟩
    · rw [normSq_smul, hz, ← mul_pow, inv_mul_cancel₀ hr0, one_pow]
    · simp [axisDot, z]
      ring

private theorem eq_axial_iff {w x : ℍ[ℝ]} (hw : w.re = 0) (hx : IsUnitPure x) :
    normSq w = axisDot w x ^ 2 ↔
      w = 0 ∨ x = (Real.sqrt (normSq w))⁻¹ • w ∨ x = -(Real.sqrt (normSq w))⁻¹ • w := by
  constructor
  · intro h
    by_cases hzero : w = 0
    · exact Or.inl hzero
    have hres : w = axisDot w x • x := by
      apply sub_eq_zero.mp
      apply normSq_eq_zero.mp
      rw [residual_normSq hw hx, h, sub_self]
    let r := Real.sqrt (normSq w)
    have hr : r ^ 2 = normSq w := Real.sq_sqrt (normSq_nonneg (a := w))
    have hn : 0 < normSq w :=
      lt_of_le_of_ne normSq_nonneg (Ne.symm (normSq_ne_zero.mpr hzero))
    have hr0 : r ≠ 0 := (Real.sqrt_pos.2 hn).ne'
    have hd : axisDot w x = r ∨ axisDot w x = -r := by
      apply sq_eq_sq_iff_eq_or_eq_neg.mp
      exact h.symm.trans hr.symm
    rcases hd with hd | hd
    · right; left
      rw [hd] at hres
      change x = r⁻¹ • w
      rw [hres, smul_smul, inv_mul_cancel₀ hr0, one_smul]
    · right; right
      rw [hd] at hres
      change x = -r⁻¹ • w
      rw [hres, smul_smul, neg_mul_neg, inv_mul_cancel₀ hr0, one_smul]
  · rintro (rfl | rfl | rfl)
    · simp [axisDot]
    all_goals
      have hn := hx.2
      rw [normSq_smul] at hn
      have hd (a : ℝ) : axisDot w (a • w) = a * normSq w := by
        rw [← dot_self_of_pure hw]
        simp [axisDot]
        ring
      rw [hd, mul_pow, pow_two (normSq w), ← mul_assoc, hn, one_mul]

private theorem orderParameter_eq_one_iff (u v : ℍ[ℝ]) (α β : ℝ) :
    orderParameter u v α β = 1 ↔
      Real.sin (α / 2) ^ 2 = 1 ∧ Real.sin (β / 2) ^ 2 = 1 ∧ axisDot u v = 0 := by
  let a := Real.sin (α / 2) ^ 2
  let b := Real.sin (β / 2) ^ 2
  let c := 1 - axisDot u v ^ 2
  have ha0 : 0 ≤ a := sq_nonneg _
  have hb0 : 0 ≤ b := sq_nonneg _
  have ha1 : a ≤ 1 := Real.sin_sq_le_one _
  have hb1 : b ≤ 1 := Real.sin_sq_le_one _
  have hc1 : c ≤ 1 := by dsimp [c]; linarith [sq_nonneg (axisDot u v)]
  change a * b * c = 1 ↔ a = 1 ∧ b = 1 ∧ axisDot u v = 0
  constructor
  · intro he
    have hab_le_a : a * b ≤ a := mul_le_of_le_one_right ha0 hb1
    have hab : a * b = 1 := by
      have h := mul_le_of_le_one_right (mul_nonneg ha0 hb0) hc1
      linarith
    have ha : a = 1 := by linarith
    have hb : b = 1 := by simpa [ha] using hab
    have hc : c = 1 := by simpa [hab] using he
    exact ⟨ha, hb, sq_eq_zero_iff.mp (by dsimp [c] at hc; linarith)⟩
  · rintro ⟨ha, hb, hd⟩
    simp [ha, hb, c, hd]

/-- Exact pointwise comparison, sharp probe bound, axial zeros and both central phases. -/
theorem order_geometry {u v : ℍ[ℝ]} (hu : normSq u.im = 1) (hv : normSq v.im = 1) (α β : ℝ) :
    let C := relative u v α β
    let w := C.im
    let t := orderParameter u v α β
    0 ≤ t ∧ t ≤ 1 ∧ C.re = 1 - 2 * t ∧ normSq w = 4 * t * (1 - t) ∧
    (C = 1 ↔ t = 0) ∧ (C = -1 ↔ t = 1) ∧
    (C = 1 ↔ Real.sin (α / 2) = 0 ∨ Real.sin (β / 2) = 0 ∨ axisDot u v ^ 2 = 1) ∧
    (C = -1 ↔
      Real.sin (α / 2) ^ 2 = 1 ∧ Real.sin (β / 2) ^ 2 = 1 ∧ axisDot u v = 0) ∧
    (∃ x : ℍ[ℝ], IsUnitPure x ∧ chordSq u v α β x = 16 * t * (1 - t)) ∧
    ∀ x : ℍ[ℝ], IsUnitPure x →
      chordSq u v α β x = 4 * (normSq w - axisDot w x ^ 2) ∧
      chordSq u v α β x ≤ 16 * t * (1 - t) ∧
      (chordSq u v α β x = 16 * t * (1 - t) ↔ axisDot w x = 0) ∧
      (chordSq u v α β x = 0 ↔
        w = 0 ∨ x = (Real.sqrt (normSq w))⁻¹ • w ∨ x = -(Real.sqrt (normSq w))⁻¹ • w) := by
  dsimp only
  set C := relative u v α β
  set t := orderParameter u v α β
  have hC : normSq C = 1 := relative_unit hu hv α β
  have hre : C.re = 1 - 2 * t := relative_re hu hv α β
  have him : normSq C.im = 4 * t * (1 - t) := by
    rw [im_normSq C, hre] at hC
    linarith only [show (1 - 2 * t) ^ 2 + normSq C.im = 1 from hC]
  have hnonneg : 0 ≤ normSq C.im := normSq_nonneg
  have ht0 : 0 ≤ t := by
    by_contra! h
    nlinarith [mul_neg_of_neg_of_pos h (show 0 < 1 - t by linarith)]
  have ht1 : t ≤ 1 := by
    by_contra! h
    nlinarith [mul_neg_of_pos_of_neg (show 0 < t by linarith) (show 1 - t < 0 by linarith)]
  have hcentral (a : ℝ) (ha : C.re = a) (hw : normSq C.im = 0) : C = (a : ℍ[ℝ]) := by
    rw [← C.re_add_im, ha, normSq_eq_zero.mp hw, add_zero]
  have hpoint (x : ℍ[ℝ]) (hx : IsUnitPure x) :
      chordSq u v α β x = 4 * (normSq C.im - axisDot C.im x ^ 2) := by
    rw [chord_eq_commutator hu hv, commutator_normSq, hx.normSq_im, mul_one]
    change 4 * (normSq C.im - axisDot C x ^ 2) = _
    simp [axisDot]
  have hpos : C = 1 ↔ t = 0 := by
    constructor
    · intro h
      rw [h, Quaternion.re_one] at hre
      linarith
    · intro h
      exact hcentral 1 (by linarith) (by simp [him, h])
  have hneg : C = -1 ↔ t = 1 := by
    constructor
    · intro h
      rw [h, re_neg, Quaternion.re_one] at hre
      linarith
    · intro h
      simpa using hcentral (-1) (by linarith) (by simp [him, h])
  refine ⟨ht0, ht1, hre, him, hpos, hneg, hpos.trans ?_,
    hneg.trans (orderParameter_eq_one_iff u v α β), ?_, ?_⟩
  · change Real.sin (α / 2) ^ 2 * Real.sin (β / 2) ^ 2 * (1 - axisDot u v ^ 2) = 0 ↔ _
    simp only [mul_eq_zero, pow_eq_zero_iff (by decide : 2 ≠ 0),
      sub_eq_zero, eq_comm (a := (1 : ℝ)), or_assoc]
  · obtain ⟨x, hx, hd⟩ := perpendicular_unit C.im
    exact ⟨x, hx, by rw [hpoint x hx, hd, him]; ring⟩
  · intro x hx
    refine ⟨hpoint x hx, ?_, ?_, ?_⟩
    · rw [hpoint x hx, him]
      nlinarith [sq_nonneg (axisDot C.im x)]
    · rw [hpoint x hx, him]
      constructor
      · intro h
        exact (sq_eq_zero_iff).mp (by nlinarith)
      · intro h
        rw [h]
        ring
    · rw [hpoint x hx, ← eq_axial_iff (re_im C) hx]
      constructor <;> intro h <;> linarith

private theorem exists_axis_dot {u : ℍ[ℝ]} (hu : IsUnitPure u) {d : ℝ} (hd : d ^ 2 ≤ 1) :
    ∃ v : ℍ[ℝ], IsUnitPure v ∧ axisDot u v = d := by
  obtain ⟨z, hz, huz⟩ := perpendicular_unit u
  let s := Real.sqrt (1 - d ^ 2)
  have hs : s ^ 2 = 1 - d ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hd)
  have hdot := dot_self_of_pure hu.1
  rw [hu.2] at hdot
  refine ⟨d • u + s • z, ⟨by simp [hu.1, hz.1], ?_⟩, ?_⟩
  · have hu' := hu.2
    have hz' := hz.2
    simp only [normSq_def', hu.1, hz.1, zero_pow (by decide : 2 ≠ 0), zero_add] at hu' hz'
    simp only [normSq_def', re_add, re_smul, imI_add, imJ_add, imK_add, imI_smul, imJ_smul,
      imK_smul, smul_eq_mul, hu.1, hz.1, mul_zero, add_zero,
      zero_pow (by decide : 2 ≠ 0), zero_add]
    unfold axisDot at huz
    linear_combination d ^ 2 * hu' + s ^ 2 * hz' + 2 * d * s * huz + hs
  · have h : axisDot u (d • u + s • z) = d * axisDot u u + s * axisDot u z := by
      simp [axisDot]
      ring
    rw [h, hdot, huz, mul_zero, add_zero, mul_one]

private theorem areaFactor_nonneg (α β : ℝ) : 0 ≤ areaFactor α β :=
  mul_nonneg (sq_nonneg _) (sq_nonneg _)

private theorem parameter_le_area (u v : ℍ[ℝ]) (α β : ℝ) :
    orderParameter u v α β ≤ areaFactor α β := by
  exact mul_le_of_le_one_right (areaFactor_nonneg α β) (by linarith [sq_nonneg (axisDot u v)])

private theorem realize_parameter {u : ℍ[ℝ]} (hu : normSq u.im = 1) (α β : ℝ) {t : ℝ}
    (ht : 0 ≤ t) (harea : t ≤ areaFactor α β) :
    ∃ v : ℍ[ℝ], IsUnitPure v ∧ orderParameter u v α β = t := by
  set area := areaFactor α β
  have hu' : IsUnitPure u.im := ⟨re_im u, hu⟩
  rcases (areaFactor_nonneg α β).eq_or_lt with h | h
  · have ht0 : t = 0 := by linarith
    exact ⟨u.im, hu', by simp [orderParameter, ← h, ht0]⟩
  · have hd0 : 0 ≤ 1 - t / area := by
      exact sub_nonneg.mpr ((div_le_iff₀ h).mpr (by simpa using harea))
    have hd1 : 1 - t / area ≤ 1 := by linarith [div_nonneg ht h.le]
    obtain ⟨v, hv, hd⟩ := exists_axis_dot hu' (d := Real.sqrt (1 - t / area))
      (by rwa [Real.sq_sqrt hd0])
    refine ⟨v, hv, ?_⟩
    change area * (1 - axisDot u.im v ^ 2) = t
    rw [hd, Real.sq_sqrt hd0]
    field_simp [show area ≠ 0 from h.ne']
    ring

private theorem parabola_optimum {area t : ℝ} (ht : t ≤ area) :
    let m := min area (1 / 2)
    t * (1 - t) ≤ m * (1 - m) ∧
      (t * (1 - t) = m * (1 - m) ↔ t = m) := by
  dsimp only
  have hstrict (hne : t ≠ min area (1 / 2)) :
      t * (1 - t) < min area (1 / 2) * (1 - min area (1 / 2)) := by
    by_cases harea : area ≤ 1 / 2
    · rw [min_eq_left harea] at hne ⊢
      have hlt := lt_of_le_of_ne ht hne
      nlinarith [mul_pos (sub_pos.mpr hlt) (show 0 < 1 - area - t by linarith)]
    · rw [min_eq_right (le_of_not_ge harea)] at hne ⊢
      nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]
  refine ⟨?_, ⟨?_, fun h => by rw [h]⟩⟩
  · by_cases h : t = min area (1 / 2)
    · rw [h]
    · exact (hstrict h).le
  · intro heq
    by_contra hne
    exact (hstrict hne).ne heq

/-- At fixed pulse areas every parameter in the feasible interval is realized. The joint
maximum is attained, and the equality cases specify both the axis and the probe. -/
theorem fixed_area_optimum {u : ℍ[ℝ]} (hu : normSq u.im = 1) (α β : ℝ) :
    let area := areaFactor α β
    let m := min area (1 / 2)
    let bound := 16 * m * (1 - m)
    (∀ t : ℝ, (∃ v : ℍ[ℝ], IsUnitPure v ∧ orderParameter u v α β = t) ↔ 0 ≤ t ∧ t ≤ area) ∧
    (∃ v x : ℍ[ℝ], IsUnitPure v ∧ IsUnitPure x ∧ chordSq u v α β x = bound) ∧
    ∀ v x : ℍ[ℝ], normSq v.im = 1 → IsUnitPure x →
      chordSq u v α β x ≤ bound ∧
      (chordSq u v α β x = bound ↔
        area = 0 ∨ (axisDot (relative u v α β).im x = 0 ∧
          ((0 < area ∧ area ≤ 1 / 2 ∧ axisDot u v = 0) ∨
           (1 / 2 < area ∧ axisDot u v ^ 2 = 1 - 1 / (2 * area))))) := by
  dsimp only
  set area := areaFactor α β
  set m := min area (1 / 2)
  have harea : 0 ≤ area := areaFactor_nonneg α β
  refine ⟨?_, ?_, ?_⟩
  · intro t
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨(order_geometry hu hv.normSq_im α β).1, parameter_le_area u v α β⟩
    · rintro ⟨ht, hle⟩
      exact realize_parameter hu α β ht hle
  · obtain ⟨v, hv, ht⟩ := realize_parameter hu α β
      (le_min harea (by norm_num) : 0 ≤ m) (min_le_left area (1 / 2))
    obtain ⟨_, _, _, _, _, _, _, _, ⟨x, hx, hmax⟩, _⟩ := order_geometry hu hv.normSq_im α β
    exact ⟨v, x, hv, hx, by rwa [ht] at hmax⟩
  · intro v x hv hx
    set t := orderParameter u v α β
    have ht : t ≤ area := parameter_le_area u v α β
    obtain ⟨_, _, _, _, hpos, _, _, _, _, hprobes⟩ := order_geometry hu hv α β
    obtain ⟨_, hprobe, hmax, _⟩ := hprobes x hx
    obtain ⟨hb, heq⟩ := parabola_optimum ht
    change t * (1 - t) ≤ m * (1 - m) at hb
    change (t * (1 - t) = m * (1 - m) ↔ t = m) at heq
    have hchain : 16 * t * (1 - t) ≤ 16 * m * (1 - m) := by linarith
    refine ⟨hprobe.trans hchain, ?_⟩
    have hpair : chordSq u v α β x = 16 * m * (1 - m) ↔
        axisDot (relative u v α β).im x = 0 ∧ t = m := by
      constructor
      · intro h
        exact ⟨hmax.mp (le_antisymm hprobe (h ▸ hchain)), heq.mp (by linarith)⟩
      · rintro ⟨hd, htm⟩
        calc
          _ = 16 * t * (1 - t) := hmax.mpr hd
          _ = _ := by rw [htm]
    by_cases hzero : area = 0
    · simp only [hzero, true_or, iff_true]
      have ht0 : t = 0 := by simp [t, orderParameter, show areaFactor α β = 0 from hzero]
      have hm0 : m = 0 := by norm_num [m, hzero]
      have hz : (relative u v α β).im = 0 := by
        have hC := hpos.mpr ht0
        rw [hC, Quaternion.im_one]
      exact hpair.mpr ⟨by simp [hz, axisDot], ht0.trans hm0.symm⟩
    · rw [hpair]
      simp only [hzero, false_or]
      have hp : 0 < area := lt_of_le_of_ne harea (Ne.symm hzero)
      have hparam : t = area * (1 - axisDot u v ^ 2) := rfl
      by_cases hhalf : area ≤ 1 / 2
      · simp only [hp, hhalf, not_lt.mpr hhalf, false_and, true_and, or_false]
        have hm : m = area := min_eq_left hhalf
        apply and_congr Iff.rfl
        rw [hm, hparam]
        constructor
        · intro h
          have hsq : area * axisDot u v ^ 2 = 0 := by linarith
          exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq).resolve_left hzero)
        · intro h
          simp [h]
      · have hlt : 1 / 2 < area := lt_of_not_ge hhalf
        simp only [hp, hhalf, hlt, false_and, true_and, false_or]
        have hm : m = 1 / 2 := min_eq_right hlt.le
        apply and_congr Iff.rfl
        rw [hm, hparam]
        constructor
        · intro h
          have hdiv : 1 - axisDot u v ^ 2 = (1 / 2) / area := by
            exact (eq_div_iff hzero).mpr (by linarith)
          rw [div_div] at hdiv
          linarith
        · intro h
          rw [h]
          field_simp [hzero]
          ring

end

end

end D5.S3.Quantum.Dynamics.TwoPulseOrder
