/- GID: D5/S3/Quantum/Measurement/Bloch/CoherentPointerJointGuess
   generality: G
   mirror-B: D5/B/S3/Quantum/Measurement/Bloch/CoherentPointerJointGuess
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Joint pointer readout has an exact optimal guessing contrast. -/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Two scalar positivity constraints for a jointly measured qubit pointer. -/

@[expose] public section

set_option autoImplicit false

namespace CoherentPointerJointGuess

def jointSquares (u w x y q h : ℝ) : Prop :=
  0 ≤ 1 + q ∧ 0 ≤ 1 - q ∧
    (x + u) ^ 2 + (y + w) ^ 2 + h ^ 2 ≤ (1 + q) ^ 2 ∧
    (x - u) ^ 2 + (y - w) ^ 2 + h ^ 2 ≤ (1 - q) ^ 2

private theorem projection_bound {s w x y h r : ℝ}
    (hn : s ^ 2 + w ^ 2 = 1) (hr : 0 ≤ r)
    (hxy : x ^ 2 + y ^ 2 + h ^ 2 ≤ r ^ 2) :
    s * x + w * y ≤ r ∧
      (s * x + w * y = r → w * x - s * y = 0 ∧ h = 0) := by
  have hid : (s * x + w * y) ^ 2 + (w * x - s * y) ^ 2 = x ^ 2 + y ^ 2 := by
    linear_combination (x ^ 2 + y ^ 2) * hn
  have hsq : (s * x + w * y) ^ 2 ≤ r ^ 2 :=
    calc
      _ ≤ x ^ 2 + y ^ 2 + h ^ 2 := by nlinarith [sq_nonneg (w * x - s * y), sq_nonneg h]
      _ ≤ _ := hxy
  constructor
  · by_contra! hlt
    have := mul_pos (sub_pos.mpr hlt) (show 0 < s * x + w * y + r by linarith)
    nlinarith only [this, hsq]
  · intro he
    rw [he] at hid
    have hrot : (w * x - s * y) ^ 2 ≤ 0 := by nlinarith [sq_nonneg h]
    have hh : h ^ 2 ≤ 0 := by nlinarith [sq_nonneg (w * x - s * y)]
    exact ⟨by nlinarith, by nlinarith⟩

private theorem sharp_compatible_guess (u w : ℝ) (hS : u ^ 2 + w ^ 2 ≤ 1) :
    let s := Real.sqrt (1 - w ^ 2)
    (∀ x y q h, jointSquares u w x y q h → x ≤ s) ∧
    (∃ y q h, jointSquares u w s y q h) ∧
    (∀ y q h, jointSquares u w s y q h → 0 < s →
      s * y = u * w ∧ s * q = u ∧ h = 0) := by
  let s := Real.sqrt (1 - w ^ 2)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hsw : s ^ 2 = 1 - w ^ 2 := Real.sq_sqrt (by nlinarith [sq_nonneg u])
  have hn : s ^ 2 + w ^ 2 = 1 := by linarith
  have hn' : s ^ 2 + (-w) ^ 2 = 1 := by nlinarith
  have plusProjection (x y q h) (hj : jointSquares u w x y q h) :=
    projection_bound hn hj.1 hj.2.2.1
  have minusProjection (x y q h) (hj : jointSquares u w x y q h) :=
    projection_bound hn' hj.2.1 hj.2.2.2
  refine ⟨?_, ?_, ?_⟩
  · intro x y q h hj
    have p := plusProjection x y q h hj
    have m := minusProjection x y q h hj
    have hmul : s * x ≤ s ^ 2 := by nlinarith only [p.1, m.1, hn]
    rcases hs.eq_or_lt with hs0 | hspos
    · have hn0 : w ^ 2 = 1 := by simpa [← hs0] using hn
      have he : s * (x + u) + w * (y + w) = 1 + q := by
        have hp := p.1
        have hm := m.1
        rw [← hs0] at hp hm ⊢
        nlinarith only [hp, hm, hn0]
      have hrot := (p.2 he).1
      have hw : w ≠ 0 := by nlinarith
      have hu : u = 0 := by nlinarith [sq_nonneg u]
      have hx : x = 0 := by
        have hhx : w * x = 0 := by simpa [← hs0, hu] using hrot
        exact (mul_eq_zero.mp hhx).resolve_left hw
      simp [hx]
    · have hmul' : s * x ≤ s * s := by rwa [pow_two] at hmul
      exact le_of_mul_le_mul_left hmul' hspos
  · rcases hs.eq_or_lt with hs0 | hspos
    · have hu : u = 0 := by nlinarith [sq_nonneg u]
      refine ⟨0, 0, 0, ?_⟩
      change jointSquares u w s 0 0 0
      unfold jointSquares
      rw [← hs0, hu]
      norm_num
      have hw : w ^ 2 ≤ (1 : ℝ) ^ 2 := by nlinarith
      simpa using (sq_le_sq.mp hw)
    · let q := u / s
      have hqs : q * s = u := div_mul_cancel₀ _ hspos.ne'
      have hu : |u| ≤ s := by
        have hu2 : u ^ 2 ≤ s ^ 2 := by linarith
        exact (sq_le_sq.mp hu2).trans_eq (abs_of_nonneg hs)
      have hqp : 0 ≤ 1 + q := by
        have hu' : -s ≤ u := (abs_le.mp hu).1
        apply le_of_mul_le_mul_right _ hspos
        nlinarith only [hqs, hu']
      have hqm : 0 ≤ 1 - q := by
        have hu' : u ≤ s := (abs_le.mp hu).2
        apply le_of_mul_le_mul_right _ hspos
        nlinarith only [hqs, hu']
      refine ⟨q * w, q, 0, hqp, hqm, ?_, ?_⟩
      · have hx : s + u = (1 + q) * s := by nlinarith only [hqs]
        have hy : q * w + w = (1 + q) * w := by ring
        rw [hx, hy]
        linear_combination (1 + q) ^ 2 * hn
      · have hx : s - u = (1 - q) * s := by nlinarith only [hqs]
        have hy : q * w - w = (1 - q) * (-w) := by ring
        rw [hx, hy]
        linear_combination (1 - q) ^ 2 * hn'
  · intro y q h hj _
    have p := plusProjection s y q h hj
    have m := minusProjection s y q h hj
    have he : s * (s + u) + w * (y + w) = 1 + q := by
      nlinarith only [p.1, m.1, hn]
    obtain ⟨hrot, hh⟩ := p.2 he
    have hy : s * y = u * w := by nlinarith only [hrot]
    have hsq : s * q = u := by
      have hq : q = s * u + w * y := by nlinarith only [he, hn]
      linear_combination s * hq + w * hy + u * hn
    exact ⟨hy, hsq, hh⟩



/-- The two Euclidean lengths precisely delimit existence of symmetrized effects. -/
private theorem joint_exists_iff (u w x y : ℝ) :
    (∃ q h, jointSquares u w x y q h) ↔
      Real.sqrt ((x + u) ^ 2 + (y + w) ^ 2) + Real.sqrt ((x - u) ^ 2 + (y - w) ^ 2) ≤ 2 := by
  let A := Real.sqrt ((x + u) ^ 2 + (y + w) ^ 2)
  let B := Real.sqrt ((x - u) ^ 2 + (y - w) ^ 2)
  have hA : A ^ 2 = (x + u) ^ 2 + (y + w) ^ 2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hB : B ^ 2 = (x - u) ^ 2 + (y - w) ^ 2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  change (∃ q h, jointSquares u w x y q h) ↔ A + B ≤ 2
  constructor
  · rintro ⟨q, h, hp, hm, hplus, hminus⟩
    have hpa : A ≤ 1 + q := by
      have hsq : A ^ 2 ≤ (1 + q) ^ 2 := by
        nlinarith only [hA, hplus, sq_nonneg h]
      exact ((sq_le_sq.mp hsq).trans_eq (abs_of_nonneg hp)).trans' (le_abs_self A)
    have hmb : B ≤ 1 - q := by
      have hsq : B ^ 2 ≤ (1 - q) ^ 2 := by
        nlinarith only [hB, hminus, sq_nonneg h]
      exact ((sq_le_sq.mp hsq).trans_eq (abs_of_nonneg hm)).trans' (le_abs_self B)
    linarith
  · intro h
    have hp : 0 ≤ A := Real.sqrt_nonneg _
    have hm : 0 ≤ B := Real.sqrt_nonneg _
    have hx : 0 ≤ 2 - A := by linarith
    have hB' : B ≤ 2 - A := by linarith
    refine ⟨A - 1, 0, by linarith, by linarith, ?_, ?_⟩
    · nlinarith only [hA]
    · have hs := pow_le_pow_left₀ hm hB' 2
      nlinarith only [hs, hB]

/-- Exact planar feasibility, maximal first component, and rigidity of the
symmetrized joint effect at a positive optimal contrast. -/
noncomputable def guessLaw (sine : ℝ × ℝ) (bound : ℝ) : Prop :=
  let u := sine.1
  let w := sine.2
  (∀ x y : ℝ, (∃ q h, jointSquares u w x y q h) ↔
    Real.sqrt ((x + u) ^ 2 + (y + w) ^ 2) + Real.sqrt ((x - u) ^ 2 + (y - w) ^ 2) ≤ 2) ∧
  (∀ x y q h, jointSquares u w x y q h → x ≤ bound) ∧
  (∃ y q h, jointSquares u w bound y q h) ∧
  (∀ y q h, jointSquares u w bound y q h → 0 < bound →
    bound * y = u * w ∧ bound * q = u ∧ h = 0)

/-- A fixed planar sine effect uniquely determines the optimal guessing contrast. -/
theorem coherent_pointer_joint_guess (sine : ℝ × ℝ) (bound : ℝ)
    (hS : sine.1 ^ 2 + sine.2 ^ 2 ≤ 1) :
    let optimum := Real.sqrt (1 - sine.2 ^ 2)
    guessLaw sine bound ↔ bound = optimum := by
  rcases sine with ⟨u, w⟩
  change guessLaw (u, w) bound ↔ bound = Real.sqrt (1 - w ^ 2)
  have ⟨hbound, hwitness, hrigidity⟩ := sharp_compatible_guess u w hS
  constructor
  · intro h
    obtain ⟨y, q, hj, hjoints⟩ := h.2.2.1
    have hle := hbound bound y q hj hjoints
    obtain ⟨y', q', h', hjoints'⟩ := hwitness
    have hge := h.2.1 _ y' q' h' hjoints'
    exact le_antisymm hle hge
  · rintro rfl
    exact ⟨joint_exists_iff u w, hbound, hwitness, hrigidity⟩

end CoherentPointerJointGuess
