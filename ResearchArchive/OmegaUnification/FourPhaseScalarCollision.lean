/- GID: D5/S3/Quantum/AURICOmega/FourPhaseScalarCollision
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/FourPhaseScalarCollision
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Classify exact collisions of integer projections of four calibrated phase labels. -/

module

public import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Clearing the common denominator of the rational phase pair isolates six
integer obstructions to separating the two reference phases and two reflected folds. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.AURICOmega.FourPhaseScalarCollision

@[expose] public def distinctReports (p q r s : ℤ) : Prop :=
  p ≠ q ∧ p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s ∧ r ≠ s

/-- Difference cancellation through a nonzero integer factor. -/
private theorem ne_iff_factor (x y c d : ℤ) (hc : c ≠ 0)
    (h : x - y = c * d) : x ≠ y ↔ d ≠ 0 := by
  rw [← sub_ne_zero, h, mul_ne_zero_iff]
  exact and_iff_right hc

/-- The four integer scores have no collisions precisely outside the six
algebraic loci. The positive parameters are the numerator and denominator of
the tangent half-angle proxy. -/
public theorem distinct_reports_iff (A B m n : ℤ) (hm : 0 < m) (hn : 0 < n) :
    let d := m ^ 4 + n ^ 4
    let p := A * d
    let q := -A * d
    let r := A * (n ^ 4 - m ^ 4) + 2 * B * m ^ 2 * n ^ 2
    let s := A * (n ^ 4 - m ^ 4) - 2 * B * m ^ 2 * n ^ 2
    distinctReports p q r s ↔
      A ≠ 0 ∧ B ≠ 0 ∧
      A * m ^ 2 ≠ B * n ^ 2 ∧ A * m ^ 2 ≠ -(B * n ^ 2) ∧
      A * n ^ 2 ≠ B * m ^ 2 ∧ A * n ^ 2 ≠ -(B * m ^ 2) := by
  dsimp only
  have hm0 : m ≠ 0 := ne_of_gt hm
  have hn0 : n ≠ 0 := ne_of_gt hn
  have hd : m ^ 4 + n ^ 4 ≠ 0 := ne_of_gt (add_pos (pow_pos hm _) (pow_pos hn _))
  have h2 : (2 : ℤ) ≠ 0 := by norm_num
  have h4 : (4 : ℤ) ≠ 0 := by norm_num
  have h2m : 2 * m ^ 2 ≠ 0 := mul_ne_zero h2 (pow_ne_zero _ hm0)
  have h2n : 2 * n ^ 2 ≠ 0 := mul_ne_zero h2 (pow_ne_zero _ hn0)
  have h4mn : 4 * m ^ 2 * n ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero h4 (pow_ne_zero _ hm0)) (pow_ne_zero _ hn0)
  let D := m ^ 4 + n ^ 4
  let p := A * D
  let q := -A * D
  let r := A * (n ^ 4 - m ^ 4) + 2 * B * m ^ 2 * n ^ 2
  let s := A * (n ^ 4 - m ^ 4) - 2 * B * m ^ 2 * n ^ 2
  have hpq : p ≠ q ↔ A ≠ 0 := by
    apply ne_iff_factor p q (2 * D) A (mul_ne_zero h2 hd)
    dsimp [p, q, D]
    ring
  have hpr : p ≠ r ↔ A * m ^ 2 ≠ B * n ^ 2 := by
    have hf := ne_iff_factor p r (2 * m ^ 2) (A * m ^ 2 - B * n ^ 2) h2m (by
      dsimp [p, r, D]
      ring)
    exact hf.trans (sub_ne_zero)
  have hps : p ≠ s ↔ A * m ^ 2 ≠ -(B * n ^ 2) := by
    have hf := ne_iff_factor p s (2 * m ^ 2) (A * m ^ 2 + B * n ^ 2) h2m (by
      dsimp [p, s, D]
      ring)
    exact hf.trans (by rw [← sub_neg_eq_add, sub_ne_zero])
  have hqr : q ≠ r ↔ A * n ^ 2 ≠ -(B * m ^ 2) := by
    have hf := ne_iff_factor q r (-(2 * n ^ 2)) (A * n ^ 2 + B * m ^ 2) (neg_ne_zero.mpr h2n) (by
      dsimp [q, r, D]
      ring)
    exact hf.trans (by rw [← sub_neg_eq_add, sub_ne_zero])
  have hqs : q ≠ s ↔ A * n ^ 2 ≠ B * m ^ 2 := by
    have hf := ne_iff_factor q s (-(2 * n ^ 2)) (A * n ^ 2 - B * m ^ 2) (neg_ne_zero.mpr h2n) (by
      dsimp [q, s, D]
      ring)
    exact hf.trans (sub_ne_zero)
  have hrs : r ≠ s ↔ B ≠ 0 := by
    apply ne_iff_factor r s (4 * m ^ 2 * n ^ 2) B h4mn
    dsimp [r, s]
    ring
  change distinctReports p q r s ↔ _
  unfold distinctReports
  rw [hpq, hpr, hps, hqr, hqs, hrs]
  constructor
  · rintro ⟨hA, hm₁, hm₂, hn₂, hn₁, hB⟩
    exact ⟨hA, hB, hm₁, hm₂, hn₁, hn₂⟩
  · rintro ⟨hA, hB, hm₁, hm₂, hn₁, hn₂⟩
    exact ⟨hA, hm₁, hm₂, hn₂, hn₁, hB⟩

end D5.S3.Quantum.AURICOmega.FourPhaseScalarCollision
