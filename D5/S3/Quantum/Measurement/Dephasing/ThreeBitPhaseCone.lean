/- GID: D5/S3/Quantum/Measurement/Dephasing/ThreeBitPhaseCone
   generality: G
   mirror-B: D5/B/S3/Quantum/Measurement/Dephasing/ThreeBitPhaseCone
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp completion interval and unique phase spectrum for three-bit decay data. -/

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Completion of a three-bit phase spectrum

Both lists use the nonzero three-bit words in numeric order. Each decay rate
sums the weights at masks with odd binary dot product against its word.
The four odd-weight masks give lower bounds on the last rate, and the three
even-weight masks give upper bounds. All seven constraints include equality.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Measurement.Dephasing.ThreeBitPhaseCone

/-- For six observed rates and a candidate seventh rate, the nonnegative solutions
are precisely the displayed inverse on the closed interval of admissible rates. -/
theorem phase_spectrum_iff (a b c d e f t u v w x y z k : ℝ) :
    ((0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ 0 ≤ k) ∧
      a = u + w + y + k ∧ b = v + w + z + k ∧ c = u + v + y + z ∧
      d = x + y + z + k ∧ e = u + w + x + z ∧ f = v + w + x + y ∧
      t = u + v + x + k) ↔
    ((b + d + f - a - c - e ≤ t ∧ a + d + e - b - c - f ≤ t ∧
      a + b + c - d - e - f ≤ t ∧ c + e + f - a - b - d ≤ t ∧
      t ≤ a + b + e + f - c - d ∧ t ≤ a + c + d + f - b - e ∧
      t ≤ b + c + d + e - a - f) ∧
      u = (a + c + e + t - b - d - f) / 4 ∧
      v = (b + c + f + t - a - d - e) / 4 ∧
      w = (a + b + e + f - c - d - t) / 4 ∧
      x = (d + e + f + t - a - b - c) / 4 ∧
      y = (a + c + d + f - b - e - t) / 4 ∧
      z = (b + c + d + e - a - f - t) / 4 ∧
      k = (a + b + d + t - c - e - f) / 4) := by
  constructor
  · rintro ⟨⟨hu, hv, hw, hx, hy, hz, hk⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    constructor
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · linarith only [hu]
      · linarith only [hv]
      · linarith only [hx]
      · linarith only [hk]
      · linarith only [hw]
      · linarith only [hy]
      · linarith only [hz]
    · exact ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
  · rintro ⟨⟨hu, hv, hx, hk, hw, hy, hz⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    constructor
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · linarith only [hu]
      · linarith only [hv]
      · linarith only [hw]
      · linarith only [hx]
      · linarith only [hy]
      · linarith only [hz]
      · linarith only [hk]
    · exact ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- A candidate rate is attainable precisely between the extremal bounds. -/
theorem phase_completion_iff (a b c d e f t : ℝ) :
    (∃ u v w x y z k : ℝ,
      (0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ 0 ≤ k) ∧
      a = u + w + y + k ∧ b = v + w + z + k ∧ c = u + v + y + z ∧
      d = x + y + z + k ∧ e = u + w + x + z ∧ f = v + w + x + y ∧
      t = u + v + x + k) ↔
    max (max (b + d + f - a - c - e) (a + d + e - b - c - f))
      (max (a + b + c - d - e - f) (c + e + f - a - b - d)) ≤ t ∧
    t ≤ min (a + b + e + f - c - d)
      (min (a + c + d + f - b - e) (b + c + d + e - a - f)) := by
  simp only [max_le_iff, le_min_iff]
  constructor
  · rintro ⟨u, v, w, x, y, z, k, h⟩
    obtain ⟨hu, hv, hx, hk, hw, hy, hz⟩ :=
      ((phase_spectrum_iff a b c d e f t u v w x y z k).mp h).1
    exact ⟨⟨⟨hu, hv⟩, hx, hk⟩, hw, hy, hz⟩
  · rintro ⟨⟨⟨hu, hv⟩, hx, hk⟩, hw, hy, hz⟩
    refine ⟨(a + c + e + t - b - d - f) / 4, (b + c + f + t - a - d - e) / 4,
      (a + b + e + f - c - d - t) / 4, (d + e + f + t - a - b - c) / 4,
      (a + c + d + f - b - e - t) / 4, (b + c + d + e - a - f - t) / 4,
      (a + b + d + t - c - e - f) / 4, ?_⟩
    exact (phase_spectrum_iff a b c d e f t _ _ _ _ _ _ _).mpr
      ⟨⟨hu, hv, hx, hk, hw, hy, hz⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end D5.S3.Quantum.Measurement.Dephasing.ThreeBitPhaseCone
