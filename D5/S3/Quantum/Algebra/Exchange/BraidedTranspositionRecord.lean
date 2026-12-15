/- GID: D5/S3/Quantum/Algebra/Exchange/BraidedTranspositionRecord
   generality: G
   mirror-B: D5/B/S3/Quantum/Algebra/Exchange/BraidedTranspositionRecord
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Braided exchanges with vanishing antisymmetrizer give three axes and pair records. -/

import Mathlib.Algebra.Group.Invertible.Basic
import Mathlib.Algebra.Ring.Commute
import Mathlib.Tactic.NoncommRing

/-! # Pair records on three two-level cells

Source: https://github.com/the-omega-institute/trureturing-books/issues/10592 .

Two transpositions `s` and `t` satisfying the braid relation generate the
three exchanges `s`, `t` and `r = s t s`. If the antisymmetrizer vanishes,
`P = (s + t + r)/3` is an absorbing projection and the three traceless axes
`s - P`, `t - P`, `r - P` behave like coplanar unit vectors at 120°.
Pinching by the eigenprojections of `s` keeps the first axis and sends the
other two to minus one half of it.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Algebra.Exchange.BraidedTranspositionRecord

variable {A : Type*} [Ring A]

/-- Two involutions satisfying the braid relation whose antisymmetrizer
`1 - s - t - s t s + s t + t s` vanishes. -/
structure IsSymmetricPair (s t : A) : Prop where
  sq_left : s * s = 1
  sq_right : t * t = 1
  braid : s * t * s = t * s * t
  antisym : 1 + s * t + t * s = s + t + s * t * s

/-- The symmetrizer `(s + t + s t s)/3`. -/
noncomputable def sym [Invertible (3 : A)] (s t : A) : A := ⅟(3 : A) * (s + t + s * t * s)

/-- The axis of the first exchange. -/
noncomputable def axisX [Invertible (3 : A)] (s t : A) : A := s - sym s t

/-- The axis of the second exchange. -/
noncomputable def axisY [Invertible (3 : A)] (s t : A) : A := t - sym s t

/-- The axis of the third exchange `s t s`. -/
noncomputable def axisZ [Invertible (3 : A)] (s t : A) : A := s * t * s - sym s t

/-- The chirality commutator of the first two axes. -/
noncomputable def chir [Invertible (3 : A)] (s t : A) : A :=
  axisX s t * axisY s t - axisY s t * axisX s t

/-- Pinching by the eigenprojections `(1 ± s)/2` of the first exchange. -/
noncomputable def pinch [Invertible (2 : A)] (s u : A) : A :=
  ⅟(2 : A) * (1 + s) * u * (⅟(2 : A) * (1 + s)) +
    ⅟(2 : A) * (1 - s) * u * (⅟(2 : A) * (1 - s))

private theorem inv3_comm [Invertible (3 : A)] (x : A) : ⅟(3 : A) * x = x * ⅟(3 : A) :=
  ((Commute.ofNat_left 3 x).invOf_left).eq

private theorem half_add_self [Invertible (2 : A)] (v : A) : ⅟(2 : A) * (v + v) = v := by
  rw [← two_mul, ← mul_assoc, invOf_mul_self, one_mul]

private theorem half_sandwich [Invertible (2 : A)] (a u b : A) :
    ⅟(2 : A) * a * u * (⅟(2 : A) * b) = ⅟(2 : A) * (⅟(2 : A) * (a * u * b)) := by
  have hc : (a * u) * ⅟(2 : A) = ⅟(2 : A) * (a * u) :=
    ((Commute.ofNat_left 2 (a * u)).invOf_left).eq.symm
  calc ⅟(2 : A) * a * u * (⅟(2 : A) * b) = ⅟(2 : A) * ((a * u) * ⅟(2 : A)) * b := by
        noncomm_ring
    _ = ⅟(2 : A) * (⅟(2 : A) * (a * u * b)) := by rw [hc]; noncomm_ring

/-- Pinching by `(1 ± s)/2` averages an element with its conjugate by `s`. -/
private theorem pinch_eq [Invertible (2 : A)] (s u : A) :
    pinch s u = ⅟(2 : A) * (u + s * u * s) := by
  rw [pinch, half_sandwich, half_sandwich, ← mul_add, ← mul_add]
  have e : (1 + s) * u * (1 + s) + (1 - s) * u * (1 - s) = (u + s * u * s) + (u + s * u * s) := by
    noncomm_ring
  rw [e, half_add_self]

namespace IsSymmetricPair

variable {s t : A} (h : IsSymmetricPair s t)
include h

private theorem s_r : s * (s * t * s) = t * s := by
  calc s * (s * t * s) = (s * s) * t * s := by noncomm_ring
    _ = t * s := by rw [h.sq_left, one_mul]

private theorem r_s : s * t * s * s = s * t := by
  rw [mul_assoc (s * t), h.sq_left, mul_one]

private theorem t_r : t * (s * t * s) = s * t := by
  rw [h.braid]
  calc t * (t * s * t) = (t * t) * s * t := by noncomm_ring
    _ = s * t := by rw [h.sq_right, one_mul]

private theorem r_t : s * t * s * t = t * s := by
  rw [h.braid, mul_assoc (t * s), h.sq_right, mul_one]

/-- The sum of the three exchanges absorbs `s` on the right. -/
private theorem sum_mul_left :
    (s + t + s * t * s) * s = s + t + s * t * s := by
  have e : (s + t + s * t * s) * s = s * s + t * s + s * t * s * s := by noncomm_ring
  rw [e, h.sq_left, h.r_s, ← h.antisym]; abel

private theorem left_mul_sum :
    s * (s + t + s * t * s) = s + t + s * t * s := by
  have e : s * (s + t + s * t * s) = s * s + s * t + s * (s * t * s) := by noncomm_ring
  rw [e, h.sq_left, h.s_r, ← h.antisym]

private theorem sum_mul_right :
    (s + t + s * t * s) * t = s + t + s * t * s := by
  have e : (s + t + s * t * s) * t = s * t + t * t + s * t * s * t := by noncomm_ring
  rw [e, h.sq_right, h.r_t, ← h.antisym]; abel

private theorem right_mul_sum :
    t * (s + t + s * t * s) = s + t + s * t * s := by
  have e : t * (s + t + s * t * s) = t * s + t * t + t * (s * t * s) := by noncomm_ring
  rw [e, h.sq_right, h.t_r, ← h.antisym]; abel

private theorem r_sq : s * t * s * (s * t * s) = 1 := by
  calc s * t * s * (s * t * s) = s * t * (s * s) * t * s := by noncomm_ring
    _ = 1 := by
      rw [h.sq_left, mul_one, mul_assoc s t t, h.sq_right, mul_one, h.sq_left]

private theorem st_r : s * t * (s * t * s) = t := by
  calc s * t * (s * t * s) = s * (t * s * t) * s := by noncomm_ring
    _ = s * (s * t * s) * s := by rw [h.braid]
    _ = (s * s) * t * (s * s) := by noncomm_ring
    _ = t := by rw [h.sq_left, one_mul, mul_one]

private theorem ts_r : t * s * (s * t * s) = s := by
  calc t * s * (s * t * s) = t * (s * s) * t * s := by noncomm_ring
    _ = s := by rw [h.sq_left, mul_one, h.sq_right, one_mul]

private theorem r_st : s * t * s * (s * t) = s := by
  calc s * t * s * (s * t) = s * t * (s * s) * t := by noncomm_ring
    _ = s := by rw [h.sq_left, mul_one, mul_assoc, h.sq_right, mul_one]

private theorem r_ts : s * t * s * (t * s) = t := by
  calc s * t * s * (t * s) = s * t * (s * t * s) := by noncomm_ring
    _ = t := h.st_r

private theorem antisym' : s * t + t * s = s + t + s * t * s - 1 := by
  rw [← h.antisym]; abel

section three

variable [Invertible (3 : A)]

/-- The symmetrizer absorbs `s` on the right. -/
private theorem sym_mul_left : sym s t * s = sym s t := by
  rw [sym, mul_assoc, h.sum_mul_left]

/-- The symmetrizer absorbs `s` on the left. -/
private theorem left_mul_sym : s * sym s t = sym s t := by
  rw [sym, ← mul_assoc, ← inv3_comm, mul_assoc, h.left_mul_sum]

/-- The symmetrizer absorbs `t` on the right. -/
private theorem sym_mul_right : sym s t * t = sym s t := by
  rw [sym, mul_assoc, h.sum_mul_right]

/-- The symmetrizer absorbs `t` on the left. -/
private theorem right_mul_sym : t * sym s t = sym s t := by
  rw [sym, ← mul_assoc, ← inv3_comm, mul_assoc, h.right_mul_sum]

private theorem sym_mul_third : sym s t * (s * t * s) = sym s t := by
  rw [← mul_assoc, ← mul_assoc, h.sym_mul_left, h.sym_mul_right, h.sym_mul_left]

private theorem third_mul_sym : s * t * s * sym s t = sym s t := by
  rw [mul_assoc, mul_assoc, h.left_mul_sym, h.right_mul_sym, h.left_mul_sym]

omit h in
private theorem sym_three : sym s t + sym s t + sym s t = s + t + s * t * s := by
  have e : sym s t + sym s t + sym s t = (3 : A) * sym s t := by noncomm_ring
  rw [e, sym, ← mul_assoc, mul_invOf_self, one_mul]

/-- The symmetrizer is idempotent. -/
private theorem sym_idem : sym s t * sym s t = sym s t := by
  have e : (s + t + s * t * s) * sym s t = s + t + s * t * s := by
    rw [add_mul, add_mul, h.left_mul_sym, h.right_mul_sym, h.third_mul_sym, sym_three]
  change ⅟(3 : A) * (s + t + s * t * s) * sym s t = _
  rw [mul_assoc, e]
  rfl

/-- **Absorbing symmetrizer.** `P = (s + t + s t s)/3` is idempotent and is
absorbed on both sides by each of the three exchanges `s`, `t`, `s t s`; in
particular it commutes with all three. -/
theorem _root_.D5.S3.Quantum.Algebra.Exchange.BraidedTranspositionRecord.sym_absorbing :
    sym s t * sym s t = sym s t ∧
      sym s t * s = sym s t ∧ s * sym s t = sym s t ∧
      sym s t * t = sym s t ∧ t * sym s t = sym s t ∧
      sym s t * (s * t * s) = sym s t ∧ s * t * s * sym s t = sym s t :=
  ⟨h.sym_idem, h.sym_mul_left, h.left_mul_sym, h.sym_mul_right, h.right_mul_sym,
    h.sym_mul_third, h.third_mul_sym⟩

/-- **Three axes.** The traceless parts `x = s - P`, `y = t - P`, `z = s t s - P`
sum to zero, each squares to `Q = 1 - P`, and each pair anticommutes to `-Q`. -/
theorem _root_.D5.S3.Quantum.Algebra.Exchange.BraidedTranspositionRecord.axes_relations :
    axisX s t + axisY s t + axisZ s t = 0 ∧
      axisX s t * axisX s t = 1 - sym s t ∧
      axisY s t * axisY s t = 1 - sym s t ∧
      axisZ s t * axisZ s t = 1 - sym s t ∧
      axisX s t * axisY s t + axisY s t * axisX s t = -(1 - sym s t) ∧
      axisY s t * axisZ s t + axisZ s t * axisY s t = -(1 - sym s t) ∧
      axisZ s t * axisX s t + axisX s t * axisZ s t = -(1 - sym s t) := by
  have hPs := h.sym_mul_left; have hsP := h.left_mul_sym
  have hPt := h.sym_mul_right; have htP := h.right_mul_sym
  have hPr := h.sym_mul_third; have hrP := h.third_mul_sym
  have hPP := h.sym_idem; have h3 := (sym_three (s := s) (t := t))
  unfold axisX axisY axisZ
  generalize sym s t = P at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc s - P + (t - P) + (s * t * s - P) = (s + t + s * t * s) - (P + P + P) := by abel
      _ = 0 := by rw [h3, sub_self]
  · have e : (s - P) * (s - P) = s * s - s * P - P * s + P * P := by noncomm_ring
    rw [e, h.sq_left, hsP, hPs, hPP]; abel
  · have e : (t - P) * (t - P) = t * t - t * P - P * t + P * P := by noncomm_ring
    rw [e, h.sq_right, htP, hPt, hPP]; abel
  · have e : (s * t * s - P) * (s * t * s - P) =
        s * t * s * (s * t * s) - s * t * s * P - P * (s * t * s) + P * P := by noncomm_ring
    rw [e, h.r_sq, hrP, hPr, hPP]; abel
  · have e : (s - P) * (t - P) + (t - P) * (s - P) =
        (s * t + t * s) - s * P - P * t - t * P - P * s + P * P + P * P := by noncomm_ring
    rw [e, hsP, hPt, htP, hPs, hPP, h.antisym', ← h3]; abel
  · have e : (t - P) * (s * t * s - P) + (s * t * s - P) * (t - P) =
        (t * (s * t * s) + s * t * s * t) - t * P - P * (s * t * s) - s * t * s * P
          - P * t + P * P + P * P := by noncomm_ring
    rw [e, h.t_r, h.r_t, htP, hPr, hrP, hPt, hPP, h.antisym', ← h3]; abel
  · have e : (s * t * s - P) * (s - P) + (s - P) * (s * t * s - P) =
        (s * t * s * s + s * (s * t * s)) - s * t * s * P - P * s - s * P
          - P * (s * t * s) + P * P + P * P := by noncomm_ring
    rw [e, h.r_s, h.s_r, hrP, hPs, hsP, hPr, hPP, h.antisym', ← h3]; abel

/-- **Chirality.** The commutator `k = x y - y x` equals `s t - t s`, squares to
`-3 Q`, and anticommutes with each of the three axes. -/
theorem _root_.D5.S3.Quantum.Algebra.Exchange.BraidedTranspositionRecord.chir_relations :
    chir s t = s * t - t * s ∧
      chir s t * chir s t = -(3 * (1 - sym s t)) ∧
      chir s t * axisX s t + axisX s t * chir s t = 0 ∧
      chir s t * axisY s t + axisY s t * chir s t = 0 ∧
      chir s t * axisZ s t + axisZ s t * chir s t = 0 := by
  have hPs := h.sym_mul_left; have hsP := h.left_mul_sym
  have hPt := h.sym_mul_right; have htP := h.right_mul_sym
  have hPP := h.sym_idem; have h3 := (sym_three (s := s) (t := t))
  have hk : chir s t = s * t - t * s := by
    unfold chir axisX axisY
    generalize sym s t = P at *
    have e : (s - P) * (t - P) - (t - P) * (s - P) =
        s * t - t * s - s * P - P * t + t * P + P * s := by noncomm_ring
    rw [e, hsP, hPt, htP, hPs]; abel
  refine ⟨hk, ?_, ?_, ?_, ?_⟩
  · rw [hk]
    generalize sym s t = P at *
    have e : (s * t - t * s) * (s * t - t * s) =
        (t * (s * t * s) + s * t * s * t) - s * (t * t) * s - t * (s * s) * t := by noncomm_ring
    rw [e, h.t_r, h.r_t, h.sq_left, h.sq_right, mul_one, mul_one, h.sq_left, h.sq_right,
      h.antisym', ← h3]
    noncomm_ring
  · rw [hk]; unfold axisX
    generalize sym s t = P at *
    have e : (s * t - t * s) * (s - P) + (s - P) * (s * t - t * s) =
        s * t * s - t * (s * s) - s * (t * P) + t * (s * P) + s * s * t - s * t * s
          - P * s * t + P * t * s := by noncomm_ring
    rw [e]; simp only [htP, hsP, hPs, hPt, h.sq_left, mul_one, one_mul]; abel
  · rw [hk]; unfold axisY
    generalize sym s t = P at *
    have e : (s * t - t * s) * (t - P) + (t - P) * (s * t - t * s) =
        s * (t * t) - t * s * t - s * (t * P) + t * (s * P) + t * s * t - t * t * s
          - P * s * t + P * t * s := by noncomm_ring
    rw [e]; simp only [htP, hsP, hPs, hPt, h.sq_right, mul_one, one_mul]; abel
  · rw [hk]; unfold axisZ
    generalize sym s t = P at *
    have e : (s * t - t * s) * (s * t * s - P) + (s * t * s - P) * (s * t - t * s) =
        s * t * (s * t * s) - t * s * (s * t * s) - s * (t * P) + t * (s * P)
          + s * t * s * (s * t) - s * t * s * (t * s) - P * s * t + P * t * s := by noncomm_ring
    rw [e, h.st_r, h.ts_r, h.r_st, h.r_ts]; simp only [htP, hsP, hPs, hPt]; abel

end three

section record

variable [Invertible (2 : A)] [Invertible (3 : A)]

/-- **Pair record.** Pinching by the eigenprojections `(1 ± s)/2` of the first
exchange keeps the first axis, sends the other two axes to `-x/2`, kills the
chirality and keeps the symmetrizer. -/
theorem _root_.D5.S3.Quantum.Algebra.Exchange.BraidedTranspositionRecord.pinch_relations :
    pinch s (axisX s t) = axisX s t ∧
      pinch s (axisY s t) = -(⅟(2 : A) * axisX s t) ∧
      pinch s (axisZ s t) = -(⅟(2 : A) * axisX s t) ∧
      pinch s (chir s t) = 0 ∧
      pinch s (sym s t) = sym s t := by
  obtain ⟨hsum, -⟩ := axes_relations h
  have hk := (chir_relations h).1
  have hPs := h.sym_mul_left; have hsP := h.left_mul_sym
  unfold axisX axisY axisZ at *
  rw [hk]
  generalize sym s t = P at *
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [pinch_eq]
    have e : s * (s - P) * s = s * s * s - s * P * s := by noncomm_ring
    rw [e, h.sq_left, one_mul, hsP, hPs, half_add_self]
  · rw [pinch_eq]
    have e : s * (t - P) * s = s * t * s - s * P * s := by noncomm_ring
    have hyz : t - P + (s * t * s - P) = -(s - P) := by
      rw [← sub_eq_zero, sub_neg_eq_add, ← hsum]; abel
    rw [e, hsP, hPs, hyz, mul_neg]
  · rw [pinch_eq]
    have e : s * (s * t * s - P) * s = s * s * t * (s * s) - s * P * s := by noncomm_ring
    have hzy : s * t * s - P + (t - P) = -(s - P) := by
      rw [← sub_eq_zero, sub_neg_eq_add, ← hsum]; abel
    rw [e, h.sq_left, one_mul, mul_one, hsP, hPs, hzy, mul_neg]
  · rw [pinch_eq]
    have e : s * (s * t - t * s) * s = s * s * t * s - s * t * (s * s) := by noncomm_ring
    rw [e, h.sq_left, one_mul, mul_one]
    have : s * t - t * s + (t * s - s * t) = 0 := by abel
    rw [this, mul_zero]
  · rw [pinch_eq, hsP, hPs, half_add_self]

end record

end IsSymmetricPair

end D5.S3.Quantum.Algebra.Exchange.BraidedTranspositionRecord
