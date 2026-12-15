/- GID: D5/S3/Quantum/Algebra/Exchange/BraidedTranspositionRecord
   generality: G
   mirror-B: D5/B/S3/Quantum/Algebra/Exchange/BraidedTranspositionRecord
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Axes, chirality and pair records of two braided exchanges. -/

import Mathlib.Algebra.Group.Invertible.Basic
import Mathlib.Algebra.Ring.Commute
import Mathlib.Tactic.NoncommRing

/-! # Pair records on three two-level cells

Source: https://github.com/the-omega-institute/trureturing-books/issues/10592 .

Two involutions `s` and `t` satisfying the braid relation generate the
three exchanges `s`, `t` and `r = s t s`. With `P = (s + t + r)/3`, the
three axes `s - P`, `t - P`, `r - P` sum to zero, their commutator is
`s t - t s` and anticommutes with each axis. The antisymmetrizer vanishes
exactly when `P` is an absorbing projection, exactly when the axes square
to `1 - P` with anticommutators `-(1 - P)`, and exactly when the commutator
squares to `-3 (1 - P)`. Pinching by the eigenprojections of `s` needs only
`s² = 1`: it keeps the first axis and sends the other two to minus one half
of it.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Algebra.Exchange.BraidedTranspositionRecord

variable {A : Type*} [Ring A]

/-- Two involutions satisfying the braid relation. -/
structure IsBraidedPair (s t : A) : Prop where
  sq_left : s * s = 1
  sq_right : t * t = 1
  braid : s * t * s = t * s * t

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

private theorem mul_central [Invertible (3 : A)] (a b : A) :
    a * (⅟(3 : A) * b) = ⅟(3 : A) * (a * b) := by
  rw [← mul_assoc, ← inv3_comm, mul_assoc]

private theorem inv3_three [Invertible (3 : A)] (b : A) : ⅟(3 : A) * (b + b + b) = b := by
  rw [show b + b + b = (3 : A) * b by noncomm_ring, ← mul_assoc, invOf_mul_self, one_mul]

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

/-- The three axes sum to zero. -/
theorem axes_sum [Invertible (3 : A)] (s t : A) :
    axisX s t + axisY s t + axisZ s t = 0 := by
  unfold axisX axisY axisZ sym
  have e : (3 : A) * (⅟(3 : A) * (s + t + s * t * s)) = s + t + s * t * s := by
    rw [← mul_assoc, mul_invOf_self, one_mul]
  calc s - ⅟(3 : A) * (s + t + s * t * s) + (t - ⅟(3 : A) * (s + t + s * t * s)) +
        (s * t * s - ⅟(3 : A) * (s + t + s * t * s))
        = (s + t + s * t * s) - (3 : A) * (⅟(3 : A) * (s + t + s * t * s)) := by noncomm_ring
    _ = 0 := by rw [e, sub_self]

/-- **Pair record.** If `s * s = 1`, pinching by the eigenprojections `(1 ± s)/2`
keeps the first axis, sends the other two axes to `-x/2`, kills the chirality and
keeps the symmetrizer. Nothing is assumed about `t`. -/
theorem pinch_relations [Invertible (2 : A)] [Invertible (3 : A)] {s : A} (t : A)
    (hs : s * s = 1) :
    pinch s (axisX s t) = axisX s t ∧
      pinch s (axisY s t) = -(⅟(2 : A) * axisX s t) ∧
      pinch s (axisZ s t) = -(⅟(2 : A) * axisX s t) ∧
      pinch s (chir s t) = 0 ∧
      pinch s (sym s t) = sym s t := by
  have hsum := axes_sum s t
  have hcomm : s * sym s t = sym s t * s := by
    have e1 : s * (s + t + s * t * s) = (s + t + s * t * s) * s := by
      have a1 : s * (s + t + s * t * s) = s * s + s * t + s * s * t * s := by noncomm_ring
      have a2 : (s + t + s * t * s) * s = s * s + t * s + s * t * (s * s) := by noncomm_ring
      rw [a1, a2, hs, one_mul, mul_one]; abel
    unfold sym
    rw [mul_central, e1, ← mul_assoc]
  have hP : s * sym s t * s = sym s t := by
    rw [hcomm, mul_assoc, hs, mul_one]
  have hx : s * axisX s t * s = axisX s t := by
    unfold axisX
    have e : s * (s - sym s t) * s = s * s * s - s * sym s t * s := by noncomm_ring
    rw [e, hP, hs, one_mul]
  have hy : s * axisY s t * s = axisZ s t := by
    unfold axisY axisZ
    have e : s * (t - sym s t) * s = s * t * s - s * sym s t * s := by noncomm_ring
    rw [e, hP]
  have hz : s * axisZ s t * s = axisY s t := by
    unfold axisZ axisY
    have e : s * (s * t * s - sym s t) * s = s * s * t * (s * s) - s * sym s t * s := by
      noncomm_ring
    rw [e, hP, hs, one_mul, mul_one]
  have hk : s * chir s t * s = axisX s t * axisZ s t - axisZ s t * axisX s t := by
    rw [← hx, ← hy]
    unfold chir
    have e : s * axisX s t * s * (s * axisY s t * s) - s * axisY s t * s * (s * axisX s t * s) =
        s * axisX s t * (s * s) * axisY s t * s - s * axisY s t * (s * s) * axisX s t * s := by
      noncomm_ring
    rw [e, hs]; noncomm_ring
  have hyz : axisY s t + axisZ s t = -axisX s t := by
    rw [← sub_eq_zero, sub_neg_eq_add, ← hsum]; abel
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [pinch_eq, hx, half_add_self]
  · rw [pinch_eq, hy, hyz, mul_neg]
  · rw [pinch_eq, hz, add_comm, hyz, mul_neg]
  · rw [pinch_eq, hk]
    have e : chir s t + (axisX s t * axisZ s t - axisZ s t * axisX s t) =
        axisX s t * (axisY s t + axisZ s t) - (axisY s t + axisZ s t) * axisX s t := by
      unfold chir; noncomm_ring
    rw [e, hyz]
    have e2 : axisX s t * -axisX s t - -axisX s t * axisX s t = 0 := by noncomm_ring
    rw [e2, mul_zero]
  · rw [pinch_eq, hP, half_add_self]

namespace IsBraidedPair

variable {s t : A} (h : IsBraidedPair s t)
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

/-! Write `T = s + t + s t s` and `B = 1 + s t + t s`. Each exchange sends `T` to `B`
on either side, and `B` back to `T`. -/

private theorem T_s : (s + t + s * t * s) * s = 1 + s * t + t * s := by
  have e : (s + t + s * t * s) * s = s * s + t * s + s * t * s * s := by noncomm_ring
  rw [e, h.sq_left, h.r_s]; abel

private theorem s_T : s * (s + t + s * t * s) = 1 + s * t + t * s := by
  have e : s * (s + t + s * t * s) = s * s + s * t + s * (s * t * s) := by noncomm_ring
  rw [e, h.sq_left, h.s_r]

private theorem T_t : (s + t + s * t * s) * t = 1 + s * t + t * s := by
  have e : (s + t + s * t * s) * t = s * t + t * t + s * t * s * t := by noncomm_ring
  rw [e, h.sq_right, h.r_t]; abel

private theorem t_T : t * (s + t + s * t * s) = 1 + s * t + t * s := by
  have e : t * (s + t + s * t * s) = t * s + t * t + t * (s * t * s) := by noncomm_ring
  rw [e, h.sq_right, h.t_r]; abel

private theorem T_r : (s + t + s * t * s) * (s * t * s) = 1 + s * t + t * s := by
  have e : (s + t + s * t * s) * (s * t * s) =
      s * (s * t * s) + t * (s * t * s) + s * t * s * (s * t * s) := by noncomm_ring
  rw [e, h.s_r, h.t_r, h.r_sq]; abel

private theorem r_T : s * t * s * (s + t + s * t * s) = 1 + s * t + t * s := by
  have e : s * t * s * (s + t + s * t * s) =
      s * t * s * s + s * t * s * t + s * t * s * (s * t * s) := by noncomm_ring
  rw [e, h.r_s, h.r_t, h.r_sq]; abel

private theorem s_B : s * (1 + s * t + t * s) = s + t + s * t * s := by
  have e : s * (1 + s * t + t * s) = s + s * s * t + s * t * s := by noncomm_ring
  rw [e, h.sq_left, one_mul]

private theorem B_s : (1 + s * t + t * s) * s = s + t + s * t * s := by
  have e : (1 + s * t + t * s) * s = s + s * t * s + t * (s * s) := by noncomm_ring
  rw [e, h.sq_left, mul_one]; abel

private theorem t_B : t * (1 + s * t + t * s) = s + t + s * t * s := by
  have e : t * (1 + s * t + t * s) = t + t * s * t + t * t * s := by noncomm_ring
  rw [e, h.sq_right, one_mul, ← h.braid]; abel

private theorem B_t : (1 + s * t + t * s) * t = s + t + s * t * s := by
  have e : (1 + s * t + t * s) * t = t + s * (t * t) + t * s * t := by noncomm_ring
  rw [e, h.sq_right, mul_one, ← h.braid]; abel

section three

variable [Invertible (3 : A)]

/-- `⅟3 * B`, the value of `P` times any exchange. -/
private noncomputable def symB (s t : A) : A := ⅟(3 : A) * (1 + s * t + t * s)

/-- All products of `P` with the exchanges, and `P * P`, in terms of `P` and `symB`. -/
private theorem core :
    s * sym s t = symB s t ∧ sym s t * s = symB s t ∧
    t * sym s t = symB s t ∧ sym s t * t = symB s t ∧
    s * t * s * sym s t = symB s t ∧ sym s t * (s * t * s) = symB s t ∧
    sym s t * sym s t = symB s t ∧
    s * symB s t = sym s t ∧ symB s t * s = sym s t ∧
    t * symB s t = sym s t ∧ symB s t * t = sym s t ∧
    sym s t + sym s t + sym s t = s + t + s * t * s ∧
    symB s t + symB s t + symB s t = 1 + s * t + t * s := by
  have three : ∀ b : A, ⅟(3 : A) * b + ⅟(3 : A) * b + ⅟(3 : A) * b = b := by
    intro b
    have e : ⅟(3 : A) * b + ⅟(3 : A) * b + ⅟(3 : A) * b = (3 : A) * (⅟(3 : A) * b) := by
      noncomm_ring
    rw [e, ← mul_assoc, mul_invOf_self, one_mul]
  unfold sym symB
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, three _, three _⟩
  · rw [mul_central, h.s_T]
  · rw [mul_assoc, h.T_s]
  · rw [mul_central, h.t_T]
  · rw [mul_assoc, h.T_t]
  · rw [mul_central, h.r_T]
  · rw [mul_assoc, h.T_r]
  · have e : (s + t + s * t * s) * (s + t + s * t * s) =
        (s + t + s * t * s) * s + (s + t + s * t * s) * t +
          (s + t + s * t * s) * (s * t * s) := by noncomm_ring
    rw [mul_assoc, mul_central, e, h.T_s, h.T_t, h.T_r, inv3_three]
  · rw [mul_central, h.s_B]
  · rw [mul_assoc, h.B_s]
  · rw [mul_central, h.t_B]
  · rw [mul_assoc, h.B_t]

private theorem antisym_iff :
    1 + s * t + t * s = s + t + s * t * s ↔ sym s t = symB s t := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h3, h3b⟩ := h.core
  constructor
  · intro ha; unfold sym symB; rw [ha]
  · intro he; rw [← h3, ← h3b, he]

end three

end IsBraidedPair

variable [Invertible (3 : A)] {s t : A}

/-- **Absorbing symmetrizer.** For two braided involutions, `P = (s + t + s t s)/3`
is idempotent and absorbed on both sides by `s`, `t` and `s t s` exactly when the
antisymmetrizer vanishes. -/
theorem sym_absorbing_iff (h : IsBraidedPair s t) :
    (sym s t * sym s t = sym s t ∧
      sym s t * s = sym s t ∧ s * sym s t = sym s t ∧
      sym s t * t = sym s t ∧ t * sym s t = sym s t ∧
      sym s t * (s * t * s) = sym s t ∧ s * t * s * sym s t = sym s t) ↔
      1 + s * t + t * s = s + t + s * t * s := by
  obtain ⟨hsP, hPs, htP, hPt, hrP, hPr, hPP, -, -, -, -, -, -⟩ := h.core
  rw [h.antisym_iff, hPP, hPs, hsP, hPt, htP, hPr, hrP]
  constructor
  · rintro ⟨e, -⟩; exact e.symm
  · intro e; rw [e]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Three axes.** For two braided involutions, the axes square to `Q = 1 - P` and
anticommute pairwise to `-Q` exactly when the antisymmetrizer vanishes. -/
theorem axes_relations_iff (h : IsBraidedPair s t) :
    (axisX s t * axisX s t = 1 - sym s t ∧
      axisY s t * axisY s t = 1 - sym s t ∧
      axisZ s t * axisZ s t = 1 - sym s t ∧
      axisX s t * axisY s t + axisY s t * axisX s t = -(1 - sym s t) ∧
      axisY s t * axisZ s t + axisZ s t * axisY s t = -(1 - sym s t) ∧
      axisZ s t * axisX s t + axisX s t * axisZ s t = -(1 - sym s t)) ↔
      1 + s * t + t * s = s + t + s * t * s := by
  obtain ⟨hsP, hPs, htP, hPt, hrP, hPr, hPP, -, -, -, -, -, h3b⟩ := h.core
  have hst : s * t + t * s = IsBraidedPair.symB s t + IsBraidedPair.symB s t +
      IsBraidedPair.symB s t - 1 := by rw [h3b]; abel
  rw [h.antisym_iff]
  unfold axisX axisY axisZ
  generalize sym s t = P at *
  generalize IsBraidedPair.symB s t = B at *
  have ex : (s - P) * (s - P) = 1 - B := by
    have e : (s - P) * (s - P) = s * s - s * P - P * s + P * P := by noncomm_ring
    rw [e, h.sq_left, hsP, hPs, hPP]; abel
  have ey : (t - P) * (t - P) = 1 - B := by
    have e : (t - P) * (t - P) = t * t - t * P - P * t + P * P := by noncomm_ring
    rw [e, h.sq_right, htP, hPt, hPP]; abel
  have ez : (s * t * s - P) * (s * t * s - P) = 1 - B := by
    have e : (s * t * s - P) * (s * t * s - P) =
        s * t * s * (s * t * s) - s * t * s * P - P * (s * t * s) + P * P := by noncomm_ring
    rw [e, h.r_sq, hrP, hPr, hPP]; abel
  have exy : (s - P) * (t - P) + (t - P) * (s - P) = -(1 - B) := by
    have e : (s - P) * (t - P) + (t - P) * (s - P) =
        (s * t + t * s) - s * P - P * t - t * P - P * s + P * P + P * P := by noncomm_ring
    rw [e, hsP, hPt, htP, hPs, hPP, hst]; abel
  have eyz : (t - P) * (s * t * s - P) + (s * t * s - P) * (t - P) = -(1 - B) := by
    have e : (t - P) * (s * t * s - P) + (s * t * s - P) * (t - P) =
        (t * (s * t * s) + s * t * s * t) - t * P - P * (s * t * s) - s * t * s * P
          - P * t + P * P + P * P := by noncomm_ring
    rw [e, h.t_r, h.r_t, htP, hPr, hrP, hPt, hPP, hst]; abel
  have ezx : (s * t * s - P) * (s - P) + (s - P) * (s * t * s - P) = -(1 - B) := by
    have e : (s * t * s - P) * (s - P) + (s - P) * (s * t * s - P) =
        (s * t * s * s + s * (s * t * s)) - s * t * s * P - P * s - s * P
          - P * (s * t * s) + P * P + P * P := by noncomm_ring
    rw [e, h.r_s, h.s_r, hrP, hPs, hsP, hPr, hPP, hst]; abel
  rw [ex, ey, ez, exy, eyz, ezx]
  constructor
  · rintro ⟨e, -⟩; exact (sub_right_inj.mp e).symm
  · intro e; rw [e]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Chirality.** For two braided involutions, `k = x y - y x` equals `s t - t s` and
anticommutes with each of the three axes. -/
theorem chir_relations (h : IsBraidedPair s t) :
    chir s t = s * t - t * s ∧
      chir s t * axisX s t + axisX s t * chir s t = 0 ∧
      chir s t * axisY s t + axisY s t * chir s t = 0 ∧
      chir s t * axisZ s t + axisZ s t * chir s t = 0 := by
  obtain ⟨hsP, hPs, htP, hPt, -, -, -, hsB, hBs, htB, hBt, -, -⟩ := h.core
  have hk : chir s t = s * t - t * s := by
    unfold chir axisX axisY
    generalize sym s t = P at *
    have e : (s - P) * (t - P) - (t - P) * (s - P) =
        s * t - t * s - s * P - P * t + t * P + P * s := by noncomm_ring
    rw [e, hsP, hPt, htP, hPs]; abel
  have hkP : (s * t - t * s) * sym s t = 0 := by
    have e : (s * t - t * s) * sym s t = s * (t * sym s t) - t * (s * sym s t) := by noncomm_ring
    rw [e, htP, hsP, hsB, htB, sub_self]
  have hPk : sym s t * (s * t - t * s) = 0 := by
    have e : sym s t * (s * t - t * s) = sym s t * s * t - sym s t * t * s := by noncomm_ring
    rw [e, hPs, hPt, hBt, hBs, sub_self]
  refine ⟨hk, ?_, ?_, ?_⟩
  · rw [hk]; unfold axisX
    have e : (s * t - t * s) * (s - sym s t) + (s - sym s t) * (s * t - t * s) =
        s * t * s - t * (s * s) + s * s * t - s * t * s
          - ((s * t - t * s) * sym s t + sym s t * (s * t - t * s)) := by noncomm_ring
    rw [e, hkP, hPk, h.sq_left, mul_one, one_mul]; abel
  · rw [hk]; unfold axisY
    have e : (s * t - t * s) * (t - sym s t) + (t - sym s t) * (s * t - t * s) =
        s * (t * t) - t * s * t + t * s * t - t * t * s
          - ((s * t - t * s) * sym s t + sym s t * (s * t - t * s)) := by noncomm_ring
    rw [e, hkP, hPk, h.sq_right, mul_one, one_mul]; abel
  · rw [hk]; unfold axisZ
    have e : (s * t - t * s) * (s * t * s - sym s t) + (s * t * s - sym s t) * (s * t - t * s) =
        s * t * (s * t * s) - t * s * (s * t * s) + s * t * s * (s * t) - s * t * s * (t * s)
          - ((s * t - t * s) * sym s t + sym s t * (s * t - t * s)) := by noncomm_ring
    rw [e, hkP, hPk, h.st_r, h.ts_r, h.r_st, h.r_ts]; abel

/-- **Chirality square.** For two braided involutions, `k² = -3 (1 - P)` exactly when
the antisymmetrizer vanishes. -/
theorem chir_sq_iff (h : IsBraidedPair s t) :
    chir s t * chir s t = -(3 * (1 - sym s t)) ↔
      1 + s * t + t * s = s + t + s * t * s := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h3b⟩ := h.core
  have hk := (chir_relations h).1
  have hsq : chir s t * chir s t = -(3 * (1 - IsBraidedPair.symB s t)) := by
    rw [hk]
    have e : (s * t - t * s) * (s * t - t * s) =
        (t * (s * t * s) + s * t * s * t) - s * (t * t) * s - t * (s * s) * t := by noncomm_ring
    rw [e, h.t_r, h.r_t, h.sq_left, h.sq_right, mul_one, mul_one, h.sq_left, h.sq_right]
    have e2 : (3 : A) * (1 - IsBraidedPair.symB s t) =
        (1 + 1 + 1) - (IsBraidedPair.symB s t + IsBraidedPair.symB s t +
          IsBraidedPair.symB s t) := by
      rw [show (3 : A) = 1 + 1 + 1 by norm_num]; noncomm_ring
    rw [e2, h3b]; abel
  rw [hsq, h.antisym_iff, neg_inj]
  constructor
  · intro e
    have e' := congrArg (fun v => ⅟(3 : A) * v) e
    simp only [← mul_assoc, invOf_mul_self, one_mul] at e'
    exact (sub_right_inj.mp e').symm
  · intro e; rw [e]

end D5.S3.Quantum.Algebra.Exchange.BraidedTranspositionRecord
