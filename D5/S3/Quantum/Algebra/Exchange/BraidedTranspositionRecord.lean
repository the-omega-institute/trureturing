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
`s t - t s` when the braid relation and one involution hold, and it
anticommutes with each axis when at least two of the three relations hold.
With `B = 1 + s t + t s`, the products of `P` with the exchanges and with
itself, the squares and anticommutators of the axes and the square of the
commutator have closed forms in `B`, each under the relations it uses.
Since `B/3 = P` exactly when the antisymmetrizer vanishes, each of these
closed forms turns into the corresponding projection identity exactly
then. Pinching by the eigenprojections of `s` needs only `s² = 1`: it
keeps the first axis and sends the other two to minus one half of it.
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

/-- The value `(1 + s t + t s)/3` of `P` times any exchange. -/
noncomputable def symB [Invertible (3 : A)] (s t : A) : A := ⅟(3 : A) * (1 + s * t + t * s)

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

private theorem inv3_add_three [Invertible (3 : A)] (b : A) :
    ⅟(3 : A) * b + ⅟(3 : A) * b + ⅟(3 : A) * b = b := by
  rw [← mul_add, ← mul_add, inv3_three]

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

section words

variable {s t : A}

/-! Write `T = s + t + s t s` and `B = 1 + s t + t s`. -/

private theorem T_mul_s (hs : s * s = 1) : (s + t + s * t * s) * s = 1 + s * t + t * s := by
  have e : (s + t + s * t * s) * s = s * s + t * s + s * t * (s * s) := by noncomm_ring
  rw [e, hs, mul_one]; abel

private theorem s_mul_T (hs : s * s = 1) : s * (s + t + s * t * s) = 1 + s * t + t * s := by
  have e : s * (s + t + s * t * s) = s * s + s * t + s * s * t * s := by noncomm_ring
  rw [e, hs, one_mul]

private theorem s_r (hs : s * s = 1) : s * (s * t * s) = t * s := by
  calc s * (s * t * s) = (s * s) * t * s := by noncomm_ring
    _ = t * s := by rw [hs, one_mul]

private theorem r_s (hs : s * s = 1) : s * t * s * s = s * t := by
  rw [mul_assoc (s * t), hs, mul_one]

private theorem tsts (ht : t * t = 1) (hb : s * t * s = t * s * t) :
    t * (s * t * s) = s * t := by
  rw [hb]
  calc t * (t * s * t) = (t * t) * s * t := by noncomm_ring
    _ = s * t := by rw [ht, one_mul]

private theorem stst (ht : t * t = 1) (hb : s * t * s = t * s * t) :
    s * t * s * t = t * s := by
  rw [hb, mul_assoc (t * s), ht, mul_one]

private theorem r_sq (hs : s * s = 1) (ht : t * t = 1) : s * t * s * (s * t * s) = 1 := by
  calc s * t * s * (s * t * s) = s * t * (s * s) * t * s := by noncomm_ring
    _ = 1 := by
      rw [hs, mul_one, mul_assoc s t t, ht, mul_one, hs]

private theorem T_mul_t (ht : t * t = 1) (hb : s * t * s = t * s * t) :
    (s + t + s * t * s) * t = 1 + s * t + t * s := by
  have e : (s + t + s * t * s) * t = s * t + t * t + s * t * s * t := by noncomm_ring
  rw [e, ht, stst ht hb]; abel

private theorem t_mul_T (ht : t * t = 1) (hb : s * t * s = t * s * t) :
    t * (s + t + s * t * s) = 1 + s * t + t * s := by
  have e : t * (s + t + s * t * s) = t * s + t * t + t * (s * t * s) := by noncomm_ring
  rw [e, ht, tsts ht hb]; abel

private theorem T_mul_r (h : IsBraidedPair s t) :
    (s + t + s * t * s) * (s * t * s) = 1 + s * t + t * s := by
  have e : (s + t + s * t * s) * (s * t * s) =
      s * (s * t * s) + t * (s * t * s) + s * t * s * (s * t * s) := by noncomm_ring
  rw [e, s_r h.sq_left, tsts h.sq_right h.braid, r_sq h.sq_left h.sq_right]; abel

private theorem r_mul_T (h : IsBraidedPair s t) :
    s * t * s * (s + t + s * t * s) = 1 + s * t + t * s := by
  have e : s * t * s * (s + t + s * t * s) =
      s * t * s * s + s * t * s * t + s * t * s * (s * t * s) := by noncomm_ring
  rw [e, r_s h.sq_left, stst h.sq_right h.braid, r_sq h.sq_left h.sq_right]; abel

/-! With only `t² = 1` and the braid relation, `s²` is central in the words used below. -/

private theorem st_ss (ht : t * t = 1) (hb : s * t * s = t * s * t) :
    s * t * (s * s) = s * t := by
  calc s * t * (s * s) = s * t * s * s := by noncomm_ring
    _ = t * s * t * s := by rw [hb]
    _ = t * (s * t * s) := by noncomm_ring
    _ = s * t := tsts ht hb

private theorem ss_ts (ht : t * t = 1) (hb : s * t * s = t * s * t) :
    s * s * t * s = t * s := by
  calc s * s * t * s = s * (s * t * s) := by noncomm_ring
    _ = s * (t * s * t) := by rw [hb]
    _ = s * t * s * t := by noncomm_ring
    _ = t * s := stst ht hb

private theorem ss_t (ht : t * t = 1) (hb : s * t * s = t * s * t) :
    s * s * t = t * (s * s) := by
  calc s * s * t = s * (s * t) := by noncomm_ring
    _ = s * (s * t * (s * s)) := by rw [st_ss ht hb]
    _ = s * s * t * s * s := by noncomm_ring
    _ = t * s * s := by rw [ss_ts ht hb]
    _ = t * (s * s) := by noncomm_ring

private theorem tts (ht : t * t = 1) : t * (t * s) = s := by
  rw [← mul_assoc, ht, one_mul]

private theorem T_comm_s (ht : t * t = 1) (hb : s * t * s = t * s * t) :
    (s + t + s * t * s) * s = s * (s + t + s * t * s) := by
  have e1 : (s + t + s * t * s) * s = s * s + t * s + s * t * (s * s) := by noncomm_ring
  have e2 : s * (s + t + s * t * s) = s * s + s * t + s * s * t * s := by noncomm_ring
  rw [e1, e2, st_ss ht hb, ss_ts ht hb]; abel

private theorem k_mul_T (ht : t * t = 1) (hb : s * t * s = t * s * t) :
    (s * t - t * s) * (s + t + s * t * s) = 0 := by
  have e : (s * t - t * s) * (s + t + s * t * s) =
      s * t * s + s * (t * t) + s * t * s * t * s - t * (s * s) - t * s * t
        - t * (s * s * t * s) := by noncomm_ring
  rw [e, ht, mul_one, stst ht hb, ss_ts ht hb, tts ht, hb]; noncomm_ring

private theorem T_mul_k (ht : t * t = 1) (hb : s * t * s = t * s * t) :
    (s + t + s * t * s) * (s * t - t * s) = 0 := by
  have e : (s + t + s * t * s) * (s * t - t * s) =
      s * s * t + t * s * t + s * t * (s * s) * t - s * t * s - t * t * s
        - s * t * s * t * s := by noncomm_ring
  rw [e, stst ht hb, st_ss ht hb, mul_assoc s t t, ht, mul_one, one_mul, ss_t ht hb, hb]
  noncomm_ring

end words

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
    unfold sym
    rw [mul_central, s_mul_T hs, ← T_mul_s hs, ← mul_assoc]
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

section three

variable [Invertible (3 : A)] {s t : A}

/-- **Absorption by the first exchange.** If `s * s = 1`, then `P s = s P = B/3`. -/
theorem sym_mul_s (hs : s * s = 1) :
    sym s t * s = symB s t ∧ s * sym s t = symB s t := by
  unfold sym symB
  exact ⟨by rw [mul_assoc, T_mul_s hs], by rw [mul_central, s_mul_T hs]⟩

/-- **Absorption by the second exchange.** If `t * t = 1` and the braid relation holds,
then `P t = t P = B/3`. -/
theorem sym_mul_t (ht : t * t = 1) (hb : s * t * s = t * s * t) :
    sym s t * t = symB s t ∧ t * sym s t = symB s t := by
  unfold sym symB
  exact ⟨by rw [mul_assoc, T_mul_t ht hb], by rw [mul_central, t_mul_T ht hb]⟩

/-- **Absorption by the third exchange and idempotence.** For two braided involutions,
`P (s t s) = (s t s) P = P P = B/3`. -/
theorem sym_mul_braided (h : IsBraidedPair s t) :
    sym s t * (s * t * s) = symB s t ∧ s * t * s * sym s t = symB s t ∧
      sym s t * sym s t = symB s t := by
  unfold sym symB
  refine ⟨by rw [mul_assoc, T_mul_r h], by rw [mul_central, r_mul_T h], ?_⟩
  have e : (s + t + s * t * s) * (s + t + s * t * s) =
      (s + t + s * t * s) * s + (s + t + s * t * s) * t +
        (s + t + s * t * s) * (s * t * s) := by noncomm_ring
  rw [mul_assoc, mul_central, e, T_mul_s h.sq_left, T_mul_t h.sq_right h.braid, T_mul_r h,
    inv3_three]

/-- **Three axes.** For two braided involutions, each axis squares to `1 - B/3` and each
pairwise anticommutator is `-(1 - B/3)`. -/
theorem axes_mul (h : IsBraidedPair s t) :
    axisX s t * axisX s t = 1 - symB s t ∧
      axisY s t * axisY s t = 1 - symB s t ∧
      axisZ s t * axisZ s t = 1 - symB s t ∧
      axisX s t * axisY s t + axisY s t * axisX s t = -(1 - symB s t) ∧
      axisY s t * axisZ s t + axisZ s t * axisY s t = -(1 - symB s t) ∧
      axisZ s t * axisX s t + axisX s t * axisZ s t = -(1 - symB s t) := by
  obtain ⟨hPs, hsP⟩ := sym_mul_s (t := t) h.sq_left
  obtain ⟨hPt, htP⟩ := sym_mul_t h.sq_right h.braid
  obtain ⟨hPr, hrP, hPP⟩ := sym_mul_braided h
  have h3b : symB s t + symB s t + symB s t = 1 + s * t + t * s := by
    unfold symB; exact inv3_add_three _
  have hst : s * t + t * s = symB s t + symB s t + symB s t - 1 := by rw [h3b]; abel
  unfold axisX axisY axisZ
  generalize sym s t = P at *
  generalize symB s t = B at *
  have ex : (s - P) * (s - P) = 1 - B := by
    have e : (s - P) * (s - P) = s * s - s * P - P * s + P * P := by noncomm_ring
    rw [e, h.sq_left, hsP, hPs, hPP]; abel
  have ey : (t - P) * (t - P) = 1 - B := by
    have e : (t - P) * (t - P) = t * t - t * P - P * t + P * P := by noncomm_ring
    rw [e, h.sq_right, htP, hPt, hPP]; abel
  have ez : (s * t * s - P) * (s * t * s - P) = 1 - B := by
    have e : (s * t * s - P) * (s * t * s - P) =
        s * t * s * (s * t * s) - s * t * s * P - P * (s * t * s) + P * P := by noncomm_ring
    rw [e, r_sq h.sq_left h.sq_right, hrP, hPr, hPP]; abel
  have exy : (s - P) * (t - P) + (t - P) * (s - P) = -(1 - B) := by
    have e : (s - P) * (t - P) + (t - P) * (s - P) =
        (s * t + t * s) - s * P - P * t - t * P - P * s + P * P + P * P := by noncomm_ring
    rw [e, hsP, hPt, htP, hPs, hPP, hst]; abel
  have eyz : (t - P) * (s * t * s - P) + (s * t * s - P) * (t - P) = -(1 - B) := by
    have e : (t - P) * (s * t * s - P) + (s * t * s - P) * (t - P) =
        (t * (s * t * s) + s * t * s * t) - t * P - P * (s * t * s) - s * t * s * P
          - P * t + P * P + P * P := by noncomm_ring
    rw [e, tsts h.sq_right h.braid, stst h.sq_right h.braid, htP, hPr, hrP, hPt, hPP, hst]
    abel
  have ezx : (s * t * s - P) * (s - P) + (s - P) * (s * t * s - P) = -(1 - B) := by
    have e : (s * t * s - P) * (s - P) + (s - P) * (s * t * s - P) =
        (s * t * s * s + s * (s * t * s)) - s * t * s * P - P * s - s * P
          - P * (s * t * s) + P * P + P * P := by noncomm_ring
    rw [e, r_s h.sq_left, s_r h.sq_left, hrP, hPs, hsP, hPr, hPP, hst]; abel
  exact ⟨ex, ey, ez, exy, eyz, ezx⟩

/-- The chirality relations when `t * t = 1`. -/
private theorem chir_of_sq_right (ht : t * t = 1) (hb : s * t * s = t * s * t) :
    chir s t = s * t - t * s ∧
      chir s t * axisX s t + axisX s t * chir s t = 0 ∧
      chir s t * axisY s t + axisY s t * chir s t = 0 ∧
      chir s t * axisZ s t + axisZ s t * chir s t = 0 := by
  have hPs : sym s t * s = s * sym s t := by
    unfold sym; rw [mul_assoc, mul_central, T_comm_s ht hb]
  have hPt : sym s t * t = t * sym s t := by
    unfold sym; rw [mul_assoc, mul_central, T_mul_t ht hb, t_mul_T ht hb]
  have hkP : (s * t - t * s) * sym s t = 0 := by
    unfold sym; rw [mul_central, k_mul_T ht hb, mul_zero]
  have hPk : sym s t * (s * t - t * s) = 0 := by
    unfold sym; rw [mul_assoc, T_mul_k ht hb, mul_zero]
  have hk : chir s t = s * t - t * s := by
    unfold chir axisX axisY
    have e : (s - sym s t) * (t - sym s t) - (t - sym s t) * (s - sym s t) =
        s * t - t * s - (s * sym s t - sym s t * s) + (t * sym s t - sym s t * t) := by
      noncomm_ring
    rw [e, hPs, hPt, sub_self, sub_self, sub_zero, add_zero]
  have hx : chir s t * axisX s t + axisX s t * chir s t = 0 := by
    rw [hk]; unfold axisX
    have e : (s * t - t * s) * (s - sym s t) + (s - sym s t) * (s * t - t * s) =
        s * s * t - t * (s * s)
          - ((s * t - t * s) * sym s t + sym s t * (s * t - t * s)) := by noncomm_ring
    rw [e, hkP, hPk, ss_t ht hb]; abel
  have hy : chir s t * axisY s t + axisY s t * chir s t = 0 := by
    rw [hk]; unfold axisY
    have e : (s * t - t * s) * (t - sym s t) + (t - sym s t) * (s * t - t * s) =
        s * (t * t) - t * t * s
          - ((s * t - t * s) * sym s t + sym s t * (s * t - t * s)) := by noncomm_ring
    rw [e, hkP, hPk, ht, mul_one, one_mul]; abel
  refine ⟨hk, hx, hy, ?_⟩
  have hz : axisZ s t = -axisX s t - axisY s t := by
    rw [← sub_eq_zero, ← axes_sum s t]; abel
  have e : chir s t * (-axisX s t - axisY s t) + (-axisX s t - axisY s t) * chir s t =
      -(chir s t * axisX s t + axisX s t * chir s t) -
        (chir s t * axisY s t + axisY s t * chir s t) := by noncomm_ring
  rw [hz, e, hx, hy, neg_zero, sub_zero]

private theorem sym_swap (hb : s * t * s = t * s * t) : sym t s = sym s t := by
  unfold sym; rw [← hb]; congr 1; abel

private theorem chir_swap (hb : s * t * s = t * s * t) : chir t s = -chir s t := by
  unfold chir axisX axisY
  rw [sym_swap hb]; noncomm_ring

/-- **Chirality.** If the braid relation holds and `s` or `t` is an involution, then
`k = x y - y x` equals `s t - t s` and anticommutes with each of the three axes. -/
theorem chir_relations (hb : s * t * s = t * s * t) (hst : s * s = 1 ∨ t * t = 1) :
    chir s t = s * t - t * s ∧
      chir s t * axisX s t + axisX s t * chir s t = 0 ∧
      chir s t * axisY s t + axisY s t * chir s t = 0 ∧
      chir s t * axisZ s t + axisZ s t * chir s t = 0 := by
  rcases hst with hs | ht
  · obtain ⟨h1, h2, h3, h4⟩ := chir_of_sq_right (s := t) (t := s) hs hb.symm
    have hX : axisX t s = axisY s t := by unfold axisX axisY; rw [sym_swap hb]
    have hY : axisY t s = axisX s t := by unfold axisY axisX; rw [sym_swap hb]
    have hZ : axisZ t s = axisZ s t := by unfold axisZ; rw [sym_swap hb, ← hb]
    rw [chir_swap hb] at h1 h2 h3 h4
    rw [hX] at h2
    rw [hY] at h3
    rw [hZ] at h4
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← neg_neg (chir s t), h1, neg_sub]
    · have e : chir s t * axisX s t + axisX s t * chir s t =
          -(-chir s t * axisX s t + axisX s t * -chir s t) := by noncomm_ring
      rw [e, h3, neg_zero]
    · have e : chir s t * axisY s t + axisY s t * chir s t =
          -(-chir s t * axisY s t + axisY s t * -chir s t) := by noncomm_ring
      rw [e, h2, neg_zero]
    · have e : chir s t * axisZ s t + axisZ s t * chir s t =
          -(-chir s t * axisZ s t + axisZ s t * -chir s t) := by noncomm_ring
      rw [e, h4, neg_zero]
  · exact chir_of_sq_right ht hb

/-! With two involutions, `B` commutes with both exchanges, so `B/3`, `P` and the
squares of the first two axes are built from mutually commuting pieces. -/

omit [Invertible (3 : A)] in
private theorem B_comm_s (hs : s * s = 1) :
    (1 + s * t + t * s) * s = s * (1 + s * t + t * s) := by
  have e1 : (1 + s * t + t * s) * s = s + s * t * s + t * (s * s) := by noncomm_ring
  have e2 : s * (1 + s * t + t * s) = s + s * s * t + s * t * s := by noncomm_ring
  rw [e1, e2, hs, mul_one, one_mul]; abel

omit [Invertible (3 : A)] in
private theorem B_comm_t (ht : t * t = 1) :
    (1 + s * t + t * s) * t = t * (1 + s * t + t * s) := by
  have e1 : (1 + s * t + t * s) * t = t + s * (t * t) + t * s * t := by noncomm_ring
  have e2 : t * (1 + s * t + t * s) = t + t * s * t + t * t * s := by noncomm_ring
  rw [e1, e2, ht, mul_one, one_mul]; abel

omit [Invertible (3 : A)] in
private theorem tT_add_Tt (hs : s * s = 1) (ht : t * t = 1) :
    t * (s + t + s * t * s) + (s + t + s * t * s) * t =
      (1 + s * t + t * s) * (1 + s * t + t * s) - (1 + s * t + t * s) := by
  have e1 : (1 + s * t + t * s) * (1 + s * t + t * s) - (1 + s * t + t * s) =
      s * t + t * s + (s * t * s * t + s * (t * t) * s + t * (s * s) * t + t * s * t * s) := by
    noncomm_ring
  have e2 : t * (s + t + s * t * s) + (s + t + s * t * s) * t =
      t * s + t * t + t * (s * t * s) + (s * t + t * t + s * t * s * t) := by noncomm_ring
  rw [e1, e2]
  simp only [hs, ht, mul_one]
  noncomm_ring

omit [Invertible (3 : A)] in
private theorem comm_sq {u w : A} (h : u * w = w * u) : u * u * w = w * (u * u) := by
  rw [mul_assoc, h, ← mul_assoc, h, mul_assoc]

private theorem comm_x {u : A} (hus : u * s = s * u) (huP : u * sym s t = sym s t * u) :
    u * axisX s t = axisX s t * u := by
  unfold axisX; rw [mul_sub, sub_mul, hus, huP]

private theorem comm_y {u : A} (hut : u * t = t * u) (huP : u * sym s t = sym s t * u) :
    u * axisY s t = axisY s t * u := by
  unfold axisY; rw [mul_sub, sub_mul, hut, huP]

omit [Invertible (3 : A)] in
private theorem comm_poly {u v w : A} (hu : u * w = w * u) (hv : v * w = w * v) :
    (1 - u + v) * w = w * (1 - u + v) := by
  simp only [add_mul, sub_mul, mul_add, mul_sub, one_mul, mul_one, hu, hv]

/-- **Chirality of two involutions.** If `s * s = 1` and `t * t = 1`, then `k = x y - y x`
anticommutes with each of the three axes. The braid relation is not used. -/
theorem chir_anticomm_of_involutions (hs : s * s = 1) (ht : t * t = 1) :
    chir s t * axisX s t + axisX s t * chir s t = 0 ∧
      chir s t * axisY s t + axisY s t * chir s t = 0 ∧
      chir s t * axisZ s t + axisZ s t * chir s t = 0 := by
  obtain ⟨hPs, hsP⟩ := sym_mul_s (t := t) hs
  have hbs : symB s t * s = s * symB s t := by
    unfold symB; rw [mul_assoc, mul_central, B_comm_s hs]
  have hbt : symB s t * t = t * symB s t := by
    unfold symB; rw [mul_assoc, mul_central, B_comm_t ht]
  have hP : sym s t = symB s t * s := by
    rw [← hPs, mul_assoc, hs, mul_one]
  have hbP : symB s t * sym s t = sym s t * symB s t := by
    rw [hP, mul_assoc (symB s t) s, ← hbs, ← mul_assoc]
  have hPP : sym s t * sym s t = symB s t * symB s t := by
    rw [hP]
    calc symB s t * s * (symB s t * s) = symB s t * (s * symB s t) * s := by noncomm_ring
      _ = symB s t * (symB s t * s) * s := by rw [hbs]
      _ = symB s t * symB s t * (s * s) := by noncomm_ring
      _ = symB s t * symB s t := by rw [hs, mul_one]
  have hBb : (1 + s * t + t * s) * symB s t = symB s t * (1 + s * t + t * s) := by
    unfold symB; rw [mul_central, mul_assoc (⅟(3 : A)) (1 + s * t + t * s)]
  have hBP : (1 + s * t + t * s) * sym s t = sym s t * (1 + s * t + t * s) := by
    rw [hP, ← mul_assoc, hBb, mul_assoc, B_comm_s hs, ← mul_assoc]
  have htP : t * sym s t + sym s t * t =
      ⅟(3 : A) * ((1 + s * t + t * s) * (1 + s * t + t * s) - (1 + s * t + t * s)) := by
    unfold sym
    rw [mul_central, mul_assoc (⅟(3 : A)) (s + t + s * t * s) t, ← mul_add, tT_add_Tt hs ht]
  have hxx : axisX s t * axisX s t = 1 - (symB s t + symB s t) + symB s t * symB s t := by
    unfold axisX
    have e : (s - sym s t) * (s - sym s t) =
        s * s - (s * sym s t + sym s t * s) + sym s t * sym s t := by noncomm_ring
    rw [e, hs, hsP, hPs, hPP]
  have hyy : axisY s t * axisY s t = 1 -
      ⅟(3 : A) * ((1 + s * t + t * s) * (1 + s * t + t * s) - (1 + s * t + t * s)) +
        symB s t * symB s t := by
    unfold axisY
    have e : (t - sym s t) * (t - sym s t) =
        t * t - (t * sym s t + sym s t * t) + sym s t * sym s t := by noncomm_ring
    rw [e, ht, htP, hPP]
  have hbY := comm_y hbt hbP
  have hbX := comm_x hbs hbP
  have hBX := comm_x (B_comm_s hs) hBP
  have hcx : ∀ w : A, w * axisX s t = axisX s t * w →
      ⅟(3 : A) * w * axisX s t = axisX s t * (⅟(3 : A) * w) := by
    intro w hw; rw [mul_assoc, hw, mul_central]
  have hBBX : ((1 + s * t + t * s) * (1 + s * t + t * s) - (1 + s * t + t * s)) * axisX s t =
      axisX s t * ((1 + s * t + t * s) * (1 + s * t + t * s) - (1 + s * t + t * s)) := by
    rw [sub_mul, mul_sub, comm_sq hBX, hBX]
  have hx : chir s t * axisX s t + axisX s t * chir s t = 0 := by
    have e : chir s t * axisX s t + axisX s t * chir s t =
        axisX s t * axisX s t * axisY s t - axisY s t * (axisX s t * axisX s t) := by
      unfold chir; noncomm_ring
    have hadd : (symB s t + symB s t) * axisY s t = axisY s t * (symB s t + symB s t) := by
      rw [add_mul, mul_add, hbY]
    rw [e, hxx, comm_poly hadd (comm_sq hbY), sub_self]
  have hy : chir s t * axisY s t + axisY s t * chir s t = 0 := by
    have e : chir s t * axisY s t + axisY s t * chir s t =
        axisX s t * (axisY s t * axisY s t) - axisY s t * axisY s t * axisX s t := by
      unfold chir; noncomm_ring
    rw [e, hyy, comm_poly (by rw [hcx _ hBBX]) (comm_sq hbX), sub_self]
  refine ⟨hx, hy, ?_⟩
  have hz : axisZ s t = -axisX s t - axisY s t := by
    rw [← sub_eq_zero, ← axes_sum s t]; abel
  have e : chir s t * (-axisX s t - axisY s t) + (-axisX s t - axisY s t) * chir s t =
      -(chir s t * axisX s t + axisX s t * chir s t) -
        (chir s t * axisY s t + axisY s t * chir s t) := by noncomm_ring
  rw [hz, e, hx, hy, neg_zero, sub_zero]

/-- **Chirality square.** For two braided involutions, `k² = -3 (1 - B/3)`. -/
theorem chir_mul_self (h : IsBraidedPair s t) :
    chir s t * chir s t = -(3 * (1 - symB s t)) := by
  have hk := (chir_relations h.braid (Or.inl h.sq_left)).1
  have h3b : symB s t + symB s t + symB s t = 1 + s * t + t * s := by
    unfold symB; exact inv3_add_three _
  rw [hk]
  have e : (s * t - t * s) * (s * t - t * s) =
      (t * (s * t * s) + s * t * s * t) - s * (t * t) * s - t * (s * s) * t := by noncomm_ring
  rw [e, tsts h.sq_right h.braid, stst h.sq_right h.braid, h.sq_left, h.sq_right, mul_one,
    mul_one, h.sq_left, h.sq_right]
  have e2 : (3 : A) * (1 - symB s t) = (1 + 1 + 1) - (symB s t + symB s t + symB s t) := by
    rw [show (3 : A) = 1 + 1 + 1 by norm_num]; noncomm_ring
  rw [e2, h3b]; abel

end three

end D5.S3.Quantum.Algebra.Exchange.BraidedTranspositionRecord
