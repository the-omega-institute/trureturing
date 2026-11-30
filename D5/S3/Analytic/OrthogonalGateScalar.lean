/- GID: D5/S3/Analytic/OrthogonalGateScalar
   generality: G
   mirror-B: D5/B/S3/Analytic/OrthogonalGateScalar
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   digest: prove the sharp scalar separation for orthogonal Pauli gate stages -/

import Mathlib.Algebra.Quaternion
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace D5.S3.Analytic.OrthogonalGateScalar

/-- Cartesian coordinates in the fixed Pauli basis. -/
structure Frame where
  x : ℝ
  y : ℝ
  z : ℝ

def Frame.dot (n m : Frame) : ℝ := n.x * m.x + n.y * m.y + n.z * m.z
def Frame.Unit (n : Frame) : Prop := n.dot n = 1
def Frame.negate (m : Frame) : Frame := ⟨-m.x, -m.y, -m.z⟩

inductive Axis where
  | xAxis | yAxis | zAxis
  deriving DecidableEq

def coord (n : Frame) : Axis → ℝ
  | .xAxis => n.x | .yAxis => n.y | .zAxis => n.z

def axisSpinor : Axis → Quaternion ℝ
  | .xAxis => ⟨0, 1, 0, 0⟩ | .yAxis => ⟨0, 0, 1, 0⟩ | .zAxis => ⟨0, 0, 0, 1⟩

def pureFrame (n : Frame) : Quaternion ℝ := ⟨0, n.x, n.y, n.z⟩

noncomputable def probability (n m : Frame) (q : Quaternion ℝ) : ℝ :=
  let v : Quaternion ℝ := q * pureFrame n * star q
  (1 + m.dot ⟨v.imI, v.imJ, v.imK⟩) / 2

theorem axis_probability (n m : Frame) (a : Axis) (q : Quaternion ℝ)
    (hq : q = axisSpinor a ∨ q = -axisSpinor a) :
    probability n m q = (1 - n.dot m) / 2 + coord n a * coord m a := by
  rcases hq with rfl | rfl <;> cases a <;>
    simp [probability, pureFrame, Frame.dot, coord, axisSpinor, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, Quaternion.re_mul] <;> ring

/-- Smallest pairwise difference of the three calibrated axis probabilities. -/
def gap (n m : Frame) : ℝ :=
  min |n.x * m.x - n.y * m.y|
    (min |n.y * m.y - n.z * m.z| |n.x * m.x - n.z * m.z|)

theorem probability_difference (n m : Frame) (a b : Axis) (q r : Quaternion ℝ)
    (hq : q = axisSpinor a ∨ q = -axisSpinor a) (hr : r = axisSpinor b ∨ r = -axisSpinor b) :
    probability n m q - probability n m r = coord n a * coord m a - coord n b * coord m b := by
  rw [axis_probability n m a q hq, axis_probability n m b r hr]
  ring

noncomputable def worstProbabilityGap (n m : Frame) : ℝ :=
  let p := fun a => probability n m (axisSpinor a)
  min |p .xAxis - p .yAxis| (min |p .yAxis - p .zAxis| |p .xAxis - p .zAxis|)

theorem probability_gap (n m : Frame) : worstProbabilityGap n m = gap n m := by
  unfold worstProbabilityGap
  dsimp only
  rw [probability_difference n m .xAxis .yAxis _ _ (Or.inl rfl) (Or.inl rfl),
    probability_difference n m .yAxis .zAxis _ _ (Or.inl rfl) (Or.inl rfl),
    probability_difference n m .xAxis .zAxis _ _ (Or.inl rfl) (Or.inl rfl)]
  rfl

private theorem gap_bound (x y z c d : ℝ) (hs : x + y + z = c)
    (hx : (c - 1) / 2 ≤ x) (hy : (c - 1) / 2 ≤ y) (hz : (c - 1) / 2 ≤ z)
    (hc : c ≤ 1) (hxy : d ≤ |x - y|) (hyz : d ≤ |y - z|) (hxz : d ≤ |x - z|) :
    d ≤ (3 - c) / 6 := by
  rcases le_total x y with h₁ | h₁ <;> rcases le_total y z with h₂ | h₂ <;>
    rcases le_total x z with h₃ | h₃ <;>
    simp_all only [abs_of_nonneg (sub_nonneg.mpr h₁), abs_of_nonpos (sub_nonpos.mpr h₁),
      abs_of_nonneg (sub_nonneg.mpr h₂), abs_of_nonpos (sub_nonpos.mpr h₂),
      abs_of_nonneg (sub_nonneg.mpr h₃), abs_of_nonpos (sub_nonpos.mpr h₃)] <;> linarith

private theorem positive_bound (n m : Frame) (hn : n.Unit) (hm : m.Unit) :
    gap n m ≤ (3 - n.dot m) / 6 := by
  unfold Frame.Unit Frame.dot at hn hm
  have hx := sq_nonneg (n.x + m.x)
  have hy := sq_nonneg (n.y + m.y)
  have hz := sq_nonneg (n.z + m.z)
  have dx := sq_nonneg (n.x - m.x)
  have dy := sq_nonneg (n.y - m.y)
  have dz := sq_nonneg (n.z - m.z)
  unfold gap Frame.dot
  apply gap_bound (n.x * m.x) (n.y * m.y) (n.z * m.z)
  · rfl
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

private theorem negate_frame (n m : Frame) :
    (m.negate.Unit ↔ m.Unit) ∧ n.dot m.negate = -n.dot m ∧ gap n m.negate = gap n m := by
  constructor
  · unfold Frame.Unit Frame.dot Frame.negate
    dsimp
    rw [neg_mul_neg, neg_mul_neg, neg_mul_neg]
  constructor
  · unfold Frame.dot Frame.negate
    dsimp
    ring
  · simp only [gap, Frame.negate, mul_neg, neg_sub_neg,
      abs_sub_comm (n.y * m.y) (n.x * m.x), abs_sub_comm (n.z * m.z) (n.y * m.y),
      abs_sub_comm (n.z * m.z) (n.x * m.x)]


theorem sharp_upper (n m : Frame) (hn : n.Unit) (hm : m.Unit) :
    gap n m ≤ (3 - |n.dot m|) / 6 := by
  rcases le_total 0 (n.dot m) with hc | hc
  · rw [abs_of_nonneg hc]
    exact positive_bound n m hn hm
  · obtain ⟨hu, hd, hg⟩ := negate_frame n m
    have h := positive_bound n m.negate hn (hu.mpr hm)
    rwa [hd, hg, ← abs_of_nonpos hc] at h

private theorem attaining_nonnegative {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) :
    ∃ n m : Frame, n.Unit ∧ m.Unit ∧ n.dot m = c ∧ gap n m = (3 - c) / 6 := by
  let u := Real.sqrt ((1 - c) / 2)
  let v := Real.sqrt (c / 3)
  let w := Real.sqrt ((3 + c) / 6)
  have hu : u * u = (1 - c) / 2 := Real.mul_self_sqrt (by linarith)
  have hv : v * v = c / 3 := Real.mul_self_sqrt (by linarith)
  have hw : w * w = (3 + c) / 6 := Real.mul_self_sqrt (by linarith)
  refine ⟨⟨u, v, w⟩, ⟨-u, v, w⟩, ?_, ?_, ?_, ?_⟩
  · simp only [Frame.Unit, Frame.dot, hu, hv, hw]
    ring
  · simp only [Frame.Unit, Frame.dot, neg_mul_neg, hu, hv, hw]
    ring
  · simp only [Frame.dot, mul_neg, hu, hv, hw]
    ring
  · simp only [gap, mul_neg, hu, hv, hw]
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
      min_eq_left (le_min (by linarith) (by linarith))]
    ring

theorem sharp_attainment {c : ℝ} (hc : -1 ≤ c) (hc' : c ≤ 1) :
    ∃ n m : Frame, n.Unit ∧ m.Unit ∧ n.dot m = c ∧ gap n m = (3 - |c|) / 6 := by
  rcases le_total 0 c with h | h
  · rw [abs_of_nonneg h]
    exact attaining_nonnegative h hc'
  · obtain ⟨n, m, hn, hm, hd, hg⟩ := attaining_nonnegative (c := -c) (by linarith) (by linarith)
    obtain ⟨hu, hd', hg'⟩ := negate_frame n m
    exact ⟨n, m.negate, hn, hu.mpr hm, by rw [hd', hd, neg_neg], by rwa [hg', abs_of_nonpos h]⟩

theorem optimal_separation {c : ℝ} (hc : -1 ≤ c) (hc' : c ≤ 1) :
    IsGreatest {d : ℝ | ∃ n m : Frame, n.Unit ∧ m.Unit ∧ n.dot m = c ∧ worstProbabilityGap n m = d}
      ((3 - |c|) / 6) := by
  simp only [probability_gap]
  refine ⟨sharp_attainment hc hc', ?_⟩
  rintro d ⟨n, m, hn, hm, rfl, rfl⟩
  exact sharp_upper n m hn hm

end D5.S3.Analytic.OrthogonalGateScalar
