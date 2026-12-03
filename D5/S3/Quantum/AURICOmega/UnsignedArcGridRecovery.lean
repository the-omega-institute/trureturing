/- GID: D5/S3/Quantum/AURICOmega/UnsignedArcGridRecovery
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/UnsignedArcGridRecovery
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Two unsigned arc comparisons determine the ordered positions of a grid. -/

import Mathlib.Analysis.Convex.Slope
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace D5.S3.Quantum.AURICOmega.UnsignedArcGridRecovery

private theorem increment_lt_of_lt_left {s : Set ℝ} {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ s f) {a b c d : ℝ}
    (ha : a ∈ s) (hd : d ∈ s) (hab : a < b) (hac : a < c)
    (hgap : b - a = d - c) :
    f b - f a < f d - f c := by
  have hbd : b < d := by linarith
  have hcd : c < d := by linarith
  have hslopes := lt_trans
    (hf.secant_strict_mono_aux2 ha hd hab hbd)
    (hf.secant_strict_mono_aux3 ha hd hac hcd)
  rw [← hgap] at hslopes
  exact (div_lt_div_iff_of_pos_right (sub_pos.mpr hab)).mp hslopes

private theorem sorted_eq_of_comparisons {s : Set ℝ} {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ s f) (hm : StrictMonoOn f s) {a b c d : ℝ}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hd : d ∈ s)
    (hab : a < b) (hcd : c ≤ d)
    (hlen : |b - a| = |d - c|) (hangle : |f b - f a| = |f d - f c|) :
    a = c ∧ b = d := by
  rw [abs_of_pos (sub_pos.mpr hab), abs_of_nonneg (sub_nonneg.mpr hcd)] at hlen
  have hcd' : c < d := by linarith
  rw [abs_of_pos (sub_pos.mpr (hm ha hb hab)),
    abs_of_pos (sub_pos.mpr (hm hc hd hcd'))] at hangle
  rcases lt_trichotomy a c with hac | hac | hca
  · exact False.elim ((increment_lt_of_lt_left hf ha hd hab hac hlen).ne hangle)
  · exact ⟨hac, by linarith⟩
  · exact False.elim ((increment_lt_of_lt_left hf hc hb hcd' hca hlen.symm).ne
      hangle.symm)

/-- At positive separation, the two unsigned differences recover the two endpoints
up to exchanging them. -/
theorem endpoints_eq_or_swap {s : Set ℝ} {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ s f) (hm : StrictMonoOn f s) {a b c d : ℝ}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hd : d ∈ s) (hab : a ≠ b)
    (hlen : |b - a| = |d - c|) (hangle : |f b - f a| = |f d - f c|) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rcases lt_or_gt_of_ne hab with hab | hba <;> rcases le_total c d with hcd | hdc
  · exact Or.inl (sorted_eq_of_comparisons hf hm ha hb hc hd hab hcd hlen hangle)
  · exact Or.inr (sorted_eq_of_comparisons hf hm ha hb hd hc hab hdc
      (hlen.trans (abs_sub_comm d c)) (hangle.trans (abs_sub_comm (f d) (f c))))
  · have h := sorted_eq_of_comparisons hf hm hb ha hc hd hba hcd
      ((abs_sub_comm a b).trans hlen) ((abs_sub_comm (f a) (f b)).trans hangle)
    exact Or.inr ⟨h.2, h.1⟩
  · have h := sorted_eq_of_comparisons hf hm hb ha hd hc hba hdc
      ((abs_sub_comm a b).trans (hlen.trans (abs_sub_comm d c)))
      ((abs_sub_comm (f a) (f b)).trans (hangle.trans (abs_sub_comm (f d) (f c))))
    exact Or.inl ⟨h.2, h.1⟩

/-- Two unsigned comparisons per interval determine the ordered grid from a
nonrepeating initial triple and nonconstant consecutive intervals. -/
theorem grid_eq_of_comparisons {s : Set ℝ} {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ s f) (hm : StrictMonoOn f s) (n : ℕ)
    {x y : ℕ → ℝ} (hx : ∀ i ≤ n + 2, x i ∈ s) (hy : ∀ i ≤ n + 2, y i ∈ s)
    (hstep : ∀ i ≤ n + 1, x i ≠ x (i + 1)) (hfirst : x 0 ≠ x 2)
    (hlen : ∀ i ≤ n + 1, |x (i + 1) - x i| = |y (i + 1) - y i|)
    (hangle : ∀ i ≤ n + 1, |f (x (i + 1)) - f (x i)| = |f (y (i + 1)) - f (y i)|) :
    ∀ i ≤ n + 2, x i = y i := by
  have edges (i : ℕ) (hi : i ≤ n + 1) :
      (x i = y i ∧ x (i + 1) = y (i + 1)) ∨
        (x i = y (i + 1) ∧ x (i + 1) = y i) :=
    endpoints_eq_or_swap hf hm (hx i (by omega)) (hx (i + 1) (by omega))
      (hy i (by omega)) (hy (i + 1) (by omega)) (hstep i hi) (hlen i hi) (hangle i hi)
  have start : x 0 = y 0 := by
    rcases edges 0 (by omega) with h | h
    · exact h.1
    · rcases edges 1 (by omega) with g | g
      · exact False.elim (hstep 0 (by omega) (h.1.trans g.1.symm))
      · exact False.elim (hfirst (h.1.trans g.2.symm))
  intro i hi
  induction i with
  | zero => exact start
  | succ i ih =>
    rcases edges i (by omega) with h | h
    · exact h.2
    · exact False.elim (hstep i (by omega) ((ih (by omega)).trans h.2.symm))

end D5.S3.Quantum.AURICOmega.UnsignedArcGridRecovery
