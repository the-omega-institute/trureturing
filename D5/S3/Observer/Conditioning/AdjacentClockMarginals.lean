/- GID: D5/S3/Observer/Conditioning/AdjacentClockMarginals
   generality: G
   mirror-B: D5/B/S3/Observer/Conditioning/AdjacentClockMarginals
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Prefix imbalances characterize adjacent transport between arbitrary finite clock marginals. -/
import Mathlib.Tactic

noncomputable section

namespace D5.S3.Observer.Conditioning.AdjacentClockMarginals

/-- A nonnegative tridiagonal transport. The left boundary of the current row
carries rightward flow u and leftward flow v. Both exterior flows must vanish. -/
def Transport : List (ℝ × ℝ) → ℝ → ℝ → Prop
  | [], u, v => u=0 ∧ v=0
  | p :: ps, u, v => ∃ stay right left : ℝ, 0 ≤ stay ∧ 0 ≤ right ∧ 0 ≤ left ∧
      p.1 = v+stay+right ∧ p.2 = u+stay+left ∧ Transport ps right left

/-- Worst local capacity deficit, including the absolute unbalanced terminal flux. -/
def defectFrom : List (ℝ × ℝ) → ℝ → ℝ
  | [], f => |f|
  | p :: ps, f =>
    let g := f + p.1 - p.2
    max (max (-f) 0 + max g 0 - p.1) (defectFrom ps g)

/-- Defect of two marginals with a closed left endpoint. -/
def defect (marginals : List (ℝ × ℝ)) : ℝ :=
  defectFrom marginals 0

private theorem parts (f : ℝ) : max f 0 - max (-f) 0 = f := by
  by_cases h : 0 ≤ f
  · rw [max_eq_left h, max_eq_right (by linarith : -f ≤ 0), sub_zero]
  · rw [max_eq_right (by linarith : f ≤ 0), max_eq_left (by linarith : 0 ≤ -f)]
    ring

private theorem nonnegative (ps : List (ℝ × ℝ)) (f : ℝ) : 0 ≤ defectFrom ps f := by
  induction ps generalizing f with
  | nil => exact abs_nonneg _
  | cons p ps ih => exact (ih _).trans (le_max_right _ _)

private theorem necessity (ps : List (ℝ × ℝ)) (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : Transport ps u v) : defectFrom ps (u-v) = 0 := by
  induction ps generalizing u v with
  | nil =>
    obtain ⟨rfl,rfl⟩ := h
    simp [defectFrom]
  | cons p ps ih =>
    obtain ⟨stay,right,left,hs,hr,hl,hp,hq,rest⟩ := h
    have flux : u-v+p.1-p.2 = right-left := by linarith
    have prev : max (-(u-v)) 0 ≤ v := max_le (by linarith) hv
    have next : max (right-left) 0 ≤ right := max_le (by linarith) hr
    change max _ (defectFrom ps (u-v+p.1-p.2)) = 0
    rw [flux, ih right left hr hl rest]
    exact max_eq_right (by linarith)

private theorem sufficiency (ps : List (ℝ × ℝ)) (f : ℝ) (h : defectFrom ps f = 0) :
    Transport ps (max f 0) (max (-f) 0) := by
  induction ps generalizing f with
  | nil =>
    change |f|=0 at h
    simp [Transport, abs_eq_zero.mp h]
  | cons p ps ih =>
    let g := f+p.1-p.2
    change max (max (-f) 0 + max g 0 - p.1) (defectFrom ps g) = 0 at h
    have bound := (max_le_iff.mp h.le).1
    have tail := le_antisymm (max_le_iff.mp h.le).2 (nonnegative ps g)
    refine ⟨p.1-max (-f) 0-max g 0, max g 0, max (-g) 0, ?_, le_max_right _ _,
      le_max_right _ _, ?_, ?_, ih g tail⟩
    · linarith
    · ring
    · have cur := parts g
      have prev := parts f
      dsimp only [g] at cur ⊢
      linarith

/-- Arbitrary two finite mass arrays are adjacent-clock marginals exactly when
their mandatory outward flows fit at each vertex and terminal imbalance vanishes. -/
theorem transport_iff_zero_defect (marginals : List (ℝ × ℝ)) :
    Transport marginals 0 0 ↔ defect marginals = 0 := by
  constructor
  · intro h
    simpa [defect] using necessity marginals 0 0 le_rfl le_rfl h
  · intro h
    simpa using sufficiency marginals 0 h

end D5.S3.Observer.Conditioning.AdjacentClockMarginals
