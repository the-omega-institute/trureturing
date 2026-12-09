/- GID: D5/S3/Quantum/Recovery/ProjectiveTwist/FourthRayReflection
   generality: I
   mirror-B: D5/B/S3/Quantum/Recovery/ProjectiveTwist/FourthRayReflection
   mirror-E: none(waiver:actual-four-ray-projective-metric-reflection)
   anchors: []
   utility: none
   digest: Literal complex Cauchy-Binet removes all fourth-ray edge-magnitude checks, while an off-pencil intensity or one oriented anchor cycle resolves the conjugate-sheet ambiguity. -/
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace D5.S3.Quantum.Recovery.ProjectiveTwist.FourthRayReflection
noncomputable section

abbrev Spinor := ℂ × ℂ

def det (a b x y : ℝ) : ℝ := a*b - x^2 - y^2

def metric (a b x y : ℝ) (u v : Spinor) : ℂ :=
  star u.1 * ((a:ℂ)*v.1 + (⟨x,y⟩:ℂ)*v.2) +
  star u.2 * ((⟨x,-y⟩:ℂ)*v.1 + (b:ℂ)*v.2)

def intensity (a b x y : ℝ) (u : Spinor) : ℝ := (metric a b x y u u).re

def wedge (u v : Spinor) : ℂ := u.1*v.2-u.2*v.1

def orientation (u : Spinor) : ℝ := (star u.1*u.2).im

def baseline (a b x : ℝ) (u : Spinor) : ℝ :=
  a*Complex.normSq u.1 + b*Complex.normSq u.2 + 2*x*(star u.1*u.2).re

theorem intensity_formula (a b x y : ℝ) (u : Spinor) :
    intensity a b x y u = baseline a b x u - 2*y*orientation u := by
  rcases u with ⟨p,q⟩
  simp [intensity, baseline, orientation, metric, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.star_def]
  ring

/-- Literal complex Cauchy–Binet. This applies to all six pairs in the
four-ray chart and requires no chart-specific phase assumption. -/
theorem edge_magnitude_determined (a b x y : ℝ) (u v : Spinor) :
    Complex.normSq (metric a b x y u v) =
      intensity a b x y u * intensity a b x y v -
        det a b x y * Complex.normSq (wedge u v) := by
  rcases u with ⟨p,q⟩
  rcases v with ⟨r,s⟩
  simp [metric,intensity,wedge,det,Complex.normSq_apply,
    Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im,Complex.star_def]
  ring

theorem e1_intensity (a b x y : ℝ) :
    intensity a b x y (1,0) = a := by
  simp [intensity,metric]

theorem e2_intensity (a b x y : ℝ) :
    intensity a b x y (0,1) = b := by
  simp [intensity,metric]

theorem sum_intensity (a b x y : ℝ) :
    intensity a b x y (1,1) = a+b+2*x := by
  simp [intensity,metric,Complex.add_re]
  ring

theorem fourth_ray_reflection_gap (a b x y : ℝ) (u : Spinor) :
    intensity a b x y u - intensity a b x (-y) u = -4*y*orientation u := by
  rw [intensity_formula,intensity_formula]
  ring

theorem fourth_ray_reflection_iff (a b x y : ℝ) (u : Spinor) :
    intensity a b x y u = intensity a b x (-y) u ↔
      y=0 ∨ orientation u=0 := by
  have h := fourth_ray_reflection_gap a b x y u
  constructor
  · intro hh
    rw [hh,sub_self] at h
    have hp : y*orientation u=0 := by linarith only [h]
    exact mul_eq_zero.mp hp
  · intro h'
    rcases h' with q|q
    · simp [q]
    · rw [q, mul_zero] at h
      exact sub_eq_zero.mp h

theorem orientation_from_fourth_intensity (a b x y : ℝ) (u : Spinor)
    (hu : orientation u ≠ 0) :
    y = (baseline a b x u - intensity a b x y u)/(2*orientation u) := by
  rw [intensity_formula]
  apply (eq_div_iff (mul_ne_zero (by norm_num) hu)).2
  ring

/-- A fourth ray distinguishes the two sheets precisely off the real
projective line and away from the coincident-sheet point. -/
theorem all_intensity_sheet_test (a b x y y' : ℝ) (u : Spinor)
    (hd : det a b x y = det a b x y') :
    intensity a b x y u = intensity a b x y' u ↔
      y=y' ∨ orientation u=0 := by
  have hsq : y^2=(y')^2 := by unfold det at hd; linarith only [hd]
  have hz : (y-y')*(y+y')=0 := by nlinarith only [hsq]
  rcases mul_eq_zero.mp hz with hv|hv
  · have hy : y=y' := sub_eq_zero.mp hv
    subst y'
    simp
  · have hy : y' = -y := by linarith
    subst y'
    rw [fourth_ray_reflection_iff]
    constructor
    · rintro (h|h)
      · exact Or.inl (by linarith only [h])
      · exact Or.inr h
    · rintro (h|h)
      · exact Or.inl (by linarith only [h])
      · exact Or.inr h

def anchorCycle (a b x y : ℝ) : ℂ :=
  metric a b x y (1,0) (0,1) *
  metric a b x y (0,1) (1,1) *
  metric a b x y (1,1) (1,0)

theorem anchor_orientation (a b x y : ℝ) :
    (anchorCycle a b x y).im = det a b x y*y := by
  simp [anchorCycle,metric,det,Complex.mul_re,Complex.mul_im,
    Complex.add_re,Complex.add_im]
  ring

/-- Equality of all magnitudes for reflected metrics on the real-pencil
chart is not enough to fix the actual rank-two Gram. -/
theorem reflected_all_magnitudes (a b x y : ℝ) (u v : Spinor)
    (hu : orientation u=0) (hv : orientation v=0) :
    Complex.normSq (metric a b x y u v) =
      Complex.normSq (metric a b x (-y) u v) := by
  rw [edge_magnitude_determined, edge_magnitude_determined,
    (fourth_ray_reflection_iff ..).2 (Or.inr hu),
    (fourth_ray_reflection_iff ..).2 (Or.inr hv)]
  unfold det
  ring

/-- The full Gram then agrees. No auxiliary fourth-ray edge phases are
independent when comparing two metrics on the same literal frame. -/
theorem compare_physical_grams (a b x y x' y' : ℝ) (u : Spinor)
    (hd : det a b x y = det a b x' y')
    (hc : intensity a b x y (1,1) = intensity a b x' y' (1,1))
    (hu : intensity a b x y u = intensity a b x' y' u)
    (hresolve : orientation u ≠ 0 ∨
      det a b x y ≠ 0 ∧ (anchorCycle a b x y).im=(anchorCycle a b x' y').im) :
    ∀ v w, metric a b x y v w = metric a b x' y' v w := by
  have hx : x=x' := by simp only [sum_intensity] at hc; linarith
  subst x'
  have hy : y=y' := by
    rcases hresolve with h | ⟨hD,hP⟩
    · rcases (all_intensity_sheet_test a b x y y' u hd).1 hu with heq|heq
      · exact heq
      · exact (h heq).elim
    · rw [anchor_orientation, anchor_orientation, ← hd] at hP
      exact mul_left_cancel₀ hD hP
  subst y'
  intro v w
  rfl

/-- Literal four-intensity reachability by the two-sheet reconstruction.
The determinant residual after the first three intensities is inclusive of
the double-root and empty cases. -/
theorem exact_fourth_intensity_fiber (a b c d I : ℝ) (u : Spinor) :
    let x := (c-a-b)/2
    let r := a*b-x^2-d
    let h := orientation u
    let e := baseline a b x u-I
    (∃ y : ℝ, c=intensity a b x y (1,1) ∧
      d=det a b x y ∧ I=intensity a b x y u) ↔
    ((h=0 ∧ e=0 ∧ 0≤r) ∨ (h≠0 ∧ (e/(2*h))^2=r)) := by
  dsimp only
  let x := (c-a-b)/2
  let r := a*b-x^2-d
  let h := orientation u
  let e := baseline a b x u-I
  have hc : ∀ y, c=intensity a b x y (1,1) := by
    intro y
    rw [sum_intensity]
    dsimp [x]
    ring
  change (∃ y, c=intensity a b x y (1,1) ∧ d=det a b x y ∧ I=intensity a b x y u) ↔
    ((h=0 ∧ e=0 ∧ 0≤r) ∨ (h≠0 ∧ (e/(2*h))^2=r))
  have hdet : ∀ y, d=det a b x y ↔ y^2=r := by
    intro y
    dsimp [det,r]
    constructor <;> intro hh <;> linarith only [hh]
  have hI : ∀ y, I=intensity a b x y u ↔ e=2*y*h := by
    intro y
    rw [intensity_formula]
    dsimp [e,h]
    constructor <;> intro hh <;> linarith only [hh]
  constructor
  · rintro ⟨y,_,hy,hi⟩
    have hy := (hdet y).1 hy
    have he := (hI y).1 hi
    by_cases hh : h=0
    · exact Or.inl ⟨hh,by simpa only [hh,mul_zero] using he,hy ▸ sq_nonneg y⟩
    · right
      refine ⟨hh,?_⟩
      have q : e/(2*h)=y := by
        apply (div_eq_iff (mul_ne_zero (by norm_num) hh)).2
        rw [he]
        ring
      rwa [q]
  · rintro (⟨hh,he,hr⟩ | ⟨hh,hr⟩)
    · refine ⟨Real.sqrt r,hc _,(hdet _).2 (Real.sq_sqrt hr),(hI _).2 ?_⟩
      rw [he,hh,mul_zero]
    · refine ⟨e/(2*h),hc _,(hdet _).2 hr,(hI _).2 ?_⟩
      field_simp [hh]


end
end D5.S3.Quantum.Recovery.ProjectiveTwist.FourthRayReflection
