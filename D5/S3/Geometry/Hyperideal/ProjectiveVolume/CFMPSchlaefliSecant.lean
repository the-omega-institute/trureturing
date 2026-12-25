/- GID: D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPSchlaefliSecant
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPSchlaefliSecant
   mirror-E: none(waiver:hyperideal-length-space-localization)
   anchors: []
   utility: none
   digest: Exact directional secant bounds from a derivative comparison. -/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPSchlaefliSecant

/-- Integrate a linear upper bound on the directional volume derivative on a
certified straight segment. Here k includes the squared norm of its angle direction. -/
theorem secant_upper (V : ℝ → ℝ) (a k : ℝ)
    (Vcont : ContinuousOn V (Set.Icc 0 1))
    (Vdiff : DifferentiableOn ℝ V (Set.Ioo 0 1))
    (upper : ∀ t ∈ Set.Ioo (0:ℝ) 1, deriv V t ≤ a - 2*k*t) :
    V 1 - V 0 - a ≤ -k := by
  let f := fun t : ℝ => V t - (a*t - k*t^2)
  have hc : Continuous (fun t : ℝ => a*t - k*t^2) := by fun_prop
  have hder (t : ℝ) : HasDerivAt (fun t : ℝ => a*t - k*t^2) (a-2*k*t) t := by
    convert ((hasDerivAt_id t).const_mul a).sub
      (((hasDerivAt_id t).pow 2).const_mul k) using 1
    · rfl
    · simp
      ring
  have hmon : AntitoneOn f (Set.Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc (0:ℝ) 1) (Vcont.sub hc.continuousOn)
    · rw [interior_Icc]
      exact Vdiff.sub (fun t _ => (hder t).differentiableAt.differentiableWithinAt)
    · rw [interior_Icc]
      intro t ht
      have ht' : DifferentiableAt ℝ V t :=
        (Vdiff t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)
      change deriv (V - fun u : ℝ => a*u-k*u^2) t ≤ 0
      rw [(ht'.hasDerivAt.sub (hder t)).deriv]
      exact sub_nonpos.mpr (upper t ht)
  have hh := hmon (by simp : (0:ℝ) ∈ Set.Icc 0 1) (by simp : (1:ℝ) ∈ Set.Icc 0 1) (by norm_num)
  dsimp [f] at hh
  linarith

theorem tangent_slice_strict (V : ℝ → ℝ) (normSq : ℝ)
    (hp : 0 < normSq)
    (Vcont : ContinuousOn V (Set.Icc 0 1))
    (Vdiff : DifferentiableOn ℝ V (Set.Ioo 0 1))
    (upper : ∀ t ∈ Set.Ioo (0:ℝ) 1, deriv V t ≤ 0 - 2*(normSq/1084)*t) :
    V 1 < V 0 := by
  have h := secant_upper V 0 (normSq/1084) Vcont Vdiff upper
  linarith

#print axioms secant_upper
#print axioms tangent_slice_strict
end D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPSchlaefliSecant
