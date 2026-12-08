/- GID: D5/S3/Geometry/Lorentz/CausalCubicContrast
   generality: G
   mirror-B: D5/B/S3/Geometry/Lorentz/CausalCubicContrast
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Cubic contrast under earlier-only additive tails. -/

module

public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace D5.S3.Geometry.Lorentz.CausalCubicContrast

/-- When the contrast of every proper pair function vanishes, the product
contrast survives arbitrary additive functions of earlier slots. Each
current-slot gain is a constant. -/
theorem cubic_contrast (Ω : Type) (contrast : (Ω → ℝ) →ₗ[ℝ] ℝ)
    (x y z : Ω → ℝ) (a b c offset : ℝ) (tail₂ : ℝ → ℝ) (tail₃ : ℝ → ℝ → ℝ)
    (hxy : ∀ f : ℝ → ℝ → ℝ, contrast (fun ω => f (x ω) (y ω)) = 0)
    (hxz : ∀ f : ℝ → ℝ → ℝ, contrast (fun ω => f (x ω) (z ω)) = 0)
    (hyz : ∀ f : ℝ → ℝ → ℝ, contrast (fun ω => f (y ω) (z ω)) = 0) :
    contrast (fun ω =>
      (a * x ω + offset) * (b * y ω + tail₂ (x ω)) * (c * z ω + tail₃ (x ω) (y ω))) =
      a * b * c * contrast (fun ω => x ω * y ω * z ω) := by
  let earlier : ℝ → ℝ → ℝ :=
    fun u v => (a * u + offset) * (b * v + tail₂ u) * tail₃ u v
  let firstThird : ℝ → ℝ → ℝ :=
    fun u w => c * (a * u + offset) * tail₂ u * w
  let secondThird : ℝ → ℝ → ℝ := fun v w => offset * b * c * v * w
  have expansion :
      (fun ω =>
        (a * x ω + offset) * (b * y ω + tail₂ (x ω)) * (c * z ω + tail₃ (x ω) (y ω))) =
        (a * b * c) • (fun ω => x ω * y ω * z ω) +
        (fun ω => earlier (x ω) (y ω)) +
        (fun ω => firstThird (x ω) (z ω)) +
        (fun ω => secondThird (y ω) (z ω)) := by
    funext ω
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, earlier, firstThird, secondThird]
    ring
  simp only [expansion, map_add, map_smul, hxy earlier, hxz firstThird,
    hyz secondThird, add_zero, smul_eq_mul]

end D5.S3.Geometry.Lorentz.CausalCubicContrast
