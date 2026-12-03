/- GID: D5/S3/Geometry/UnitQuaternions/ThreePhaseLatitude
   generality: G
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/ThreePhaseLatitude
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A third-turn scan gives an exact small-circle mean and detects the exceptional trace-only latitude. -/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

noncomputable section
namespace D5.S3.Geometry.UnitQuaternions.ThreePhaseLatitude
open Real

/-- Coefficients of a real symmetric form in an orthonormal frame with the axis first. -/
structure Form where
  axial : ℝ
  tangent₁ : ℝ
  tangent₂ : ℝ
  axial₁ : ℝ
  axial₂ : ℝ
  tangent₁₂ : ℝ

def Form.trace (q : Form) : ℝ := q.axial + q.tangent₁ + q.tangent₂

def Form.eval (q : Form) (a u v : ℝ) : ℝ :=
  q.axial*a^2 + q.tangent₁*u^2 + q.tangent₂*v^2 +
    2*(q.axial₁*a*u + q.axial₂*a*v + q.tangent₁₂*u*v)

/-- The normalized latitude vector has frame coordinates (k, cos t, sin t)/sqrt(1+k²). -/
def sample (q : Form) (k t : ℝ) : ℝ :=
  q.eval k (cos t) (sin t) / (1+k^2)

structure Observation where
  form : Form
  curvature : ℝ
  phase : ℝ

/-- The sample labels are retained while the phase advances by a third turn. -/
def mean (o : Observation) : ℝ :=
  let k := o.curvature
  let t := o.phase
  (sample o.form k t + sample o.form k (t+2*π/3) + sample o.form k (t-2*π/3))/3

private theorem mean_eq (q : Form) (k t : ℝ) :
    mean ⟨q,k,t⟩ = (q.trace + (2*k^2-1)*q.axial)/(2*(1+k^2)) := by
  have angle : 2*π/3 = π-π/3 := by ring
  have hc : cos (2*π/3) = -(1/2:ℝ) := by rw [angle,cos_pi_sub,cos_pi_div_three]
  have hs : sin (2*π/3) = √3/2 := by rw [angle,sin_pi_sub,sin_pi_div_three]
  have hsqrt : √(3:ℝ)^2 = 3 := Real.sq_sqrt (by norm_num)
  have hcos : cos t ^ 2 = 1 - sin t ^ 2 := by linarith [Real.sin_sq_add_cos_sq t]
  have hden : (1+k^2) ≠ 0 := by positivity
  simp only [mean,sample,Form.eval,Form.trace,cos_add,sin_add,cos_sub,sin_sub,hc,hs]
  field_simp
  ring_nf
  rw [hsqrt,hcos]
  ring

/-- Equal trace leaves one axial contrast. Its coefficient vanishes exactly at
twice the squared curvature equal to one. Both scans may start at arbitrary phases. -/
theorem three_phase_latitude_mean (o : Observation) :
    mean o = (o.form.trace + (2*o.curvature^2-1)*o.form.axial)/(2*(1+o.curvature^2)) ∧
    ∀ (p : Form) (t : ℝ), p.trace = o.form.trace →
      (mean o = mean ⟨p,o.curvature,t⟩ ↔ 2*o.curvature^2 = 1 ∨ o.form.axial = p.axial) := by
  rcases o with ⟨q,k,a⟩
  refine ⟨mean_eq q k a, ?_⟩
  intro p t htrace
  change mean ⟨q,k,a⟩ = mean ⟨p,k,t⟩ ↔ 2*k^2 = 1 ∨ q.axial = p.axial
  rw [mean_eq,mean_eq,htrace]
  have den : 2*(1+k^2) ≠ 0 := by positivity
  rw [div_left_inj' den,add_right_inj,mul_eq_mul_left_iff]
  constructor
  · rintro (h | h)
    · exact Or.inr h
    · exact Or.inl (sub_eq_zero.mp h)
  · rintro (h | h)
    · exact Or.inr (sub_eq_zero.mpr h)
    · exact Or.inl h
end D5.S3.Geometry.UnitQuaternions.ThreePhaseLatitude
