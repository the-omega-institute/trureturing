/- GID: D5/S3/Geometry/AngularReadouts/NativeReferenceResolution
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/NativeReferenceResolution
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact attainable line separations at bounded error in two native reference probabilities. -/
import D5.S3.Geometry.AngularReadouts.SingleAxisPhaseInversion
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace D5.S3.Geometry.AngularReadouts.NativeReferenceResolution

open D5.S3.Geometry.AngularReadouts.SingleAxisPhaseInversion (Rotation)

/-- Two native row probabilities for a unit transverse reference. -/
def observed (p : Rotation) : ℝ × ℝ := (p.c ^ 2, (p.c + p.s) ^ 2 / 4)

/-- Absolute sine of the angle between the underlying unoriented lines. -/
def separation (p q : Rotation) : ℝ := |p.c * q.s - p.s * q.c|

def Attainable (s e : ℝ) : Prop :=
  ∃ p q : Rotation, separation p q = s ∧
    |(observed p).1 - (observed q).1| ≤ e ∧ |(observed p).2 - (observed q).2| ≤ e

private theorem separation_identity (p q : Rotation) :
    separation p q ^ 2 =
    ((observed p).1 - (observed q).1) ^ 2 + 4 * ((observed p).2 - (observed q).2) ^ 2 := by
  have diagonal : (observed p).2 - (observed q).2 = (p.c*p.s - q.c*q.s)/2 := by
    unfold observed
    dsimp
    linear_combination (p.unit-q.unit)/4
  rw [diagonal]
  unfold separation observed
  simp only [sq_abs]
  linear_combination -(p.c ^ 2 - q.c ^ 2) * (p.unit - q.unit)

private theorem separation_le_one (p q : Rotation) : separation p q ≤ 1 := by
  have identity : (p.c * q.s - p.s * q.c)^2 + (p.c * q.c + p.s * q.s)^2 = 1 := by
    calc
      _ = (p.c^2+p.s^2)*(q.c^2+q.s^2) := by ring
      _ = 1 := by rw [p.unit,q.unit,mul_one]
  unfold separation
  apply abs_le.mpr
  constructor <;> nlinarith [sq_nonneg (p.c*q.c+p.s*q.s),
    sq_nonneg (p.c*q.s-p.s*q.c+1), sq_nonneg (p.c*q.s-p.s*q.c-1)]

private theorem lift_circle {x y : ℝ} (h : x^2+y^2=1) :
    ∃ p : Rotation, (observed p).1 = (1+x)/2 ∧ (observed p).2 = (1+y)/4 := by
  have hx : -1 ≤ x := by nlinarith [sq_nonneg y, sq_nonneg (x+1)]
  by_cases endpoint : x = -1
  · have hy : y = 0 := by rw [endpoint] at h; nlinarith [sq_nonneg y]
    exact ⟨⟨0,1,by norm_num⟩, by simp [observed,endpoint], by norm_num [observed,hy]⟩
  · let c := Real.sqrt ((1+x)/2)
    have hc : 0 < c := Real.sqrt_pos.2 (by linarith [lt_of_le_of_ne hx (Ne.symm endpoint)])
    have hc2 : c^2 = (1+x)/2 := Real.sq_sqrt (by linarith)
    let d := y/(2*c)
    have prod : 2*c*d = y := by dsimp [d]; field_simp
    have d2 : d^2 = (1-x)/2 := by
      dsimp [d]
      field_simp
      nlinarith [show y^2 = (1-x)*(1+x) by nlinarith, hc2,
        show c^2*x = (1+x)/2*x by rw [hc2]]
    have unit : c^2+d^2=1 := by linarith
    exact ⟨⟨c,d,unit⟩,hc2,by dsimp [observed]; nlinarith⟩

/-- Squared sine limit imposed by the two coordinate errors. -/
def squaredLimit (e : ℝ) : ℝ := 5*e^2

def ResolutionLaw (e limit : ℝ) : Prop :=
  ∀ s : ℝ, Attainable s e ↔ 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ e ∧ s^2 ≤ limit

/-- Every separation from zero through one is attainable exactly when its square is at
most five times the squared coordinatewise discrepancy budget. -/
theorem reference_resolution (e : ℝ) : ResolutionLaw e (squaredLimit e) := by
  intro s
  unfold squaredLimit
  constructor
  · rintro ⟨p,q,hsep,hu,hv⟩
    have he := (abs_nonneg _).trans hu
    have bound {v : ℝ} (hv : |v| ≤ e) : v^2 ≤ e^2 := by
      have b := mul_self_le_mul_self (abs_nonneg v) hv
      simpa only [← sq, sq_abs] using b
    refine ⟨hsep ▸ abs_nonneg _, hsep ▸ separation_le_one p q, he, ?_⟩
    nlinarith [separation_identity p q, bound hu, bound hv, congrArg (fun z : ℝ => z^2) hsep]
  · rintro ⟨hs,hs1,he,hse⟩
    let k := Real.sqrt (1/5 : ℝ)
    have hk : 0 ≤ k := Real.sqrt_nonneg _
    have hk2 : k^2 = 1/5 := Real.sq_sqrt (by norm_num)
    let m := Real.sqrt (1-s^2)
    have hm2 : m^2 = 1-s^2 := Real.sq_sqrt (by nlinarith [mul_nonneg hs (sub_nonneg.mpr hs1)])
    have circle (a b : ℝ) (h : a^2+b^2=1) :
        (k*(-2*a+b))^2 + (k*(a+2*b))^2 = 1 := by
      calc
        _ = 5*k^2*(a^2+b^2) := by ring
        _ = 1 := by rw [hk2,h]; norm_num
    obtain ⟨p,hp,hp'⟩ := lift_circle (circle m s (by linarith))
    obtain ⟨q,hq,hq'⟩ := lift_circle (circle m (-s) (by nlinarith))
    have hu : (observed p).1 - (observed q).1 = k*s := by rw [hp,hq]; ring
    have hv : (observed p).2 - (observed q).2 = k*s := by rw [hp',hq']; ring
    have hks : (k*s)^2 = s^2/5 := by rw [mul_pow,hk2]; ring
    have pos := mul_nonneg hk hs
    have within : |k*s| ≤ e := by rw [abs_of_nonneg pos]; nlinarith [sq_nonneg (e-k*s)]
    refine ⟨p,q,?_,hu ▸ within,hv ▸ within⟩
    have ident := separation_identity p q
    rw [hu,hv,hks] at ident
    have sp : 0 ≤ separation p q := abs_nonneg _
    nlinarith [sq_nonneg (separation p q-s)]

end D5.S3.Geometry.AngularReadouts.NativeReferenceResolution
