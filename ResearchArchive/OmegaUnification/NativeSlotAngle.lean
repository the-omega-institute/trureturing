import NativeSlotProjection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
namespace NativeSlotAngle
open Real Filter NativeSlotTangent
open scoped Topology
noncomputable section

theorem angle (A B : ℝ → ℝ) (a : ℝ) (p : A 0 = 0) (q : B 0 = 1)
    (h : HasDerivAt A a 0) (b : ContinuousAt B 0) :
    HasDerivAt (fun t => arctan (A t / B t)) a 0 := by
  have j : HasDerivAt (fun t => A t / B t) a 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero] at h ⊢
    have t := h.div (b.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))) (by rw [q]; norm_num)
    rw [q,div_one] at t
    apply t.congr'
    filter_upwards with x
    simp only [Pi.div_apply,p,zero_add,sub_zero,zero_div,smul_eq_mul]
    ring
  simpa [p] using j.arctan

variable (F G : V → ℝ) (x : ℝ)
    (e : ∀ t, F (graph t) = sin (6*t) ∧ G (graph t) = cos (6*t))
    (g : ∀ u v, (F u-F v)^2+(G u-G v)^2 ≤ 4/21*∑ i, (u i-v i)^2)
    (u : ℝ → V) (w : V) (h : u 0 = graph x)
    (d : ∀ i, HasDerivAt (fun t => u t i) (w i) 0)
include e g h d


theorem radial :
    Tendsto (fun t => F (u t)*sin (6*x)+G (u t)*cos (6*x)) (𝓝 0) (𝓝 1) := by
  have a := (tendsto_finsetSum Finset.univ (fun i _ =>
    (((d i).continuousAt.tendsto.sub_const (u 0 i)).pow 2))).const_mul (4/21)
  simp only [sub_self,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero,mul_zero] at a
  have b := a.sqrt
  rw [sqrt_zero] at b
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun t => dist_nonneg) (fun t => ?_) b
  rw [Real.dist_eq]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  refine le_trans ?_ (g (u t) (u 0))
  rw [h,(e x).1,(e x).2]
  have l := sin_sq_add_cos_sq (6*x)
  have j := sq_nonneg (F (u t)*cos (6*x)-G (u t)*sin (6*x))
  nlinarith only [l,j,congrArg (fun r : ℝ => ((F (u t))^2+(G (u t))^2)*r) l]

def phase (F G : V → ℝ) (x : ℝ) (v : V) :=
  arctan ((F v*cos (6*x)-G v*sin (6*x))/(F v*sin (6*x)+G v*cos (6*x)))

theorem localPhase :
    (∀ᶠ t in 𝓝 (0:ℝ), 0 < F (u t)*sin (6*x)+G (u t)*cos (6*x)) ∧
    HasDerivAt (fun t => phase F G x (u t)) (2/63*∑ i, w i*tangent x i) 0 := by
  have r := radial F G x e g u w h d
  have b : F (u 0)*sin (6*x)+G (u 0)*cos (6*x) = 1 := by
    rw [h,(e x).1,(e x).2,← sq,← sq,sin_sq_add_cos_sq]
  refine ⟨r.eventually (lt_mem_nhds zero_lt_one),?_⟩
  apply angle (fun t => F (u t)*cos (6*x)-G (u t)*sin (6*x))
    (fun t => F (u t)*sin (6*x)+G (u t)*cos (6*x)) _ _ b
    (NativeSlotProjection.projected F G x e g u w h d)
  · unfold ContinuousAt
    simp only [b]
    exact r
  · rw [h,(e x).1,(e x).2]
    ring

theorem orthogonal (perp : ∑ i, w i*tangent x i = 0) :
    HasDerivAt (fun t => phase F G x (u t)) 0 0 := by
  simpa only [perp,mul_zero] using (localPhase F G x e g u w h d).2

#print axioms localPhase
#print axioms orthogonal
#print axioms radial
#print axioms angle
end
end NativeSlotAngle
