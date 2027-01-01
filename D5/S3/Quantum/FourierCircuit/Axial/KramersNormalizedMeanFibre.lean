/- GID: D5/S3/Quantum/FourierCircuit/Axial/KramersNormalizedMeanFibre
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/Axial/KramersNormalizedMeanFibre
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Exact normalized smaller-mean quadratic fibre uniqueness and transported third shape equality. -/
import D5.S3.Quantum.FourierCircuit.Axial.KramersAnchorMomentTransport
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace D5.S3.Quantum.FourierCircuit.Axial.KramersNormalizedMeanFibre
open KramersAnchorShapeElimination

def meanL (C a M : ℝ) : ℝ := a*(a^2-2*C)/2+4*M
def meanHeronSum (C a M h : ℝ) : ℝ :=
    (1+6*h*a^2+h^2*a^4)/4-(1+h*a^2)*h*C+8*h^2*a*M-h^2*C^2/3
def meanF (C d a M h : ℝ) : ℝ :=
  (a^2+d)*(meanHeronSum C a M h-h*(a^2+d))-(a/2+h*meanL C a M)^2

theorem meanF_zero (C d a M : ℝ) : meanF C d a M 0=d/4 := by
  unfold meanF meanHeronSum meanL
  ring

/-- The exact upper endpoint identity of the #2118 quadratic, with the
positive difference of the two actual shared-pair shape constants. -/
theorem meanF_upper_identity (C d a M : ℝ) (hC:0<C) (hd:0<d) :
    (a^2+d)^2*meanF C d a M (1/(a^2+d)) =
      -(16*(C*a-3*M)^2+48*M^2+d*(24*C*(a-M/C)^2+4*C^2-24*M^2/C)+
        12*C*d^2+12*a^2*d^2+9*d^3)/12 := by
  have hb : 0<a^2+d := by positivity
  unfold meanF meanHeronSum meanL
  field_simp [hC.ne',hb.ne']
  ring

theorem meanF_upper_neg (C d a M : ℝ) (hC:0<C) (hd:0<d)
    (hM : M^2<C^3/54) : meanF C d a M (1/(a^2+d))<0 := by
  have hb : 0<a^2+d := by positivity
  have h1 := meanF_upper_identity C d a M hC hd
  have hcore : 0<4*C^2-24*M^2/C := by
    have he : 24*M^2/C<4*C^2 := (div_lt_iff₀ hC).2 (by nlinarith)
    linarith
  have hterm : 0 < d*(24*C*(a-M/C)^2+4*C^2-24*M^2/C) := by
    apply mul_pos hd
    have hn : 0≤24*C*(a-M/C)^2 := by positivity
    linarith
  have hh : 0 < 16*(C*a-3*M)^2+48*M^2+d*(24*C*(a-M/C)^2+4*C^2-24*M^2/C)+
      12*C*d^2+12*a^2*d^2+9*d^3 := by
    have h2 : 0≤16*(C*a-3*M)^2 := by positivity
    have h3 : 0≤48*M^2 := by positivity
    have h4 : 0≤12*C*d^2 := by positivity
    have h5 : 0≤12*a^2*d^2 := by positivity
    have h6 : 0≤9*d^3 := by positivity
    linarith
  have hn : (a^2+d)^2*meanF C d a M (1/(a^2+d))<0 := by linarith
  exact neg_of_mul_neg_right hn (sq_nonneg _)

private theorem quadratic_sign_unique (a b c u x y : ℝ)
    (hc:0<c) (hu:a*u^2+b*u+c<0)
    (hx:0<x) (hy:0<y) (hxu:x<u) (hyu:y<u)
    (h1:a*x^2+b*x+c=0) (h2:a*y^2+b*y+c=0) : x=y := by
  by_contra hne
  have he : (x-y)*(a*(x+y)+b)=0 := by linear_combination h1-h2
  have hB := (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hne)
  have hC : c=a*x*y := by linear_combination h1-x*hB
  have ha : 0<a := by
    have hxy : 0<x*y := mul_pos hx hy
    have he : 0<a*(x*y) := by rw [←mul_assoc,←hC]; exact hc
    exact pos_of_mul_pos_left he hxy.le
  have hfact : a*u^2+b*u+c=a*(u-x)*(u-y) := by linear_combination u*hB+(hC)
  rw [hfact] at hu
  exact (not_lt_of_ge (by positivity : 0≤a*(u-x)*(u-y))) hu

/-- The actual normalized-mean fibre quadratic has precisely at most one
physical positive scale. Its existence is not postulated by this lemma. -/
theorem normalized_mean_fibre_scale_unique (C d a M h₁ h₂ : ℝ)
    (hC:0<C) (hd:0<d) (hM:M^2<C^3/54)
    (hh₁:0<h₁) (hh₂:0<h₂) (hbound₁:h₁<1/(a^2+d))
    (hbound₂:h₂<1/(a^2+d))
    (hf₁:meanF C d a M h₁=0) (hf₂:meanF C d a M h₂=0) : h₁=h₂ := by
  let B := a^2+d
  let L := meanL C a M
  let A₂ := B*(a^4/4-a^2*C+8*a*M-C^2/3)-L^2
  let A₁ := B*(3*a^2/2-C-B)-a*L
  have hpoly (h : ℝ) : meanF C d a M h=A₂*h^2+A₁*h+d/4 := by
    dsimp [A₂,A₁,B,L,meanF,meanHeronSum,meanL]
    ring
  have hn := meanF_upper_neg C d a M hC hd hM
  rw [hpoly] at hn hf₁ hf₂
  exact quadratic_sign_unique A₂ A₁ (d/4) (1/(a^2+d)) h₁ h₂
    (by positivity) hn hh₁ hh₂ hbound₁ hbound₂ hf₁ hf₂

/-- Actual normalized equal smaller means and the two third-mean equations
give equal third intrinsic shapes once the physical scales agree. The
Heron and transported variance equations are explicit inputs. -/
theorem equal_third_shape_of_mean_scale
    (C a M h₁ h₂ beta k₁ k₂ v₁ v₂ : ℝ)
    (hh : h₁=h₂) (hb : beta≠0)
    (hk₁ : beta*k₁= -(a/2+h₁*meanL C a M))
    (hk₂ : beta*k₂= -(a/2+h₂*meanL C a M))
    (hv₁ : v₁=h₁*C+3/2*(k₁^2-h₁*a^2))
    (hv₂ : v₂=h₂*C+3/2*(k₂^2-h₂*a^2)) :
    v₁/h₁=v₂/h₂ := by
  subst h₂
  have h : beta*(k₁-k₂)=0 := by linear_combination hk₁-hk₂
  have hk : k₁=k₂ := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hb)
  rw [hk] at hv₁
  rw [hv₁,hv₂]

/-- The actual profile variances provide the final normalized third-shape
contradiction, using the explicit physical face equations. -/
theorem actual_smaller_mean_third_shape_eq
    (p q : Fin 3 → ℂ) (C d a M h₁ h₂ beta k₁ k₂ : ℝ)
    (hC:0<C) (hd:0<d) (hM:M^2<C^3/54)
    (hh₁:0<h₁) (hh₂:0<h₂) (hbound₁:h₁<1/(a^2+d)) (hbound₂:h₂<1/(a^2+d))
    (hf₁:meanF C d a M h₁=0) (hf₂:meanF C d a M h₂=0)
    (hb:beta≠0)
    (hk₁:beta*k₁= -(a/2+h₁*meanL C a M))
    (hk₂:beta*k₂= -(a/2+h₂*meanL C a M))
    (hv₁:profileVariance p=h₁*C+3/2*(k₁^2-h₁*a^2))
    (hv₂:profileVariance q=h₂*C+3/2*(k₂^2-h₂*a^2)) :
    profileVariance p/h₁=profileVariance q/h₂ := by
  exact equal_third_shape_of_mean_scale C a M h₁ h₂ beta k₁ k₂ _ _
    (normalized_mean_fibre_scale_unique C d a M h₁ h₂ hC hd hM hh₁ hh₂ hbound₁ hbound₂ hf₁ hf₂)
    hb hk₁ hk₂ hv₁ hv₂

end KramersNormalizedMeanFibre
