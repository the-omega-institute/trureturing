/- GID: D5/S3/Quantum/FourierCircuit/KramersPoleReflectedMean
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/KramersPoleReflectedMean
   mirror-E: none(waiver:exact-reflected-quaternionic-pole-mean)
   anchors: []
   utility: none
   digest: Literal quaternionic pole chord reflection and incompatible physical incident mean lines via an exact positive rational residual. -/
import D5.S3.Quantum.AURICOmega.QuaternionComparisonModel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The actual mixed-root slope-one chart supplies the row circle and the
two normalized incident mean lines. This file proves the pole obstruction
from those literal coordinate conditions; the conversion from full MUB
frames to these conditions is separate written geometry. -/
open scoped Quaternion InnerProductSpace
noncomputable section
set_option autoImplicit false
namespace D5.S3.Quantum.FourierCircuit.KramersPoleReflectedMean
open D5.S3.Quantum.AURICOmega.QuaternionComparisonModel (inner_eq_components)

private def fp (t : ℝ) : ℝ := t^4+t^3+t^2+t+1
private def gp (t : ℝ) : ℝ := t^4-t^3+t^2-t+1
private def qp (t : ℝ) : ℝ := (t^2-t+1)*(t^2+t+1)
private def pp (t : ℝ) : ℝ := t^8+t^6+4*t^4+t^2+1
private def lp (t : ℝ) : ℝ := t^12-t^10+6*t^8+6*t^4-t^2+1
private def np (t : ℝ) : ℝ := t^12+2*t^10+3*t^8+12*t^6+3*t^4+2*t^2+1

private theorem fp_pos (t : ℝ) : 0<fp t := by
  unfold fp
  nlinarith [sq_nonneg (t^2+t/2),sq_nonneg (t+2/3)]
private theorem gp_pos (t : ℝ) : 0<gp t := by
  have h := fp_pos (-t)
  unfold fp at h
  unfold gp
  nlinarith
private theorem qm_pos (t : ℝ) : 0<t^2-t+1 := by
  nlinarith [sq_nonneg (t-1/2)]
private theorem qq_pos (t : ℝ) : 0<t^2+t+1 := by
  nlinarith [sq_nonneg (t+1/2)]
private theorem qp_pos (t : ℝ) : 0<qp t := mul_pos (qm_pos t) (qq_pos t)
private theorem pp_pos (t : ℝ) : 0<pp t := by
  unfold pp
  positivity
private theorem lp_pos (t : ℝ) : 0<lp t := by
  have hz : 0<t^4-t^2+1 := by nlinarith [qm_pos (t^2)]
  have h1 : 0≤(t^2)^4*(t^4-t^2+1) := mul_nonneg (by positivity) hz.le
  have h2 : 0≤5*(t^2)^4 := by positivity
  have h3 : 0≤5*(t^2)^2 := by positivity
  calc
    0 < (t^2)^4*(t^4-t^2+1)+5*(t^2)^4+5*(t^2)^2+(t^4-t^2+1) := by
      linarith
    _ = lp t := by unfold lp; ring
private theorem np_pos (t : ℝ) : 0<np t := by
  unfold np
  positivity

private def betaClosed (t : ℝ) : ℝ := pp t/(2*fp t*gp t)
private def aClosed (t : ℝ) : ℝ := fp t/(2*qp t)
private def cClosed (t : ℝ) : ℝ := gp t/(2*qp t)
private def uClosed (t : ℝ) : ℝ :=
  9*(t+1)^2*(t^2+1)^2/(8*qp t*fp t)
private def vClosed (t : ℝ) : ℝ :=
  9*(t-1)^2*(t^2+1)^2/(8*qp t*gp t)
private def tClosed (t : ℝ) : ℝ :=
  3*(t^6+2*t^5+3*t^4+3*t^2+2*t+1)/(8*qp t*fp t)
private def rClosed (t : ℝ) : ℝ :=
  3*(t^6-2*t^5+3*t^4+3*t^2-2*t+1)/(8*qp t*gp t)
private def yClosed (t : ℝ) : ℝ :=
  3*(t^2+1)*pp t/(4*qp t*gp t*fp t)
private def sumClosed (t : ℝ) : ℝ :=
  3*(t^16+3*t^14+3*t^12+5*t^10+5*t^6+3*t^4+3*t^2+1)/pp t^2
private def prodClosed (t : ℝ) : ℝ :=
  -3*t*(t^2+1)*qp t*(t^8-2*t^6+4*t^4-2*t^2+1)/pp t^2

private theorem residual_positive (t : ℝ) (ht : t≠0) :
    let b := betaClosed t
    let m := 1/b-2
    let rr := 1/(2*b)-1/4
    let H := sumClosed t
    let K := prodClosed t
    let c := aClosed t-cClosed t
    let d := 4*aClosed t*cClosed t
    0<m^2*H-4*m*K^2+H*K^2-2*c*K*(m^2-m*H+K^2)-4*d*rr*K^2 := by
  dsimp only
  have hf := ne_of_gt (fp_pos t)
  have hg := ne_of_gt (gp_pos t)
  have hq := ne_of_gt (qp_pos t)
  have hp := ne_of_gt (pp_pos t)
  have he :
      (1/betaClosed t-2)^2*sumClosed t -
        4*(1/betaClosed t-2)*(prodClosed t)^2+
        sumClosed t*(prodClosed t)^2 -
        2*(aClosed t-cClosed t)*prodClosed t*
          ((1/betaClosed t-2)^2-(1/betaClosed t-2)*sumClosed t+(prodClosed t)^2) -
        4*(4*aClosed t*cClosed t)*(1/(2*betaClosed t)-1/4)*(prodClosed t)^2 =
      108*t^4*(fp t)^2*(gp t)^2*lp t*np t/(pp t)^6 := by
    unfold betaClosed sumClosed prodClosed aClosed cClosed
    field_simp [hf,hg,hq,hp]
    unfold fp gp qp pp lp np
    ring
  rw [he]
  have htp : 0<t^4 := by
    rw [show t^4=(t^2)^2 by ring]
    exact sq_pos_of_ne_zero (pow_ne_zero 2 ht)
  exact div_pos
    (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) htp)
      (pow_pos (fp_pos t) 2)) (pow_pos (gp_pos t) 2)) (lp_pos t)) (np_pos t))
    (pow_pos (pp_pos t) 6)

private theorem pole_lines_impossible
    (t a c b h k f g w : ℝ) (ht : t≠0)
    (ha : a^2=aClosed t) (hc : c^2=cClosed t)
    (hab : a^2+c^2=1) (hb : b=betaClosed t)
    (hH : h^2+k^2=sumClosed t) (hK : h*k=prodClosed t)
    (hleft : 2*h*f+h^2=1/b-2) (hright : 2*k*g+k^2=1/b-2)
    (hrot : g=(a^2-c^2)*f+2*a*c*w)
    (hnorm : w^2+f^2=1/(2*b)-1/4) : False := by
  let M := 1/b-2
  let rr := 1/(2*b)-1/4
  have hl : 2*h*f=M-h^2 := by dsimp [M]; linarith
  have hr : 2*k*g=M-k^2 := by dsimp [M]; linarith
  have he : g^2+f^2-2*(a^2-c^2)*g*f=4*a^2*c^2*rr := by
    rw [hrot]
    change _=4*a^2*c^2*(1/(2*b)-1/4)
    rw [← hnorm]
    linear_combination -(a^2+c^2+1)*f^2*hab
  have hf : 4*(h*k)^2*f^2=k^2*(M-h^2)^2 := by
    rw [← hl]
    ring
  have hg : 4*(h*k)^2*g^2=h^2*(M-k^2)^2 := by
    rw [← hr]
    ring
  have hfg : 4*(h*k)^2*f*g=(h*k)*(M-h^2)*(M-k^2) := by
    rw [← hl,← hr]
    ring
  have hz : M^2*(h^2+k^2)-4*M*(h*k)^2+(h^2+k^2)*(h*k)^2-
      2*(a^2-c^2)*(h*k)*(M^2-M*(h^2+k^2)+(h*k)^2)-
      4*(4*a^2*c^2)*rr*(h*k)^2=0 := by
    linear_combination 4*(h*k)^2*he-hf-hg+2*(a^2-c^2)*hfg
  rw [hH,hK,ha,hc] at hz
  dsimp [M,rr] at hz
  rw [hb] at hz
  have hp := residual_positive t ht
  dsimp only at hp
  exact (ne_of_gt hp) hz

/-- Literal pole row in physical quaternion coordinates. Its complex
components are (a+pr*u)+i*pi*u and qr*v+i*(c+qi*v). -/
def poleRow (a c pr pi qr qi u v : ℝ) : ℍ[ℝ] :=
  ⟨a+pr*u,pi*u,qr*v,c+qi*v⟩

/-- The two literal W chords and the two actual incident normalized
mean lines in the mixed-root slope-one pole gauge. The circle equality
and independent physical normal lines are supplied by the written
gauge reduction; the row norm, component variance/energy and pole
mean projection constraints are used directly below. -/
structure PoleChart where
  a : ℝ
  c : ℝ
  pr : ℝ
  pi : ℝ
  qr : ℝ
  qi : ℝ
  u₁ : ℝ
  u₂ : ℝ
  v₁ : ℝ
  v₂ : ℝ
  beta : ℝ
  f : ℝ
  g : ℝ
  w : ℝ
  pole_unit : a^2+c^2=1
  phase_p : pr^2+pi^2=1
  phase_q : qr^2+qi^2=1
  row_one : ⟪poleRow a c pr pi qr qi u₁ v₁,
      poleRow a c pr pi qr qi u₁ v₁⟫_ℝ=1
  row_two : ⟪poleRow a c pr pi qr qi u₂ v₂,
      poleRow a c pr pi qr qi u₂ v₂⟫_ℝ=1
  chord_independent : u₁*v₂-u₂*v₁≠0
  normal_independent : pi^2≠qr^2
  circle_one : beta*(u₁^2+v₁^2)=2*(pi^2*u₁^2+qr^2*v₁^2)
  circle_two : beta*(u₂^2+v₂^2)=2*(pi^2*u₂^2+qr^2*v₂^2)
  variance_u : 2*(u₁^2+u₂^2-u₁*u₂)=3
  variance_v : 2*(v₁^2+v₂^2-v₁*v₂)=3
  energy_a : a^2+(a+pr*u₁)^2+(pi*u₁)^2+(a+pr*u₂)^2+(pi*u₂)^2=3/2
  energy_b : c^2+(c+qi*v₁)^2+(qr*v₁)^2+(c+qi*v₂)^2+(qr*v₂)^2=3/2
  mean_left :
    2*((-(pr*u₂)*(pi*u₂)+(qi*v₂)*(qr*v₂))/((pi*u₂)^2+(qr*v₂)^2))*f+
      ((-(pr*u₂)*(pi*u₂)+(qi*v₂)*(qr*v₂))/((pi*u₂)^2+(qr*v₂)^2))^2=1/beta-2
  mean_right :
    2*(((pr*u₂)*(pi*u₂)+(qi*v₂)*(qr*v₂))/((pi*u₂)^2+(qr*v₂)^2))*g+
      (((pr*u₂)*(pi*u₂)+(qi*v₂)*(qr*v₂))/((pi*u₂)^2+(qr*v₂)^2))^2=1/beta-2
  rotated_mean : g=(a^2-c^2)*f+2*a*c*w
  pole_norm : w^2+f^2=1/(2*beta)-1/4

/-- The two actual nonpole chord ratios are opposite when their pole
circle equations have the same intercept, and the two component-plane
normal weights and chord rows are independent. The reflected parameter
is a genuine varying ratio on this partial chart. -/
theorem pole_chord_reflected_parameter
    (u₁ u₂ v₁ v₂ pi qr beta : ℝ)
    (hdet : u₁*v₂-u₂*v₁≠0) (hn : pi^2≠qr^2)
    (h1 : beta*(u₁^2+v₁^2)=2*(pi^2*u₁^2+qr^2*v₁^2))
    (h2 : beta*(u₂^2+v₂^2)=2*(pi^2*u₂^2+qr^2*v₂^2)) :
    u₂≠0 ∧ v₂≠0 ∧ u₁/u₂≠0 ∧ v₁/v₂= -(u₁/u₂) := by
  have hprod : (pi^2-qr^2)*(u₁^2*v₂^2-u₂^2*v₁^2)=0 := by
    linear_combination -(u₂^2+v₂^2)/2*h1+(u₁^2+v₁^2)/2*h2
  have hsq := (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hn)
  have hprod' : (u₁*v₂-u₂*v₁)*(u₁*v₂+u₂*v₁)=0 := by
    linear_combination hsq
  have href := (mul_eq_zero.mp hprod').resolve_left hdet
  have hu2 : u₂≠0 := by
    intro hz
    apply hdet
    rw [hz,zero_mul,sub_zero]
    rw [hz,zero_mul,add_zero] at href
    exact href
  have hv2 : v₂≠0 := by
    intro hz
    apply hdet
    rw [hz,mul_zero,zero_sub]
    rw [hz,mul_zero,zero_add] at href
    rw [href,neg_zero]
  have hu1 : u₁≠0 := by
    intro hz
    apply hdet
    rw [hz,zero_mul,zero_sub]
    rw [hz,zero_mul,zero_add] at href
    rw [href,neg_zero]
  refine ⟨hu2,hv2,div_ne_zero hu1 hu2,?_⟩
  field_simp [hu2,hv2]
  linear_combination href

/-- The physical reflected-chord pole chart is inconsistent. The
proof uses actual quaternionic unit-row components, literal Fourier
component variances and energies, and both normalized incident mean
lines. The residual is a positive product of exact real polynomials. -/
theorem no_reflected_pole_chart (D : PoleChart) : False := by
  obtain ⟨hu2,hv2,ht0,hrat⟩ := pole_chord_reflected_parameter
    D.u₁ D.u₂ D.v₁ D.v₂ D.pi D.qr D.beta
    D.chord_independent D.normal_independent D.circle_one D.circle_two
  let t := D.u₁/D.u₂
  have ht : t≠0 := ht0
  have hu : D.u₁=t*D.u₂ := by
    dsimp [t]
    field_simp [hu2]
  have hv : D.v₁= -t*D.v₂ := (div_eq_iff hv2).1 hrat
  have hqm := ne_of_gt (qm_pos t)
  have hqq := ne_of_gt (qq_pos t)
  have hF := ne_of_gt (fp_pos t)
  have hG := ne_of_gt (gp_pos t)
  have hqm' : 1-t+t^2≠0 := by nlinarith [qm_pos t]
  have hqq' : 1+t+t^2≠0 := by nlinarith [qq_pos t]
  have hQ := ne_of_gt (qp_pos t)
  have hP := ne_of_gt (pp_pos t)
  have hu2sq : D.u₂^2=3/(2*(t^2-t+1)) := by
    have h := D.variance_u
    rw [hu] at h
    apply (eq_div_iff (mul_ne_zero (by norm_num) hqm)).2
    linear_combination h
  have hv2sq : D.v₂^2=3/(2*(t^2+t+1)) := by
    have h := D.variance_v
    rw [hv] at h
    apply (eq_div_iff (mul_ne_zero (by norm_num) hqq)).2
    linear_combination h
  have hcs : D.u₂^2+D.v₂^2=3*(t^2+1)/qp t := by
    rw [hu2sq,hv2sq]
    field_simp [hqm,hqq,hQ,hqm',hqq']
    simp only [qp]
    ring_nf
    field_simp [hqm',hqq'] <;> ring
  have row1 := D.row_one
  have row2 := D.row_two
  rw [inner_eq_components] at row1 row2
  simp only [poleRow] at row1 row2
  have hurow1 : D.u₁^2+D.v₁^2+2*D.a*D.pr*D.u₁+2*D.c*D.qi*D.v₁=0 := by
    linear_combination row1-D.pole_unit-D.u₁^2*D.phase_p-D.v₁^2*D.phase_q
  have hurow2 : D.u₂^2+D.v₂^2+2*D.a*D.pr*D.u₂+2*D.c*D.qi*D.v₂=0 := by
    linear_combination row2-D.pole_unit-D.u₂^2*D.phase_p-D.v₂^2*D.phase_q
  rw [hu,hv] at hurow1
  have hrow1 : t*(t*(D.u₂^2+D.v₂^2)+2*D.a*D.pr*D.u₂-2*D.c*D.qi*D.v₂)=0 := by
    linear_combination hurow1
  have hr1 := (mul_eq_zero.mp hrow1).resolve_left ht
  have hAU : D.a*(D.pr*D.u₂)=-(t+1)*(D.u₂^2+D.v₂^2)/4 := by
    linear_combination hr1/4+hurow2/4
  have hCV : D.c*(D.qi*D.v₂)=(t-1)*(D.u₂^2+D.v₂^2)/4 := by
    linear_combination hurow2/4-hr1/4
  have haenergy := D.energy_a
  have hcenergy := D.energy_b
  rw [hu] at haenergy
  rw [hv] at hcenergy
  have hae : 3*D.a^2+2*(t+1)*D.a*(D.pr*D.u₂)+(t^2+1)*D.u₂^2=3/2 := by
    linear_combination haenergy-(t^2+1)*D.u₂^2*D.phase_p
  have hce : 3*D.c^2+2*(1-t)*D.c*(D.qi*D.v₂)+(t^2+1)*D.v₂^2=3/2 := by
    linear_combination hcenergy-(t^2+1)*D.v₂^2*D.phase_q
  have ha0 : D.a^2=
      (3/2+(t+1)^2*(D.u₂^2+D.v₂^2)/2-(t^2+1)*D.u₂^2)/3 := by
    linear_combination hae/3-2*(t+1)/3*hAU
  have hc0 : D.c^2=
      (3/2+(t-1)^2*(D.u₂^2+D.v₂^2)/2-(t^2+1)*D.v₂^2)/3 := by
    linear_combination hce/3-2*(1-t)/3*hCV
  have ha : D.a^2=aClosed t := by
    rw [ha0,hcs,hu2sq]
    unfold aClosed
    field_simp [hqm,hqq,hQ,hqm',hqq']
    simp only [qp,fp]
    ring_nf
    field_simp [hqm'] <;> ring
  have hc : D.c^2=cClosed t := by
    rw [hc0,hcs,hv2sq]
    unfold cClosed
    field_simp [hqm,hqq,hQ,hqm',hqq']
    simp only [qp,gp]
    ring_nf
    field_simp [hqq'] <;> ring
  have hapos : 0<aClosed t := div_pos (fp_pos t) (mul_pos (by norm_num) (qp_pos t))
  have hcpos : 0<cClosed t := div_pos (gp_pos t) (mul_pos (by norm_num) (qp_pos t))
  have han : D.a≠0 := by
    intro hz
    have hz' : aClosed t=0 := by simpa [hz] using ha.symm
    exact (ne_of_gt hapos) hz'
  have hcn : D.c≠0 := by
    intro hz
    have hz' : cClosed t=0 := by simpa [hz] using hc.symm
    exact (ne_of_gt hcpos) hz'
  have hU : (D.pr*D.u₂)^2=uClosed t := by
    calc
      _ = (D.a*(D.pr*D.u₂))^2/D.a^2 := by field_simp [han] <;> ring
      _ = _ := by
        rw [hAU,hcs,ha]
        unfold aClosed uClosed
        field_simp [hQ,hF]
        ring
  have hV : (D.qi*D.v₂)^2=vClosed t := by
    calc
      _ = (D.c*(D.qi*D.v₂))^2/D.c^2 := by field_simp [hcn] <;> ring
      _ = _ := by
        rw [hCV,hcs,hc]
        unfold cClosed vClosed
        field_simp [hQ,hG]
        ring
  have hT0 : (D.pi*D.u₂)^2=D.u₂^2-(D.pr*D.u₂)^2 := by
    linear_combination D.u₂^2*D.phase_p
  have hR0 : (D.qr*D.v₂)^2=D.v₂^2-(D.qi*D.v₂)^2 := by
    linear_combination D.v₂^2*D.phase_q
  have hT : (D.pi*D.u₂)^2=tClosed t := by
    rw [hT0,hu2sq,hU]
    unfold uClosed tClosed
    field_simp [hqm,hQ,hF,hqm']
    simp only [qp, fp]
    ring_nf
    field_simp [hqm'] <;> ring
  have hR : (D.qr*D.v₂)^2=rClosed t := by
    rw [hR0,hv2sq,hV]
    unfold vClosed rClosed
    field_simp [hqq,hQ,hG,hqq']
    simp only [qp, gp]
    ring_nf
    field_simp [hqq'] <;> ring
  have hY : (D.pi*D.u₂)^2+(D.qr*D.v₂)^2=yClosed t := by
    rw [hT,hR]
    unfold tClosed rClosed yClosed
    field_simp [hQ,hF,hG]
    simp only [qp, fp, gp, pp]
    ring
  have ht1 : 0<t^2+1 := by positivity
  have hcp : 0<3*(t^2+1)/qp t :=
    div_pos (mul_pos (by norm_num) ht1) (qp_pos t)
  have hb : D.beta=betaClosed t := by
    have h := D.circle_two
    have hy : D.pi^2*D.u₂^2+D.qr^2*D.v₂^2=yClosed t := by
      linear_combination hY
    rw [hcs,hy] at h
    calc
      D.beta=2*yClosed t/(3*(t^2+1)/qp t) :=
        (eq_div_iff (ne_of_gt hcp)).2 h
      _=betaClosed t := by
        unfold yClosed betaClosed
        field_simp [hQ,hF,hG,ne_of_gt ht1]
        ring
  let Y := (D.pi*D.u₂)^2+(D.qr*D.v₂)^2
  let h := (-(D.pr*D.u₂)*(D.pi*D.u₂)+(D.qi*D.v₂)*(D.qr*D.v₂))/Y
  let k := ((D.pr*D.u₂)*(D.pi*D.u₂)+(D.qi*D.v₂)*(D.qr*D.v₂))/Y
  have hypos : 0<yClosed t := by
    unfold yClosed
    exact div_pos (mul_pos (mul_pos (by norm_num) ht1) (pp_pos t))
      (mul_pos (mul_pos (mul_pos (by norm_num) (qp_pos t)) (gp_pos t)) (fp_pos t))
  have hy0 : yClosed t≠0 := ne_of_gt hypos
  have hYeq : Y=yClosed t := hY
  have hyY : Y≠0 := by rw [hYeq]; exact hy0
  have hh : h^2+k^2=sumClosed t := by
    have he : h^2+k^2=
        2*((D.pr*D.u₂)^2*(D.pi*D.u₂)^2+(D.qi*D.v₂)^2*(D.qr*D.v₂)^2)/Y^2 := by
      dsimp only [h,k]
      field_simp [hyY] <;> ring
    rw [he,hYeq,hU,hT,hV,hR]
    unfold uClosed tClosed vClosed rClosed yClosed sumClosed
    field_simp [hQ,hF,hG,hP,ne_of_gt ht1]
    simp only [fp, gp, qp, pp]
    ring
  have hk : h*k=prodClosed t := by
    have he : h*k=
        ((D.qi*D.v₂)^2*(D.qr*D.v₂)^2-(D.pr*D.u₂)^2*(D.pi*D.u₂)^2)/Y^2 := by
      dsimp only [h,k]
      field_simp [hyY] <;> ring
    rw [he,hYeq,hU,hT,hV,hR]
    unfold uClosed tClosed vClosed rClosed yClosed prodClosed
    field_simp [hQ,hF,hG,hP,ne_of_gt ht1]
    simp only [fp, gp, qp, pp]
    ring
  exact pole_lines_impossible t D.a D.c D.beta h k D.f D.g D.w
    ht ha hc D.pole_unit hb hh hk D.mean_left D.mean_right D.rotated_mean D.pole_norm

#print axioms pole_chord_reflected_parameter
#print axioms no_reflected_pole_chart

end D5.S3.Quantum.FourierCircuit.KramersPoleReflectedMean
