/- GID: D5/S3/Quantum/FourierCircuit/KramersTripleDependencyObstruction
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/KramersTripleDependencyObstruction
   mirror-E: none(waiver:exact-quaternionic-three-dependency-transport)
   anchors: []
   utility: none
   digest: Literal transverse quaternionic transport excludes three distinct rooted dependencies in both normalizer branches. -/
import D5.S3.Quantum.AURICOmega.QuaternionComparisonModel
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact three-edge obstruction in the rooted quaternionic packet
coordinate normal form. The full physical gauge reduction is written separately. -/
open scoped ComplexConjugate Quaternion InnerProductSpace
noncomputable section
set_option autoImplicit false
namespace D5.S3.Quantum.FourierCircuit.KramersTripleDependencyObstruction
open D5.S3.Quantum.AURICOmega.QuaternionComparisonModel (inner_eq_components)
private abbrev H := ℍ[ℝ]

def mass (a : ℝ) : ℝ := 3/4-a^2

/-- Pure-imaginary normalizer branch, with actual three transverse overlap
coordinates and their literal quaternionic-MU-forced values. The contradiction
is an exact rational polynomial combination, not a trusted Gröbner result. -/
theorem no_pure_imaginary_normalizer (a b c : ℝ) (X Y Z : ℂ)
    (hX : Complex.normSq X=mass a) (hY : Complex.normSq Y=mass b)
    (hZ : Complex.normSq Z=mass c)
    (hP : conj X*Y=⟨1/4-a+b-a*b,1/2-(a-b)/2⟩)
    (hQ : conj X*Z=⟨1/4+a-c-a*c,-1/2-(a-c)/2⟩)
    (hR : conj Y*Z=⟨b*c-1/4+b-c,-1/2+(b-c)/2⟩) : False := by
  have hp := congrArg Complex.normSq hP
  have hq := congrArg Complex.normSq hQ
  have hr := congrArg Complex.normSq hR
  rw [Complex.normSq_mul,Complex.normSq_conj,hX,hY] at hp
  rw [Complex.normSq_mul,Complex.normSq_conj,hX,hZ] at hq
  rw [Complex.normSq_mul,Complex.normSq_conj,hY,hZ] at hr
  simp [mass,Complex.normSq_apply] at hp hq hr
  have hmul : (conj X*Y)*(conj Y*Z)=((mass b : ℝ):ℂ)*(conj X*Z) := by
    calc
      _ = (Y*conj Y)*(conj X*Z) := by ring
      _ = _ := by rw [Complex.mul_conj,hY]
  rw [hP,hQ,hR] at hmul
  have hreal := congrArg Complex.re hmul
  have himag := congrArg Complex.im hmul
  simp [mass,pow_two,Complex.mul_re,Complex.mul_im] at hreal himag
  have f1 : 8*a^2*b+8*a^2-8*a*b^2-12*a*b-4*a+8*b^2+4*b-1=0 := by
    linear_combination -4*hp
  have f2 : -8*a^2*c+8*a^2+8*a*c^2-12*a*c+4*a+8*c^2-4*c-1=0 := by
    linear_combination -4*hq
  have f3 : 8*b^2*c+8*b^2-8*b*c^2-12*b*c-4*b+8*c^2+4*c-1=0 := by
    linear_combination -4*hr
  have f4 : -8*a*b^2*c-2*a*b+6*a*c-3*a+4*b^2-2*b*c+3*c=0 := by
    linear_combination 4*hreal
  have f5 : -8*a*b^2-4*a*b+8*a*c+8*a+8*b^2*c+4*b^2-4*b*c-8*c+1=0 := by
    linear_combination 8*himag
  have hc : (112404:ℝ)=0 := by
    linear_combination
      (78072*a*b*c+13728*a*b-9304*a*c^2-25760*a*c-12366*a-
        9408*b^2*c-9408*b^2-97872*b*c^2-18696*b*c-46296*b+
        9304*c^3+27612*c^2+57712*c-29469)*f1 -
      (19848*a*b^2+15424*a*b*c-27708*a*b+3184*a*c-52146*a-
        23136*b^3-18256*b^2*c-20432*b^2+6120*b*c^2-14672*b*c+
        33908*b-6120*c^2+25950*c+50359)*f2 +
      2*(3060*a^3-13126*a^2+53640*a*b^2-50604*a*b*c+50560*a*b-
        3060*a*c^2-48778*a*c-16522*a-53640*b^2+43496*b*c-
        6140*b-3060*c^2+29885*c-4379)*f3 +
      4*(26010*a^2-27654*a*b-31668*a*c-29527*a+29172*b^2-
        21870*b*c+8676*b+26010*c^2+17959*c+8354)*f4 +
      2*(58344*b^2-59768*b*c-4820*b+32776*c^2+7712*c+11909)*f5
  norm_num at hc

/-- Actual complex-circle phase in rational half-angle coordinates. -/
def circlePhase (t : ℝ) : ℂ :=
  ⟨(1-t^2)/(1+t^2),2*t/(1+t^2)⟩

private def realPhase (t : ℝ) : ℝ := (1-t^2)/(1+t^2)
private def imagPhase (t : ℝ) : ℝ := 2*t/(1+t^2)
private def pairDot (t a b : ℝ) : ℝ := 1/4-realPhase t-imagPhase t*(a-b)

/-- The exact transverse inner product forced by the two literal
quaternionic cross-entry norm tests. -/
def edgeProfile (t a b : ℝ) : ℂ :=
  ⟨pairDot t a b-a*b,
    (1/2+realPhase t*(1/4+pairDot t a b))/imagPhase t-(a-b)/2⟩

private def scalarPart (a : ℝ) : ℂ := ⟨-1/2,a⟩

/-- Physical dot of the unnormalized transported transverse axes, with
complex overlap components alpha and L X + M Y. This is the actual
component expansion of q(Vj)q*, for V=X(1+2ia). -/
def edgeEnergy (a b : ℝ) (p alpha L M : ℂ) : ℝ :=
  (p*(⟨1,-2*a⟩:ℂ)*(⟨1,2*b⟩:ℂ)*alpha^2+
    (⟨1,-2*a⟩:ℂ)*(⟨1,-2*b⟩:ℂ)*
      (L^2*(mass a:ℂ)*conj p+M^2*(mass b:ℂ)*p+
        2*L*M*(mass a:ℂ)*(mass b:ℂ))).re

/-- The actual two mixed-slot overlap energies in the complex-circle
normal form, together with their transverse inner-product value. -/
def edgeTests (t a b : ℝ) (p : ℂ) : Prop :=
  p=edgeProfile t a b ∧
  edgeEnergy a b p (conj (scalarPart a)+1+circlePhase t*scalarPart b)
    (-1) (circlePhase t)=0 ∧
  edgeEnergy a b p (scalarPart b+1+conj (scalarPart a)*circlePhase t)
    (-conj (circlePhase t)) 1=0

private def qOf (alpha beta : ℂ) : H := ⟨alpha.re,alpha.im,beta.re,beta.im⟩
def transverseAxis (a : ℝ) (X : ℂ) : H := qOf 0 (X*⟨1,2*a⟩)

private def packet02 (t a b : ℝ) (X Y : ℂ) : H :=
  star (qOf (scalarPart a) X)+1+qOf (circlePhase t) 0*qOf (scalarPart b) Y
private def packet20 (t a b : ℝ) (X Y : ℂ) : H :=
  qOf (scalarPart b) Y+1+star (qOf (scalarPart a) X)*qOf (circlePhase t) 0

private theorem form02 (t a b : ℝ) (X Y : ℂ) :
    packet02 t a b X Y=
      qOf (conj (scalarPart a)+1+circlePhase t*scalarPart b) (-X+circlePhase t*Y) := by
  ext <;> simp [packet02,qOf,Quaternion.re_mul,Quaternion.imI_mul,
    Quaternion.imJ_mul,Quaternion.imK_mul,Complex.mul_re,Complex.mul_im] <;> ring

private theorem form20 (t a b : ℝ) (X Y : ℂ) :
    packet20 t a b X Y=
      qOf (scalarPart b+1+conj (scalarPart a)*circlePhase t) (-conj (circlePhase t)*X+Y) := by
  ext <;> simp [packet20,qOf,Quaternion.re_mul,Quaternion.imI_mul,
    Quaternion.imJ_mul,Quaternion.imK_mul,Complex.mul_re,Complex.mul_im] <;> ring

private theorem actual_energy (a b : ℝ) (X Y alpha L M : ℂ)
    (hX : Complex.normSq X=mass a) (hY : Complex.normSq Y=mass b) :
    ⟪transverseAxis a X,
      qOf alpha (L*X+M*Y)*transverseAxis b Y*star (qOf alpha (L*X+M*Y))⟫_ℝ =
      edgeEnergy a b (conj X*Y) alpha L M := by
  rw [inner_eq_components]
  unfold transverseAxis edgeEnergy
  rw [←hX,←hY]
  norm_num [qOf,Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,
    Quaternion.imK_mul,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
    Complex.conj_re,Complex.conj_im,Complex.normSq_apply,pow_two] <;> ring

/-- Literal quaternion sums and their actual physical transported-axis
orthogonality, rather than scalar polynomial constraints as hypotheses. -/
def actualEdgeTests (t a b : ℝ) (X Y : ℂ) : Prop :=
  conj X*Y=edgeProfile t a b ∧
  ⟪transverseAxis a X,packet02 t a b X Y*transverseAxis b Y*star (packet02 t a b X Y)⟫_ℝ=0 ∧
  ⟪transverseAxis a X,packet20 t a b X Y*transverseAxis b Y*star (packet20 t a b X Y)⟫_ℝ=0

private theorem actual_to_component (t a b : ℝ) (X Y : ℂ)
    (hX : Complex.normSq X=mass a) (hY : Complex.normSq Y=mass b)
    (he : actualEdgeTests t a b X Y) : edgeTests t a b (conj X*Y) := by
  obtain ⟨hp,h02,h20⟩ := he
  rw [form02,show -X+circlePhase t*Y=(-1:ℂ)*X+circlePhase t*Y by ring,
    actual_energy a b X Y _ _ _ hX hY] at h02
  rw [form20,show -conj (circlePhase t)*X+Y=-conj (circlePhase t)*X+1*Y by ring,
    actual_energy a b X Y _ _ _ hX hY] at h20
  exact ⟨hp,h02,h20⟩

private def P (u v t : ℝ) : ℝ :=
  (-t^2+4*t*v+3)*u+t^4-2*t^3*v+5*t^2*v^2-3*t^2-4*t*v^3-6*t*v+9*v^2
private def R (u v t : ℝ) : ℝ :=
  (t^4-2*t^3*v-6*t^2-2*t*v-3)*u-t^4*v^2+t^4+2*t^3*v^3+
    2*t^3*v-6*t^2*v^2+6*t^2+2*t*v^3-6*t*v-9*v^2+9
private def F (v t : ℝ) : ℝ :=
  t^4-4*t^3*v+8*t^2*v^2-6*t^2-8*t*v^3+9

private theorem phase_den_nonzero (t : ℝ) : 1+t^2≠0 := by positivity

private theorem norm_profile_identity (t a b : ℝ) (ht : t≠0) :
    Complex.normSq (edgeProfile t a b)-mass a*mass b =
      P ((a+b)^2) (a-b) t/(4*(1+t^2)) := by
  have hden := phase_den_nonzero t
  simp [edgeProfile,pairDot,realPhase,imagPhase,mass,P,Complex.normSq_apply]
  field_simp [ht,hden] <;> ring

private theorem energy_difference_identity (t a b : ℝ) (ht : t≠0) :
    edgeEnergy a b (edgeProfile t a b)
      (conj (scalarPart a)+1+circlePhase t*scalarPart b) (-1) (circlePhase t) -
    edgeEnergy a b (edgeProfile t a b)
      (scalarPart b+1+conj (scalarPart a)*circlePhase t)
      (-conj (circlePhase t)) 1 =
      -2*t*(a+b)*R ((a+b)^2) (a-b) t/(1+t^2)^2 := by
  have hden := phase_den_nonzero t
  norm_num [edgeEnergy,edgeProfile,pairDot,realPhase,imagPhase,circlePhase,
    scalarPart,mass,R,pow_two,Complex.mul_re,Complex.mul_im,Complex.add_re,
    Complex.add_im,Complex.conj_re,Complex.conj_im,Complex.sub_re,Complex.sub_im]
  field_simp [ht,hden] <;> ring

private theorem pair_constraints (t a b : ℝ) (ht : t≠0) (p : ℂ)
    (he : edgeTests t a b p) (hn : Complex.normSq p=mass a*mass b) :
    P ((a+b)^2) (a-b) t=0 ∧ (a+b)*R ((a+b)^2) (a-b) t=0 := by
  obtain ⟨hp,h1,h2⟩ := he
  rw [hp] at hn h1 h2
  have hnp := norm_profile_identity t a b ht
  rw [hn,sub_self] at hnp
  have hE := energy_difference_identity t a b ht
  rw [h1,h2,sub_self] at hE
  have hp0 : P ((a+b)^2) (a-b) t=0 := (div_eq_zero_iff.mp hnp.symm).resolve_right
    (by positivity)
  have hR0 : -2*t*((a+b)*R ((a+b)^2) (a-b) t)=0 := by
    have h := (div_eq_zero_iff.mp hE.symm).resolve_right (pow_ne_zero _ (phase_den_nonzero t))
    linear_combination h
  exact ⟨hp0,(mul_eq_zero.mp hR0).resolve_left (mul_ne_zero (by norm_num) ht)⟩

private abbrev Pair (t a b : ℝ) : Prop :=
  P ((a+b)^2) (a-b) t=0 ∧ (a+b)*R ((a+b)^2) (a-b) t=0

private theorem pair_root (t a b : ℝ) (h3 : t^2≠3) (h : Pair t a b)
    (hs : a+b≠0) : F (a-b) t=0 := by
  have hr := (mul_eq_zero.mp h.2).resolve_left hs
  have hp := h.1
  have H : -(t^2-3)*(t^2+1)*F (a-b) t=0 := by
    unfold P at hp
    unfold R at hr
    unfold F
    linear_combination (-t^2+4*t*(a-b)+3)*hr-
      (t^4-2*t^3*(a-b)-6*t^2-2*t*(a-b)-3)*hp
  exact (mul_eq_zero.mp H).resolve_left (mul_ne_zero
    (neg_ne_zero.mpr (sub_ne_zero.mpr h3)) (by positivity))

private theorem root_unique (t v w : ℝ) (ht : t≠0)
    (hv : F v t=0) (hw : F w t=0) : v=w := by
  have hp : 0<(t-v-w)^2+v^2+w^2 := by
    by_contra! h
    have hv2 : v^2=0 := by nlinarith [sq_nonneg (t-v-w),sq_nonneg w,sq_nonneg v]
    have hw2 : w^2=0 := by nlinarith [sq_nonneg (t-v-w),sq_nonneg v,sq_nonneg w]
    rw [sq_eq_zero_iff.mp hv2,sq_eq_zero_iff.mp hw2] at h
    have ht2 : t^2=0 := by nlinarith [sq_nonneg t]
    exact ht (sq_eq_zero_iff.mp ht2)
  have H : -4*t*(v-w)*((t-v-w)^2+v^2+w^2)=0 := by
    unfold F at hv hw
    linear_combination hv-hw
  have h := (mul_eq_zero.mp H).resolve_right hp.ne'
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) ht))

private theorem root_not_zero (t : ℝ) (h3 : t^2≠3) (h : F 0 t=0) : False := by
  have hh : (t^2-3)^2=0 := by unfold F at h; linear_combination h
  exact (pow_ne_zero _ (sub_ne_zero.mpr h3)) hh

private theorem pair_zero_case (t a b c : ℝ) (ht : t≠0) (h3 : t^2≠3)
    (hab : Pair t a b) (hbc : Pair t b c) (hca : Pair t c a)
    (h0 : a+b=0) : False := by
  have hb : b= -a := by linarith
  by_cases hz : b+c=0
  · have hc : c=a := by linarith
    by_cases hz' : c+a=0
    · have ha : a=0 := by linarith
      have hb0 : b=0 := by linarith
      have hp := hab.1
      rw [ha,hb0] at hp
      unfold P at hp
      have H : t^2*(t^2-3)=0 := by linear_combination hp
      exact (mul_ne_zero (pow_ne_zero _ ht) (sub_ne_zero.mpr h3)) H
    · have H := pair_root t c a h3 hca hz'
      rw [hc,sub_self] at H
      exact root_not_zero t h3 H
  · by_cases hz' : c+a=0
    · have hcb : b=c := by linarith
      have H := pair_root t b c h3 hbc hz
      rw [hcb,sub_self] at H
      exact root_not_zero t h3 H
    · have hf := pair_root t b c h3 hbc hz
      have hf' := pair_root t c a h3 hca hz'
      have hd := root_unique t (b-c) (c-a) ht hf hf'
      have hc : c=0 := by linarith
      have p1 : 4*a^2*(t^2+3)+2*a*t*(t^2+3)+t^2*(t^2-3)=0 := by
        have H := hbc.1
        rw [hb,hc] at H
        unfold P at H
        linear_combination H
      have q1 : (t-2*a)*(16*a^2*t-2*a*t^2-18*a+t^3-3*t)=0 := by
        have H := hab.1
        rw [hb] at H
        unfold P at H
        linear_combination H
      have f1 : 8*a^3*t+8*a^2*t^2+4*a*t^3+(t^2-3)^2=0 := by
        rw [hb,hc] at hf
        unfold F at hf
        linear_combination hf
      have ht2 : t-2*a≠0 := by
        intro H
        have ha : a=t/2 := by linarith
        rw [ha] at p1
        have h : 3*t^2*(t^2+1)=0 := by linear_combination p1
        exact (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ ht))
          (by positivity)) h
      have q2 := (mul_eq_zero.mp q1).resolve_left ht2
      have h4 : 4*a*t^3-3*t^2+9=0 := by
        linear_combination (t^2+3)/3*f1-t*(2*a+t)/3*p1
      have hh : (10*t^4+48*t^2+54)*a+3*t^5-12*t^3+9*t=0 := by
        linear_combination 4*t*p1-(t^2+3)*q2
      have hh' : 6*(t^2-3)*(2*t^6+3*t^4+24*t^2+27)=0 := by
        linear_combination 4*t^3*hh-(10*t^4+48*t^2+54)*h4
      exact (mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr h3))
        (by positivity)) hh'

private theorem cubic_phase (t a b c : ℝ) (ht : t≠0)
    (hab : Pair t a b) (hbc : Pair t b c) (hca : Pair t c a) : t^2=3 := by
  by_contra h3
  by_cases h0 : a+b=0
  · exact pair_zero_case t a b c ht h3 hab hbc hca h0
  by_cases h1 : b+c=0
  · exact pair_zero_case t b c a ht h3 hbc hca hab h1
  by_cases h2 : c+a=0
  · exact pair_zero_case t c a b ht h3 hca hab hbc h2
  have f0 := pair_root t a b h3 hab h0
  have f1 := pair_root t b c h3 hbc h1
  have f2 := pair_root t c a h3 hca h2
  have e1 := root_unique t (a-b) (b-c) ht f0 f1
  have e2 := root_unique t (a-b) (c-a) ht f0 f2
  have ez : a-b=0 := by linarith
  rw [ez] at f0
  exact root_not_zero t h3 f0

private theorem equal_axial (t a b : ℝ) (ht : t≠0) (h3 : t^2=3)
    (ha : 0<mass a) (hb : 0<mass b) (h : Pair t a b) : a=b := by
  have hp := h.1
  unfold P at hp
  have H : 4*t*(a-b)*(2*a-t)*(2*b+t)=0 := by
    linear_combination hp-(-4*a^2+4*a*b+2*a*t-4*b^2-2*b*t+t^2)*h3
  have ha0 : 2*a-t≠0 := by
    intro e
    have he : a=t/2 := by linarith
    rw [he] at ha
    unfold mass at ha
    nlinarith
  have hb0 : 2*b+t≠0 := by
    intro e
    have he : b= -t/2 := by linarith
    rw [he] at hb
    unfold mass at hb
    nlinarith
  have H' := (mul_eq_zero.mp ((mul_eq_zero.mp H).resolve_right hb0)).resolve_right ha0
  exact sub_eq_zero.mp ((mul_eq_zero.mp H').resolve_left (mul_ne_zero (by norm_num) ht))

private theorem phase_mass (t : ℝ) : Complex.normSq (circlePhase t)=1 := by
  simp [circlePhase,Complex.normSq_apply]
  field_simp [phase_den_nonzero t] <;> ring

private theorem cubic_profile (t a : ℝ) (ht : t≠0) (h3 : t^2=3) :
    edgeProfile t a a=(mass a:ℂ) := by
  have hr : realPhase t= -1/2 := by
    unfold realPhase
    rw [h3]
    norm_num
  have hs : imagPhase t≠0 := by
    unfold imagPhase
    exact div_ne_zero (mul_ne_zero (by norm_num) ht) (phase_den_nonzero t)
  apply Complex.ext <;> simp [edgeProfile,pairDot,hr,mass,hs,pow_two,Complex.mul_re,Complex.mul_im] <;> ring

private theorem same_transverse (X Y : ℂ) (m : ℝ)
    (hX : Complex.normSq X=m) (hY : Complex.normSq Y=m)
    (hp : conj X*Y=(m:ℂ)) : X=Y := by
  have hr := congrArg Complex.re hp
  simp [Complex.mul_re,Complex.conj_re,Complex.conj_im] at hr
  simp [Complex.normSq_apply] at hX hY
  have hs : (X.re-Y.re)^2+(X.im-Y.im)^2=0 := by
    linear_combination hX+hY-2*hr
  have hre : (X.re-Y.re)^2=0 := by nlinarith [sq_nonneg (X.re-Y.re),sq_nonneg (X.im-Y.im)]
  have him : (X.im-Y.im)^2=0 := by nlinarith [sq_nonneg (X.re-Y.re),sq_nonneg (X.im-Y.im)]
  exact Complex.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp hre)) (sub_eq_zero.mp (sq_eq_zero_iff.mp him))

/-- Three distinct rooted dependencies in the literal complex-circle
normal form cannot satisfy the actual two mixed-slot physical transport
tests on every external pair and their transverse overlap identities.
The third pair uses the conjugated second-column phase, as required by
the literal relative diagonal gauge. -/
theorem no_three_aligned_complex_circle (t a b c : ℝ) (ht : t≠0)
    (X Y Z : ℂ)
    (ha : 0<mass a) (hb : 0<mass b) (hc : 0<mass c)
    (hX : Complex.normSq X=mass a) (hY : Complex.normSq Y=mass b)
    (hZ : Complex.normSq Z=mass c)
    (hBC : actualEdgeTests t a b X Y)
    (hCD : actualEdgeTests t b c Y (conj (circlePhase t)^2*Z))
    (hDB : actualEdgeTests t c a Z X) : False := by
  have nBC : Complex.normSq (conj X*Y)=mass a*mass b := by
    rw [Complex.normSq_mul,Complex.normSq_conj,hX,hY]
  have nCD : Complex.normSq (conj Y*(conj (circlePhase t)^2*Z))=mass b*mass c := by
    rw [Complex.normSq_mul,Complex.normSq_conj,hY,Complex.normSq_mul]
    rw [show conj (circlePhase t)^2=conj (circlePhase t)*conj (circlePhase t) by ring]
    simp only [Complex.normSq_mul,Complex.normSq_conj,phase_mass,one_mul,hZ]
  have nDB : Complex.normSq (conj Z*X)=mass c*mass a := by
    rw [Complex.normSq_mul,Complex.normSq_conj,hZ,hX]
  have hZrot : Complex.normSq (conj (circlePhase t)^2*Z)=mass c := by
    rw [Complex.normSq_mul]
    rw [show conj (circlePhase t)^2=conj (circlePhase t)*conj (circlePhase t) by ring]
    simp only [Complex.normSq_mul,Complex.normSq_conj,phase_mass,one_mul,hZ]
  have hBC' := actual_to_component t a b X Y hX hY hBC
  have hCD' := actual_to_component t b c Y (conj (circlePhase t)^2*Z) hY hZrot hCD
  have hDB' := actual_to_component t c a Z X hZ hX hDB
  have eBC := pair_constraints t a b ht _ hBC' nBC
  have eCD := pair_constraints t b c ht _ hCD' nCD
  have eDB := pair_constraints t c a ht _ hDB' nDB
  have h3 := cubic_phase t a b c ht eBC eCD eDB
  have hab := equal_axial t a b ht h3 ha hb eBC
  have hbc := equal_axial t b c ht h3 hb hc eCD
  have hca : c=a := hbc.symm.trans hab.symm
  have pBC : conj X*Y=(mass a:ℂ) := by
    have H := hBC.1
    rw [←hab,cubic_profile t a ht h3] at H
    exact H
  have pDB : conj Z*X=(mass a:ℂ) := by
    have H := hDB.1
    rw [hca,cubic_profile t a ht h3] at H
    exact H
  have pCD : conj Y*(conj (circlePhase t)^2*Z)=(mass a:ℂ) := by
    have H := hCD.1
    rw [←hab,hca,cubic_profile t a ht h3] at H
    exact H
  have hYa : Complex.normSq Y=mass a := by simpa [←hab] using hY
  have hZa : Complex.normSq Z=mass a := by simpa [hca] using hZ
  have hXY := same_transverse X Y (mass a) hX hYa pBC
  have hZX := same_transverse Z X (mass a) hZa hX pDB
  rw [←hXY,hZX] at pCD
  rw [←hXY] at pBC
  have H : (conj (circlePhase t)^2-1)*(conj X*X)=0 := by
    linear_combination pCD-pBC
  have hX0 : X≠0 := by
    intro h
    rw [h] at hX
    simp at hX
    linarith
  have hz : conj (circlePhase t)^2=1 := sub_eq_zero.mp
    ((mul_eq_zero.mp H).resolve_right (mul_ne_zero (by simpa using hX0) hX0))
  have hi := congrArg Complex.im hz
  have hr : realPhase t= -1/2 := by unfold realPhase; rw [h3]; norm_num
  have hs : imagPhase t≠0 := by
    unfold imagPhase
    exact div_ne_zero (mul_ne_zero (by norm_num) ht) (phase_den_nonzero t)
  change (conj (⟨realPhase t,imagPhase t⟩:ℂ)^2).im=0 at hi
  simp [pow_two,Complex.mul_im,Complex.conj_re,Complex.conj_im,hr] at hi
  exact hs (by linarith)

end D5.S3.Quantum.FourierCircuit.KramersTripleDependencyObstruction
