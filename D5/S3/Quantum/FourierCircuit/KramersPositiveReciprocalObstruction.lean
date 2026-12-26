/- GID: D5/S3/Quantum/FourierCircuit/KramersPositiveReciprocalObstruction
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/KramersPositiveReciprocalObstruction
   mirror-E: none(waiver:same-sign-reciprocal-obstruction)
   anchors: []
   utility: none
   digest: Literal reciprocal chart Cramer quartics and imaginary correlation elimination exclude the positive distinct-slope commuting subchart. -/
import D5.S3.Quantum.FourierCircuit.KramersBalancedReciprocalSlope
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
noncomputable section
namespace D5.S3.Quantum.FourierCircuit.KramersPositiveReciprocalObstruction
open D5.S3.Quantum.FourierCircuit.KramersBalancedReciprocalSlope (reciprocalChart)

private def vec (a b c : ℝ) : Fin 3 → ℝ := fun i => if i=0 then a else if i=1 then b else c
private def X (u : ℝ) : Fin 3 → ℝ := vec 1 u (-1-u)
private def scaled (s u : ℝ) : Fin 3 → ℝ := fun i=>s*X u i
private def slope (h a b c : ℝ) : Fin 3 → ℝ := fun i=>h*vec a b c i
private def crD (a b c u : ℝ) := -(a*u-b)*(a*u+a+c)*((b+c)*u+b)
private def crL (a b c u : ℝ) := -a^2*c+a*b^2-a*c^2+b^2*c+(-a^2*b-a^2*c+b^2*c+b*c^2)*u
private def crM (a b c u : ℝ) := -a^2+c^2+2*(b^2-a^2)*u+(b^2-c^2)*u^2
private def crN (a b c u : ℝ) := a+c+(2*a+c)*u-(2*b+c)*u^2-(b+c)*u^3
private def crS (a b c u : ℝ) := (a+b+c)^2*((b+c-2*a)*u-a+2*b-c)
private def crC (a b c u : ℝ) := crS a b c u-3*crL a b c u
private def quartic (a b c T u : ℝ) := 3*(crM a b c u)^2+4*crC a b c u*(T*crD a b c u+crN a b c u)

private theorem X_ne (u : ℝ) (hu : u≠0) (hu1 : u≠ -1) (i : Fin 3) : X u i≠0 := by
  fin_cases i
  · norm_num [X,vec]
  · simpa [X,vec] using hu
  · simp [X,vec]
    intro h
    apply hu1
    linarith

private theorem chart_root (a b c h s u R0 R1 R2 : ℝ)
    (hh : h≠0) (hk : a+b+c≠0) (hs : s≠0) (hu : u≠0) (hu1 : u≠ -1)
    (hc : reciprocalChart (scaled s u) (vec R0 R1 R2) (slope h a b c)) :
    quartic a b c (h^2) u=0 ∧ ∃ A : ℝ, crC a b c u=A^2*crS a b c u := by
  obtain ⟨_,_,hunit,hdet,hcorr⟩ := hc
  have h0 := hunit 0
  have h1 := hunit 1
  have h2 := hunit 2
  norm_num [scaled,X,vec,slope] at h0 h1 h2 hdet hcorr
  let B := (R0+R1+R2)/(h*(a+b+c))
  let A := (R0-B*h*a)/s
  have hsum : R0+R1+R2=B*h*(a+b+c) := by
    dsimp [B]
    field_simp [hh,hk] <;> ring
  have hR0 : R0=A*s+B*h*a := by
    dsimp [A]
    field_simp [hs] <;> ring
  have hR2' : R2=B*h*(a+b+c)-R0-R1 := by linarith only [hsum]
  rw [hR2',hR0] at hdet
  have hr1 : s*h*(a+b+c)*(R1-A*s*u-B*h*b)=0 := by
    linear_combination hdet
  have hR1 : R1=A*s*u+B*h*b := by
    have he := (mul_eq_zero.mp hr1).resolve_left (mul_ne_zero (mul_ne_zero hs hh) hk)
    linear_combination he
  have hR2 : R2=A*s*(-1-u)+B*h*c := by
    linear_combination hsum-hR0-hR1
  rw [hR0] at h0
  rw [hR1] at h1
  rw [hR2] at h2
  rw [hR0,hR1,hR2] at hcorr
  let E1 := (1-A^2)*s^2
  let E2 := -2*A*B*s*h
  let E3 := -(1+B^2)*h^2
  have e0 : E1+E2*a+E3*a^2=1 := by dsimp [E1,E2,E3]; linear_combination -h0
  have e1 : E1*u^2+E2*u*b+E3*b^2=1 := by dsimp [E1,E2,E3]; linear_combination -h1
  have e2 : E1*(u+1)^2-E2*(u+1)*c+E3*c^2=1 := by dsimp [E1,E2,E3]; linear_combination -h2
  have hL : E1*crD a b c u=crL a b c u := by
    unfold crD crL
    linear_combination (u*b*c^2+(u+1)*c*b^2)*e0-
      (a*c^2+(u+1)*c*a^2)*e1+(a*b^2-u*b*a^2)*e2
  have hM : E2*crD a b c u=crM a b c u := by
    unfold crD crM
    linear_combination ((u+1)^2*b^2-u^2*c^2)*e0+
      (c^2-(u+1)^2*a^2)*e1+(u^2*a^2-b^2)*e2
  have hN : E3*crD a b c u=crN a b c u := by
    unfold crD crN
    linear_combination (-u^2*(u+1)*c-(u+1)^2*u*b)*e0+
      ((u+1)*c+(u+1)^2*a)*e1+(u*b-a*u^2)*e2
  let p := -u*(u+1)
  let cm := -2*(a*u^2+a*u+b*u+b-c*u)
  let wg := -a*b*u-a*b+a*c*u+b*c
  have hp : p≠0 := by
    dsimp [p]
    apply mul_ne_zero (neg_ne_zero.mpr hu)
    intro hz
    apply hu1
    linarith
  have hscaled : s*(3*(s^2-E1)*p-E2*cm/2-E3*wg)=0 := by
    dsimp [E1,E2,E3,p,cm,wg]
    linear_combination hcorr
  have hreal := (mul_eq_zero.mp hscaled).resolve_left hs
  have hScaleP : p*(3*s^2*crD a b c u-crS a b c u)=0 := by
    unfold crD crS
    unfold crD crL at hL
    unfold crD crM at hM
    unfold crD crN at hN
    dsimp [p,cm,wg] at hreal ⊢
    linear_combination (-(a*u-b)*(a*u+a+c)*((b+c)*u+b))*hreal+
      3*(-u*(u+1))*hL+(-2*(a*u^2+a*u+b*u+b-c*u))/2*hM+
      (-a*b*u-a*b+a*c*u+b*c)*hN
  have hScale : 3*s^2*crD a b c u=crS a b c u :=
    sub_eq_zero.mp ((mul_eq_zero.mp hScaleP).resolve_left hp)
  have hC : crC a b c u=A^2*crS a b c u := by
    unfold crC
    dsimp [E1] at hL
    linear_combination 3*hL-(1-A^2)*hScale
  refine ⟨?_,A,hC⟩
  unfold quartic
  rw [←hM,←hN,hC,←hScale]
  dsimp [E2,E3]
  ring

private def det3 (x y k : Fin 3→ℝ) :=
  x 0*(y 1*k 2-y 2*k 1)-y 0*(x 1*k 2-x 2*k 1)+k 0*(x 1*y 2-x 2*y 1)
private def projTerm (j k l : ℝ) : Fin 3→ℝ := fun i=>X k i*X l i/X j i
private def entry (a b c t j k l : ℝ) :=
  j*(j+1)*(a+b+c)*(k+l-j-t)+(j-k)*(j-l)*((a+b+c)*j+a*t+a+c)

private theorem entry_eq (a b c t j k l : ℝ) (hj : j≠0) (hj1 : j≠ -1) :
    det3 (X t) (projTerm j k l) (vec a b c)=entry a b c t j k l/(j*(j+1)) := by
  have hjp : j+1≠0 := by intro hz; apply hj1; linarith
  have hjm : -1-j≠0 := by intro hz; apply hj1; linarith
  norm_num [det3,X,vec,projTerm,entry]
  field_simp [hj,hjp,hjm] <;> ring

private def cot (sx sy sz u v w p q r : ℝ) : Fin 3→ℝ := fun i=>
  (p*(scaled sx u i*scaled sz w i/scaled sy v i)+
   q*(scaled sx u i*scaled sy v i/scaled sz w i)+
   r*(scaled sy v i*scaled sz w i/scaled sx u i))/2

private theorem cot_eq (sx sy sz u v w p q r : ℝ)
    (hsx : sx≠0) (hsy : sy≠0) (hsz : sz≠0)
    (hu : u≠0) (hv : v≠0) (hw : w≠0)
    (hu1 : u≠ -1) (hv1 : v≠ -1) (hw1 : w≠ -1) (i : Fin 3) :
    cot sx sy sz u v w p q r i =
    (sx*sy*sz/2)*(p*projTerm v u w i/sy^2+q*projTerm w u v i/sz^2+
      r*projTerm u v w i/sx^2) := by
  unfold cot scaled projTerm
  field_simp [hsx,hsy,hsz,X_ne u hu hu1 i,X_ne v hv hv1 i,X_ne w hw hw1 i] <;> ring

private theorem det_cot_eq (a b c h sx sy sz t u v w p q r s : ℝ)
    (hsx : sx≠0) (hsy : sy≠0) (hsz : sz≠0)
    (hu : u≠0) (hv : v≠0) (hw : w≠0)
    (hu1 : u≠ -1) (hv1 : v≠ -1) (hw1 : w≠ -1) :
    det3 (scaled s t) (cot sx sy sz u v w p q r) (slope h a b c) =
      (s*h*(sx*sy*sz/2)) *
        (p*(entry a b c t v u w/(v*(v+1)))/sy^2+
         q*(entry a b c t w u v/(w*(w+1)))/sz^2+
         r*(entry a b c t u v w/(u*(u+1)))/sx^2) := by
  rw [←entry_eq a b c t v u w hv hv1,←entry_eq a b c t w u v hw hw1,
      ←entry_eq a b c t u v w hu hu1]
  unfold det3
  simp only [cot_eq sx sy sz u v w p q r hsx hsy hsz hu hv hw hu1 hv1 hw1,scaled,slope]
  ring

private theorem determinant_zero_from_kernel
    (a11 a12 a13 a21 a22 a23 a31 a32 a33 x y z : ℝ)
    (hx : x≠0)
    (h1 : a11*x+a12*y+a13*z=0)
    (h2 : a21*x+a22*y+a23*z=0)
    (h3 : a31*x+a32*y+a33*z=0) :
    a11*(a22*a33-a23*a32)-a12*(a21*a33-a23*a31)+a13*(a21*a32-a22*a31)=0 := by
  have he : x*(a11*(a22*a33-a23*a32)-a12*(a21*a33-a23*a31)+a13*(a21*a32-a22*a31))=0 := by
    linear_combination (a22*a33-a23*a32)*h1-(a12*a33-a13*a32)*h2+(a12*a23-a13*a22)*h3
  exact (mul_eq_zero.mp he).resolve_left hx

private def symT (a b c e1 e2 e3 : ℝ) :=
  a*(b+c)*(a-b-c)*e3+a*b*(a-b-c)*e2+a*b*(a-b+c)*e1+b*(a+c)*(a-b+c)
private def offDiagB (a b c t j : ℝ) :=
  j*(b+(b+c)*t)+t*(a*t+a+c)

private theorem entry_offdiag (a b c t j l : ℝ) :
    entry a b c t j t l=(l-j)*offDiagB a b c t j := by
  unfold entry offDiagB
  ring

private theorem entry_swap (a b c t j k l : ℝ) :
    entry a b c t j k l=entry a b c t j l k := by
  unfold entry
  ring

private theorem entry_affine (a b c t j k l : ℝ) :
    entry a b c t j k l=entry a b c 0 j k l+
      t*(-j*(j+1)*(a+b+c)+(j-k)*(j-l)*a) := by
  unfold entry
  ring

private theorem unsigned_affine_det
    (u v w A B C P Q R : ℝ) :
    (A+u*P)*((B+v*Q)*(C+w*R)-(C+v*R)*(B+w*Q))-
    (B+u*Q)*((A+v*P)*(C+w*R)-(C+v*R)*(A+w*P))+
    (C+u*R)*((A+v*P)*(B+w*Q)-(B+v*Q)*(A+w*P))=0 := by
  ring

private theorem signed_det_diff
    (A B C D E F G H I : ℝ) :
    (-A)*(E*(-I)-(-F)*H)-B*((-D)*(-I)-(-F)*G)+C*((-D)*H-E*G)=
    (A*(E*I-F*H)-B*(D*I-F*G)+C*(D*H-E*G))-2*(B*F*G+C*D*H) := by
  ring

private theorem cyclic_offDiag (a b c u v w : ℝ) :
    offDiagB a b c u v*offDiagB a b c v w*offDiagB a b c w u-
    offDiagB a b c u w*offDiagB a b c v u*offDiagB a b c w v=
    (u-v)*(u-w)*(v-w)*symT a b c (u+v+w) (u*v+u*w+v*w) (u*v*w) := by
  unfold offDiagB symT
  ring

set_option maxHeartbeats 0 in
private theorem det_factor (a b c u v w : ℝ) :
    (-entry a b c u u v w)*(entry a b c v v u w*(-entry a b c w w u v)-(-entry a b c v w u v)*entry a b c w v u w)
    -entry a b c u v u w*((-entry a b c v u v w)*(-entry a b c w w u v)-(-entry a b c v w u v)*entry a b c w u v w)
    +entry a b c u w u v*((-entry a b c v u v w)*entry a b c w v u w-entry a b c v v u w*entry a b c w u v w)
    = -2*(u-v)^2*(u-w)^2*(v-w)^2*symT a b c (u+v+w) (u*v+u*w+v*w) (u*v*w) := by
  rw [signed_det_diff]
  have hz :
      entry a b c u u v w*(entry a b c v v u w*entry a b c w w u v-entry a b c v w u v*entry a b c w v u w)
      -entry a b c u v u w*(entry a b c v u v w*entry a b c w w u v-entry a b c v w u v*entry a b c w u v w)
      +entry a b c u w u v*(entry a b c v u v w*entry a b c w v u w-entry a b c v v u w*entry a b c w u v w)=0 := by
    simp only [entry_affine a b c u,entry_affine a b c v,entry_affine a b c w]
    exact unsigned_affine_det u v w _ _ _ _ _ _
  rw [hz]
  rw [entry_offdiag a b c u v w, entry_swap a b c v w u v,
    entry_offdiag a b c v w u,entry_swap a b c w u v w,
    entry_offdiag a b c w u v,entry_offdiag a b c u w v,
    entry_offdiag a b c v u w,entry_swap a b c w v u w,
    entry_offdiag a b c w v u]
  have he := cyclic_offDiag a b c u v w
  linear_combination (-2*(u-v)*(u-w)*(v-w))*he

private theorem actual_symT (a b c h sx sy sz u v w : ℝ)
    (hh : h≠0) (hsx : sx≠0) (hsy : sy≠0) (hsz : sz≠0)
    (hu : u≠0) (hv : v≠0) (hw : w≠0)
    (hu1 : u≠ -1) (hv1 : v≠ -1) (hw1 : w≠ -1)
    (huv : u≠v) (huw : u≠w) (hvw : v≠w)
    (hU : reciprocalChart (scaled sx u) (cot sx sy sz u v w 1 1 (-1)) (slope h a b c))
    (hV : reciprocalChart (scaled sy v) (cot sx sy sz u v w 1 (-1) (-1)) (slope h a b c))
    (hW : reciprocalChart (scaled sz w) (cot sx sy sz u v w 1 (-1) 1) (slope h a b c)) :
    symT a b c (u+v+w) (u*v+u*w+v*w) (u*v*w)=0 := by
  have hdu : det3 (scaled sx u) (cot sx sy sz u v w 1 1 (-1)) (slope h a b c)=0 := hU.2.2.2.1
  have hdv : det3 (scaled sy v) (cot sx sy sz u v w 1 (-1) (-1)) (slope h a b c)=0 := hV.2.2.2.1
  have hdw : det3 (scaled sz w) (cot sx sy sz u v w 1 (-1) 1) (slope h a b c)=0 := hW.2.2.2.1
  rw [det_cot_eq a b c h sx sy sz u u v w 1 1 (-1) sx hsx hsy hsz hu hv hw hu1 hv1 hw1] at hdu
  rw [det_cot_eq a b c h sx sy sz v u v w 1 (-1) (-1) sy hsx hsy hsz hu hv hw hu1 hv1 hw1] at hdv
  rw [det_cot_eq a b c h sx sy sz w u v w 1 (-1) 1 sz hsx hsy hsz hu hv hw hu1 hv1 hw1] at hdw
  have hcommon : sx*sy*sz/2≠0 := div_ne_zero (mul_ne_zero (mul_ne_zero hsx hsy) hsz) (by norm_num)
  have eu := (mul_eq_zero.mp hdu).resolve_left (mul_ne_zero (mul_ne_zero hsx hh) hcommon)
  have ev := (mul_eq_zero.mp hdv).resolve_left (mul_ne_zero (mul_ne_zero hsy hh) hcommon)
  have ew := (mul_eq_zero.mp hdw).resolve_left (mul_ne_zero (mul_ne_zero hsz hh) hcommon)
  let x := 1/((u*(u+1))*sx^2)
  let y := 1/((v*(v+1))*sy^2)
  let z := 1/((w*(w+1))*sz^2)
  have hu' : u+1≠0 := by intro hn; apply hu1; linarith
  have hv' : v+1≠0 := by intro hn; apply hv1; linarith
  have hw' : w+1≠0 := by intro hn; apply hw1; linarith
  have hx : x≠0 := div_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero hu hu') (pow_ne_zero 2 hsx))
  have eU : (-entry a b c u u v w)*x+entry a b c u v u w*y+entry a b c u w u v*z=0 := by
    dsimp [x,y,z]
    field_simp [hu,hu',hv,hv',hw,hw',hsx,hsy,hsz] at eu ⊢
    linear_combination eu
  have eV : (-entry a b c v u v w)*x+entry a b c v v u w*y+(-entry a b c v w u v)*z=0 := by
    dsimp [x,y,z]
    field_simp [hu,hu',hv,hv',hw,hw',hsx,hsy,hsz] at ev ⊢
    linear_combination ev
  have eW : entry a b c w u v w*x+entry a b c w v u w*y+(-entry a b c w w u v)*z=0 := by
    dsimp [x,y,z]
    field_simp [hu,hu',hv,hv',hw,hw',hsx,hsy,hsz] at ew ⊢
    linear_combination ew
  have hd := determinant_zero_from_kernel
    (-entry a b c u u v w) (entry a b c u v u w) (entry a b c u w u v)
    (-entry a b c v u v w) (entry a b c v v u w) (-entry a b c v w u v)
    (entry a b c w u v w) (entry a b c w v u w) (-entry a b c w w u v)
    x y z hx eU eV eW
  rw [det_factor] at hd
  exact (mul_eq_zero.mp hd).resolve_left
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 (sub_ne_zero.mpr huv)))
      (pow_ne_zero 2 (sub_ne_zero.mpr huw))) (pow_ne_zero 2 (sub_ne_zero.mpr hvw)))

private def c0 (a b c : ℝ) := 2*b^3-a^3-c^3
private def c1 (a b c : ℝ) := b^3+c^3-2*a^3
private def m0 (a b c : ℝ) := c^2-a^2
private def m1 (a b : ℝ) := 2*(b^2-a^2)
private def m2 (b c : ℝ) := b^2-c^2
private def g0 (a b c T : ℝ) := T*b^2*(a+c)+(a+c)
private def g1 (a b c T : ℝ) := -T*b*(a^2-2*a*b-b*c-c^2)+(2*a+c)
private def g2 (a b c T : ℝ) := -T*a*(2*a*b+a*c-b^2+c^2)-(2*b+c)
private def g3 (a b c T : ℝ) := -T*a^2*(b+c)-(b+c)
private def f0 (a b c T : ℝ) := 3*(m0 a b c)^2+4*c0 a b c*g0 a b c T
private def f1 (a b c T : ℝ) := 6*m0 a b c*m1 a b+4*(c0 a b c*g1 a b c T+c1 a b c*g0 a b c T)
private def f2 (a b c T : ℝ) := 3*(m1 a b)^2+6*m0 a b c*m2 b c+4*(c0 a b c*g2 a b c T+c1 a b c*g1 a b c T)
private def f3 (a b c T : ℝ) := 6*m1 a b*m2 b c+4*(c0 a b c*g3 a b c T+c1 a b c*g2 a b c T)
private def f4 (a b c T : ℝ) := 3*(m2 b c)^2+4*c1 a b c*g3 a b c T

private theorem quartic_eval (a b c T z : ℝ) :
    quartic a b c T z=f0 a b c T+f1 a b c T*z+f2 a b c T*z^2+f3 a b c T*z^3+f4 a b c T*z^4 := by
  unfold quartic crC crS crL crM crD crN f0 f1 f2 f3 f4 c0 c1 m0 m1 m2 g0 g1 g2 g3
  ring

private theorem f4_neg (a b c T : ℝ) (ha : 0<a) (hab : a<b) (hbc : b<c) (hT : 0<T) : f4 a b c T<0 := by
  have hb : 0<b := lt_trans ha hab
  have hc : 0<c := lt_trans hb hbc
  have hs : 2*a<b+c := by linarith
  have hpow : (2*a)^3<(b+c)^3 := by
    nlinarith only [mul_pos (sub_pos.mpr hs) (show 0<(b+c)^2+(b+c)*(2*a)+(2*a)^2 by positivity)]
  have hb3 : a^3<b^3 := by
    nlinarith only [mul_pos (sub_pos.mpr hab) (show 0<b^2+b*a+a^2 by positivity)]
  have hc3 : a^3<c^3 := by
    nlinarith only [mul_pos (sub_pos.mpr (lt_trans hab hbc)) (show 0<c^2+c*a+a^2 by positivity)]
  have hfac : f4 a b c T=(b+c)*(8*a^3-(b+c)^3-4*T*a^2*(b^3+c^3-2*a^3)) := by
    unfold f4 m2 c1 g3
    ring
  rw [hfac]
  apply mul_neg_of_pos_of_neg (add_pos hb hc)
  have hdiff : 0<b^3+c^3-2*a^3 := by linarith only [hb3,hc3]
  have hn : 0<4*T*a^2*(b^3+c^3-2*a^3) := by positivity
  linarith only [hn,hpow]

private def q2 (a b c T r : ℝ) := f3 a b c T+r*f4 a b c T
private def q1 (a b c T r : ℝ) := f2 a b c T+r*q2 a b c T r
private def q0 (a b c T r : ℝ) := f1 a b c T+r*q1 a b c T r
private def elimZ (a b c T r : ℝ) :=
  -a*(b+c)*(a-b-c)*q0 a b c T r+a*b*(a-b-c)*q1 a b c T r-
    a*b*(a-b+c)*q2 a b c T r+b*(a+c)*(a-b+c)*f4 a b c T
private def Jlin (a b c r : ℝ) :=
  a^3*b*r+a^3*b+a^3*c*r-a*b^3*r-a*b^3-a*c^3*r-b^3*c+b*c^3

private def poly4 (A0 A1 A2 A3 A4 r : ℝ) := A0+A1*r^1+A2*r^2+A3*r^3+A4*r^4
private def Z4 (A0 A1 A2 A3 A4 L0 L1 L2 L3 r : ℝ) := L0*(A1+A2*r^1+A3*r^2+A4*r^3)+L1*(A2+A3*r^1+A4*r^2)+L2*(A3+A4*r^1)+L3*(A4)
private def bezCoeff0 (A0 A1 A2 A3 A4 B0 B1 B2 B3 B4 L0 L1 L2 L3 : ℝ) := L0*((A1*B0-B1*A0))+L1*((A2*B0-B2*A0))+L2*((A3*B0-B3*A0))+L3*((A4*B0-B4*A0))
private def bezCoeff1 (A0 A1 A2 A3 A4 B0 B1 B2 B3 B4 L0 L1 L2 L3 : ℝ) := L0*((A2*B0-B2*A0))+L1*((A2*B1-B2*A1)+(A3*B0-B3*A0))+L2*((A3*B1-B3*A1)+(A4*B0-B4*A0))+L3*((A4*B1-B4*A1))
private def bezCoeff2 (A0 A1 A2 A3 A4 B0 B1 B2 B3 B4 L0 L1 L2 L3 : ℝ) := L0*((A3*B0-B3*A0))+L1*((A3*B1-B3*A1)+(A4*B0-B4*A0))+L2*((A3*B2-B3*A2)+(A4*B1-B4*A1))+L3*((A4*B2-B4*A2))
private def bezCoeff3 (A0 A1 A2 A3 A4 B0 B1 B2 B3 B4 L0 L1 L2 L3 : ℝ) := L0*((A4*B0-B4*A0))+L1*((A4*B1-B4*A1))+L2*((A4*B2-B4*A2))+L3*((A4*B3-B4*A3))

private theorem bezout4 (A0 A1 A2 A3 A4 B0 B1 B2 B3 B4 L0 L1 L2 L3 r : ℝ) :
    Z4 A0 A1 A2 A3 A4 L0 L1 L2 L3 r*poly4 B0 B1 B2 B3 B4 r-
      Z4 B0 B1 B2 B3 B4 L0 L1 L2 L3 r*poly4 A0 A1 A2 A3 A4 r =
    bezCoeff0 A0 A1 A2 A3 A4 B0 B1 B2 B3 B4 L0 L1 L2 L3 +
    bezCoeff1 A0 A1 A2 A3 A4 B0 B1 B2 B3 B4 L0 L1 L2 L3*r^1 +
    bezCoeff2 A0 A1 A2 A3 A4 B0 B1 B2 B3 B4 L0 L1 L2 L3*r^2 +
    bezCoeff3 A0 A1 A2 A3 A4 B0 B1 B2 B3 B4 L0 L1 L2 L3*r^3 := by
  unfold Z4 poly4 bezCoeff0 bezCoeff1 bezCoeff2 bezCoeff3
  ring

set_option maxHeartbeats 0 in
private theorem elim_coeff0 (a b c : ℝ) :
    bezCoeff0 (f0 a b c 0) (f1 a b c 0) (f2 a b c 0) (f3 a b c 0) (f4 a b c 0)
      (f0 a b c 1-f0 a b c 0) (f1 a b c 1-f1 a b c 0) (f2 a b c 1-f2 a b c 0) (f3 a b c 1-f3 a b c 0) (f4 a b c 1-f4 a b c 0)
      (-a*(b+c)*(a-b-c)) (a*b*(a-b-c)) (-a*b*(a-b+c)) (b*(a+c)*(a-b+c))=
    -4*(a+b+c)^3*((crC a b c 0)*(crL a b c 0)*(Jlin a b c 0)) := by
  unfold bezCoeff0 crC crS crL Jlin f0 f1 f2 f3 f4 c0 c1 m0 m1 m2 g0 g1 g2 g3
  ring

set_option maxHeartbeats 0 in
private theorem elim_coeff1 (a b c : ℝ) :
    bezCoeff1 (f0 a b c 0) (f1 a b c 0) (f2 a b c 0) (f3 a b c 0) (f4 a b c 0)
      (f0 a b c 1-f0 a b c 0) (f1 a b c 1-f1 a b c 0) (f2 a b c 1-f2 a b c 0) (f3 a b c 1-f3 a b c 0) (f4 a b c 1-f4 a b c 0)
      (-a*(b+c)*(a-b-c)) (a*b*(a-b-c)) (-a*b*(a-b+c)) (b*(a+c)*(a-b+c))=
    -4*(a+b+c)^3*((crC a b c 0)*(crL a b c 0)*((Jlin a b c 1-Jlin a b c 0))+(crC a b c 0)*((crL a b c 1-crL a b c 0))*(Jlin a b c 0)+((crC a b c 1-crC a b c 0))*(crL a b c 0)*(Jlin a b c 0)) := by
  unfold bezCoeff1 crC crS crL Jlin f0 f1 f2 f3 f4 c0 c1 m0 m1 m2 g0 g1 g2 g3
  ring

set_option maxHeartbeats 0 in
private theorem elim_coeff2 (a b c : ℝ) :
    bezCoeff2 (f0 a b c 0) (f1 a b c 0) (f2 a b c 0) (f3 a b c 0) (f4 a b c 0)
      (f0 a b c 1-f0 a b c 0) (f1 a b c 1-f1 a b c 0) (f2 a b c 1-f2 a b c 0) (f3 a b c 1-f3 a b c 0) (f4 a b c 1-f4 a b c 0)
      (-a*(b+c)*(a-b-c)) (a*b*(a-b-c)) (-a*b*(a-b+c)) (b*(a+c)*(a-b+c))=
    -4*(a+b+c)^3*((crC a b c 0)*((crL a b c 1-crL a b c 0))*((Jlin a b c 1-Jlin a b c 0))+((crC a b c 1-crC a b c 0))*(crL a b c 0)*((Jlin a b c 1-Jlin a b c 0))+((crC a b c 1-crC a b c 0))*((crL a b c 1-crL a b c 0))*(Jlin a b c 0)) := by
  unfold bezCoeff2 crC crS crL Jlin f0 f1 f2 f3 f4 c0 c1 m0 m1 m2 g0 g1 g2 g3
  ring

set_option maxHeartbeats 0 in
private theorem elim_coeff3 (a b c : ℝ) :
    bezCoeff3 (f0 a b c 0) (f1 a b c 0) (f2 a b c 0) (f3 a b c 0) (f4 a b c 0)
      (f0 a b c 1-f0 a b c 0) (f1 a b c 1-f1 a b c 0) (f2 a b c 1-f2 a b c 0) (f3 a b c 1-f3 a b c 0) (f4 a b c 1-f4 a b c 0)
      (-a*(b+c)*(a-b-c)) (a*b*(a-b-c)) (-a*b*(a-b+c)) (b*(a+c)*(a-b+c))=
    -4*(a+b+c)^3*(((crC a b c 1-crC a b c 0))*((crL a b c 1-crL a b c 0))*((Jlin a b c 1-Jlin a b c 0))) := by
  unfold bezCoeff3 crC crS crL Jlin f0 f1 f2 f3 f4 c0 c1 m0 m1 m2 g0 g1 g2 g3
  ring

private theorem elimZ_eq_Z4 (a b c T r : ℝ) :
    elimZ a b c T r=Z4 (f0 a b c T) (f1 a b c T) (f2 a b c T) (f3 a b c T) (f4 a b c T) (-a*(b+c)*(a-b-c)) (a*b*(a-b-c)) (-a*b*(a-b+c)) (b*(a+c)*(a-b+c)) r := by
  unfold elimZ q0 q1 q2 Z4
  ring

private theorem Z4_sub (A0 A1 A2 A3 A4 B0 B1 B2 B3 B4 L0 L1 L2 L3 r : ℝ) :
    Z4 B0 B1 B2 B3 B4 L0 L1 L2 L3 r-Z4 A0 A1 A2 A3 A4 L0 L1 L2 L3 r =
    Z4 (B0-A0) (B1-A1) (B2-A2) (B3-A3) (B4-A4) L0 L1 L2 L3 r := by
  unfold Z4
  ring

private theorem poly4_sub (A0 A1 A2 A3 A4 B0 B1 B2 B3 B4 r : ℝ) :
    poly4 B0 B1 B2 B3 B4 r-poly4 A0 A1 A2 A3 A4 r=
    poly4 (B0-A0) (B1-A1) (B2-A2) (B3-A3) (B4-A4) r := by
  unfold poly4
  ring

private theorem quartic_eq_poly4 (a b c T r : ℝ) :
    quartic a b c T r=poly4 (f0 a b c T) (f1 a b c T) (f2 a b c T) (f3 a b c T) (f4 a b c T) r := by
  rw [quartic_eval]
  unfold poly4
  ring

private theorem elim_product (K C0 C1 L0 L1 J0 J1 r : ℝ) :
    -4*K^3*(C0*L0*J0)+
      (-4*K^3*(C0*L0*J1+C0*L1*J0+C1*L0*J0))*r^1+
      (-4*K^3*(C0*L1*J1+C1*L0*J1+C1*L1*J0))*r^2+
      (-4*K^3*(C1*L1*J1))*r^3 =
    -4*K^3*(-(C0+r*C1))*(-(L0+r*L1))*(J0+r*J1) := by
  ring

set_option maxHeartbeats 0 in
private theorem elim_factor (a b c r : ℝ) :
    elimZ a b c 0 r*(quartic a b c 1 r-quartic a b c 0 r)-
      (elimZ a b c 1 r-elimZ a b c 0 r)*quartic a b c 0 r =
    -4*(a+b+c)^3*(-crC a b c r)*(-crL a b c r)*Jlin a b c r := by
  simp only [elimZ_eq_Z4,quartic_eq_poly4]
  rw [Z4_sub,poly4_sub,bezout4]
  rw [elim_coeff0,elim_coeff1,elim_coeff2,elim_coeff3]
  have hc : crC a b c r=crC a b c 0+r*(crC a b c 1-crC a b c 0) := by
    unfold crC crS crL
    ring
  have hl : crL a b c r=crL a b c 0+r*(crL a b c 1-crL a b c 0) := by
    unfold crL
    ring
  have hj : Jlin a b c r=Jlin a b c 0+r*(Jlin a b c 1-Jlin a b c 0) := by
    unfold Jlin
    ring
  rw [hc,hl,hj]
  exact elim_product _ _ _ _ _ _ _ _

private theorem three_root_factor (a b c T u v w : ℝ)
    (hf4 : f4 a b c T≠0)
    (huv : u≠v) (huw : u≠w) (hvw : v≠w)
    (hu : quartic a b c T u=0) (hv : quartic a b c T v=0) (hw : quartic a b c T w=0) :
    ∃ r : ℝ, (∀ z, quartic a b c T z=f4 a b c T*(z-u)*(z-v)*(z-w)*(z-r)) ∧
      q2 a b c T r= -f4 a b c T*(u+v+w) ∧
      q1 a b c T r=f4 a b c T*(u*v+u*w+v*w) ∧
      q0 a b c T r= -f4 a b c T*(u*v*w) := by
  let r := -f3 a b c T/f4 a b c T-u-v-w
  have hr : f4 a b c T*(u+v+w+r)+f3 a b c T=0 := by
    dsimp [r]
    field_simp [hf4] <;> ring
  let A := f0 a b c T-f4 a b c T*u*v*w*r
  let B := f1 a b c T+f4 a b c T*(u*v*w+r*(u*v+u*w+v*w))
  let C := f2 a b c T-f4 a b c T*(u*v+u*w+v*w+r*(u+v+w))
  have he (z : ℝ) : quartic a b c T z-f4 a b c T*(z-u)*(z-v)*(z-w)*(z-r)=A+B*z+C*z^2 := by
    rw [quartic_eval]
    dsimp [A,B,C]
    linear_combination z^3*hr
  have hU : A+B*u+C*u^2=0 := by simpa [hu] using (he u).symm
  have hV : A+B*v+C*v^2=0 := by simpa [hv] using (he v).symm
  have hW : A+B*w+C*w^2=0 := by simpa [hw] using (he w).symm
  have hUV : (u-v)*(B+C*(u+v))=0 := by linear_combination hU-hV
  have hUW : (u-w)*(B+C*(u+w))=0 := by linear_combination hU-hW
  have eUV := (mul_eq_zero.mp hUV).resolve_left (sub_ne_zero.mpr huv)
  have eUW := (mul_eq_zero.mp hUW).resolve_left (sub_ne_zero.mpr huw)
  have hzC : C=0 := by
    have h : (v-w)*C=0 := by linear_combination eUV-eUW
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hvw)
  have hzB : B=0 := by simpa [hzC] using eUV
  have hzA : A=0 := by simpa [hzC,hzB] using hU
  have hq2 : q2 a b c T r= -f4 a b c T*(u+v+w) := by
    unfold q2
    linear_combination hr
  have hq1 : q1 a b c T r=f4 a b c T*(u*v+u*w+v*w) := by
    unfold q1
    rw [hq2]
    dsimp [C] at hzC
    linear_combination hzC
  have hq0 : q0 a b c T r= -f4 a b c T*(u*v*w) := by
    unfold q0
    rw [hq1]
    dsimp [B] at hzB
    linear_combination hzB
  refine ⟨r,?_,hq2,hq1,hq0⟩
  intro z
  have hh := he z
  rw [hzA,hzB,hzC] at hh
  have hz : quartic a b c T z-f4 a b c T*(z-u)*(z-v)*(z-w)*(z-r)=0 := by simpa using hh
  exact sub_eq_zero.mp hz

private theorem bracket_nonneg {l h r : ℝ} (hlh : l<h) (hn : ¬(l<r ∧ r<h)) :
    0≤(l-r)*(h-r) := by
  by_cases hrl : r≤l
  · exact mul_nonneg (sub_nonneg.mpr hrl) (sub_nonneg.mpr (le_trans hrl hlh.le))
  · have hlr : l<r := lt_of_not_ge hrl
    have hhr : h≤r := le_of_not_gt (fun hrh=>hn ⟨hlr,hrh⟩)
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hlr.le) (sub_nonpos.mpr hhr)

private theorem forbidden_missing (a b c T u v w r : ℝ)
    (ha : 0<a) (hab : a<b) (hbc : b<c) (hT : 0<T)
    (fac : ∀ z, quartic a b c T z=f4 a b c T*(z-u)*(z-v)*(z-w)*(z-r))
    (hU : ∃ A : ℝ, crC a b c u=A^2*crS a b c u)
    (hV : ∃ A : ℝ, crC a b c v=A^2*crS a b c v)
    (hW : ∃ A : ℝ, crC a b c w=A^2*crS a b c w) :
    crC a b c r<0 ∧ 0<crL a b c r ∧ 0<Jlin a b c r := by
  let x := b-a
  let y := c-b
  let K := a+b+c
  have hx : 0<x := sub_pos.mpr hab
  have hy : 0<y := sub_pos.mpr hbc
  have hb : 0<b := lt_trans ha hab
  have hc : 0<c := lt_trans hb hbc
  have hK : 0<K := by dsimp [K]; positivity
  have hd1 : 0<2*x+y := by positivity
  have hd2 : 0<c1 a b c := by
    unfold c1
    have e : b^3-a^3=(b-a)*(b^2+b*a+a^2) := by ring
    have f : c^3-a^3=(c-a)*(c^2+c*a+a^2) := by ring
    rw [show b^3+c^3-2*a^3=(b^3-a^3)+(c^3-a^3) by ring,e,f]
    exact add_pos (mul_pos (sub_pos.mpr hab) (by positivity))
      (mul_pos (sub_pos.mpr (lt_trans hab hbc)) (by positivity))
  let s := (y-x)/(2*x+y)
  let q := -c0 a b c/c1 a b c
  have hqdiff : (q-s)*(2*x+y)*c1 a b c=3*x*y*(x+y)*K := by
    dsimp [s,q]
    field_simp [hd1.ne',hd2.ne'] <;> dsimp [x,y,K,c0,c1] <;> ring
  have hsq : s<q := by
    by_contra! hn
    have hbad := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn) hd1.le) hd2.le
    rw [hqdiff] at hbad
    exact (not_lt_of_ge hbad) (by positivity)
  have hSf (z : ℝ) : crS a b c z=K^2*(2*x+y)*(z-s) := by
    unfold crS
    dsimp [s,K]
    field_simp [hd1.ne'] <;> dsimp [x,y] <;> ring
  have hCf (z : ℝ) : crC a b c z=c1 a b c*(z-q) := by
    unfold crC crS crL
    dsimp [q]
    field_simp [hd2.ne'] <;> unfold c0 c1 <;> ring
  have no_actual (z : ℝ) (hz : ∃ A : ℝ, crC a b c z=A^2*crS a b c z) :
      ¬(s<z ∧ z<q) := by
    rintro ⟨hsz,hzq⟩
    obtain ⟨A,hA⟩ := hz
    have hS : 0<crS a b c z := by
      rw [hSf]
      exact mul_pos (mul_pos (sq_pos_of_pos hK) hd1) (sub_pos.mpr hsz)
    have hC : crC a b c z<0 := by rw [hCf]; exact mul_neg_of_pos_of_neg hd2 (sub_neg.mpr hzq)
    rw [hA] at hC
    exact (not_lt_of_ge (mul_nonneg (sq_nonneg _) hS.le)) hC
  have hsF : quartic a b c T s<0 := by
    have he : quartic a b c T s= -12*T*x^2*y^2*(x+y)^2*K^4/(2*x+y)^4 := by
      unfold quartic crC crS crL crM crD crN
      dsimp [s,K]
      field_simp [hd1.ne'] <;> dsimp [x,y] <;> ring
    rw [he]
    apply div_neg_of_neg_of_pos
    · have hp : 0<12*T*x^2*y^2*(x+y)^2*K^4 := by positivity
      linarith only [hp]
    · positivity
  have hMq : crM a b c q=3*x*y*(x+y)*K^2*(a^2*b+a^2*c+a*b^2+a*c^2+b^2*c+b*c^2)/(c1 a b c)^2 := by
    unfold crM
    dsimp [q,K]
    field_simp [hd2.ne'] <;> dsimp [x,y,c0,c1] <;> ring
  have hMp : 0<crM a b c q := by rw [hMq]; positivity
  have hqF : 0<quartic a b c T q := by
    simp only [quartic,hCf q,sub_self,mul_zero,zero_mul,add_zero]
    positivity
  have hr : s<r ∧ r<q := by
    by_contra hn
    have hp : 0≤quartic a b c T s*quartic a b c T q := by
      rw [fac s,fac q]
      have he : (f4 a b c T*(s-u)*(s-v)*(s-w)*(s-r))*
          (f4 a b c T*(q-u)*(q-v)*(q-w)*(q-r))=
          (f4 a b c T)^2*((s-u)*(q-u))*((s-v)*(q-v))*((s-w)*(q-w))*((s-r)*(q-r)) := by ring
      rw [he]
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _)
        (bracket_nonneg hsq (no_actual u hU))) (bracket_nonneg hsq (no_actual v hV)))
        (bracket_nonneg hsq (no_actual w hW))) (bracket_nonneg hsq hn)
    exact (not_lt_of_ge hp) (mul_neg_of_neg_of_pos hsF hqF)
  have hSr : 0<crS a b c r := by
    rw [hSf]
    exact mul_pos (mul_pos (sq_pos_of_pos hK) hd1) (sub_pos.mpr hr.1)
  have hCr : crC a b c r<0 := by rw [hCf]; exact mul_neg_of_pos_of_neg hd2 (sub_neg.mpr hr.2)
  have hLr : 0<crL a b c r := by unfold crC at hCr; linarith only [hSr,hCr]
  let den := 6*a^2*x+3*a^2*y+6*a*x^2+6*a*x*y+3*a*y^2+2*x^3+3*x^2*y+3*x*y^2+y^3
  have hden : 0<den := by dsimp [den]; positivity
  have hJq : Jlin a b c q=x*y*(x+y)*K*(den+3*a^3)/den := by
    unfold Jlin
    dsimp [q,K]
    field_simp [hden.ne',hd2.ne'] <;> dsimp [den,x,y,c0,c1] <;> ring
  have hJqp : 0<Jlin a b c q := by rw [hJq]; positivity
  have hJcoef : 0<a*((b^3+c^3)-a^2*(b+c)) := by
    have hbb : b^2-a^2>0 := by nlinarith only [mul_pos (sub_pos.mpr hab) (add_pos hb ha)]
    have hcc : c^2-a^2>0 := by nlinarith only [mul_pos (sub_pos.mpr (lt_trans hab hbc)) (add_pos hc ha)]
    rw [show b^3+c^3-a^2*(b+c)=b*(b^2-a^2)+c*(c^2-a^2) by ring]
    positivity
  have hJdiff : Jlin a b c r-Jlin a b c q=a*(b^3+c^3-a^2*(b+c))*(q-r) := by unfold Jlin; ring
  have hJr : 0<Jlin a b c r := by
    have hp := mul_pos hJcoef (sub_pos.mpr hr.2)
    linarith only [hp,hJdiff,hJqp]
  exact ⟨hCr,hLr,hJr⟩

/-- The literal nonzero reciprocal chart for three relative phases
with positive distinct slopes is impossible. This consumes the
actual unit and alpha-correlation supplier, with the actual cotangent
relative-product expressions; no numeric root approximation. -/
theorem actual_sorted_positive_reciprocal_obstruction
    (a b c h sx sy sz u v w : ℝ)
    (ha : 0<a) (hab : a<b) (hbc : b<c) (hh : 0<h)
    (hsx : sx≠0) (hsy : sy≠0) (hsz : sz≠0)
    (hu : u≠0) (hv : v≠0) (hw : w≠0)
    (hu1 : u≠ -1) (hv1 : v≠ -1) (hw1 : w≠ -1)
    (huv : u≠v) (huw : u≠w) (hvw : v≠w)
    (hU : reciprocalChart (scaled sx u) (cot sx sy sz u v w 1 1 (-1)) (slope h a b c))
    (hV : reciprocalChart (scaled sy v) (cot sx sy sz u v w 1 (-1) (-1)) (slope h a b c))
    (hW : reciprocalChart (scaled sz w) (cot sx sy sz u v w 1 (-1) 1) (slope h a b c)) :
    False := by
  have hk : 0<a+b+c := by have hb := lt_trans ha hab; have hc := lt_trans hb hbc; positivity
  have ve (f : Fin 3→ℝ) : vec (f 0) (f 1) (f 2)=f := by
    funext i
    fin_cases i <;> norm_num [vec]
  have hRoot (s u : ℝ) (f : Fin 3→ℝ) (hs : s≠0) (hu : u≠0) (hu1 : u≠ -1)
      (hc : reciprocalChart (scaled s u) f (slope h a b c)) :=
    chart_root a b c h s u (f 0) (f 1) (f 2) hh.ne' hk.ne' hs hu hu1 (by rwa [ve f])
  obtain ⟨hFu,hAu⟩ := hRoot sx u _ hsx hu hu1 hU
  obtain ⟨hFv,hAv⟩ := hRoot sy v _ hsy hv hv1 hV
  obtain ⟨hFw,hAw⟩ := hRoot sz w _ hsz hw hw1 hW
  have hsym := actual_symT a b c h sx sy sz u v w hh.ne' hsx hsy hsz hu hv hw hu1 hv1 hw1 huv huw hvw hU hV hW
  have hf4 := f4_neg a b c (h^2) ha hab hbc (sq_pos_of_pos hh)
  obtain ⟨r,fac,e2,e1,e0⟩ := three_root_factor a b c (h^2) u v w hf4.ne huv huw hvw hFu hFv hFw
  have hFr : quartic a b c (h^2) r=0 := by rw [fac r]; ring
  have hZ : elimZ a b c (h^2) r=0 := by
    unfold elimZ
    rw [e0,e1,e2]
    unfold symT at hsym
    linear_combination f4 a b c (h^2)*hsym
  have hAffZ : elimZ a b c (h^2) r=elimZ a b c 0 r+h^2*(elimZ a b c 1 r-elimZ a b c 0 r) := by
    unfold elimZ q0 q1 q2 f1 f2 f3 f4 c0 c1 m0 m1 m2 g0 g1 g2 g3
    ring
  have hAffF : quartic a b c (h^2) r=quartic a b c 0 r+h^2*(quartic a b c 1 r-quartic a b c 0 r) := by
    unfold quartic
    ring
  rw [hAffZ] at hZ
  rw [hAffF] at hFr
  have he : elimZ a b c 0 r*(quartic a b c 1 r-quartic a b c 0 r)-
      (elimZ a b c 1 r-elimZ a b c 0 r)*quartic a b c 0 r=0 := by
    linear_combination (quartic a b c 1 r-quartic a b c 0 r)*hZ-
      (elimZ a b c 1 r-elimZ a b c 0 r)*hFr
  rw [elim_factor] at he
  obtain ⟨hC,hL,hJ⟩ := forbidden_missing a b c (h^2) u v w r ha hab hbc (sq_pos_of_pos hh) fac hAu hAv hAw
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-4:ℝ)≠0) (pow_ne_zero 3 hk.ne')) (neg_ne_zero.mpr hC.ne)) (neg_ne_zero.mpr hL.ne')) hJ.ne') he

#print axioms actual_sorted_positive_reciprocal_obstruction
end D5.S3.Quantum.FourierCircuit.KramersPositiveReciprocalObstruction
