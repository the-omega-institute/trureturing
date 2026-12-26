/- GID: D5/S3/Quantum/FourierCircuit/KramersAffineYObstruction
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/KramersAffineYObstruction
   mirror-E: none(waiver:exact-physical-normalized-mean-covariance)
   anchors: []
   utility: none
   digest: Actual scaled quaternionic Fourier rows exclude affine collinearity of the relative Y projection at equal offset and unequal covariance magnitudes. -/
import Mathlib.Algebra.Quaternion
import D5.S3.Quantum.FourierCircuit.KramersProportionalReciprocal
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Actual three-row physical coordinates in the mixed-root slope-one
normalization. Incident complex components are multiplied by sqrt(6),
and the actual relative quaternion components by 6. The full frame
gauge reduction and the prior exclusion of equal covariance magnitudes
are separate written theorems; the row, Fourier, norm and relative
projection calculations here are native. -/
noncomputable section
open scoped Quaternion ComplexConjugate
set_option autoImplicit false
namespace D5.S3.Quantum.FourierCircuit.KramersAffineYObstruction
open D5.S3.Quantum.FourierCircuit.KramersProportionalReciprocal (lineDet)

private abbrev H := ℍ[ℝ]

/-- The literal normalized real three-row mean. -/
def mean (x : Fin 3 → ℝ) : ℝ := (x 0+x 1+x 2)/3

/-- One literal normalized nonconstant Fourier coefficient of a real
three-row sequence; the other coefficient is its conjugate. -/
def mode (x : Fin 3 → ℝ) : ℂ :=
  ⟨(2*x 0-x 1-x 2)/6,Real.sqrt 3*(x 1-x 2)/6⟩

/-- All three literal normalized complex Fourier squared magnitudes. -/
def flatPair (x y : Fin 3 → ℝ) (mass : ℝ) : Prop :=
  Complex.normSq (⟨mean x,mean y⟩ : ℂ)=mass ∧
  Complex.normSq (mode x+Complex.I*mode y)=mass ∧
  Complex.normSq (conj (mode x)+Complex.I*conj (mode y))=mass

private theorem mean_const (a : ℝ) : mean (fun _ => a)=a := by
  unfold mean
  ring
private theorem mode_const (a : ℝ) : mode (fun _ => a)=0 := by
  apply Complex.ext <;> simp [mode] <;> ring
private theorem mode_add (x y : Fin 3 → ℝ) :
    mode (fun i => x i+y i)=mode x+mode y := by
  apply Complex.ext <;> simp [mode] <;> ring
private theorem mode_linear4 (a b c d : ℝ) (x y z w : Fin 3 → ℝ) :
    mode (fun i => a*x i+b*y i-c*z i-d*w i)=
      (a:ℂ)*mode x+(b:ℂ)*mode y-(c:ℂ)*mode z-(d:ℂ)*mode w := by
  apply Complex.ext <;> simp [mode,Complex.mul_re,Complex.mul_im] <;> ring

private theorem mode_square (x : Fin 3 → ℝ) :
    mode (fun i => x i^2)=2*(mean x:ℂ)*mode x+conj ((mode x)^2) := by
  have hs : (Real.sqrt 3)^2=(3:ℝ) := Real.sq_sqrt (by norm_num)
  apply Complex.ext
  · simp [mode,mean,pow_two,Complex.mul_re,Complex.mul_im,
      Complex.conj_re,Complex.conj_im]
    linear_combination (x 1-x 2)^2/36*hs
  · simp [mode,mean,pow_two,Complex.mul_re,Complex.mul_im,
      Complex.conj_re,Complex.conj_im] <;> ring

/-- Equality of the two literal nonconstant complex Fourier squared
magnitudes forces the two real coordinate profiles to have zero
oriented affine area. Uses the existing protected line determinant. -/
theorem flatPair_line (x y : Fin 3 → ℝ) (mass : ℝ)
    (h : flatPair x y mass) : lineDet x y=0 := by
  have hh := h.2.1.trans h.2.2.symm
  simp [mode,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
    Complex.conj_re,Complex.conj_im] at hh
  have he : Real.sqrt 3*lineDet x y=0 := by
    unfold lineDet
    linear_combination -(9/2:ℝ)*hh
  exact (mul_eq_zero.mp he).resolve_left (Real.sqrt_ne_zero'.2 (by norm_num))

/-- The scaled physical incident row, in the actual slope-one gauge.
Its complex components are x-i*t and s+i*y. -/
def scaledRow (x y : Fin 3 → ℝ) (s t : ℝ) (i : Fin 3) : H :=
  ⟨x i,-t,s,y i⟩

/-- Literal physical incident unit and Fourier-flat data after multiplying
each complex entry by sqrt(6). -/
structure Incident where
  x : Fin 3 → ℝ
  y : Fin 3 → ℝ
  s : ℝ
  t : ℝ
  row_norm : ∀ i,Quaternion.normSq (scaledRow x y s t i)=6
  alpha_flat : flatPair x (fun _ => -t) 1
  beta_flat : flatPair (fun _ => s) y 1

/-- Actual covariance of the two centered real Fourier coefficients. -/
def covariance (D : Incident) : ℝ := (conj (mode D.x)*mode D.y).re

/-- The literal scaled relative quaternion. -/
def relative (U V : Incident) (i : Fin 3) : H :=
  star (scaledRow U.x U.y U.s U.t i)*scaledRow V.x V.y V.s V.t i

private theorem mean_gates (D : Incident) :
    D.t^2=1-(mean D.x)^2 ∧ D.s^2=1-(mean D.y)^2 := by
  have ha := D.alpha_flat.1
  have hb := D.beta_flat.1
  rw [mean_const] at ha hb
  simp [Complex.normSq_apply] at ha hb
  constructor <;> nlinarith

private theorem mode_gates (D : Incident) :
    Complex.normSq (mode D.x)=1 ∧ Complex.normSq (mode D.y)=1 := by
  have ha := D.alpha_flat.2.1
  have hb := D.beta_flat.2.1
  rw [mode_const,mul_zero,add_zero] at ha
  rw [mode_const,zero_add,Complex.normSq_mul] at hb
  simp at hb
  exact ⟨ha,hb⟩

private theorem row_invariant (D : Incident) (i : Fin 3) :
    D.x i^2+D.y i^2=6-D.s^2-D.t^2 := by
  have h := D.row_norm i
  simp [scaledRow,Quaternion.normSq_def'] at h
  nlinarith

private theorem incident_harmonic (D : Incident) :
    2*(mean D.x:ℂ)*mode D.x+2*(mean D.y:ℂ)*mode D.y+
      conj ((mode D.x)^2+(mode D.y)^2)=0 := by
  have hfun : (fun i => D.x i^2+D.y i^2)=
      (fun _ => 6-D.s^2-D.t^2) := by
    funext i
    exact row_invariant D i
  have h := congrArg mode hfun
  rw [mode_const,mode_add,mode_square,mode_square] at h
  simp only [map_add]
  linear_combination h

private theorem norm_linear (P Q : ℂ) (a b : ℝ)
    (hP : Complex.normSq P=1) (hQ : Complex.normSq Q=1) :
    Complex.normSq ((a:ℂ)*P+(b:ℂ)*Q)=
      a^2+b^2+2*a*b*(conj P*Q).re := by
  simp [Complex.normSq_apply] at hP hQ
  simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
    Complex.conj_re,Complex.conj_im]
  linear_combination a^2*hP+b^2*hQ

/-- The scaled actual mean/covariance identity forced by unit physical
rows and all incident component Fourier magnitudes. -/
theorem actual_mean_covariance (D : Incident) :
    (mean D.x)^2+(mean D.y)^2+
      2*covariance D*mean D.x*mean D.y=(covariance D)^2 := by
  let P := mode D.x
  let Q := mode D.y
  let a := mean D.x
  let b := mean D.y
  let C := covariance D
  obtain ⟨hP,hQ⟩ := mode_gates D
  change Complex.normSq P=1 at hP
  change Complex.normSq Q=1 at hQ
  have h := incident_harmonic D
  change 2*(a:ℂ)*P+2*(b:ℂ)*Q+conj (P^2+Q^2)=0 at h
  have hC : ((2*C:ℝ):ℂ)=conj P*Q+P*conj Q := by
    change ((2*(conj P*Q).re:ℝ):ℂ)=_
    apply Complex.ext <;>
      simp [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im] <;> ring
  have hPc : P*conj P=1 := by rw [Complex.mul_conj,hP] <;> norm_num
  have hQc : Q*conj Q=1 := by rw [Complex.mul_conj,hQ] <;> norm_num
  have hsum : P^2+Q^2=((2*C:ℝ):ℂ)*(P*Q) := by
    rw [hC]
    symm
    calc
      _ = Q^2*(P*conj P)+P^2*(Q*conj Q) := by ring
      _ = _ := by simp [hPc,hQc,add_comm]
  have he : (2:ℂ)*((a:ℂ)*P+(b:ℂ)*Q)= -conj (P^2+Q^2) := by
    linear_combination h
  have hn := congrArg Complex.normSq he
  simp only [Complex.normSq_mul,Complex.normSq_neg,Complex.normSq_conj,hsum,hP,hQ,mul_one] at hn
  rw [norm_linear P Q a b hP hQ] at hn
  change Complex.normSq (2:ℂ)*(a^2+b^2+2*a*b*C)=
    Complex.normSq ((2*C:ℝ):ℂ) at hn
  simp [Complex.normSq_apply] at hn
  change a^2+b^2+2*C*a*b=C^2
  nlinarith

private theorem relative_unit (U V : Incident) (i : Fin 3) :
    Quaternion.normSq (relative U V i)=36 := by
  unfold relative
  rw [map_mul,Quaternion.normSq_star,U.row_norm,V.row_norm] <;> norm_num

private theorem relative_y_re (U V : Incident) (i : Fin 3) :
    (relative U V i).imJ=V.s*U.x i+V.t*U.y i-U.s*V.x i-U.t*V.y i := by
  simp [relative,scaledRow,Quaternion.imJ_mul,Quaternion.re_star,
    Quaternion.imI_star,Quaternion.imJ_star,Quaternion.imK_star] <;> ring

private theorem relative_y_im (U V : Incident) (i : Fin 3) :
    -(relative U V i).imI=V.t*U.x i-V.s*U.y i-U.t*V.x i+U.s*V.y i := by
  simp [relative,scaledRow,Quaternion.imI_mul,Quaternion.re_star,
    Quaternion.imI_star,Quaternion.imJ_star,Quaternion.imK_star]
  <;> ring

private theorem line_projection_constant (w : Fin 3 → H)
    (hunit : ∀ i,Quaternion.normSq (w i)=36)
    (hd : ∀ i j,i≠j → w i≠w j)
    (hab : lineDet (fun i => (w i).re) (fun i => (w i).imI)=0)
    (hcd : lineDet (fun i => (w i).imJ) (fun i => (w i).imK)=0)
    (hcb : lineDet (fun i => (w i).imJ) (fun i => (w i).imI)=0) :
    (∀ i,(w i).imI=(w 0).imI) ∨ (∀ i,(w i).imJ=(w 0).imJ) := by
  let a : Fin 3 → ℝ := fun i => (w i).re
  let b : Fin 3 → ℝ := fun i => (w i).imI
  let c : Fin 3 → ℝ := fun i => (w i).imJ
  let d : Fin 3 → ℝ := fun i => (w i).imK
  change lineDet a b=0 at hab
  change lineDet c d=0 at hcd
  change lineDet c b=0 at hcb
  change (∀ i,b i=b 0) ∨ (∀ i,c i=c 0)
  by_cases hb1 : b 1=b 0
  · by_cases hb2 : b 2=b 0
    · left
      intro i
      fin_cases i <;> first | rfl | exact hb1 | exact hb2
    · have hc1 : c 1=c 0 := by
        unfold lineDet at hcb
        rw [hb1,sub_self,mul_zero,sub_zero] at hcb
        exact sub_eq_zero.mp ((mul_eq_zero.mp hcb).resolve_right (sub_ne_zero.mpr hb2))
      by_cases hc2 : c 2=c 0
      · right
        intro i
        fin_cases i <;> first | rfl | exact hc1 | exact hc2
      · have ha1 : a 1=a 0 := by
          unfold lineDet at hab
          rw [hb1,sub_self,mul_zero,sub_zero] at hab
          exact sub_eq_zero.mp ((mul_eq_zero.mp hab).resolve_right (sub_ne_zero.mpr hb2))
        have hd1 : d 1=d 0 := by
          unfold lineDet at hcd
          rw [hc1,sub_self,zero_mul,zero_sub,neg_eq_zero] at hcd
          exact sub_eq_zero.mp ((mul_eq_zero.mp hcd).resolve_left (sub_ne_zero.mpr hc2))
        exfalso
        apply hd 1 0 (by decide)
        ext <;> first | exact ha1 | exact hb1 | exact hc1 | exact hd1
  · by_cases hc1 : c 1=c 0
    · have hc2 : c 2=c 0 := by
        unfold lineDet at hcb
        rw [hc1,sub_self,zero_mul,zero_sub,neg_eq_zero] at hcb
        exact sub_eq_zero.mp ((mul_eq_zero.mp hcb).resolve_right (sub_ne_zero.mpr hb1))
      right
      intro i
      fin_cases i <;> first | rfl | exact hc1 | exact hc2
    · let r := (b 2-b 0)/(b 1-b 0)
      have hr : b 2-b 0=r*(b 1-b 0) := by
        dsimp [r]
        field_simp [sub_ne_zero.mpr hb1]
      have ha2 : a 2-a 0=r*(a 1-a 0) := by
        have hh : (b 1-b 0)*(a 2-a 0-r*(a 1-a 0))=0 := by
          unfold lineDet at hab
          linear_combination -hab+(a 1-a 0)*hr
        exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hb1))
      have hc2 : c 2-c 0=r*(c 1-c 0) := by
        have hh : (b 1-b 0)*(c 2-c 0-r*(c 1-c 0))=0 := by
          unfold lineDet at hcb
          linear_combination -hcb+(c 1-c 0)*hr
        exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hb1))
      have hd2 : d 2-d 0=r*(d 1-d 0) := by
        have hh : (c 1-c 0)*(d 2-d 0-r*(d 1-d 0))=0 := by
          unfold lineDet at hcd
          linear_combination hcd+(d 1-d 0)*hc2
        exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hc1))
      have haeq : a 2=a 0+r*(a 1-a 0) := by linarith
      have hbeq : b 2=b 0+r*(b 1-b 0) := by linarith
      have hceq : c 2=c 0+r*(c 1-c 0) := by linarith
      have hdeq : d 2=d 0+r*(d 1-d 0) := by linarith
      have h0 : a 0^2+b 0^2+c 0^2+d 0^2=36 := by
        simpa [a,b,c,d,Quaternion.normSq_def'] using hunit 0
      have h1 : a 1^2+b 1^2+c 1^2+d 1^2=36 := by
        simpa [a,b,c,d,Quaternion.normSq_def'] using hunit 1
      have h2 : a 2^2+b 2^2+c 2^2+d 2^2=36 := by
        simpa [a,b,c,d,Quaternion.normSq_def'] using hunit 2
      rw [haeq,hbeq,hceq,hdeq] at h2
      let D := (a 1-a 0)^2+(b 1-b 0)^2+(c 1-c 0)^2+(d 1-d 0)^2
      have hD : 0<D := by
        dsimp [D]
        have hp := sq_pos_of_ne_zero (sub_ne_zero.mpr hb1)
        nlinarith [sq_nonneg (a 1-a 0),sq_nonneg (c 1-c 0),sq_nonneg (d 1-d 0)]
      have hz : r*(r-1)*D=0 := by
        dsimp [D]
        linear_combination h2-r*h1+(r-1)*h0
      have hz' := (mul_eq_zero.mp hz).resolve_right (ne_of_gt hD)
      exfalso
      rcases mul_eq_zero.mp hz' with h | h
      · apply hd 2 0 (by decide)
        rw [h,zero_mul,add_zero] at haeq hbeq hceq hdeq
        ext <;> first | exact haeq | exact hbeq | exact hceq | exact hdeq
      · have hr1 := sub_eq_zero.mp h
        apply hd 2 1 (by decide)
        rw [hr1,one_mul] at haeq hbeq hceq hdeq
        have a1 : a 2=a 1 := by linarith
        have b1 : b 2=b 1 := by linarith
        have c1 : c 2=c 1 := by linarith
        have d1 : d 2=d 1 := by linarith
        ext <;> first | exact a1 | exact b1 | exact c1 | exact d1

private theorem covariance_impossible (M C E n k S T : ℝ)
    (hM : 0<M) (hM2 : M<2)
    (hC0 : C≠0) (hE0 : E≠0) (hC1 : C^2<1) (hE1 : E^2<1)
    (hneq : C^2≠E^2)
    (hn : M+2*C*n=C^2) (hk : M+2*E*k=E^2)
    (hS : S=1-M+n^2) (hT : T=1-M+k^2)
    (hS0 : 0≤S) (hcross : C^2*T=E^2*S) : False := by
  have hn' : n=(C^2-M)/(2*C) := (eq_div_iff (mul_ne_zero (by norm_num) hC0)).2 (by linear_combination hn)
  have hk' : k=(E^2-M)/(2*E) := (eq_div_iff (mul_ne_zero (by norm_num) hE0)).2 (by linear_combination hk)
  have he : 4*C^2*E^2*(C^2*T-E^2*S)=
      (C^2-E^2)*((4-6*M)*C^2*E^2+M^2*(C^2+E^2)) := by
    rw [hS,hT,hn',hk']
    field_simp [hC0,hE0] <;> ring
  rw [hcross,sub_self,mul_zero] at he
  have hz := (mul_eq_zero.mp he.symm).resolve_left (sub_ne_zero.mpr hneq)
  have hCpos := sq_pos_of_ne_zero hC0
  have hEpos := sq_pos_of_ne_zero hE0
  have hCne := ne_of_gt hCpos
  have hEne := ne_of_gt hEpos
  have hrec : 6*M-4=M^2/C^2+M^2/E^2 := by
    field_simp [hC0,hE0,hCne,hEne]
    linear_combination -hz
  have hmC : M^2<M^2/C^2 := (lt_div_iff₀ hCpos).2 (by
    simpa using mul_lt_mul_of_pos_left hC1 (pow_pos hM 2))
  have hmE : M^2<M^2/E^2 := (lt_div_iff₀ hEpos).2 (by
    simpa using mul_lt_mul_of_pos_left hE1 (pow_pos hM 2))
  have hM1 : 1<M := by
    by_contra! hh
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hM2.le)]
  have hs' : 4*S=C^2+4-6*M+M^2/C^2 := by
    rw [hS,hn']
    field_simp [hC0] <;> ring
  have hs'' : 4*S=C^2-M^2/E^2 := by linarith
  have hMdiv : 1<M^2/E^2 := (lt_div_iff₀ hEpos).2 (by nlinarith [sq_nonneg (M-1)])
  linarith

/-- In the actual normalized slope-one relative quaternion chart,
physical Fourier-flat incident rows with equal strict-intermediate
offsets and unequal nonzero covariance magnitudes cannot have an
affinely collinear relative Y projection. The covariance inequality
is the residual condition delivered by the separately written
unordered mean-magnitude exclusion. -/
theorem actual_equal_offset_Y_noncollinear (U V : Incident)
    (hoff : U.s^2+U.t^2=V.s^2+V.t^2)
    (hlo : 0<U.s^2+U.t^2) (hhi : U.s^2+U.t^2<2)
    (hC1 : (covariance U)^2<1) (hE1 : (covariance V)^2<1)
    (hneq : (covariance U)^2≠(covariance V)^2)
    (hd : ∀ i j,i≠j → relative U V i≠relative U V j)
    (ha : flatPair (fun i => (relative U V i).re)
      (fun i => (relative U V i).imI) 6)
    (hb : flatPair (fun i => (relative U V i).imJ)
      (fun i => (relative U V i).imK) 6) :
    lineDet (fun i => (relative U V i).imJ)
      (fun i => (relative U V i).imI)≠0 := by
  intro hyline
  let P := mode U.x
  let Q := mode U.y
  let R := mode V.x
  let T := mode V.y
  let C := covariance U
  let E := covariance V
  let a := mean U.x
  let b := mean U.y
  let c := mean V.x
  let e := mean V.y
  let M := a^2+b^2
  obtain ⟨hsU,htU⟩ := mean_gates U
  obtain ⟨hsV,htV⟩ := mean_gates V
  change U.t^2=1-a^2 at hsU
  change U.s^2=1-b^2 at htU
  change V.t^2=1-c^2 at hsV
  change V.s^2=1-e^2 at htV
  have hM : 0<M := by dsimp [M]; linarith
  have hM2 : M<2 := by dsimp [M]; linarith
  have hMV : c^2+e^2=M := by dsimp [M]; linarith
  have hCU := actual_mean_covariance U
  have hEV := actual_mean_covariance V
  change M+2*C*a*b=C^2 at hCU
  change c^2+e^2+2*E*c*e=E^2 at hEV
  rw [hMV] at hEV
  have hC : C≠0 := by
    intro hz
    rw [hz] at hCU
    norm_num at hCU
    exact (ne_of_gt hM) hCU
  have hE : E≠0 := by
    intro hz
    rw [hz] at hEV
    norm_num at hEV
    exact (ne_of_gt hM) hEV
  obtain ⟨hP,hQ⟩ := mode_gates U
  obtain ⟨hR,hT⟩ := mode_gates V
  have hpa := flatPair_line _ _ 6 ha
  have hpb := flatPair_line _ _ 6 hb
  have hconst := line_projection_constant (relative U V) (relative_unit U V) hd hpa hpb hyline
  have hcross : C^2*(V.s*V.t)^2=E^2*(U.s*U.t)^2 := by
    have heq : V.s*V.t*C=U.s*U.t*E := by
      rcases hconst with hi | hj
      · have hfun : (fun i => -(relative U V i).imI)=
            (fun _ => -(relative U V 0).imI) := by
          funext i
          rw [hi i]
        have hmode := congrArg mode hfun
        rw [mode_const] at hmode
        have hf : (fun i => -(relative U V i).imI)=
            (fun i => V.t*U.x i-V.s*U.y i-U.t*V.x i+U.s*V.y i) := by
          funext i
          exact relative_y_im U V i
        rw [hf] at hmode
        have hlin :
            mode (fun i => V.t*U.x i-V.s*U.y i-U.t*V.x i+U.s*V.y i)=
            (V.t:ℂ)*P+(-V.s:ℂ)*Q-(U.t:ℂ)*R-(-U.s:ℂ)*T := by
          dsimp [P,Q,R,T]
          apply Complex.ext <;> simp [mode,Complex.mul_re,Complex.mul_im] <;> ring
        rw [hlin] at hmode
        have he : (V.t:ℂ)*P+(-V.s:ℂ)*Q=(U.t:ℂ)*R+(-U.s:ℂ)*T := by
          linear_combination hmode
        have hh := congrArg Complex.normSq he
        simp only [← Complex.ofReal_neg] at hh
        rw [norm_linear P Q V.t (-V.s) hP hQ,
          norm_linear R T U.t (-U.s) hR hT] at hh
        change V.t^2+(-V.s)^2+2*V.t*(-V.s)*C=U.t^2+(-U.s)^2+2*U.t*(-U.s)*E at hh
        nlinarith [hoff]
      · have hfun : (fun i => (relative U V i).imJ)=
            (fun _ => (relative U V 0).imJ) := by
          funext i
          rw [hj i]
        have hmode := congrArg mode hfun
        rw [mode_const] at hmode
        have hf : (fun i => (relative U V i).imJ)=
            (fun i => V.s*U.x i+V.t*U.y i-U.s*V.x i-U.t*V.y i) := by
          funext i
          exact relative_y_re U V i
        rw [hf,mode_linear4] at hmode
        change (V.s:ℂ)*P+(V.t:ℂ)*Q-(U.s:ℂ)*R-(U.t:ℂ)*T=0 at hmode
        have he : (V.s:ℂ)*P+(V.t:ℂ)*Q=(U.s:ℂ)*R+(U.t:ℂ)*T := by
          linear_combination hmode
        have hh := congrArg Complex.normSq he
        rw [norm_linear P Q V.s V.t hP hQ,norm_linear R T U.s U.t hR hT] at hh
        change V.s^2+V.t^2+2*V.s*V.t*C=U.s^2+U.t^2+2*U.s*U.t*E at hh
        nlinarith [hoff]
    have hsq := congrArg (fun x : ℝ => x^2) heq
    linear_combination hsq
  have hS : (U.s*U.t)^2=1-M+(a*b)^2 := by
    rw [mul_pow,htU,hsU]
    dsimp [M]
    ring
  have hT' : (V.s*V.t)^2=1-M+(c*e)^2 := by
    rw [mul_pow,htV,hsV,← hMV]
    ring
  exact covariance_impossible M C E (a*b) (c*e) ((U.s*U.t)^2) ((V.s*V.t)^2)
    hM hM2 hC hE hC1 hE1 hneq (by linear_combination hCU)
    (by linear_combination hEV) hS hT' (sq_nonneg _) hcross

#print axioms flatPair_line
#print axioms actual_mean_covariance
#print axioms actual_equal_offset_Y_noncollinear

end D5.S3.Quantum.FourierCircuit.KramersAffineYObstruction
