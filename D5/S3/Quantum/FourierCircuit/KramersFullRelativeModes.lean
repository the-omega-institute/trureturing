/- GID: D5/S3/Quantum/FourierCircuit/KramersFullRelativeModes
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/KramersFullRelativeModes
   mirror-E: none(waiver:actual-full-relative-phase-gates)
   anchors: []
   utility: none
   digest: Literal relative nonconstant Fourier modes and full normalized physical gate equivalence, reduced by the actual incident cubic phase. -/
import D5.S3.Quantum.FourierCircuit.KramersRelativeMeanEllipse

noncomputable section
open scoped ComplexConjugate
set_option autoImplicit false
namespace D5.S3.Quantum.FourierCircuit.KramersFullRelativeModes
open D5.S3.Quantum.FourierCircuit.KramersAffineYObstruction
open D5.S3.Quantum.FourierCircuit.KramersNearMaximalMean
open D5.S3.Quantum.FourierCircuit.KramersRelativeMeanEllipse

/-- Exact nonconstant Fourier coefficient of two literal real
three-row profiles multiplied pointwise. -/
theorem mode_product (x y : Fin 3→ℝ) :
    mode (fun i => x i*y i)=(mean x:ℂ)*mode y+
      (mean y:ℂ)*mode x+conj (mode x*mode y) := by
  have hs : (Real.sqrt 3)^2=(3:ℝ) := Real.sq_sqrt (by norm_num)
  apply Complex.ext
  · simp [mode,mean,Complex.mul_re,
      Complex.conj_re,Complex.conj_im]
    linear_combination (x 1-x 2)*(y 1-y 2)/36*hs
  · simp [mode,mean,Complex.mul_im,
      Complex.conj_re,Complex.conj_im]
    ring

/-- Literal real-coordinate relative nonconstant mode. -/
theorem relative_mode_re (U V : Incident) :
    mode (fun i => (relative U V i).re)=
    (mean U.x:ℂ)*mode V.x+(mean V.x:ℂ)*mode U.x+
    (mean U.y:ℂ)*mode V.y+(mean V.y:ℂ)*mode U.y+
    conj (mode U.x*mode V.x+mode U.y*mode V.y) := by
  have hx := mode_product U.x V.x
  have hy := mode_product U.y V.y
  apply Complex.ext
  · have hxr := congrArg Complex.re hx
    have hyr := congrArg Complex.re hy
    simp [mode, relative, scaledRow, Complex.mul_re,
      Complex.conj_re,Complex.conj_im] at hxr hyr ⊢
    linear_combination hxr+hyr
  · have hxi := congrArg Complex.im hx
    have hyi := congrArg Complex.im hy
    simp [mode, relative, scaledRow, Complex.mul_im,
      Complex.conj_re,Complex.conj_im] at hxi hyi ⊢
    linear_combination hxi+hyi

theorem relative_mode_imI (U V : Incident) :
    mode (fun i => (relative U V i).imI)=
      -(V.t:ℂ)*mode U.x+(V.s:ℂ)*mode U.y+
      (U.t:ℂ)*mode V.x-(U.s:ℂ)*mode V.y := by
  apply Complex.ext <;> simp [mode,relative,scaledRow,Complex.mul_re,
    Complex.mul_im] <;> ring

theorem relative_mode_imJ (U V : Incident) :
    mode (fun i => (relative U V i).imJ)=
      (V.s:ℂ)*mode U.x+(V.t:ℂ)*mode U.y-
      (U.s:ℂ)*mode V.x-(U.t:ℂ)*mode V.y := by
  apply Complex.ext <;> simp [mode,relative,scaledRow,Complex.mul_re,
    Complex.mul_im] <;> ring

theorem relative_mode_imK (U V : Incident) :
    mode (fun i => (relative U V i).imK)=
      (mean U.x:ℂ)*mode V.y+(mean V.y:ℂ)*mode U.x-
      (mean U.y:ℂ)*mode V.x-(mean V.x:ℂ)*mode U.y+
      conj (mode U.x*mode V.y-mode U.y*mode V.x) := by
  have hx := mode_product U.x V.y
  have hy := mode_product U.y V.x
  apply Complex.ext
  · have hxr := congrArg Complex.re hx
    have hyr := congrArg Complex.re hy
    simp [mode, relative, scaledRow, Complex.mul_re,
      Complex.conj_re,Complex.conj_im] at hxr hyr ⊢
    linear_combination hxr-hyr
  · have hxi := congrArg Complex.im hx
    have hyi := congrArg Complex.im hy
    simp [mode, relative, scaledRow, Complex.mul_im,
      Complex.conj_re,Complex.conj_im] at hxi hyi ⊢
    linear_combination hxi-hyi

end D5.S3.Quantum.FourierCircuit.KramersFullRelativeModes


open scoped ComplexConjugate
namespace D5.S3.Quantum.FourierCircuit.KramersFullRelativeModes
open D5.S3.Quantum.FourierCircuit.KramersAffineYObstruction
open D5.S3.Quantum.FourierCircuit.KramersNearMaximalMean
open D5.S3.Quantum.FourierCircuit.KramersRelativeMeanEllipse

/-- Shape-determined conjugate cubic of the first incident mode. -/
def incidentLambda (U : Incident) : ℂ :=
    -covMode U*((mean U.x:ℂ)+(mean U.y:ℂ)*covMode U)/(covariance U:ℂ)

/-- Shape-determined physical relative cubic. -/
def relativeKappa (U V : Incident) : ℂ :=
    (covariance V:ℂ)*covMode U*conj (covMode V)*
      ((mean U.x:ℂ)+(mean U.y:ℂ)*covMode U)/
    ((covariance U:ℂ)*((mean V.x:ℂ)+(mean V.y:ℂ)*covMode V))

theorem actual_incident_lambda (U : Incident) (hC : covariance U≠0) :
    (conj (mode U.x))^3=incidentLambda U := by
  let p := mode U.x
  let d := covMode U
  let m : ℂ := (mean U.x:ℂ)+(mean U.y:ℂ)*d
  let C : ℂ := covariance U
  have hp : p*conj p=1 := by
    change mode U.x*conj (mode U.x)=1
    rw [Complex.mul_conj,(actual_mode_gates U).1]
    norm_num
  have hdc : d*conj d=1 := by rw [Complex.mul_conj,covMode_unit U]; norm_num
  have hp3 : p^3*(conj p)^3=1 := by rw [← mul_pow,hp]; norm_num
  have hc := actual_incident_phase_cube U
  change m*p^3= -C*conj d at hc
  have h : d*m+C*(conj p)^3=0 := by
    linear_combination d*(conj p)^3*hc-d*m*hp3-C*(conj p)^3*hdc
  have hc0 : C≠0 := by
    change (covariance U:ℂ)≠0
    exact_mod_cast hC
  change (conj p)^3= -d*m/C
  apply (eq_div_iff hc0).2
  linear_combination h

/-- Nonzero covariance guarantees the mixed mean coefficient is
nonzero by the protected mean/covariance identity. -/
theorem mixed_mean_nonzero (U : Incident) (hC : covariance U≠0) :
    (mean U.x:ℂ)+(mean U.y:ℂ)*covMode U≠0 := by
  intro he
  have hh := actual_incident_phase_cube U
  rw [he,zero_mul] at hh
  have h1 : (covariance U:ℂ)≠0 := by exact_mod_cast hC
  have h2 : conj (covMode U)≠0 := by
    intro h
    have hs := covMode_unit U
    have ht := congrArg Complex.normSq h
    rw [Complex.normSq_conj,hs,Complex.normSq_zero] at ht
    norm_num at ht
  exact (mul_ne_zero (neg_ne_zero.mpr h1) h2) hh.symm

theorem actual_relative_kappa (U V : Incident)
    (hU : covariance U≠0) (hV : covariance V≠0) :
    (relMode U V)^3=relativeKappa U V := by
  have hC : (covariance U:ℂ)≠0 := by exact_mod_cast hU
  have hn := mixed_mean_nonzero V hV
  unfold relativeKappa
  apply (eq_div_iff (mul_ne_zero hC hn)).2
  linear_combination actual_relative_phase_cube U V

private theorem mode_mul_cov_local (p q : ℂ) (hp : Complex.normSq p=1) :
    p*(conj p*q)=q := by
  rw [← mul_assoc,Complex.mul_conj,hp]
  norm_num

private theorem shape_modes (U V : Incident) :
    mode U.y=mode U.x*covMode U ∧
    mode V.x=mode U.x*relMode U V ∧
    mode V.y=mode U.x*relMode U V*covMode V := by
  have hp := (actual_mode_gates U).1
  have hr := (actual_mode_gates V).1
  have hq : mode U.y=mode U.x*covMode U := by
    symm
    exact mode_mul_cov_local _ _ hp
  have hh : mode V.x=mode U.x*relMode U V := by
    symm
    exact mode_mul_cov_local _ _ hp
  have hl : mode V.y=mode V.x*covMode V := by
    symm
    exact mode_mul_cov_local _ _ hr
  exact ⟨hq,hh,by rw [hl,hh]⟩

/-- Four relative nonconstant mode profiles divided by the common
unit first mode of U, at a supplied phase h. -/
def ampA (U V : Incident) (h : ℂ) : ℂ :=
    (mean V.x:ℂ)+(mean V.y:ℂ)*covMode U+
      h*((mean U.x:ℂ)+(mean U.y:ℂ)*covMode V)+
      incidentLambda U*conj h*(1+conj (covMode U)*conj (covMode V))
def ampB (U V : Incident) (h : ℂ) : ℂ :=
    -(V.t:ℂ)+(V.s:ℂ)*covMode U+h*((U.t:ℂ)-(U.s:ℂ)*covMode V)
def ampD (U V : Incident) (h : ℂ) : ℂ :=
    (V.s:ℂ)+(V.t:ℂ)*covMode U-h*((U.s:ℂ)+(U.t:ℂ)*covMode V)
def ampF (U V : Incident) (h : ℂ) : ℂ :=
    (mean V.y:ℂ)-(mean V.x:ℂ)*covMode U+
      h*((mean U.x:ℂ)*covMode V-(mean U.y:ℂ))+
      incidentLambda U*conj h*(conj (covMode V)-conj (covMode U))

/-- Actual literal normalized real-coordinate nonconstant mode. -/
theorem actual_ampA (U V : Incident) (hC : covariance U≠0) :
    mode (fun i => (relative U V i).re)=
      mode U.x*ampA U V (relMode U V) := by
  let p := mode U.x
  let d := covMode U
  let f := covMode V
  let h := relMode U V
  have ⟨hq,hr,hl⟩ := shape_modes U V
  have hp : p*conj p=1 := by
    change mode U.x*conj (mode U.x)=1
    rw [Complex.mul_conj,(actual_mode_gates U).1]
    norm_num
  have hp2 : p*(conj p)^3=(conj p)^2 := by
    calc
      _ = (p*conj p)*(conj p)^2 := by ring
      _ = _ := by rw [hp,one_mul]
  rw [relative_mode_re,hq,hl,hr,ampA,← actual_incident_lambda U hC]
  change (mean U.x:ℂ)*(p*h)+(mean V.x:ℂ)*p+
      (mean U.y:ℂ)*(p*h*f)+(mean V.y:ℂ)*(p*d)+
      conj (p*(p*h)+(p*d)*(p*h*f))=p*((mean V.x:ℂ)+(mean V.y:ℂ)*d+
      h*((mean U.x:ℂ)+(mean U.y:ℂ)*f)+(conj p)^3*conj h*(1+conj d*conj f))
  simp only [map_add,map_mul]
  linear_combination -(conj h)*(1+conj d*conj f)*hp2

theorem actual_ampB (U V : Incident) :
    mode (fun i => (relative U V i).imI)=
      mode U.x*ampB U V (relMode U V) := by
  have ⟨hq,hr,hl⟩ := shape_modes U V
  rw [relative_mode_imI,hq,hl,hr,ampB]
  ring

theorem actual_ampD (U V : Incident) :
    mode (fun i => (relative U V i).imJ)=
      mode U.x*ampD U V (relMode U V) := by
  have ⟨hq,hr,hl⟩ := shape_modes U V
  rw [relative_mode_imJ,hq,hl,hr,ampD]
  ring

theorem actual_ampF (U V : Incident) (hC : covariance U≠0) :
    mode (fun i => (relative U V i).imK)=
      mode U.x*ampF U V (relMode U V) := by
  let p := mode U.x
  let d := covMode U
  let f := covMode V
  let h := relMode U V
  have ⟨hq,hr,hl⟩ := shape_modes U V
  have hp : p*conj p=1 := by
    change mode U.x*conj (mode U.x)=1
    rw [Complex.mul_conj,(actual_mode_gates U).1]
    norm_num
  have hp2 : p*(conj p)^3=(conj p)^2 := by
    calc
      _ = (p*conj p)*(conj p)^2 := by ring
      _ = _ := by rw [hp,one_mul]
  rw [relative_mode_imK,hq,hl,hr,ampF,← actual_incident_lambda U hC]
  change (mean U.x:ℂ)*(p*h*f)+(mean V.y:ℂ)*p-
      (mean U.y:ℂ)*(p*h)-(mean V.x:ℂ)*(p*d)+
      conj (p*(p*h*f)-(p*d)*(p*h))=p*((mean V.y:ℂ)-(mean V.x:ℂ)*d+
      h*((mean U.x:ℂ)*f-(mean U.y:ℂ))+(conj p)^3*conj h*(conj f-conj d))
  simp only [map_sub,map_mul]
  linear_combination -(conj h)*(conj f-conj d)*hp2

end D5.S3.Quantum.FourierCircuit.KramersFullRelativeModes


open scoped ComplexConjugate
namespace D5.S3.Quantum.FourierCircuit.KramersFullRelativeModes
open D5.S3.Quantum.FourierCircuit.KramersAffineYObstruction
open D5.S3.Quantum.FourierCircuit.KramersNearMaximalMean
open D5.S3.Quantum.FourierCircuit.KramersRelativeMeanEllipse

/-- The three literal physical flatPair gates are equivalent to
constant-mode norm, centered area zero, and centered energy. -/
theorem flatPair_gate_iff (x y : Fin 3→ℝ) (m : ℝ) :
    flatPair x y m ↔
    (mean x)^2+(mean y)^2=m ∧
    (mode x*conj (mode y)).im=0 ∧
    Complex.normSq (mode x)+Complex.normSq (mode y)=m := by
  unfold flatPair
  simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
    Complex.conj_re,Complex.conj_im,pow_two]
  intro _h0
  constructor
  · rintro ⟨h1,h2⟩
    exact ⟨by nlinarith,by nlinarith⟩
  · rintro ⟨ha,hn⟩
    exact ⟨by nlinarith,by nlinarith⟩

/-- Parseval at the literal native normalization for a real
three-row sequence. -/
theorem literal_parseval (x : Fin 3→ℝ) :
    (x 0^2+x 1^2+x 2^2)/3=(mean x)^2+2*Complex.normSq (mode x) := by
  have hs : (Real.sqrt 3)^2=(3:ℝ) := Real.sq_sqrt (by norm_num)
  simp [mode,mean,Complex.normSq_apply,pow_two]
  linear_combination -(x 1-x 2)^2/18*hs

/-- Four physical relative coordinate profiles, named without
changing the literal quaternion product. -/
def relA (U V : Incident) (i : Fin 3) : ℝ := (relative U V i).re
def relB (U V : Incident) (i : Fin 3) : ℝ := (relative U V i).imI
def relD (U V : Incident) (i : Fin 3) : ℝ := (relative U V i).imJ
def relF (U V : Incident) (i : Fin 3) : ℝ := (relative U V i).imK

/-- The four actual relative mean squares and twice the four
nonconstant norm squares sum to thirty-six. -/
theorem actual_relative_parseval (U V : Incident) :
    (mean (relA U V))^2+(mean (relB U V))^2+
    (mean (relD U V))^2+(mean (relF U V))^2+
    2*(Complex.normSq (mode (relA U V))+Complex.normSq (mode (relB U V))+
      Complex.normSq (mode (relD U V))+Complex.normSq (mode (relF U V)))=36 := by
  let A := relA U V
  let B := relB U V
  let D := relD U V
  let F := relF U V
  have hr (i : Fin 3) : A i^2+B i^2+D i^2+F i^2=36 := by
    have h : Quaternion.normSq (relative U V i)=36 := by
      unfold relative
      rw [map_mul,Quaternion.normSq_star,U.row_norm,V.row_norm]
      norm_num
    simpa [A,B,D,F,relA,relB,relD,relF,Quaternion.normSq_def',pow_two] using h
  have ha := literal_parseval A
  have hb := literal_parseval B
  have hd := literal_parseval D
  have hf := literal_parseval F
  change (mean A)^2+(mean B)^2+(mean D)^2+(mean F)^2+
    2*(Complex.normSq (mode A)+Complex.normSq (mode B)+
       Complex.normSq (mode D)+Complex.normSq (mode F))=36
  linear_combination (hr 0+hr 1+hr 2)/3-ha-hb-hd-hf

private theorem unit_pair_product (p x y : ℂ) (hp : Complex.normSq p=1) :
    (p*x)*conj (p*y)=x*conj y := by
  have hh : p*conj p=1 := by rw [Complex.mul_conj,hp]; norm_num
  rw [map_mul]
  calc
    _ = (p*conj p)*(x*conj y) := by ring
    _ = _ := by rw [hh,one_mul]

/-- Define the five physical gates in normalized shape variables.
The sixth (beta amplitude) is redundant by actual row Parseval. -/
def fiveGates (U V : Incident) : Prop :=
    (mean (relA U V))^2+(mean (relB U V))^2=6 ∧
    (mean (relD U V))^2+(mean (relF U V))^2=6 ∧
    (ampA U V (relMode U V)*conj (ampB U V (relMode U V))).im=0 ∧
    (ampD U V (relMode U V)*conj (ampF U V (relMode U V))).im=0 ∧
    Complex.normSq (ampA U V (relMode U V))+
      Complex.normSq (ampB U V (relMode U V))=6

/-- Exact native equivalence: both complete actual relative physical
flatPair conditions hold iff the five normalized gates hold. -/
theorem actual_five_gates_iff (U V : Incident) (hC : covariance U≠0) :
    (flatPair (relA U V) (relB U V) 6 ∧ flatPair (relD U V) (relF U V) 6) ↔
      fiveGates U V := by
  have ha := actual_ampA U V hC
  have hb := actual_ampB U V
  have hd := actual_ampD U V
  have hf := actual_ampF U V hC
  change mode (relA U V)=_ at ha
  change mode (relB U V)=_ at hb
  change mode (relD U V)=_ at hd
  change mode (relF U V)=_ at hf
  have hp := (actual_mode_gates U).1
  have hparse := actual_relative_parseval U V
  rw [ha,hb,hd,hf] at hparse
  simp only [Complex.normSq_mul,hp,one_mul] at hparse
  rw [flatPair_gate_iff,flatPair_gate_iff,ha,hb,hd,hf,
    unit_pair_product _ _ _ hp,unit_pair_product _ _ _ hp]
  simp only [Complex.normSq_mul,hp,one_mul]
  unfold fiveGates
  constructor
  · rintro ⟨⟨h1,h2,h3⟩,⟨h4,h5,h6⟩⟩
    exact ⟨h1,h4,h2,h5,h3⟩
  · rintro ⟨h1,h2,h3,h4,h5⟩
    exact ⟨⟨h1,h3,h5⟩,⟨h2,h4,by linarith⟩⟩

end D5.S3.Quantum.FourierCircuit.KramersFullRelativeModes


open scoped ComplexConjugate
namespace D5.S3.Quantum.FourierCircuit.KramersFullRelativeModes

/-- A Laurent profile of degree at most one in a unit phase. -/
structure LaurentOne where
  neg : ℂ
  zero : ℂ
  pos : ℂ

namespace LaurentOne
def eval (z : LaurentOne) (h : ℂ) : ℂ := z.neg*conj h+z.zero+z.pos*h

/-- A real Laurent gate with degree at most two in the unit phase. -/
structure RealGate where
  constant : ℝ
  first : ℂ
  second : ℂ

namespace RealGate
def eval (g : RealGate) (h : ℂ) : ℝ :=
    g.constant+2*(g.first*h+g.second*h^2).re
def folded (g : RealGate) (k : ℂ) : ℂ := g.first+conj (k*g.second)
def affine (g : RealGate) (k h : ℂ) : ℝ :=
    g.constant+2*(g.folded k*h).re
def add (g q : RealGate) : RealGate :=
    ⟨g.constant+q.constant,g.first+q.first,g.second+q.second⟩
def shift (g : RealGate) (x : ℝ) : RealGate :=
    ⟨g.constant+x,g.first,g.second⟩

theorem eval_add (g q : RealGate) (h : ℂ) :
    (g.add q).eval h=g.eval h+q.eval h := by
  simp [add,eval,Complex.mul_re]
  ring

theorem eval_shift (g : RealGate) (x : ℝ) (h : ℂ) :
    (g.shift x).eval h=g.eval h+x := by simp [shift,eval]; ring

/-- Exact folding of a quadratic real Laurent gate to an affine real
function on a unit cubic phase. -/
theorem eval_eq_affine (g : RealGate) (k h : ℂ)
    (hh : Complex.normSq h=1) (hc : h^3=k) :
    g.eval h=g.affine k h := by
  have hhc : h*conj h=1 := by rw [Complex.mul_conj,hh]; norm_num
  have hsq : h^2=k*conj h := by
    rw [← hc]
    calc
      _ = h^2*(h*conj h) := by rw [hhc,mul_one]
      _ = _ := by ring
  unfold eval affine folded
  rw [hsq]
  simp [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring

end RealGate

/-- Coefficients of the exact norm-square Laurent gate. -/
def normGate (z : LaurentOne) : RealGate :=
    ⟨Complex.normSq z.neg+Complex.normSq z.zero+Complex.normSq z.pos,
      z.pos*conj z.zero+z.zero*conj z.neg,z.pos*conj z.neg⟩

/-- Complex number divided by 2i, represented without division in ℂ. -/
def divTwoI (z : ℂ) : ℂ := ⟨z.im/2,-z.re/2⟩

/-- Cross-area coefficients of Im(z(h) conj w(h)). -/
def areaGate (z w : LaurentOne) : RealGate :=
    ⟨(z.neg*conj w.neg+z.zero*conj w.zero+z.pos*conj w.pos).im,
      divTwoI (z.pos*conj w.zero+z.zero*conj w.neg-
        conj (z.neg*conj w.zero+z.zero*conj w.pos)),
      divTwoI (z.pos*conj w.neg-conj (z.neg*conj w.pos))⟩

/-- The Laurent norm coefficients give the exact literal norm square
at every unit phase. -/
theorem normGate_eval (z : LaurentOne) (h : ℂ)
    (hh : Complex.normSq h=1) :
    z.normGate.eval h=Complex.normSq (z.eval h) := by
  have hu : h.re*h.re+h.im*h.im=1 := by simpa [Complex.normSq_apply] using hh
  simp [normGate,RealGate.eval,eval,Complex.normSq_apply,pow_two,
    Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  linear_combination -(z.neg.re*z.neg.re+z.neg.im*z.neg.im+
      z.pos.re*z.pos.re+z.pos.im*z.pos.im)*hu

/-- The Laurent cross-area coefficients give the actual imaginary
cross product at every unit phase. -/
theorem areaGate_eval (z w : LaurentOne) (h : ℂ)
    (hh : Complex.normSq h=1) :
    (z.areaGate w).eval h=(z.eval h*conj (w.eval h)).im := by
  have hu : h.re*h.re+h.im*h.im=1 := by simpa [Complex.normSq_apply] using hh
  simp [areaGate,divTwoI,RealGate.eval,eval,pow_two,
    Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  linear_combination -(-z.neg.re*w.neg.im+z.neg.im*w.neg.re-
      z.pos.re*w.pos.im+z.pos.im*w.pos.re)*hu

end LaurentOne
end D5.S3.Quantum.FourierCircuit.KramersFullRelativeModes


open scoped ComplexConjugate
namespace D5.S3.Quantum.FourierCircuit.KramersFullRelativeModes
open D5.S3.Quantum.FourierCircuit.KramersAffineYObstruction
open D5.S3.Quantum.FourierCircuit.KramersNearMaximalMean
open D5.S3.Quantum.FourierCircuit.KramersRelativeMeanEllipse
open LaurentOne

/-- Literal coefficient Laurent profiles of the normalized four
nonconstant relative modes, all at the same comparison phase. -/
def polyA (U V : Incident) : LaurentOne :=
    ⟨incidentLambda U*(1+conj (covMode U)*conj (covMode V)),
      (mean V.x:ℂ)+(mean V.y:ℂ)*covMode U,
      (mean U.x:ℂ)+(mean U.y:ℂ)*covMode V⟩
def polyB (U V : Incident) : LaurentOne :=
    ⟨0,-(V.t:ℂ)+(V.s:ℂ)*covMode U,(U.t:ℂ)-(U.s:ℂ)*covMode V⟩
def polyD (U V : Incident) : LaurentOne :=
    ⟨0,(V.s:ℂ)+(V.t:ℂ)*covMode U,-((U.s:ℂ)+(U.t:ℂ)*covMode V)⟩
def polyF (U V : Incident) : LaurentOne :=
    ⟨incidentLambda U*(conj (covMode V)-conj (covMode U)),
      (mean V.y:ℂ)-(mean V.x:ℂ)*covMode U,
      (mean U.x:ℂ)*covMode V-(mean U.y:ℂ)⟩

theorem polyA_eval (U V : Incident) (h : ℂ) :
    (polyA U V).eval h=ampA U V h := by
  unfold polyA LaurentOne.eval ampA
  ring

theorem polyB_eval (U V : Incident) (h : ℂ) :
    (polyB U V).eval h=ampB U V h := by
  unfold polyB LaurentOne.eval ampB
  ring

theorem polyD_eval (U V : Incident) (h : ℂ) :
    (polyD U V).eval h=ampD U V h := by
  unfold polyD LaurentOne.eval ampD
  ring

theorem polyF_eval (U V : Incident) (h : ℂ) :
    (polyF U V).eval h=ampF U V h := by
  unfold polyF LaurentOne.eval ampF
  ring

/-- Actual constant-mode Laurent profiles, from the protected
mean-plane ellipse; real-valued on the unit circle. -/
def polyMeanA (U V : Incident) : LaurentOne :=
    ⟨conj (ellipseX (covMode U) (covMode V)),((rawM U V).re:ℂ),
      ellipseX (covMode U) (covMode V)⟩
def polyMeanF (U V : Incident) : LaurentOne :=
    ⟨conj (ellipseY (covMode U) (covMode V)),((rawM U V).im:ℂ),
      ellipseY (covMode U) (covMode V)⟩

private theorem plane_eq (U V : Incident) :
    relAF U V=rawM U V+centeredRelative U V := by
  exact actual_relative_mean_plane U V

theorem actual_polyMeanA_eval (U V : Incident) :
    (polyMeanA U V).eval (relMode U V)=((mean (relA U V)):ℂ) := by
  have he := plane_eq U V
  rw [centered_relative_ellipse] at he
  have ha := congrArg Complex.re he
  change mean (relA U V)=(rawM U V).re+
      2*(ellipseX (covMode U) (covMode V)*relMode U V).re at ha
  apply Complex.ext
  · simp [polyMeanA,LaurentOne.eval,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    simp [Complex.mul_re] at ha
    linarith
  · simp [polyMeanA,LaurentOne.eval,Complex.mul_im,Complex.conj_re,Complex.conj_im]
    ring

theorem actual_polyMeanF_eval (U V : Incident) :
    (polyMeanF U V).eval (relMode U V)=((mean (relF U V)):ℂ) := by
  have he := plane_eq U V
  rw [centered_relative_ellipse] at he
  have hf := congrArg Complex.im he
  change mean (relF U V)=(rawM U V).im+
      2*(ellipseY (covMode U) (covMode V)*relMode U V).re at hf
  apply Complex.ext
  · simp [polyMeanF,LaurentOne.eval,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    simp [Complex.mul_re] at hf
    linarith
  · simp [polyMeanF,LaurentOne.eval,Complex.mul_im,Complex.conj_re,Complex.conj_im]
    ring

/-- The five explicit real Laurent gates; their coefficients depend
on the fixed shape, not a remaining continuous phase. -/
def gateMeanAlpha (U V : Incident) : RealGate :=
    (polyMeanA U V).normGate.shift ((mean (relB U V))^2-6)
def gateMeanBeta (U V : Incident) : RealGate :=
    (polyMeanF U V).normGate.shift ((mean (relD U V))^2-6)
def gateAreaAlpha (U V : Incident) : RealGate :=
    (polyA U V).areaGate (polyB U V)
def gateAreaBeta (U V : Incident) : RealGate :=
    (polyD U V).areaGate (polyF U V)
def gateAmpAlpha (U V : Incident) : RealGate :=
    ((polyA U V).normGate.add (polyB U V).normGate).shift (-6)

theorem gateMeanAlpha_eval (U V : Incident) :
    (gateMeanAlpha U V).eval (relMode U V)=
      (mean (relA U V))^2+(mean (relB U V))^2-6 := by
  rw [gateMeanAlpha,RealGate.eval_shift,normGate_eval _ _ (relMode_unit U V),
    actual_polyMeanA_eval]
  simp [Complex.normSq_apply,pow_two]
  ring

theorem gateMeanBeta_eval (U V : Incident) :
    (gateMeanBeta U V).eval (relMode U V)=
      (mean (relD U V))^2+(mean (relF U V))^2-6 := by
  rw [gateMeanBeta,RealGate.eval_shift,normGate_eval _ _ (relMode_unit U V),
    actual_polyMeanF_eval]
  simp [Complex.normSq_apply,pow_two]
  ring

theorem gateAreaAlpha_eval (U V : Incident) :
    (gateAreaAlpha U V).eval (relMode U V)=
      (ampA U V (relMode U V)*conj (ampB U V (relMode U V))).im := by
  rw [gateAreaAlpha,areaGate_eval _ _ _ (relMode_unit U V),polyA_eval,polyB_eval]

theorem gateAreaBeta_eval (U V : Incident) :
    (gateAreaBeta U V).eval (relMode U V)=
      (ampD U V (relMode U V)*conj (ampF U V (relMode U V))).im := by
  rw [gateAreaBeta,areaGate_eval _ _ _ (relMode_unit U V),polyD_eval,polyF_eval]

theorem gateAmpAlpha_eval (U V : Incident) :
    (gateAmpAlpha U V).eval (relMode U V)=
      Complex.normSq (ampA U V (relMode U V))+
       Complex.normSq (ampB U V (relMode U V))-6 := by
  rw [gateAmpAlpha,RealGate.eval_shift,RealGate.eval_add,
    normGate_eval _ _ (relMode_unit U V),normGate_eval _ _ (relMode_unit U V),
    polyA_eval,polyB_eval]
  ring

/-- Explicit five affine real equations at the actual cubic phase. -/
def fiveAffineGates (U V : Incident) : Prop :=
    (gateMeanAlpha U V).affine (relativeKappa U V) (relMode U V)=0 ∧
    (gateMeanBeta U V).affine (relativeKappa U V) (relMode U V)=0 ∧
    (gateAreaAlpha U V).affine (relativeKappa U V) (relMode U V)=0 ∧
    (gateAreaBeta U V).affine (relativeKappa U V) (relMode U V)=0 ∧
    (gateAmpAlpha U V).affine (relativeKappa U V) (relMode U V)=0

/-- Full actual normalized relative Fourier gates are equivalent to
the five affine real equations, on the literal physical cubic phase. -/
theorem actual_affine_gates_iff (U V : Incident)
    (hU : covariance U≠0) (hV : covariance V≠0) :
    (flatPair (relA U V) (relB U V) 6 ∧ flatPair (relD U V) (relF U V) 6) ↔
      fiveAffineGates U V := by
  have hh := relMode_unit U V
  have hc := actual_relative_kappa U V hU hV
  rw [actual_five_gates_iff U V hU]
  unfold fiveAffineGates
  rw [← RealGate.eval_eq_affine _ _ _ hh hc,
      ← RealGate.eval_eq_affine _ _ _ hh hc,
      ← RealGate.eval_eq_affine _ _ _ hh hc,
      ← RealGate.eval_eq_affine _ _ _ hh hc,
      ← RealGate.eval_eq_affine _ _ _ hh hc,
      gateMeanAlpha_eval,gateMeanBeta_eval,gateAreaAlpha_eval,gateAreaBeta_eval,gateAmpAlpha_eval]
  unfold fiveGates
  constructor
  · rintro ⟨h1,h2,h3,h4,h5⟩
    exact ⟨by linarith,by linarith,h3,h4,by linarith⟩
  · rintro ⟨h1,h2,h3,h4,h5⟩
    exact ⟨by linarith,by linarith,h3,h4,by linarith⟩

end D5.S3.Quantum.FourierCircuit.KramersFullRelativeModes


open scoped ComplexConjugate
namespace D5.S3.Quantum.FourierCircuit.KramersFullRelativeModes
open LaurentOne

/-- Canonical top-level interface for the exact sum of two real Laurent gates. -/
theorem laurent_gate_eval_add (g q : RealGate) (h : ℂ) :
    (g.add q).eval h=g.eval h+q.eval h :=
  RealGate.eval_add g q h

/-- Canonical top-level interface for an exact constant shift of a real Laurent gate. -/
theorem laurent_gate_eval_shift (g : RealGate) (x : ℝ) (h : ℂ) :
    (g.shift x).eval h=g.eval h+x :=
  RealGate.eval_shift g x h

/-- Canonical top-level interface for exact affine folding on a unit cubic phase. -/
theorem laurent_gate_eval_eq_affine (g : RealGate) (k h : ℂ)
    (hh : Complex.normSq h=1) (hc : h^3=k) :
    g.eval h=g.affine k h :=
  RealGate.eval_eq_affine g k h hh hc

/-- Canonical top-level interface for exact Laurent norm-square coefficients. -/
theorem laurent_normGate_eval (z : LaurentOne) (h : ℂ)
    (hh : Complex.normSq h=1) :
    z.normGate.eval h=Complex.normSq (z.eval h) :=
  LaurentOne.normGate_eval z h hh

/-- Canonical top-level interface for exact Laurent cross-area coefficients. -/
theorem laurent_areaGate_eval (z w : LaurentOne) (h : ℂ)
    (hh : Complex.normSq h=1) :
    (z.areaGate w).eval h=(z.eval h*conj (w.eval h)).im :=
  LaurentOne.areaGate_eval z w h hh

end D5.S3.Quantum.FourierCircuit.KramersFullRelativeModes
