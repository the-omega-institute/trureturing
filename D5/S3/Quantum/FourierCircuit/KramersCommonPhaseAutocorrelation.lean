/- GID: D5/S3/Quantum/FourierCircuit/KramersCommonPhaseAutocorrelation
   generality: G
   mirror-B: D5/B/S3/Quantum/FourierCircuit/KramersCommonPhaseAutocorrelation
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: [mathlib/module/Mathlib.Basic.Complex.Basic, mathlib/module/Mathlib.Tactic.Ring, mathlib/module/Mathlib.Tactic.Linarith, mathlib/module/Mathlib.Tactic.NormNum]
   utility: none
   digest: Exact shared complex phase and four real affine equations for three-row cross-complement autocorrelations. -/
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

noncomputable section
set_option autoImplicit false
open scoped ComplexConjugate

namespace D5.S3.Quantum.FourierCircuit.KramersCommonPhaseAutocorrelation

/-- Three-cycle directed complex cross-correlation, with successor orientation. -/
def cross (a b : Fin 3 → ℂ) : ℂ :=
  a 0 * conj (b 1) + a 1 * conj (b 2) + a 2 * conj (b 0)

/-- Common phase for the two cross-complement component rows. -/
def commonPhase (A B C D : ℂ) : ℂ := A*B*conj (C*D)

def mix (a b : Fin 3 → ℂ) (t : ℂ) : Fin 3 → ℂ :=
  fun i => a i + t*b i

private theorem conj_mul_self_of_unit (t : ℂ) (ht : Complex.normSq t = 1) :
    conj t*t = 1 := by
  rw [mul_comm (conj t) t, Complex.mul_conj, ht] <;> norm_num

theorem commonPhase_unit (A B C D : ℂ)
    (hA : Complex.normSq A = 1) (hB : Complex.normSq B = 1)
    (hC : Complex.normSq C = 1) (hD : Complex.normSq D = 1) :
    Complex.normSq (commonPhase A B C D) = 1 := by
  simp [commonPhase, Complex.normSq_mul, Complex.normSq_conj,hA,hB,hC,hD]

/-- Scalar component of the pointwise product of conjugate quaternion rows,
when the four original component arrays are scaled by unit phases. -/
theorem first_component_factor (A B C D a b c d : ℂ)
    (hA : Complex.normSq A = 1) (hC : Complex.normSq C = 1) :
    conj (A*a)*(C*c)+(B*b)*conj (D*d) =
      (conj A*C)*(conj a*c+commonPhase A B C D*(b*conj d)) := by
  have ha := conj_mul_self_of_unit A hA
  have hc := conj_mul_self_of_unit C hC
  simp only [map_mul,commonPhase]
  calc
    _ = (conj A*C)*(conj a*c)+(conj A*A)*(conj C*C)*(B*b*conj D*conj d) := by rw [ha,hc]; ring
    _ = _ := by ring

/-- The second component has the very same relative phase, not an
independently chosen phase. -/
theorem second_component_factor (A B C D a b c d : ℂ)
    (hA : Complex.normSq A = 1) (hD : Complex.normSq D = 1) :
    conj (A*a)*(D*d)-(B*b)*conj (C*c) =
      (conj A*D)*(conj a*d+commonPhase A B C D*(-b*conj c)) := by
  have ha := conj_mul_self_of_unit A hA
  have hd := conj_mul_self_of_unit D hD
  simp only [map_mul,commonPhase]
  calc
    _ = (conj A*D)*(conj a*d)-(conj A*A)*(conj D*D)*(B*b*conj C*conj c) := by rw [ha,hd]; ring
    _ = _ := by ring

theorem cross_scale_unit (a b : Fin 3 → ℂ) (u : ℂ) (hu : Complex.normSq u = 1) :
    cross (fun i => u*a i) (fun i => u*b i) = cross a b := by
  have h := conj_mul_self_of_unit u hu
  simp only [cross,map_mul]
  calc
    _ = (conj u*u)*(a 0*conj (b 1)+a 1*conj (b 2)+a 2*conj (b 0)) := by ring
    _ = _ := by rw [h,one_mul]

/-- Unit-phase autocorrelation is affine in the common phase and its conjugate. -/
theorem mix_autocorrelation (a b : Fin 3 → ℂ) (t : ℂ)
    (ht : Complex.normSq t = 1) :
    cross (mix a b t) (mix a b t) =
      cross a a+cross b b+t*cross b a+conj t*cross a b := by
  have h := conj_mul_self_of_unit t ht
  simp only [cross,mix,map_add,map_mul]
  calc
    _ = (a 0*conj (a 1)+a 1*conj (a 2)+a 2*conj (a 0))+
        (conj t*t)*(b 0*conj (b 1)+b 1*conj (b 2)+b 2*conj (b 0))+
        t*(b 0*conj (a 1)+b 1*conj (a 2)+b 2*conj (a 0))+
        conj t*(a 0*conj (b 1)+a 1*conj (b 2)+a 2*conj (b 0)) := by ring
    _ = _ := by rw [h,one_mul]

/-- Exact real and imaginary parts of the affine complex phase equation. -/
private theorem affine_complex_iff (K U V t : ℂ) :
    K+t*U+conj t*V = 0 ↔
      (U.re+V.re)*t.re+(V.im-U.im)*t.im = -K.re ∧
      (U.im+V.im)*t.re+(U.re-V.re)*t.im = -K.im := by
  rw [Complex.ext_iff]
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.conj_re,Complex.conj_im,Complex.zero_re,Complex.zero_im]
  constructor
  · rintro ⟨h1,h2⟩
    constructor <;> nlinarith
  · rintro ⟨h1,h2⟩
    constructor <;> nlinarith

/-- Four real scalar constraints for the two cross-complement components. -/
theorem two_autocorrelations_iff (a b c d : Fin 3 → ℂ) (t : ℂ)
    (ht : Complex.normSq t = 1) :
    (cross (mix a b t) (mix a b t)=0 ∧ cross (mix c d t) (mix c d t)=0) ↔
      (((cross b a).re+(cross a b).re)*t.re+
        ((cross a b).im-(cross b a).im)*t.im = -(cross a a+cross b b).re ∧
       ((cross b a).im+(cross a b).im)*t.re+
        ((cross b a).re-(cross a b).re)*t.im = -(cross a a+cross b b).im) ∧
      (((cross d c).re+(cross c d).re)*t.re+
        ((cross c d).im-(cross d c).im)*t.im = -(cross c c+cross d d).re ∧
       ((cross d c).im+(cross c d).im)*t.re+
        ((cross d c).re-(cross c d).re)*t.im = -(cross c c+cross d d).im) := by
  rw [mix_autocorrelation a b t ht,mix_autocorrelation c d t ht,
    affine_complex_iff (cross a a+cross b b) (cross b a) (cross a b) t,
    affine_complex_iff (cross c c+cross d d) (cross d c) (cross c d) t]

private theorem unit_iff_real_circle (t : ℂ) :
    Complex.normSq t = 1 ↔ t.re^2+t.im^2=1 := by
  simp [Complex.normSq_apply,pow_two]

/-- Any three consistent affine equations have zero augmented determinant. -/
private theorem augmented_minor_zero (a b c d e f p q r X Y : ℝ)
    (h1 : a*X+b*Y=p) (h2 : c*X+d*Y=q) (h3 : e*X+f*Y=r) :
    a*(d*r-q*f)-b*(c*r-q*e)+p*(c*f-d*e)=0 := by
  rw [← h1,← h2,← h3]
  ring

/-- Literal complex components of the pointwise relative quaternion row. -/
def firstRelative (a b c d : Fin 3 → ℂ) (A B C D : ℂ) : Fin 3 → ℂ :=
  fun i => conj (A*a i)*(C*c i)+(B*b i)*conj (D*d i)

def secondRelative (a b c d : Fin 3 → ℂ) (A B C D : ℂ) : Fin 3 → ℂ :=
  fun i => conj (A*a i)*(D*d i)-(B*b i)*conj (C*c i)

theorem first_relative_autocorrelation (a b c d : Fin 3 → ℂ) (A B C D : ℂ)
    (hA : Complex.normSq A=1) (hC : Complex.normSq C=1) :
    cross (firstRelative a b c d A B C D) (firstRelative a b c d A B C D) =
      cross (mix (fun i => conj (a i)*c i) (fun i => b i*conj (d i)) (commonPhase A B C D))
        (mix (fun i => conj (a i)*c i) (fun i => b i*conj (d i)) (commonPhase A B C D)) := by
  have hu : Complex.normSq (conj A*C)=1 := by
    simp [Complex.normSq_mul,Complex.normSq_conj,hA,hC]
  let v := mix (fun i => conj (a i)*c i) (fun i => b i*conj (d i)) (commonPhase A B C D)
  have he : firstRelative a b c d A B C D = fun i => (conj A*C)*v i := by
    funext i
    exact first_component_factor A B C D (a i) (b i) (c i) (d i) hA hC
  change cross (firstRelative a b c d A B C D) (firstRelative a b c d A B C D) = cross v v
  rw [he]
  exact cross_scale_unit v v (conj A*C) hu

theorem second_relative_autocorrelation (a b c d : Fin 3 → ℂ) (A B C D : ℂ)
    (hA : Complex.normSq A=1) (hD : Complex.normSq D=1) :
    cross (secondRelative a b c d A B C D) (secondRelative a b c d A B C D) =
      cross (mix (fun i => conj (a i)*d i) (fun i => -b i*conj (c i)) (commonPhase A B C D))
        (mix (fun i => conj (a i)*d i) (fun i => -b i*conj (c i)) (commonPhase A B C D)) := by
  have hu : Complex.normSq (conj A*D)=1 := by
    simp [Complex.normSq_mul,Complex.normSq_conj,hA,hD]
  let v := mix (fun i => conj (a i)*d i) (fun i => -b i*conj (c i)) (commonPhase A B C D)
  have he : secondRelative a b c d A B C D = fun i => (conj A*D)*v i := by
    funext i
    exact second_component_factor A B C D (a i) (b i) (c i) (d i) hA hD
  change cross (secondRelative a b c d A B C D) (secondRelative a b c d A B C D) = cross v v
  rw [he]
  exact cross_scale_unit v v (conj A*D) hu

/-- Existential compatibility of four unit component phases is exactly
existence of one shared unit relative phase for both autocorrelations. -/
theorem shared_phase_iff (a b c d : Fin 3 → ℂ) :
    (∃ A B C D : ℂ, Complex.normSq A=1 ∧ Complex.normSq B=1 ∧
      Complex.normSq C=1 ∧ Complex.normSq D=1 ∧
      cross (firstRelative a b c d A B C D) (firstRelative a b c d A B C D)=0 ∧
      cross (secondRelative a b c d A B C D) (secondRelative a b c d A B C D)=0) ↔
    (∃ t : ℂ, Complex.normSq t=1 ∧
      cross (mix (fun i => conj (a i)*c i) (fun i => b i*conj (d i)) t)
        (mix (fun i => conj (a i)*c i) (fun i => b i*conj (d i)) t)=0 ∧
      cross (mix (fun i => conj (a i)*d i) (fun i => -b i*conj (c i)) t)
        (mix (fun i => conj (a i)*d i) (fun i => -b i*conj (c i)) t)=0) := by
  constructor
  · rintro ⟨A,B,C,D,hA,hB,hC,hD,h1,h2⟩
    refine ⟨commonPhase A B C D,commonPhase_unit A B C D hA hB hC hD,?_,?_⟩
    · rw [← first_relative_autocorrelation a b c d A B C D hA hC]
      exact h1
    · rw [← second_relative_autocorrelation a b c d A B C D hA hD]
      exact h2
  · rintro ⟨t,ht,h1,h2⟩
    have h : Complex.normSq (1:ℂ)=1 := by simp
    refine ⟨t,1,1,1,ht,h,h,h,?_,?_⟩
    · rw [first_relative_autocorrelation a b c d t 1 1 1 ht h]
      simpa [commonPhase] using h1
    · rw [second_relative_autocorrelation a b c d t 1 1 1 ht h]
      simpa [commonPhase] using h2

/-- The actual four affine coefficient rows. The first bit selects the
relative component, and the second bit selects its real or imaginary part.
Each triple consists of the X coefficient, the Y coefficient, and right-hand side. -/
def phaseRow (a b c d : Fin 3 → ℂ) (i : Bool × Bool) : ℝ × ℝ × ℝ :=
  let p : Fin 3 → ℂ := if i.1 then (fun j => conj (a j)*d j) else (fun j => conj (a j)*c j)
  let q : Fin 3 → ℂ := if i.1 then (fun j => -b j*conj (c j)) else (fun j => b j*conj (d j))
  let K := cross p p+cross q q
  let U := cross q p
  let V := cross p q
  if i.2 then (U.im+V.im,U.re-V.re,-K.im)
  else (U.re+V.re,V.im-U.im,-K.re)

/-- A literal shared-phase compatibility problem is equivalent to one point
on the real unit circle satisfying precisely its four coefficient rows. -/
theorem shared_phase_real_iff (a b c d : Fin 3 → ℂ) :
    (∃ A B C D : ℂ, Complex.normSq A=1 ∧ Complex.normSq B=1 ∧
      Complex.normSq C=1 ∧ Complex.normSq D=1 ∧
      cross (firstRelative a b c d A B C D) (firstRelative a b c d A B C D)=0 ∧
      cross (secondRelative a b c d A B C D) (secondRelative a b c d A B C D)=0) ↔
    (∃ X Y : ℝ, X^2+Y^2=1 ∧ ∀ i : Bool × Bool,
      (phaseRow a b c d i).1*X+(phaseRow a b c d i).2.1*Y=(phaseRow a b c d i).2.2) := by
  rw [shared_phase_iff a b c d]
  let f : Fin 3 → ℂ := fun i => conj (a i)*c i
  let g : Fin 3 → ℂ := fun i => b i*conj (d i)
  let h : Fin 3 → ℂ := fun i => conj (a i)*d i
  let k : Fin 3 → ℂ := fun i => -b i*conj (c i)
  change (∃ t : ℂ, Complex.normSq t=1 ∧
      cross (mix f g t) (mix f g t)=0 ∧ cross (mix h k t) (mix h k t)=0) ↔ _
  constructor
  · rintro ⟨t,ht,h1,h2⟩
    have hh := (two_autocorrelations_iff f g h k t ht).mp ⟨h1,h2⟩
    refine ⟨t.re,t.im,(unit_iff_real_circle t).mp ht,?_⟩
    rintro ⟨i,j⟩
    cases i <;> cases j
    · simpa [phaseRow,f,g,h,k] using hh.1.1
    · simpa [phaseRow,f,g,h,k] using hh.1.2
    · simpa [phaseRow,f,g,h,k] using hh.2.1
    · simpa [phaseRow,f,g,h,k] using hh.2.2
  · rintro ⟨X,Y,hcircle,hr⟩
    let t : ℂ := ⟨X,Y⟩
    have ht : Complex.normSq t=1 := (unit_iff_real_circle t).mpr (by exact hcircle)
    refine ⟨t,ht,?_⟩
    apply (two_autocorrelations_iff f g h k t ht).mpr
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
    · simpa [phaseRow,f,g,h,k,t] using hr (false,false)
    · simpa [phaseRow,f,g,h,k,t] using hr (false,true)
    · simpa [phaseRow,f,g,h,k,t] using hr (true,false)
    · simpa [phaseRow,f,g,h,k,t] using hr (true,true)

/-- An augmented determinant from any three of the actual four rows. -/
def phaseMinor (a b c d : Fin 3 → ℂ) (i j k : Bool × Bool) : ℝ :=
  let u := phaseRow a b c d i
  let v := phaseRow a b c d j
  let w := phaseRow a b c d k
  u.1*(v.2.1*w.2.2-v.2.2*w.2.1)-
    u.2.1*(v.1*w.2.2-v.2.2*w.1)+u.2.2*(v.1*w.2.1-v.2.1*w.1)

/-- The finite certificate used in the written generic theorem:
a nonzero augmented minor of the actual rows excludes every choice of the
four unit component phases, without any coefficient-rank hypothesis. -/
theorem nonzero_phase_minor_incompatible (a b c d : Fin 3 → ℂ) (i j k : Bool × Bool)
    (hn : phaseMinor a b c d i j k≠0) :
    ¬ (∃ A B C D : ℂ, Complex.normSq A=1 ∧ Complex.normSq B=1 ∧
      Complex.normSq C=1 ∧ Complex.normSq D=1 ∧
      cross (firstRelative a b c d A B C D) (firstRelative a b c d A B C D)=0 ∧
      cross (secondRelative a b c d A B C D) (secondRelative a b c d A B C D)=0) := by
  intro hc
  obtain ⟨X,Y,_,hr⟩ := (shared_phase_real_iff a b c d).mp hc
  apply hn
  exact augmented_minor_zero
    (phaseRow a b c d i).1 (phaseRow a b c d i).2.1
    (phaseRow a b c d j).1 (phaseRow a b c d j).2.1
    (phaseRow a b c d k).1 (phaseRow a b c d k).2.1
    (phaseRow a b c d i).2.2 (phaseRow a b c d j).2.2 (phaseRow a b c d k).2.2
    X Y (hr i) (hr j) (hr k)

end D5.S3.Quantum.FourierCircuit.KramersCommonPhaseAutocorrelation
