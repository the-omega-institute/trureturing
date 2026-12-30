/- GID: D5/S3/Quantum/FourierCircuit/Axial/KramersOrderThreeCubicObstruction
   generality: G
   mirror-B: D5/B/S3/Quantum/FourierCircuit/Axial/KramersOrderThreeCubicObstruction
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Actual component-autocorrelation imaginary Gram and exact cubic discriminant obstruct the high nondegenerate axial increment chart. -/
import D5.S3.Quantum.FourierCircuit.KramersCommonPhaseAutocorrelation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace D5.S3.Quantum.FourierCircuit.Axial.KramersOrderThreeCubicObstruction
private def A (R P Q : ℝ) := -2*R^3-3*R^2+4*R*P+4*R*Q+2*R+6*P+6*Q+3
private def B (R P Q : ℝ) := -R^3-2*R^2*P+2*R*P+2*R*Q+R+4*P^2+4*P*Q+2*P
private def C (R P Q : ℝ) := -R^4+4*R^2*P-4*R^2*Q+R^2-4*P^2+8*P*Q-2*P+12*Q^2+6*Q
private def delta (R P Q : ℝ) := 1+2*Q-R^2+2*P
private def K (R Q : ℝ) := 96*Q*R+72*Q+16*R^4-24*R^3-24*R^2+12*R+9
private theorem scalar_no_go (x y z R P Q : ℝ)
  (hR : R=x+y+z) (hP : P=x*y+y*z+z*x) (hQ : Q=x*y*z)
  (hhigh : 3/2 < R) (hp : P=R/2) (hd : delta R P Q ≠ 0)
  (h : P*A R P Q*(A R P Q*C R P Q-B R P Q^2)+
       (delta R P Q)^2*(A R P Q^2*P-2*A R P Q*B R P Q*R+3*B R P Q^2)=0) : False := by
  have hfac : P*A R P Q*(A R P Q*C R P Q-B R P Q^2)+
       (delta R P Q)^2*(A R P Q^2*P-2*A R P Q*B R P Q*R+3*B R P Q^2)=
       R*(delta R P Q)^3*K R Q/2 := by
    rw [hp]
    unfold A B C delta K
    ring
  have hzero : R*(delta R P Q)^3*K R Q=0 := by linarith [hfac]
  have hK : K R Q=0 :=
    (mul_eq_zero.mp hzero).resolve_left (mul_ne_zero (by linarith) (pow_ne_zero 3 hd))
  have hdisc : (x-y)^2*(y-z)^2*(z-x)^2 =
      R^2*P^2-4*P^3-4*R^3*Q-27*Q^2+18*R*P*Q := by
    rw [hR,hP,hQ]
    ring
  rw [hp] at hdisc
  have hid : 192*(4*R+3)^2*(R^2*(R/2)^2-4*(R/2)^3-4*R^3*Q-27*Q^2+18*R*(R/2)*Q)
      +(2*R-3)^2*(8*R^3-18*R-9)^2=0 := by
    unfold K at hK
    linear_combination (Q*(-864*R-648)+16*R^4-24*R^3+108*R+81)*hK
  rw [←hdisc] at hid
  have hc : 8*R^3-18*R-9 ≠ 0 := by
    intro hz
    have hd' : 12*(4*R+3)*delta R P Q+(2*R+3)*(8*R^3-18*R-9)=0 := by
      rw [hp]
      unfold delta K at *
      linear_combination hK
    rw [hz,mul_zero,add_zero] at hd'
    exact (mul_ne_zero (by positivity) hd) hd'
  have hpos : 0 < (2*R-3)^2*(8*R^3-18*R-9)^2 :=
    mul_pos (sq_pos_of_ne_zero (by linarith)) (sq_pos_of_ne_zero hc)
  have hn : 0 ≤ 192*(4*R+3)^2*((x-y)^2*(y-z)^2*(z-x)^2) := by positivity
  linarith


private def adjForm (a b c d e f x y z X Y Z : ℝ) : ℝ :=
  (b*c-e^2)*x*X+(a*c-f^2)*y*Y+(a*b-d^2)*z*Z+
  (e*f-c*d)*(x*Y+y*X)+(d*f-a*e)*(y*Z+z*Y)+(d*e-b*f)*(z*X+x*Z)

private def modelForm (r s t x y z X Y Z : ℝ) : ℝ :=
  adjForm (1-r^2) (1-s^2) (1-t^2) (r*s-t) (s*t-r) (t*r-s) x y z X Y Z

private def gramDet (a b c d e f : ℝ) : ℝ := a*b*c+2*d*e*f-a*e^2-b*f^2-c*d^2

private def dot3 (a b c x y z : ℝ) : ℝ := a*x+b*y+c*z

private def det3 (p q r x y z u v w : ℝ) : ℝ :=
  p*(y*w-z*v)-q*(x*w-z*u)+r*(x*v-y*u)

private def coordForm (p q r x y z u v w a b c X Y Z : ℝ) : ℝ :=
  adjForm (dot3 p x u p x u) (dot3 q y v q y v) (dot3 r z w r z w)
    (dot3 p x u q y v) (dot3 q y v r z w) (dot3 r z w p x u) a b c X Y Z

private theorem det_identity (p q r x y z u v w : ℝ) :
    gramDet (dot3 p x u p x u) (dot3 q y v q y v) (dot3 r z w r z w)
      (dot3 p x u q y v) (dot3 q y v r z w) (dot3 r z w p x u) =
    (det3 p q r x y z u v w)^2 := by
  unfold gramDet dot3 det3
  ring

private theorem coord_norm (p q r x y z u v w : ℝ) :
    coordForm p q r x y z u v w p q r p q r = (det3 p q r x y z u v w)^2 := by
  unfold coordForm adjForm dot3 det3
  ring

private theorem coord_orth (p q r x y z u v w : ℝ) :
    coordForm p q r x y z u v w p q r 1 1 1 =
      det3 p q r x y z u v w*(x*v-y*u+y*w-z*v+z*u-x*w) := by
  unfold coordForm adjForm dot3 det3
  ring

private theorem coord_positive (p q r x y z u v w : ℝ)
    (hn : det3 p q r x y z u v w ≠ 0) :
    0 < coordForm p q r x y z u v w 1 1 1 1 1 1 := by
  let k := x*v-y*u+y*w-z*v+z*u-x*w
  let l := u*q-v*p+v*r-w*q+w*p-u*r
  let m := p*y-q*x+q*z-r*y+r*x-p*z
  have hs : coordForm p q r x y z u v w 1 1 1 1 1 1=k^2+l^2+m^2 := by
    dsimp [k,l,m]
    unfold coordForm adjForm dot3
    ring
  rw [hs]
  by_contra! h
  have hk : k=0 := by nlinarith [sq_nonneg k,sq_nonneg l,sq_nonneg m]
  have hl : l=0 := by nlinarith [sq_nonneg k,sq_nonneg l,sq_nonneg m]
  have hm : m=0 := by nlinarith [sq_nonneg k,sq_nonneg l,sq_nonneg m]
  have hdet : det3 p q r x y z u v w=p*k+x*l+u*m := by
    dsimp [k,l,m]
    unfold det3
    ring
  rw [hk,hl,hm] at hdet
  apply hn
  linarith

private theorem affine_coordinates (r s t p q u : ℝ)
    (h : (s-t)*p+(t-r)*q+(r-s)*u=0)
    (hne : ¬(r=s ∧ s=t)) :
    ∃ L a b : ℝ, L≠0 ∧ L*p=a+b*r ∧ L*q=a+b*s ∧ L*u=a+b*t := by
  by_cases hrs : r=s
  · have hst : s≠t := fun hst => hne ⟨hrs,hst⟩
    refine ⟨s-t,s*u-t*q,q-u,sub_ne_zero.mpr hst,?_,by ring,by ring⟩
    linear_combination h
  · refine ⟨r-s,r*q-s*p,p-q,sub_ne_zero.mpr hrs,by ring,by ring,?_⟩
    linear_combination h

private theorem model_moments (r s t R P Q : ℝ)
    (hR : R=r+s+t) (hP : P=r*s+s*t+t*r) (hQ : Q=r*s*t) :
    modelForm r s t 1 1 1 1 1 1=A R P Q ∧
    modelForm r s t r s t 1 1 1=B R P Q ∧
    modelForm r s t r s t r s t=C R P Q ∧
    gramDet (1-r^2) (1-s^2) (1-t^2) (r*s-t) (s*t-r) (t*r-s)=(delta R P Q)^2 := by
  rw [hR,hP,hQ]
  unfold modelForm adjForm A B C gramDet delta
  refine ⟨?_,?_,?_,?_⟩ <;> ring

private theorem physical_core (r s t p q u x y z U V W : ℝ)
    (h0 : dot3 p x U p x U=1-r^2)
    (h1 : dot3 q y V q y V=1-s^2)
    (h2 : dot3 u z W u z W=1-t^2)
    (h01 : dot3 p x U q y V=r*s-t)
    (h12 : dot3 q y V u z W=s*t-r)
    (h20 : dot3 u z W p x U=t*r-s)
    (hreal : r*s+s*t+t*r+p*q+q*u+u*p=0)
    (hrealB : x*y+y*z+z*x+U*V+V*W+W*U=0)
    (him : (s-t)*p+(t-r)*q+(r-s)*u=0)
    (himB : x*V-y*U+y*W-z*V+z*U-x*W=0)
    (hdet : det3 p q u x y z U V W ≠ 0)
    (hhigh : 3/2<r+s+t) : False := by
  let R := r+s+t
  let P := r*s+s*t+t*r
  let Q := r*s*t
  have hp : P=R/2 := by
    dsimp [P,R]
    unfold dot3 at h01 h12 h20
    linarith
  have hn : ¬(r=s ∧ s=t) := by
    rintro ⟨hrs,hst⟩
    have hr : 1/2<r := by linarith
    have hpp := hp
    dsimp [P,R] at hpp
    rw [←hrs,←hst,←hrs] at hpp
    nlinarith [mul_pos (show 0<r by linarith) (sub_pos.mpr hr)]
  rcases affine_coordinates r s t p q u him hn with ⟨L,a,b,hL,hp0,hp1,hp2⟩
  have heq (a b c X Y Z : ℝ) :
      coordForm p q u x y z U V W a b c X Y Z=modelForm r s t a b c X Y Z := by
    unfold coordForm modelForm
    rw [h0,h1,h2,h01,h12,h20]
  obtain ⟨hA,hB,hC,hD⟩ := model_moments r s t R P Q rfl rfl rfl
  have hApos : 0<A R P Q := by
    rw [←hA,←heq]
    exact coord_positive p q u x y z U V W hdet
  have hD' : (det3 p q u x y z U V W)^2=(delta R P Q)^2 := by
    rw [←det_identity,h0,h1,h2,h01,h12,h20,hD]
  have hdn : delta R P Q≠0 := by
    intro hz
    rw [hz,zero_pow (by norm_num : 2≠0)] at hD'
    exact (pow_ne_zero 2 hdet) hD'
  have hnrm : modelForm r s t p q u p q u=(delta R P Q)^2 := by
    rw [←heq,coord_norm,hD']
  have hort : modelForm r s t p q u 1 1 1=0 := by
    rw [←heq,coord_orth,himB,mul_zero]
  have ha : a*A R P Q+b*B R P Q=0 := by
    rw [←hA,←hB]
    have hline : modelForm r s t (L*p) (L*q) (L*u) 1 1 1 =
      a*modelForm r s t 1 1 1 1 1 1+b*modelForm r s t r s t 1 1 1 := by
      rw [hp0,hp1,hp2]
      unfold modelForm adjForm
      ring
    have hlin : modelForm r s t (L*p) (L*q) (L*u) 1 1 1 =
      L*modelForm r s t p q u 1 1 1 := by
      unfold modelForm adjForm
      ring
    rw [hlin,hort,mul_zero] at hline
    exact hline.symm
  let AA := A R P Q
  let BB := B R P Q
  let CC := C R P Q
  have he0 : L*AA*p=b*(AA*r-BB) := by
    dsimp [AA,BB]
    linear_combination A R P Q*hp0+ha
  have he1 : L*AA*q=b*(AA*s-BB) := by
    dsimp [AA,BB]
    linear_combination A R P Q*hp1+ha
  have he2 : L*AA*u=b*(AA*t-BB) := by
    dsimp [AA,BB]
    linear_combination A R P Q*hp2+ha
  have hnorm' : (L*AA)^2*(delta R P Q)^2=b^2*AA*(AA*CC-BB^2) := by
    rw [←hnrm]
    calc
      _ = modelForm r s t (L*AA*p) (L*AA*q) (L*AA*u) (L*AA*p) (L*AA*q) (L*AA*u) := by
        unfold modelForm adjForm
        ring
      _ = b^2*(AA^2*modelForm r s t r s t r s t-2*AA*BB*modelForm r s t r s t 1 1 1+
          BB^2*modelForm r s t 1 1 1 1 1 1) := by
        rw [he0,he1,he2]
        unfold modelForm adjForm
        ring
      _ = _ := by rw [hA,hB,hC]; dsimp [AA,BB,CC]; ring
  have hreal' : (L*AA)^2*P+b^2*(AA^2*P-2*AA*BB*R+3*BB^2)=0 := by
    have hsum : (L*AA*p)*(L*AA*q)+(L*AA*q)*(L*AA*u)+(L*AA*u)*(L*AA*p) =
        b^2*(AA^2*P-2*AA*BB*R+3*BB^2) := by
      rw [he0,he1,he2]
      dsimp [P,R]
      ring
    dsimp [P] at hsum ⊢
    linear_combination (L*AA)^2*hreal-hsum
  have helim : (L*AA)^2*(P*AA*(AA*CC-BB^2)+(delta R P Q)^2*(AA^2*P-2*AA*BB*R+3*BB^2))=0 := by
    linear_combination AA*(AA*CC-BB^2)*hreal'+(AA^2*P-2*AA*BB*R+3*BB^2)*hnorm'
  have hLA : (L*AA)^2≠0 := pow_ne_zero 2 (mul_ne_zero hL hApos.ne')
  have hfinal := (mul_eq_zero.mp helim).resolve_left hLA
  exact scalar_no_go r s t R P Q rfl rfl rfl hhigh hp hdn hfinal

open scoped ComplexConjugate
open D5.S3.Quantum.FourierCircuit.KramersCommonPhaseAutocorrelation

/-- Literal Gram entry for the imaginary parts of the two complex components of a quaternion increment. -/
def incrementImagDot (a b : Fin 3 → ℂ) (i j : Fin 3) : ℝ :=
  (a i).im*(a j).im+(b i).re*(b j).re+(b i).im*(b j).im

/-- Oriented determinant of the three actual imaginary coordinate columns. -/
def incrementImagDet (a b : Fin 3 → ℂ) : ℝ :=
  det3 (a 0).im (a 1).im (a 2).im (b 0).re (b 1).re (b 2).re
    (b 0).im (b 1).im (b 2).im

/-- The high real-sum order-three quaternion increment chart is impossible
when both actual complex autocorrelations vanish and its imaginary Gram is nondegenerate.
The three diagonal and three pair entries are the literal unit-product Gram constraints. -/
theorem no_high_nondegenerate_autocorrelation (a b : Fin 3 → ℂ)
    (hA : cross a a=0) (hB : cross b b=0)
    (hdiag : ∀ i, incrementImagDot a b i i=1-(a i).re^2)
    (h01 : incrementImagDot a b 0 1=(a 0).re*(a 1).re-(a 2).re)
    (h12 : incrementImagDot a b 1 2=(a 1).re*(a 2).re-(a 0).re)
    (h20 : incrementImagDot a b 2 0=(a 2).re*(a 0).re-(a 1).re)
    (hdet : incrementImagDet a b≠0)
    (hhigh : 3/2 < (a 0).re+(a 1).re+(a 2).re) : False := by
  have har := congrArg Complex.re hA
  have hai := congrArg Complex.im hA
  have hbr := congrArg Complex.re hB
  have hbi := congrArg Complex.im hB
  simp only [cross,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.conj_re,Complex.conj_im,Complex.zero_re,Complex.zero_im] at har hai hbr hbi
  apply physical_core (a 0).re (a 1).re (a 2).re (a 0).im (a 1).im (a 2).im
    (b 0).re (b 1).re (b 2).re (b 0).im (b 1).im (b 2).im
  · simpa [dot3,incrementImagDot] using hdiag 0
  · simpa [dot3,incrementImagDot] using hdiag 1
  · simpa [dot3,incrementImagDot] using hdiag 2
  · simpa [dot3,incrementImagDot] using h01
  · simpa [dot3,incrementImagDot] using h12
  · simpa [dot3,incrementImagDot] using h20
  · linarith [har]
  · linarith [hbr]
  · linear_combination hai
  · linear_combination -hbi
  · exact hdet
  · exact hhigh

end D5.S3.Quantum.FourierCircuit.Axial.KramersOrderThreeCubicObstruction
#print axioms D5.S3.Quantum.FourierCircuit.Axial.KramersOrderThreeCubicObstruction.no_high_nondegenerate_autocorrelation

