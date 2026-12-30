/- GID: D5/S3/Quantum/FourierCircuit/Axial/KramersUnequalAxialQuartics
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/Axial/KramersUnequalAxialQuartics
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Exact homogeneous quartic obstruction for literal unequal-rotor three-row component autocorrelations, including singular adjugate branches. -/
import D5.S3.Quantum.FourierCircuit.KramersCommonPhaseAutocorrelation
import Mathlib.Algebra.Quaternion
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped ComplexConjugate Quaternion

namespace D5.S3.Quantum.FourierCircuit.Axial.KramersUnequalAxialQuartics
open KramersCommonPhaseAutocorrelation

private def alphaRows (A B pa qa P Q c s : ℝ) : Fin 3 → ℂ :=
  fun i => if i=0 then ⟨pa,qa⟩ else if i=1 then ⟨A*(P*c-Q*s),B*(Q*c+P*s)⟩ else
    ⟨A*(P*c+Q*s),B*(Q*c-P*s)⟩
private def betaRows (C D pb qb P Q c s : ℝ) : Fin 3 → ℂ :=
  fun i => if i=0 then ⟨pb,qb⟩ else if i=1 then ⟨C*(Q*c+P*s),D*(P*c-Q*s)⟩ else
    ⟨C*(Q*c-P*s),D*(P*c+Q*s)⟩

private theorem closure_equations (A B C D pa qa pb qb P Q c s : ℝ)
    (hp : P^2+Q^2=1) (ht : c^2+s^2=1) (hs : s≠0)
    (ha : cross (alphaRows A B pa qa P Q c s) (alphaRows A B pa qa P Q c s)=0)
    (hb : cross (betaRows C D pb qb P Q c s) (betaRows C D pb qb P Q c s)=0) :
    B*pa*P+A*qa*Q=A*B*c ∧
    C*qb*P+D*pb*Q=C*D*c ∧
    (A^2+B^2)*c^2+(B^2-A^2)*Q^2-B^2+2*c*(A*pa*P+B*qa*Q)=0 ∧
    (C^2+D^2)*c^2+(C^2-D^2)*Q^2-C^2+2*c*(D*qb*P+C*pb*Q)=0 := by
  have haI := congrArg Complex.im ha
  have hbI := congrArg Complex.im hb
  have haR := congrArg Complex.re ha
  have hbR := congrArg Complex.re hb
  simp [cross,alphaRows,Complex.add_re,Complex.mul_re,Complex.conj_re,
    Complex.conj_im] at haR
  simp [cross,betaRows,Complex.add_re,Complex.mul_re,Complex.conj_re,
    Complex.conj_im] at hbR
  simp [cross,alphaRows,Complex.add_im,Complex.mul_im,Complex.conj_re,
    Complex.conj_im] at haI
  simp [cross,betaRows,Complex.add_im,Complex.mul_im,Complex.conj_re,
    Complex.conj_im] at hbI
  have h1 : (2*s)*(B*pa*P+A*qa*Q-A*B*c)=0 := by
    linear_combination -haI+2*s*A*B*c*hp
  have h2 : (2*s)*(C*qb*P+D*pb*Q-C*D*c)=0 := by
    linear_combination hbI+2*s*C*D*c*hp
  have hs2 : 2*s≠0 := mul_ne_zero (by norm_num) hs
  have h1' := (mul_eq_zero.mp h1).resolve_left hs2
  have h2' := (mul_eq_zero.mp h2).resolve_left hs2
  refine ⟨sub_eq_zero.mp h1',sub_eq_zero.mp h2',?_,?_⟩
  · linear_combination haR-(A^2*c^2-B^2*s^2)*hp-
      (B^2*(Q^2-1)-A^2*Q^2)*ht
  · linear_combination hbR-(D^2*c^2-C^2*s^2)*hp-
      (C^2*(Q^2-1)-D^2*Q^2)*ht

/-- Exact adjugate elimination for the actual three-row complex component arrays.
The minority values are the literal complex coordinates after either chirp.
No inverse of the imaginary coefficient matrix is used. -/
private theorem unequal_rotor_quartics (A B C D pa qa pb qb u v P Q c s : ℝ)
    (hAD : A^2+D^2=1) (hBC : B^2+C^2=1)
    (huv : u^2+v^2=1) (hp : P^2+Q^2=1) (ht : c^2+s^2=1)
    (hc : c≠0) (hs : s≠0)
    (ha : cross (alphaRows A B pa qa P Q c s) (alphaRows A B pa qa P Q c s)=0)
    (hb : cross (betaRows C D pb qb P Q c s) (betaRows C D pb qb P Q c s)=0) :
    let T := B*pa*D*pb-A*qa*C*qb
    let NP := D*pb*A*B-A*qa*C*D
    let NQ := B*pa*C*D-C*qb*A*B
    (NP^2+NQ^2)*(u^2+v^2)-2*T^2-
      2*T*((A*pa+D*qb)*NP+(B*qa+C*pb)*NQ)=0 ∧
    (A^2+B^2)*T^2-(B^2*NP^2+A^2*NQ^2)*(u^2+v^2)+
      2*T*(A*pa*NP+B*qa*NQ)=0 := by
  obtain ⟨hiA,hiB,hra,hrb⟩ := closure_equations A B C D pa qa pb qb P Q c s hp ht hs ha hb
  let T := B*pa*D*pb-A*qa*C*qb
  let NP := D*pb*A*B-A*qa*C*D
  let NQ := B*pa*C*D-C*qb*A*B
  change (NP^2+NQ^2)*(u^2+v^2)-2*T^2-
    2*T*((A*pa+D*qb)*NP+(B*qa+C*pb)*NQ)=0 ∧
    (A^2+B^2)*T^2-(B^2*NP^2+A^2*NQ^2)*(u^2+v^2)+
    2*T*(A*pa*NP+B*qa*NQ)=0
  have hTP : T*P=c*NP := by
    dsimp [T,NP]
    linear_combination D*pb*hiA-A*qa*hiB
  have hTQ : T*Q=c*NQ := by
    dsimp [T,NQ]
    linear_combination B*pa*hiB-C*qb*hiA
  have hT2 : T^2=c^2*(NP^2+NQ^2) := by
    linear_combination (T*P+c*NP)*hTP+(T*Q+c*NQ)*hTQ-T^2*hp
  have hsum : 2*c^2-1+2*c*((A*pa+D*qb)*P+(B*qa+C*pb)*Q)=0 := by
    linear_combination hra+hrb-c^2*hAD-c^2*hBC+Q^2*hAD-Q^2*hBC+hBC
  rw [huv,mul_one,mul_one]
  have hc2 : c^2≠0 := pow_ne_zero _ hc
  constructor
  · apply (mul_eq_zero.mp (?_ : c^2*((NP^2+NQ^2)-2*T^2-
      2*T*((A*pa+D*qb)*NP+(B*qa+C*pb)*NQ))=0)).resolve_left hc2
    linear_combination -T^2*hsum-hT2+
      2*c*T*(A*pa+D*qb)*hTP+2*c*T*(B*qa+C*pb)*hTQ
  · apply (mul_eq_zero.mp (?_ : c^2*((A^2+B^2)*T^2-(B^2*NP^2+A^2*NQ^2)+
      2*T*(A*pa*NP+B*qa*NQ))=0)).resolve_left hc2
    linear_combination T^2*hra-(B^2-A^2)*(T*Q+c*NQ)*hTQ+B^2*hT2-
      2*c*T*A*pa*hTP-2*c*T*B*qa*hTQ


/-- Literal unchirped relative quaternion row from the two unit source
rotors and the minority-row complex-times-J ratio. -/
def relativeRotorRow (c1 s1 c2 s2 u v P Q c s : ℝ) (i : Fin 3) : ℍ[ℝ] :=
  let z : ℍ[ℝ] := if i=0 then ⟨0,0,u,v⟩ else if i=1 then
    ⟨P*c-Q*s,Q*c+P*s,0,0⟩ else ⟨P*c+Q*s,Q*c-P*s,0,0⟩
  (⟨c1,0,0,s1⟩ : ℍ[ℝ])*z*star (⟨c2,0,0,s2⟩ : ℍ[ℝ])

/-- Alpha component of the literal relative row, with the normalized
minority twist for opposite source chirps. -/
def rotorAlpha (c1 s1 c2 s2 u v P Q c s e : ℝ) (equal : Bool) (i : Fin 3) : ℂ :=
  let q := relativeRotorRow c1 s1 c2 s2 u v P Q c s i
  let z : ℂ := ⟨q.re,q.imI⟩
  if i=0 ∧ equal=false then (⟨-1/2,e/2⟩ : ℂ)*z else z

/-- Beta component, with the normalized minority twist for equal chirps. -/
def rotorBeta (c1 s1 c2 s2 u v P Q c s e : ℝ) (equal : Bool) (i : Fin 3) : ℂ :=
  let q := relativeRotorRow c1 s1 c2 s2 u v P Q c s i
  let z : ℂ := ⟨q.imJ,q.imK⟩
  if i=0 ∧ equal=true then (⟨-1/2,e/2⟩ : ℂ)*z else z

/-- Both actual normalized relative quaternion component autocorrelations
force the two explicit homogeneous binary quartics on the minority angular
direction. The imaginary adjugate determinant can vanish; no inverse is used. -/
theorem actual_chirp_quartics (c1 s1 c2 s2 u v P Q c s e : ℝ) (equal : Bool)
    (h1 : c1^2+s1^2=1) (h2 : c2^2+s2^2=1)
    (huv : u^2+v^2=1) (hp : P^2+Q^2=1) (ht : c^2+s^2=1)
    (hc : c≠0) (hs : s≠0)
    (ha : cross (rotorAlpha c1 s1 c2 s2 u v P Q c s e equal)
      (rotorAlpha c1 s1 c2 s2 u v P Q c s e equal)=0)
    (hb : cross (rotorBeta c1 s1 c2 s2 u v P Q c s e equal)
      (rotorBeta c1 s1 c2 s2 u v P Q c s e equal)=0) :
    let A := c1*c2+s1*s2
    let B := c1*c2-s1*s2
    let C := s1*c2+c1*s2
    let D := s1*c2-c1*s2
    let pa := if equal then -D*v else (D*v+e*C*u)/2
    let qa := if equal then -C*u else (C*u-e*D*v)/2
    let pb := if equal then (-B*u-e*A*v)/2 else B*u
    let qb := if equal then (e*B*u-A*v)/2 else A*v
    let T := B*pa*D*pb-A*qa*C*qb
    let NP := D*pb*A*B-A*qa*C*D
    let NQ := B*pa*C*D-C*qb*A*B
    (NP^2+NQ^2)*(u^2+v^2)-2*T^2-
      2*T*((A*pa+D*qb)*NP+(B*qa+C*pb)*NQ)=0 ∧
    (A^2+B^2)*T^2-(B^2*NP^2+A^2*NQ^2)*(u^2+v^2)+
      2*T*(A*pa*NP+B*qa*NQ)=0 := by
  let A := c1*c2+s1*s2
  let B := c1*c2-s1*s2
  let C := s1*c2+c1*s2
  let D := s1*c2-c1*s2
  let pa := if equal then -D*v else (D*v+e*C*u)/2
  let qa := if equal then -C*u else (C*u-e*D*v)/2
  let pb := if equal then (-B*u-e*A*v)/2 else B*u
  let qb := if equal then (e*B*u-A*v)/2 else A*v
  have hAD : A^2+D^2=1 := by
    dsimp [A,D]
    linear_combination (c2^2+s2^2)*h1+h2
  have hBC : B^2+C^2=1 := by
    dsimp [B,C]
    linear_combination (c2^2+s2^2)*h1+h2
  have hα : rotorAlpha c1 s1 c2 s2 u v P Q c s e equal=
      alphaRows A B pa qa P Q c s := by
    funext i
    cases equal <;> fin_cases i <;> apply Complex.ext <;>
      simp [rotorAlpha,relativeRotorRow,alphaRows,A,B,C,D,pa,qa,
        Complex.mul_re,Complex.mul_im] <;> ring
  have hβ : rotorBeta c1 s1 c2 s2 u v P Q c s e equal=
      betaRows C D pb qb P Q c s := by
    funext i
    cases equal <;> fin_cases i <;> apply Complex.ext <;>
      simp [rotorBeta,relativeRotorRow,betaRows,A,B,C,D,pb,qb,
        Complex.mul_re,Complex.mul_im] <;> ring
  rw [hα] at ha
  rw [hβ] at hb
  exact unequal_rotor_quartics A B C D pa qa pb qb u v P Q c s hAD hBC huv hp ht hc hs ha hb

end D5.S3.Quantum.FourierCircuit.Axial.KramersUnequalAxialQuartics
