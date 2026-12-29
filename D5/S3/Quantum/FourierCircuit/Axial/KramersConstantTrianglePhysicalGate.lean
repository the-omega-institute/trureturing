/- GID: D5/S3/Quantum/FourierCircuit/Axial/KramersConstantTrianglePhysicalGate
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/Axial/KramersConstantTrianglePhysicalGate
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Literal unequal rotor overlap attachment and exact scaled physical quaternion gate after adjugate mass transport. -/
import D5.S3.Quantum.FourierCircuit.Axial.KramersUnequalAxialQuartics
import Mathlib.Algebra.Quaternion
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open scoped Quaternion

namespace D5.S3.Quantum.FourierCircuit.Axial.KramersConstantTrianglePhysicalGate
open KramersUnequalAxialQuartics

/-- Undo the normalized minority twist by rotating the majority pair by
the conjugate primitive root on the actual chirped component. -/
def majorityTwist (e : ℝ) (equal : Bool) (q : ℍ[ℝ]) : ℍ[ℝ] :=
  if equal then ⟨q.re,q.imI,(-q.imJ+e*q.imK)/2,(-e*q.imJ-q.imK)/2⟩
  else ⟨(-q.re+e*q.imI)/2,(-e*q.re-q.imI)/2,q.imJ,q.imK⟩

/-- The literal relative B0-C0 overlap before its positive Fourier scale. -/
def actualOverlap (c1 s1 c2 s2 u v P Q c s e : ℝ) (equal : Bool) : ℍ[ℝ] :=
  relativeRotorRow c1 s1 c2 s2 u v P Q c s 0+
  majorityTwist e equal (relativeRotorRow c1 s1 c2 s2 u v P Q c s 1)+
  majorityTwist e equal (relativeRotorRow c1 s1 c2 s2 u v P Q c s 2)

private def qscale (a : ℝ) (q : ℍ[ℝ]) : ℍ[ℝ] :=
  ⟨a*q.re,a*q.imI,a*q.imJ,a*q.imK⟩

/-- Literal scaled polynomial overlap used by the exact physical gate
certificate. The adjugate numerators are Np,Nq and determinant T. -/
def polynomialOverlap (A B C D u v T Np Nq e : ℝ) (equal : Bool) : ℍ[ℝ] :=
  qscale (Np^2+Nq^2) ⟨-D*v,-C*u,B*u,A*v⟩+
    qscale (2*T) (majorityTwist e equal ⟨A*Np,B*Nq,C*Nq,D*Np⟩)

private theorem overlap_attach (c1 s1 c2 s2 u v P Q c s T Np Nq e : ℝ) (equal : Bool)
    (hTP : T*P=c*Np) (hTQ : T*Q=c*Nq)
    (hT2 : T^2=c^2*(Np^2+Nq^2)) (hT : T≠0) :
    let A:=c1*c2+s1*s2
    let B:=c1*c2-s1*s2
    let C:=s1*c2+c1*s2
    let D:=s1*c2-c1*s2
    qscale (Np^2+Nq^2) (actualOverlap c1 s1 c2 s2 u v P Q c s e equal)=
      polynomialOverlap A B C D u v T Np Nq e equal := by
  let N := Np^2+Nq^2
  have h1 : T*(N*c*P-T*Np)=0 := by
    dsimp [N]
    linear_combination (Np^2+Nq^2)*c*hTP-Np*hT2
  have h2 : T*(N*c*Q-T*Nq)=0 := by
    dsimp [N]
    linear_combination (Np^2+Nq^2)*c*hTQ-Nq*hT2
  have hp : N*c*P=T*Np := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hT)
  have hq : N*c*Q=T*Nq := sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hT)
  dsimp [N] at hp hq
  cases equal <;> ext <;> simp [qscale,actualOverlap,polynomialOverlap,majorityTwist,relativeRotorRow]
  all_goals first
    | linear_combination 2*(c1*c2+s1*s2)*hp
    | linear_combination 2*(c1*c2-s1*s2)*hq
    | linear_combination 2*(s1*c2+c1*s2)*hq
    | linear_combination 2*(s1*c2-c1*s2)*hp
    | linear_combination -(c1*c2+s1*s2)*hp+e*(c1*c2-s1*s2)*hq
    | linear_combination -e*(c1*c2+s1*s2)*hp-(c1*c2-s1*s2)*hq
    | linear_combination -(s1*c2+c1*s2)*hq+e*(s1*c2-c1*s2)*hp
    | linear_combination -e*(s1*c2+c1*s2)*hq-(s1*c2-c1*s2)*hp

/-- The literal real dot governing the physical paired-quaternion
complex mutual unbiasedness gate. -/
def physicalGate (g n m : ℍ[ℝ]) : ℝ :=
  let rot:=g*m*star g
  n.imI*rot.imI+n.imJ*rot.imJ+n.imK*rot.imK

private theorem gate_scale (a : ℝ) (g n m : ℍ[ℝ]) :
    physicalGate (qscale a g) n m=a^2*physicalGate g n m := by
  simp [physicalGate,qscale]
  ring

/-- The actual target Bloch line scaled by the positive source transverse factor. -/
def targetAxis (c s e : ℝ) : ℍ[ℝ] := ⟨0,2*c*s,-(c^2-s^2),e*(c^2-s^2)⟩

/-- The full literal scaled physical gate used in the finite triangle
certificate follows from the actual normalized quaternion relative overlap,
with the stated adjugate identities and nonzero determinant. -/
theorem polynomial_physical_gate (c1 s1 c2 s2 u v P Q c s T Np Nq e : ℝ) (equal : Bool)
    (hTP : T*P=c*Np) (hTQ : T*Q=c*Nq)
    (hT2 : T^2=c^2*(Np^2+Nq^2)) (hT : T≠0)
    (hg : physicalGate (actualOverlap c1 s1 c2 s2 u v P Q c s e equal)
      (targetAxis c1 s1 e) (targetAxis c2 s2 (if equal then e else -e))=0) :
    physicalGate (polynomialOverlap (c1*c2+s1*s2) (c1*c2-s1*s2)
      (s1*c2+c1*s2) (s1*c2-c1*s2) u v T Np Nq e equal)
      (targetAxis c1 s1 e) (targetAxis c2 s2 (if equal then e else -e))=0 := by
  rw [←overlap_attach c1 s1 c2 s2 u v P Q c s T Np Nq e equal hTP hTQ hT2 hT,
    gate_scale,hg,mul_zero]

end D5.S3.Quantum.FourierCircuit.Axial.KramersConstantTrianglePhysicalGate
