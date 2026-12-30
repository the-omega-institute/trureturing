/- GID: D5/S3/Quantum/FourierCircuit/KramersEqualAxialOppositeGate
   generality: G
   mirror-B: D5/B/S3/Quantum/FourierCircuit/KramersEqualAxialOppositeGate
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: [mathlib/module/Mathlib.Basic.Real.Basic, mathlib/module/Mathlib.Algebra.Quaternion, mathlib/module/Mathlib.Tactic.Ring, mathlib/module/Mathlib.Tactic.Linarith, mathlib/module/Mathlib.Tactic.LinearCombination]
   utility: none
   digest: Exact opposite-chirp algebraic mass root and strict literal scaled quaternion physical overlap gate. -/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Quaternion
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open scoped Quaternion

namespace D5.S3.Quantum.FourierCircuit.KramersEqualAxialOppositeGate

private def num (k : ℝ) : ℝ := 3*k^2-2*k+3
private def den (k : ℝ) : ℝ := 9*k^2+2*k+1

/-- The two literal opposite-chirp cyclic mass equations eliminate the
half-angle ratio and force the sole cubic on the positive axial square. -/
theorem opposite_mass_cubic (k r : ℝ) (hk : 0<k)
    (h1 : k*r^2+(3*k^2-2*k+1)*r-3+3*k=0)
    (h2 : r^2-(4+6*k)*r+1+3*k=0) :
    9*k^3-3*k-2=0 ∧ (1/2:ℝ)<k := by
  have hlin : den k*r=num k := by
    unfold den num
    linear_combination h1-k*h2
  have he : (num k)^2-(4+6*k)*num k*den k+(1+3*k)*(den k)^2=0 := by
    rw [←hlin]
    linear_combination (den k)^2*h2
  have hf : (num k)^2-(4+6*k)*num k*den k+(1+3*k)*(den k)^2=
      (9*k^2+18*k+1)*(9*k^3-3*k-2) := by unfold num den; ring
  rw [hf] at he
  have hp : 0<9*k^2+18*k+1 := by nlinarith only [sq_nonneg k,hk]
  have hc := (mul_eq_zero.mp he).resolve_left hp.ne'
  refine ⟨hc,?_⟩
  by_contra! hn
  have hk2 : 0≤k^2 := sq_nonneg _
  have hh := mul_nonneg hk2 (sub_nonneg.mpr hn)
  have hkk := mul_nonneg hk.le (sub_nonneg.mpr hn)
  nlinarith only [hc,hk,hh,hkk,hn]

/-- The equal-chirp real and imaginary cyclic mass equations force the
balanced axial square. The exact scalar equations are obtained by the
written equal-rotor normalization, with c the half-angle cosine and Q
the midpoint sine. -/
theorem equal_chirp_mass_balance (k t C c z Q : ℝ)
    (ht : t^2=k) (hC : C^2=1-k)
    (hz : (1+3*k)*z^2=1)
    (hi : t*c= -C*z*Q)
    (hsum : 2*c^2-1-6*t*C*z*Q*c=0)
    (hbeta : C^2*(Q^2-1+c^2)-4*t*C*z*Q*c=0) :
    k=1/3 := by
  have hp : t*C*z*Q*c= -k*c^2 := by
    linear_combination t*c*hi-c^2*ht
  have hcos : (2+6*k)*c^2=1 := by
    linear_combination hsum+6*hp
  have hsq : k*c^2=C^2*z^2*Q^2 := by
    linear_combination (t*c-C*z*Q)*hi-c^2*ht
  have hQ : C^2*Q^2=(1+3*k)*k*c^2 := by
    linear_combination -(1+3*k)*hsq-C^2*Q^2*hz
  have hbal : (1+k)*(1+3*k)*c^2=1-k := by
    linear_combination hbeta+4*hp-hQ-(c^2-1)*hC
  linear_combination (2*hbal-(1+k)*hcos)/3

private def t0 (k : ℝ) : ℝ := (1-k)*(den k)^2+k*num k*(num k+2*den k)
private def u1 (k : ℝ) : ℝ := (1-k)*den k*(num k*(1+3*k)-2*den k)
private def v0 (k : ℝ) : ℝ := (1-k)*(t0 k+den k*(2*den k-num k*(1-k)))
private def w0 (k : ℝ) : ℝ := t0 k+2*(1-k)*den k*num k

/-- The actual cleared-scale relative quaternion at the retained packet pair. -/
def scaledRelative (k t c s : ℝ) : ℍ[ℝ] :=
  ⟨u1 k,-s*v0 k,s*t*c*w0 k,0⟩

/-- The two actual cleared-scale target Bloch directions. -/
def scaledTargetLeft (t c s : ℝ) : ℍ[ℝ] := ⟨0,c,-t,s*t⟩
def scaledTargetRight (t c s : ℝ) : ℍ[ℝ] := ⟨0,c,-t,-s*t⟩

private def gateNumerator (k u v w : ℝ) : ℝ :=
  (1-3*k)*u^2+3*(1+k)*v^2+12*k*u*v-
  12*k*(1-k)*u*w+12*k*(1-k)*v*w+3*k*(1-k)*(5*k-1)*w^2

private theorem quaternion_gate_eval (k u v w t c s : ℝ)
    (ht : t^2=k) (hc : c^2=1-k) (hs : s^2=3) :
    let g : ℍ[ℝ] := ⟨u,-s*v,s*t*c*w,0⟩
    let n := scaledTargetLeft t c s
    let m := scaledTargetRight t c s
    let z := g*m*star g
    n.imI*z.imI+n.imJ*z.imJ+n.imK*z.imK = gateNumerator k u v w := by
  simp only [scaledTargetLeft,scaledTargetRight,gateNumerator,
    Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul,
    Quaternion.re_star,Quaternion.imI_star,Quaternion.imJ_star,Quaternion.imK_star]
  ring_nf
  have ht4 : t^4=k^2 := by rw [show t^4=(t^2)^2 by ring,ht]
  have hc4 : c^4=(1-k)^2 := by rw [show c^4=(c^2)^2 by ring,hc]
  have hs4 : s^4=9 := by rw [show s^4=(s^2)^2 by ring,hs]; norm_num
  rw [ht4,hc4,hs4,ht,hc,hs]
  ring

private theorem gate_remainder (k : ℝ) (hc : 9*k^3-3*k-2=0) :
    27*gateNumerator k (u1 k) (v0 k) (w0 k)=452787*k^2+361126*k+19003 := by
  unfold gateNumerator u1 v0 w0 t0 num den
  linear_combination (-78732*k^10+144342*k^9-52488*k^8+407511*k^7+530550*k^6-
    1160784*k^5-122976*k^4+24390*k^3-78912*k^2+169382*k+9488)*hc

/-- For the actual scaled target directions and overlap quaternion of the
opposite chirp, the rotated physical dot gate is strictly positive.
The two stated mass equations and exact square-coordinate gates are
furnished by the written equal-axial rotor normalization. -/
theorem opposite_chirp_actual_gate_positive (k r t c s : ℝ)
    (hk : 0<k)
    (ht : t^2=k) (hc : c^2=1-k) (hs : s^2=3)
    (h1 : k*r^2+(3*k^2-2*k+1)*r-3+3*k=0)
    (h2 : r^2-(4+6*k)*r+1+3*k=0) :
    let g := scaledRelative k t c s
    let n := scaledTargetLeft t c s
    let m := scaledTargetRight t c s
    let z := g*m*star g
    0 < n.imI*z.imI+n.imJ*z.imJ+n.imK*z.imK := by
  have hcube := (opposite_mass_cubic k r hk h1 h2).1
  have hn := gate_remainder k hcube
  have hgate := quaternion_gate_eval k (u1 k) (v0 k) (w0 k) t c s ht hc hs
  dsimp only at hgate ⊢
  unfold scaledRelative
  rw [hgate]
  nlinarith only [hn,hk,sq_nonneg k]

end D5.S3.Quantum.FourierCircuit.KramersEqualAxialOppositeGate
