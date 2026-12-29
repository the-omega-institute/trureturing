/- GID: D5/S3/Quantum/FourierCircuit/Axial/KramersMissingSignChamber
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/Axial/KramersMissingSignChamber
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Literal physical squared axial sum and endpoint signed Gram deficit bound on the sign-frustrated three-row pencil. -/
import D5.S3.Quantum.FourierCircuit.KramersPhysicalGramDefect
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Matrix
open scoped Matrix BigOperators

namespace D5.S3.Quantum.FourierCircuit.Axial.KramersMissingSignChamber
open KramersPhysicalGramDefect

private theorem axial_energy (X : M3) (n b : V3) (S : ℝ)
    (hn : n ⬝ᵥ n=1) (hb : b=axialProjection X n) (hs : b ⬝ᵥ b=S)
    (hx : ∀ i, (X.transpose*X) i i=1) :
    S*(S-1)/2 ≤ b 0*b 1*(X.transpose*X) 0 1 +
      b 0*b 2*(X.transpose*X) 0 2 + b 1*b 2*(X.transpose*X) 1 2 := by
  let G := X.transpose*X
  have hsym (i j : Fin 3) : G i j=G j i := by
    have hG : G.transpose=G := by simp [G,Matrix.transpose_mul]
    exact congrArg (fun A : M3 => A j i) hG
  have hq : n ⬝ᵥ (X *ᵥ b)=S := by
    rw [←Matrix.dotProduct_transpose_mulVec,←axialProjection,←hb,hs]
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) (Finset.univ : Finset (Fin 3))
    n (X *ᵥ b)
  simp only [pow_two] at hc
  change (n ⬝ᵥ (X *ᵥ b))*(n ⬝ᵥ (X *ᵥ b)) ≤
    (n ⬝ᵥ n)*((X *ᵥ b) ⬝ᵥ (X *ᵥ b)) at hc
  rw [hq,hn,one_mul,←Matrix.dotProduct_transpose_mulVec,Matrix.mulVec_mulVec] at hc
  change S*S ≤ b ⬝ᵥ (G *ᵥ b) at hc
  change ∀ i, G i i=1 at hx
  have hpoly : b ⬝ᵥ (G *ᵥ b)=S+2*(b 0*b 1*G 0 1+b 0*b 2*G 0 2+b 1*b 2*G 1 2) := by
    rw [←hs]
    simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_three,hx 0,hx 1,hx 2,
      hsym 1 0,hsym 2 0,hsym 2 1]
    ring
  change S*(S-1)/2 ≤ b 0*b 1*G 0 1+b 0*b 2*G 0 2+b 1*b 2*G 1 2
  rw [hpoly] at hc
  nlinarith only [hc]

/-- Actual physical common-axis projections with a constant squared total and
the three distinct relative sign patterns around the missing pattern. The
column labels are chosen so the low, middle, high rows agree with the missing
pattern on pairs 01, 02, 12 respectively. No PSD inverse or Gram-entry sign is assumed. -/
theorem endpoint_signed_deficit (L M H : M3) (nl nm nh : V3)
    (a b c S t : ℝ) (ht : 0≤t) (ht' : t≤1)
    (hg : M.transpose*M=(1-t) • (L.transpose*L)+t • (H.transpose*H))
    (hL : ∀ i, (L.transpose*L) i i=1)
    (hM : ∀ i, (M.transpose*M) i i=1)
    (hH : ∀ i, (H.transpose*H) i i=1)
    (hnl : nl ⬝ᵥ nl=1) (hnm : nm ⬝ᵥ nm=1) (hnh : nh ⬝ᵥ nh=1)
    (hsl : axialProjection L nl ⬝ᵥ axialProjection L nl=S)
    (hsm : axialProjection M nm ⬝ᵥ axialProjection M nm=S)
    (hsh : axialProjection H nh ⬝ᵥ axialProjection H nh=S)
    (hl01 : axialProjection L nl 0*axialProjection L nl 1=a)
    (hl02 : axialProjection L nl 0*axialProjection L nl 2= -b)
    (hl12 : axialProjection L nl 1*axialProjection L nl 2= -c)
    (hm01 : axialProjection M nm 0*axialProjection M nm 1= -a)
    (hm02 : axialProjection M nm 0*axialProjection M nm 2=b)
    (hm12 : axialProjection M nm 1*axialProjection M nm 2= -c)
    (hh01 : axialProjection H nh 0*axialProjection H nh 1= -a)
    (hh02 : axialProjection H nh 0*axialProjection H nh 2= -b)
    (hh12 : axialProjection H nh 1*axialProjection H nh 2=c) :
    S*(S-1)/2+(1-t)*c*(L.transpose*L) 1 2+t*a*(H.transpose*H) 0 1≤0 := by
  have hl := axial_energy L nl (axialProjection L nl) S hnl rfl hsl hL
  have hm := axial_energy M nm (axialProjection M nm) S hnm rfl hsm hM
  have hh := axial_energy H nh (axialProjection H nh) S hnh rfl hsh hH
  rw [hl01,hl02,hl12] at hl
  rw [hm01,hm02,hm12] at hm
  rw [hh01,hh02,hh12] at hh
  have hc (i j : Fin 3) := congrArg (fun A : M3 => A i j) hg
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] at hc
  rw [hc 0 1,hc 0 2,hc 1 2] at hm
  have hll := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr ht')
  have hhh := mul_le_mul_of_nonneg_left hh ht
  nlinarith only [hm,hll,hhh]

end D5.S3.Quantum.FourierCircuit.Axial.KramersMissingSignChamber
