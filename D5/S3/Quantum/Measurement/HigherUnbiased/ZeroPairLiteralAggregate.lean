/- GID: D5/S3/Quantum/Measurement/HigherUnbiased/ZeroPairLiteralAggregate
   generality: I
   mirror-B: D5/B/S3/Quantum/Measurement/HigherUnbiased/ZeroPairLiteralAggregate
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Literal signed scalar-zero midpoint equations and actual grouped modal aggregate equality. -/
import D5.S3.Quantum.Measurement.HigherUnbiased.ModalPairAggregate
import D5.S3.Quantum.Measurement.HigherUnbiased.LiteralWeightedMidpoint
import D5.S3.Quantum.Measurement.HigherUnbiased.QuaternionTraceMaximum

set_option autoImplicit false
open scoped BigOperators
open Matrix
noncomputable section

namespace D5.S3.Quantum.Measurement.HigherUnbiased.ZeroPairLiteralAggregate
open D5.S3.Quantum.Measurement.HigherUnbiased.RankTwoModalTensorCore
open D5.S3.Quantum.Measurement.HigherUnbiased.RankTwoModalCore
open D5.S3.Quantum.Measurement.HigherUnbiased.ModalPairAggregate
open D5.S3.Quantum.Measurement.HigherUnbiased.WeightedDavenportCore
open D5.S3.Quantum.Measurement.HigherUnbiased.WeightedMidpointGeometry
open D5.S3.Quantum.Measurement.HigherUnbiased.LiteralWeightedMidpoint
open D5.S3.Quantum.Measurement.HigherUnbiased.QuaternionTraceMaximum

/-- Projection of the fixed pair midpoint axis under a literal third rotation. -/
def axisProjection (a b c : ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ :=
  fun j => a*R 0 j+b*R 1 j+c*R 2 j

theorem axisProjection_norm (a b c : ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ)
    (hn : a^2+b^2+c^2=1) (hR : R*Rᵀ=1) :
    (axisProjection a b c R 0)^2+(axisProjection a b c R 1)^2+(axisProjection a b c R 2)^2=1 := by
  have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ=>M 0 0) hR
  have h11 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ=>M 1 1) hR
  have h22 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ=>M 2 2) hR
  have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ=>M 0 1) hR
  have h02 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ=>M 0 2) hR
  have h12 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ=>M 1 2) hR
  simp [Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_succ] at h00 h11 h22 h01 h02 h12
  unfold axisProjection
  linear_combination a^2*h00+b^2*h11+c^2*h22+2*a*b*h01+2*a*c*h02+2*b*c*h12+hn

/-- Signed scalar-zero midpoint equations are obtained without dividing by tensor weights. -/
theorem zero_midpoint_literal (a b c u v z : ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ)
    (hn : a^2+b^2+c^2=1) (ha : a≠0) (hb : b≠0) (hc : c≠0)
    (he : SixFrameEqualities u v z (leftFrame a b c 0 1) (rightFrame a b c 0 1) R) :
    (u*axisProjection a b c R 1+v*axisProjection a b c R 2+2*b*c/a*z=0) ∧
    (u*axisProjection a b c R 0+z*axisProjection a b c R 2+2*a*c/b*v=0) ∧
    (v*axisProjection a b c R 0+z*axisProjection a b c R 1+2*a*b/c*u=0) := by
  constructor
  · have h0 := he.fgr; have h1 := he.gfr
    simp [frameEq,leftFrame,rightFrame,midSymm,midCross,Matrix.sub_apply,Matrix.add_apply,Fin.sum_univ_succ] at h0 h1
    have hh : a*(u*axisProjection a b c R 1+v*axisProjection a b c R 2)+2*b*c*z=0 := by
      unfold axisProjection
      linear_combination h0/2+h1/2-b*c*z*hn
    apply (mul_left_cancel₀ ha)
    field_simp [ha]
    linear_combination hh
  constructor
  · have h0 := he.frg; have h1 := he.grf
    simp [frameEq,leftFrame,rightFrame,midSymm,midCross,Matrix.sub_apply,Matrix.add_apply,Fin.sum_univ_succ] at h0 h1
    have hh : b*(u*axisProjection a b c R 0+z*axisProjection a b c R 2)+2*a*c*v=0 := by
      unfold axisProjection
      linear_combination h0/2+h1/2-a*c*v*hn
    apply (mul_left_cancel₀ hb)
    field_simp [hb]
    linear_combination hh
  · have h0 := he.rfg; have h1 := he.rgf
    simp [frameEq,leftFrame,rightFrame,midSymm,midCross,Matrix.sub_apply,Matrix.add_apply,Fin.sum_univ_succ] at h0 h1
    have hh : c*(v*axisProjection a b c R 0+z*axisProjection a b c R 1)+2*a*b*u=0 := by
      unfold axisProjection
      linear_combination h0/2+h1/2-a*b*u*hn
    apply (mul_left_cancel₀ hc)
    field_simp [hc]
    linear_combination hh

/-- All mixed tensor coefficients landing in either original group vanish by product closure. -/
theorem grouped_mixed_tensor_zero {n m g : ℕ} (T : ContrastBasis n m) (group : Fin m → Fin g)
    {p q r : Fin m} (hpq : group p≠group q)
    (hclosed : ∀ G : Fin g,ProductClosed T (modeGroup group G))
    (hr : group r=group p ∨ group r=group q) : tensor T p q r=0 := by
  rcases hr with hr|hr
  · apply mixed_tensor_outside_groups T (modeGroup group (group p)) (hclosed _)
    · simp [modeGroup]
    · simp [modeGroup,hpq.symm]
    · simp [modeGroup,hr]
  · rw [tensor_swap12]
    apply mixed_tensor_outside_groups T (modeGroup group (group q)) (hclosed _)
    · simp [modeGroup]
    · simp [modeGroup,hpq]
    · simp [modeGroup,hr]

/-- Actual scalar-zero pair forces an equal-modulus nonzero tensor in a third group, from literal frame equations. -/
theorem zero_pair_literal_equal_modulus {n m g : ℕ} (U V W : ContrastBasis n m)
    (group : Fin m → Fin g) (hn : n≠0) {p q : Fin m} (hpq : group p≠group q)
    (hU : ∀ p k, group p≠group k → tensor U p p k=0)
    (hV : ∀ p k, group p≠group k → tensor V p p k=0)
    (hW : ∀ p k, group p≠group k → tensor W p p k=0)
    (hcU : ∀ G : Fin g,ProductClosed U (modeGroup group G))
    (hcV : ∀ G : Fin g,ProductClosed V (modeGroup group G))
    (hcW : ∀ G : Fin g,ProductClosed W (modeGroup group G))
    (a b c : ℝ) (hunit : a^2+b^2+c^2=1) (ha : a≠0) (hb : b≠0) (hc : c≠0)
    (R : Fin m → Matrix (Fin 3) (Fin 3) ℝ) (hR : ∀ r,R r*(R r)ᵀ=1)
    (he : ∀ r,SixFrameEqualities (tensor U p q r) (tensor V p q r) (-tensor W p q r)
      (leftFrame a b c 0 1) (rightFrame a b c 0 1) (R r)) :
    ∃ r, group r≠group p ∧ group r≠group q ∧ tensor U p q r≠0 ∧
      tensor U p q r^2=tensor V p q r^2 ∧ tensor V p q r^2=tensor W p q r^2 := by
  have hprod (r : Fin m) (hr : group r=group p ∨ group r=group q) :
      tensor U p q r=0 ∧ tensor V p q r=0 ∧ tensor W p q r=0 :=
    ⟨grouped_mixed_tensor_zero U group hpq hcU hr,grouped_mixed_tensor_zero V group hpq hcV hr,
      grouped_mixed_tensor_zero W group hpq hcW hr⟩
  have h0 (r : Fin m) := zero_midpoint_literal a b c (tensor U p q r) (tensor V p q r)
    (-tensor W p q r) (R r) hunit ha hb hc (he r)
  exact literal_zero_pair_equal_modulus U V W group hn hpq hU hV hW hprod a b c hunit ha hb hc
    (fun r=>axisProjection a b c (R r) 0) (fun r=>axisProjection a b c (R r) 1)
    (fun r=>axisProjection a b c (R r) 2) (fun r=>axisProjection_norm a b c (R r) hunit (hR r))
    (by intro r; linarith [(h0 r).1]) (by intro r; linarith [(h0 r).2.1])
    (by intro r; linarith [(h0 r).2.2])

end D5.S3.Quantum.Measurement.HigherUnbiased.ZeroPairLiteralAggregate
