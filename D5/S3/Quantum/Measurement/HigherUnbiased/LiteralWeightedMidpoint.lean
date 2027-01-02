/- GID: D5/S3/Quantum/Measurement/HigherUnbiased/LiteralWeightedMidpoint
   generality: I
   mirror-B: D5/B/S3/Quantum/Measurement/HigherUnbiased/LiteralWeightedMidpoint
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Literal six weighted frame equations projected onto actual midpoint sums and differences. -/
import D5.S3.Quantum.Measurement.HigherUnbiased.WeightedMidpointGeometry

set_option autoImplicit false
open scoped BigOperators
open Matrix
noncomputable section

namespace D5.S3.Quantum.Measurement.HigherUnbiased.LiteralWeightedMidpoint
open D5.S3.Quantum.Measurement.HigherUnbiased.WeightedDavenportCore
open D5.S3.Quantum.Measurement.HigherUnbiased.WeightedModalInvariant
open D5.S3.Quantum.Measurement.HigherUnbiased.WeightedMidpointGeometry

def leftFrame (a b c w h : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  midSymm a b c w-h • midCross a b c

def rightFrame (a b c w h : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  midSymm a b c w+h • midCross a b c

/-- A weighted literal frame-triple equation; columns are the proper axes. -/
def frameEq (u v z : ℝ) (F G R : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  u*(∑ d,G d 0*R d 1)+v*(∑ d,F d 0*R d 2)+z*(∑ d,F d 1*G d 2)

structure SixFrameEqualities (u v z : ℝ) (F G R : Matrix (Fin 3) (Fin 3) ℝ) : Prop where
  fgr : frameEq u v z F G R=0
  gfr : frameEq u v z G F R=0
  frg : frameEq u v z F R G=0
  grf : frameEq u v z G R F=0
  rfg : frameEq u v z R F G=0
  rgf : frameEq u v z R G F=0

theorem midpoint_raw_E (a b c w h u v z : ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ)
    (hn : a^2+b^2+c^2=1) (hh : h^2=1-w^2)
    (he : SixFrameEqualities u v z (leftFrame a b c w h) (rightFrame a b c w h) R) :
    midE a b c w (rightWeighted R u v z)=midErhs a b c w u v z := by
  ext i
  fin_cases i
  · have he0 := he.fgr; have he1 := he.gfr
    simp [frameEq,leftFrame,rightFrame,midSymm,midCross,Matrix.sub_apply,Matrix.add_apply,
      Fin.sum_univ_succ] at he0 he1
    simp [midE,midErhs,rightWeighted,midSymm,Fin.sum_univ_succ]
    linear_combination z/2*he0 + z/2*he1 - b*c*z^2*hh-b*c*z^2*(w-1)^2*hn
  · have he0 := he.frg; have he1 := he.grf
    simp [frameEq,leftFrame,rightFrame,midSymm,midCross,Matrix.sub_apply,Matrix.add_apply,
      Fin.sum_univ_succ] at he0 he1
    simp [midE,midErhs,rightWeighted,midSymm,Fin.sum_univ_succ]
    linear_combination v/2*he0 + v/2*he1-a*c*v^2*hh-a*c*v^2*(w-1)^2*hn
  · have he0 := he.rfg; have he1 := he.rgf
    simp [frameEq,leftFrame,rightFrame,midSymm,midCross,Matrix.sub_apply,Matrix.add_apply,
      Fin.sum_univ_succ] at he0 he1
    simp [midE,midErhs,rightWeighted,midSymm,Fin.sum_univ_succ]
    linear_combination u/2*he0 + u/2*he1-a*b*u^2*hh-a*b*u^2*(w-1)^2*hn

theorem midpoint_raw_F (a b c w h u v z : ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ)
    (hh : h≠0) (he : SixFrameEqualities u v z (leftFrame a b c w h) (rightFrame a b c w h) R) :
    midF a b c (rightWeighted R u v z)=midFrhs a b c w u v z := by
  ext i
  fin_cases i
  · have he0 := he.fgr; have he1 := he.gfr
    simp [frameEq,leftFrame,rightFrame,midSymm,midCross,Matrix.sub_apply,Matrix.add_apply,
      Fin.sum_univ_succ] at he0 he1
    simp [midF,midFrhs,rightWeighted,midCross,Fin.sum_univ_succ]
    apply (mul_left_cancel₀ hh)
    linear_combination z/2*he0 - z/2*he1
  · have he0 := he.frg; have he1 := he.grf
    simp [frameEq,leftFrame,rightFrame,midSymm,midCross,Matrix.sub_apply,Matrix.add_apply,
      Fin.sum_univ_succ] at he0 he1
    simp [midF,midFrhs,rightWeighted,midCross,Fin.sum_univ_succ]
    apply (mul_left_cancel₀ hh)
    linear_combination -v/2*he0 + v/2*he1
  · have he0 := he.rfg; have he1 := he.rgf
    simp [frameEq,leftFrame,rightFrame,midSymm,midCross,Matrix.sub_apply,Matrix.add_apply,
      Fin.sum_univ_succ] at he0 he1
    simp [midF,midFrhs,rightWeighted,midCross,Fin.sum_univ_succ]
    apply (mul_left_cancel₀ hh)
    linear_combination u/2*he0 - u/2*he1

theorem literal_weighted_inequality (a b c w h u v z : ℝ) (hn : a^2+b^2+c^2=1)
    (hh : h^2=1-w^2) (hh0 : h≠0) (hw : w≠0) (ha : a≠0) (hb : b≠0) (hc : c≠0)
    (hu : u≠0) (hv : v≠0) (hz : z≠0)
    (q : Fin 4 → ℝ) (hq : q⬝ᵥq=1)
    (he : SixFrameEqualities u v z (leftFrame a b c w h) (rightFrame a b c w h) (qRotation q)) :
    3*traceK a b c w u v z≤traceT a b c w*weightSum u v z := by
  exact midpoint_weighted_inequality a b c w u v z hn hw ha hb hc hu hv hz q hq
    (midpoint_raw_E a b c w h u v z _ hn hh he)
    (midpoint_raw_F a b c w h u v z _ hh0 he)

theorem literal_weighted_equality_rigid (a b c w h u v z : ℝ) (hn : a^2+b^2+c^2=1)
    (hh : h^2=1-w^2) (hh0 : h≠0) (hw : w≠0) (ha : a≠0) (hb : b≠0) (hc : c≠0)
    (hu : u≠0) (hv : v≠0) (hz : z≠0)
    (q : Fin 4 → ℝ) (hq : q⬝ᵥq=1)
    (he : SixFrameEqualities u v z (leftFrame a b c w h) (rightFrame a b c w h) (qRotation q))
    (heq : 3*traceK a b c w u v z=traceT a b c w*weightSum u v z) :
    ∀ i : Fin 3, 3*traceB a b c w i=traceT a b c w := by
  exact midpoint_weighted_equality_rigid a b c w u v z hn hw ha hb hc hu hv hz q hq
    (midpoint_raw_E a b c w h u v z _ hn hh he)
    (midpoint_raw_F a b c w h u v z _ hh0 he) heq

end D5.S3.Quantum.Measurement.HigherUnbiased.LiteralWeightedMidpoint
