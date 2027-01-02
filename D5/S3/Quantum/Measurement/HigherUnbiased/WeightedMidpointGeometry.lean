/- GID: D5/S3/Quantum/Measurement/HigherUnbiased/WeightedMidpointGeometry
   generality: I
   mirror-B: D5/B/S3/Quantum/Measurement/HigherUnbiased/WeightedMidpointGeometry
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Literal midpoint symmetric/antisymmetric projected equation scaling and weighted trace symmetric part. -/
import D5.S3.Quantum.Measurement.HigherUnbiased.WeightedTraceRigidity

set_option autoImplicit false
open scoped BigOperators
open Matrix
noncomputable section

namespace D5.S3.Quantum.Measurement.HigherUnbiased.WeightedMidpointGeometry
open D5.S3.Quantum.Measurement.HigherUnbiased.WeightedDavenportCore
open D5.S3.Quantum.Measurement.HigherUnbiased.WeightedModalInvariant
open D5.S3.Quantum.Measurement.HigherUnbiased.WeightedTraceRigidity

/-- Real midpoint symmetric factor. -/
def midSymm (a b c w : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![w+(1-w)*a^2,(1-w)*a*b,(1-w)*a*c;
     (1-w)*a*b,w+(1-w)*b^2,(1-w)*b*c;
     (1-w)*a*c,(1-w)*b*c,w+(1-w)*c^2]

/-- Cross product by the unit midpoint axis. -/
def midCross (a b c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0,-c,b;c,0,-a;-b,a,0]

/-- Column scaling by pair weights; this is rotation times D L. -/
def rightWeighted (R : Matrix (Fin 3) (Fin 3) ℝ) (u v z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => R i j * ![u*v,u*z,v*z] j

/-- Midpoint symmetric coefficient E_i for a literal real matrix M. -/
def midE (a b c w : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ :=
  ![∑ d, midSymm a b c w d 0*(M d 1+M d 2),
    ∑ d, midSymm a b c w d 1*(M d 2+M d 0),
    ∑ d, midSymm a b c w d 2*(M d 0+M d 1)]

/-- Midpoint antisymmetric coefficient F_i. -/
def midF (a b c : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ :=
  ![∑ d, midCross a b c d 0*(M d 1-M d 2),
    ∑ d, midCross a b c d 1*(M d 2-M d 0),
    ∑ d, midCross a b c d 2*(M d 0-M d 1)]

/-- Weight-indexed actual midpoint projected right sides. -/
def midErhs (a b c w u v z : ℝ) : Fin 3 → ℝ :=
  ![-2*(1-w^2)*z^2*b*c,-2*(1-w^2)*v^2*c*a,-2*(1-w^2)*u^2*a*b]

def midFrhs (a b c w u v z : ℝ) : Fin 3 → ℝ :=
  ![2*w*z^2*a,2*w*v^2*b,2*w*u^2*c]

/-- Exact linear isolation of first weighted diagonal trace contribution. -/
theorem mid_iso_diag0 (a b c w : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    2*(scaledMidpoint a b c w*M) 0 0 =
      b*c*midE a b c w M 0-a*c*midE a b c w M 1-a*b*midE a b c w M 2
       -w*a*midF a b c M 0+w*b*midF a b c M 1+w*c*midF a b c M 2 := by
  simp [scaledMidpoint,midE,midF,midSymm,midCross,Matrix.mul_apply,Fin.sum_univ_succ]
  ring

theorem mid_iso_diag1 (a b c w : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    2*(scaledMidpoint a b c w*M) 1 1 =
      c*a*midE a b c w M 1-b*a*midE a b c w M 2-b*c*midE a b c w M 0
       -w*b*midF a b c M 1+w*c*midF a b c M 2+w*a*midF a b c M 0 := by
  simp [scaledMidpoint,midE,midF,midSymm,midCross,Matrix.mul_apply,Fin.sum_univ_succ]
  ring

theorem mid_iso_diag2 (a b c w : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    2*(scaledMidpoint a b c w*M) 2 2 =
      a*b*midE a b c w M 2-c*b*midE a b c w M 0-c*a*midE a b c w M 1
       -w*c*midF a b c M 2+w*a*midF a b c M 0+w*b*midF a b c M 1 := by
  simp [scaledMidpoint,midE,midF,midSymm,midCross,Matrix.mul_apply,Fin.sum_univ_succ]
  ring

theorem mid_iso_off01 (a b c w : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    (scaledMidpoint a b c w*M) 0 1+(scaledMidpoint a b c w*M) 1 0 =
      -a*b*midE a b c w M 2-w*c*midF a b c M 2 := by
  simp [scaledMidpoint,midE,midF,midSymm,midCross,Matrix.mul_apply,Fin.sum_univ_succ]
  ring

theorem mid_iso_off12 (a b c w : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    (scaledMidpoint a b c w*M) 1 2+(scaledMidpoint a b c w*M) 2 1 =
      -b*c*midE a b c w M 0-w*a*midF a b c M 0 := by
  simp [scaledMidpoint,midE,midF,midSymm,midCross,Matrix.mul_apply,Fin.sum_univ_succ]
  ring

theorem mid_iso_off20 (a b c w : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    (scaledMidpoint a b c w*M) 2 0+(scaledMidpoint a b c w*M) 0 2 =
      -c*a*midE a b c w M 1-w*b*midF a b c M 1 := by
  simp [scaledMidpoint,midE,midF,midSymm,midCross,Matrix.mul_apply,Fin.sum_univ_succ]
  ring

theorem rightWeighted_diag_commute (a b c w u v z : ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ)
    (i : Fin 3) :
    (scaledMidpoint a b c w*rightWeighted R u v z) i i =
      (weightedMidpoint a b c w u v z*R) i i := by
  simp [Matrix.mul_apply,rightWeighted,weightedMidpoint]
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- The actual weighted midpoint equations determine all diagonal contributions. -/
theorem midpoint_trace_diagonal (a b c w u v z : ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ)
    (hE : midE a b c w (rightWeighted R u v z)=midErhs a b c w u v z)
    (hF : midF a b c (rightWeighted R u v z)=midFrhs a b c w u v z) :
    ∀ i : Fin 3, (weightedMidpoint a b c w u v z*R) i i =
      traceK a b c w u v z-2*(![z^2,v^2,u^2] i)*(traceB a b c w i) := by
  intro i
  rw [←rightWeighted_diag_commute]
  fin_cases i
  · have h := mid_iso_diag0 a b c w (rightWeighted R u v z)
    rw [hE,hF] at h
    simp [midErhs,midFrhs,traceK,traceB] at h ⊢
    linear_combination h/2
  · have h := mid_iso_diag1 a b c w (rightWeighted R u v z)
    rw [hE,hF] at h
    simp [midErhs,midFrhs,traceK,traceB] at h ⊢
    linear_combination h/2
  · have h := mid_iso_diag2 a b c w (rightWeighted R u v z)
    rw [hE,hF] at h
    simp [midErhs,midFrhs,traceK,traceB] at h ⊢
    linear_combination h/2

theorem midpoint_trace_value (a b c w u v z : ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ)
    (hE : midE a b c w (rightWeighted R u v z)=midErhs a b c w u v z)
    (hF : midF a b c (rightWeighted R u v z)=midFrhs a b c w u v z) :
    Matrix.trace (weightedMidpoint a b c w u v z*R)=traceK a b c w u v z := by
  simp only [Matrix.trace,Matrix.diag,midpoint_trace_diagonal _ _ _ _ _ _ _ _ hE hF]
  simp [Fin.sum_univ_succ,traceK]
  ring

/-- Actual midpoint chart implies weighted inequality, without separate trace hypotheses. -/
theorem midpoint_weighted_inequality (a b c w u v z : ℝ) (hn : a^2+b^2+c^2=1)
    (hw : w≠0) (ha : a≠0) (hb : b≠0) (hc : c≠0)
    (hu : u≠0) (hv : v≠0) (hz : z≠0)
    (q : Fin 4 → ℝ) (hq : q⬝ᵥq=1)
    (hE : midE a b c w (rightWeighted (qRotation q) u v z)=midErhs a b c w u v z)
    (hF : midF a b c (rightWeighted (qRotation q) u v z)=midFrhs a b c w u v z) :
    3*traceK a b c w u v z≤traceT a b c w*weightSum u v z := by
  apply weighted_trace_inequality a b c w u v z hn hw ha hb hc hu hv hz q hq
  rw [davenport_quadratic]
  exact midpoint_trace_value _ _ _ _ _ _ _ _ hE hF

theorem midpoint_weighted_equality_rigid (a b c w u v z : ℝ) (hn : a^2+b^2+c^2=1)
    (hw : w≠0) (ha : a≠0) (hb : b≠0) (hc : c≠0)
    (hu : u≠0) (hv : v≠0) (hz : z≠0)
    (q : Fin 4 → ℝ) (hq : q⬝ᵥq=1)
    (hE : midE a b c w (rightWeighted (qRotation q) u v z)=midErhs a b c w u v z)
    (hF : midF a b c (rightWeighted (qRotation q) u v z)=midFrhs a b c w u v z)
    (heq : 3*traceK a b c w u v z=traceT a b c w*weightSum u v z) :
    ∀ i : Fin 3, 3*traceB a b c w i=traceT a b c w := by
  have ht : q⬝ᵥ(davenport (weightedMidpoint a b c w u v z)*ᵥq)=traceK a b c w u v z := by
    rw [davenport_quadratic]
    exact midpoint_trace_value _ _ _ _ _ _ _ _ hE hF
  have hd := midpoint_trace_diagonal _ _ _ _ _ _ _ _ hE hF
  exact weighted_trace_equality_rigid a b c w u v z hn hw ha hb hc hu hv hz q hq ht heq
    (hd 0) (hd 1) (hd 2)

end D5.S3.Quantum.Measurement.HigherUnbiased.WeightedMidpointGeometry
