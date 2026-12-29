/- GID: D5/S3/Quantum/FourierCircuit/KramersIntrinsicCovarianceGram
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/KramersIntrinsicCovarianceGram
   mirror-E: none(waiver:literal-quaternion-gram)
   anchors: []
   utility: none
   digest: Gauge-free actual incident covariance square from the three literal quaternion real Gram dots. -/
import D5.S3.Quantum.FourierCircuit.KramersNearMaximalMean
set_option autoImplicit false
noncomputable section
open Complex
open scoped Quaternion ComplexConjugate
namespace D5.S3.Quantum.FourierCircuit.KramersIntrinsicCovarianceGram
open D5.S3.Quantum.FourierCircuit.KramersAffineYObstruction
open D5.S3.Quantum.FourierCircuit.KramersNearMaximalMean

def dot (U : Incident) (i j : Fin 3) : ℝ :=
    (star (scaledRow U.x U.y U.s U.t i)*scaledRow U.x U.y U.s U.t j).re

theorem dot_distance (U : Incident) (i j : Fin 3) :
    dot U i j=6-((U.x i-U.x j)^2+(U.y i-U.y j)^2)/2 := by
  have hi:=U.row_norm i
  have hj:=U.row_norm j
  simp [scaledRow,Quaternion.normSq] at hi hj
  simp [dot,scaledRow]
  nlinarith [hi,hj]

theorem difference_modes (x : Fin 3→ℝ) :
    x 0-x 1=3*(mode x).re-Real.sqrt 3*(mode x).im ∧
    x 0-x 2=3*(mode x).re+Real.sqrt 3*(mode x).im ∧
    x 1-x 2=2*Real.sqrt 3*(mode x).im := by
  have hs : (Real.sqrt 3)^2=3 := Real.sq_sqrt (by norm_num)
  unfold mode
  constructor
  · change x 0-x 1=3*((2*x 0-x 1-x 2)/6)-Real.sqrt 3*(Real.sqrt 3*(x 1-x 2)/6)
    linear_combination ((x 1-x 2)/6)*hs
  · constructor
    · change x 0-x 2=3*((2*x 0-x 1-x 2)/6)+Real.sqrt 3*(Real.sqrt 3*(x 1-x 2)/6)
      linear_combination -((x 1-x 2)/6)*hs
    · change x 1-x 2=2*Real.sqrt 3*(Real.sqrt 3*(x 1-x 2)/6)
      linear_combination -((x 1-x 2)/3)*hs

theorem unit_pair_frame_identity (A B C D : ℝ) (hP : A^2+B^2=1) (hQ : C^2+D^2=1) :
    (A^2+C^2-1)^2+(A*B+C*D)^2=(A*C+B*D)^2 := by
  linear_combination (A^2-D^2)*hP+(A^2+C^2-1)*hQ

theorem actual_gram_covariance (U : Incident) :
    (dot U 0 1)^2+(dot U 0 2)^2+(dot U 1 2)^2=54*(covariance U)^2 := by
  obtain ⟨hx,hy⟩:=actual_mode_gates U
  let A:=(mode U.x).re
  let B:=(mode U.x).im
  let C:=(mode U.y).re
  let D:=(mode U.y).im
  have hp : A^2+B^2=1 := by simpa [A,B,Complex.normSq_apply,pow_two] using hx
  have hq : C^2+D^2=1 := by simpa [C,D,Complex.normSq_apply,pow_two] using hy
  have hs : (Real.sqrt 3)^2=3 := Real.sq_sqrt (by norm_num)
  obtain ⟨hx1,hx2,hx3⟩:=difference_modes U.x
  obtain ⟨hy1,hy2,hy3⟩:=difference_modes U.y
  change U.x 0-U.x 1=3*A-Real.sqrt 3*B at hx1
  change U.x 0-U.x 2=3*A+Real.sqrt 3*B at hx2
  change U.x 1-U.x 2=2*Real.sqrt 3*B at hx3
  change U.y 0-U.y 1=3*C-Real.sqrt 3*D at hy1
  change U.y 0-U.y 2=3*C+Real.sqrt 3*D at hy2
  change U.y 1-U.y 2=2*Real.sqrt 3*D at hy3
  have h01 : dot U 0 1=3-3*(A^2+C^2)+3*Real.sqrt 3*(A*B+C*D) := by
    rw [dot_distance,hx1,hy1]
    linear_combination -(3/2:ℝ)*hp-(3/2:ℝ)*hq-((B^2+D^2)/2)*hs
  have h02 : dot U 0 2=3-3*(A^2+C^2)-3*Real.sqrt 3*(A*B+C*D) := by
    rw [dot_distance,hx2,hy2]
    linear_combination -(3/2:ℝ)*hp-(3/2:ℝ)*hq-((B^2+D^2)/2)*hs
  have h12 : dot U 1 2=6*(A^2+C^2-1) := by
    rw [dot_distance,hx3,hy3]
    linear_combination -6*hp-6*hq-2*(B^2+D^2)*hs
  have hc : covariance U=A*C+B*D := by
    simp [covariance,A,B,C,D,Complex.mul_re]
  rw [h01,h02,h12,hc]
  have hframe:=unit_pair_frame_identity A B C D hp hq
  linear_combination 54*hframe+18*(A*B+C*D)^2*hs
end D5.S3.Quantum.FourierCircuit.KramersIntrinsicCovarianceGram
#print axioms D5.S3.Quantum.FourierCircuit.KramersIntrinsicCovarianceGram.actual_gram_covariance
