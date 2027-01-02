/- GID: D5/S3/Quantum/Measurement/HigherUnbiased/EqualKernelMidpointNoGo
   generality: I
   mirror-B: D5/B/S3/Quantum/Measurement/HigherUnbiased/EqualKernelMidpointNoGo
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Complete nonzero-coordinate equal-kernel midpoint obstruction by matching sums and Davenport equality. -/
import D5.S3.Quantum.Measurement.HigherUnbiased.LiteralWeightedMidpoint
import D5.S3.Quantum.Measurement.HigherUnbiased.UniformMatchingCubic

set_option autoImplicit false
open scoped BigOperators
open Matrix
noncomputable section

namespace D5.S3.Quantum.Measurement.HigherUnbiased.EqualKernelMidpointNoGo
open D5.S3.Quantum.Measurement.HigherUnbiased.WeightedDavenportCore
open D5.S3.Quantum.Measurement.HigherUnbiased.WeightedModalInvariant
open D5.S3.Quantum.Measurement.HigherUnbiased.WeightedTraceRigidity
open D5.S3.Quantum.Measurement.HigherUnbiased.WeightedMidpointGeometry
open D5.S3.Quantum.Measurement.HigherUnbiased.LiteralWeightedMidpoint
open D5.S3.Quantum.Measurement.HigherUnbiased.UniformMatchingCubic

/-- Squared coordinates of the relative rotation quaternion, from its midpoint axis. -/
def pairSquares (a b c w : ℝ) : Fin 4 → ℝ :=
  ![w^2,(1-w^2)*a^2,(1-w^2)*b^2,(1-w^2)*c^2]

theorem pairSquares_sum (a b c w : ℝ) (hn : a^2+b^2+c^2=1) :
    ∑ i,pairSquares a b c w i=1 := by
  simp [pairSquares,Fin.sum_univ_succ]
  linear_combination (1-w^2)*hn

theorem pairSquares_match (a b c w : ℝ) :
    let x := pairSquares a b c w
    x 0*x 1+x 2*x 3=(1-w^2)*traceB a b c w 0 ∧
    x 0*x 2+x 1*x 3=(1-w^2)*traceB a b c w 1 ∧
    x 0*x 3+x 1*x 2=(1-w^2)*traceB a b c w 2 := by
  simp [pairSquares,traceB]
  constructor
  · ring
  constructor <;> ring

theorem pairSquares_symm (a b c w : ℝ) (hn : a^2+b^2+c^2=1) :
    let x := pairSquares a b c w
    symmTwo (x 0) (x 1) (x 2) (x 3)=(1-w^2)*traceT a b c w ∧
    symmThree (x 0) (x 1) (x 2) (x 3)=(1-w^2)^2*traceA a b c w := by
  simp [pairSquares,symmTwo,symmThree,traceT,traceA,pairSecond]
  constructor
  · linear_combination w^2*(1-w^2)*hn
  · ring

/-- Nonzero-coordinate equal-kernel obstruction from the actual six midpoint equations. -/
theorem equal_kernel_midpoint_no_go (a b c w h : ℝ) (hn : a^2+b^2+c^2=1)
    (hh : h^2=1-w^2) (hh0 : h≠0) (hw2 : 0<w^2) (hw1 : w^2<1)
    (ha : a≠0) (hb : b≠0) (hc : c≠0)
    (q : Fin 4 → ℝ) (hq : q⬝ᵥq=1)
    (he : SixFrameEqualities 1 1 1 (leftFrame a b c w h) (rightFrame a b c w h) (qRotation q)) : False := by
  have hw : w≠0 := by intro h0; rw [h0] at hw2; norm_num at hw2
  have hK : traceK a b c w 1 1 1=traceT a b c w := by
    have hh0 := traceB_sum a b c w hn
    simp [Fin.sum_univ_succ,traceK] at hh0 ⊢
    linarith
  have heq : 3*traceK a b c w 1 1 1=traceT a b c w*weightSum 1 1 1 := by
    rw [hK]
    norm_num [weightSum]
    ring
  have hE := midpoint_raw_E a b c w h 1 1 1 _ hn hh he
  have hF := midpoint_raw_F a b c w h 1 1 1 _ hh0 he
  have hB := midpoint_weighted_equality_rigid a b c w 1 1 1 hn hw ha hb hc one_ne_zero one_ne_zero one_ne_zero q hq hE hF heq
  have ht : q⬝ᵥ(davenport (weightedMidpoint a b c w 1 1 1)*ᵥq)=traceK a b c w 1 1 1 := by
    rw [davenport_quadratic]
    exact midpoint_trace_value _ _ _ _ _ _ _ _ hE hF
  have hsq := weighted_trace_equality_square a b c w 1 1 1 hn hw ha hb hc
    one_ne_zero one_ne_zero one_ne_zero q hq ht heq
  rw [hK] at hsq
  norm_num [weightPair] at hsq
  let x := pairSquares a b c w
  have x0 : 0<x 0 := by simpa [x,pairSquares] using hw2
  have x1 : 0<x 1 := by simp [x,pairSquares]; positivity
  have x2 : 0<x 2 := by simp [x,pairSquares]; positivity
  have x3 : 0<x 3 := by simp [x,pairSquares]; positivity
  have hsum : x 0+x 1+x 2+x 3=1 := by
    have hs := pairSquares_sum a b c w hn
    simp [Fin.sum_univ_succ] at hs
    change x 0+(x 1+(x 2+x 3))=1 at hs
    linarith
  obtain ⟨m1,m2,m3⟩ := pairSquares_match a b c w
  change x 0*x 1+x 2*x 3=(1-w^2)*traceB a b c w 0 at m1
  change x 0*x 2+x 1*x 3=(1-w^2)*traceB a b c w 1 at m2
  change x 0*x 3+x 1*x 2=(1-w^2)*traceB a b c w 2 at m3
  have hm1 : x 0*x 1+x 2*x 3=x 0*x 2+x 1*x 3 := by
    rw [m1,m2]
    have hh0 := hB 0; have hh1 := hB 1
    nlinarith
  have hm2 : x 0*x 1+x 2*x 3=x 0*x 3+x 1*x 2 := by
    rw [m1,m3]
    have hh0 := hB 0; have hh2 := hB 2
    nlinarith
  obtain ⟨hS2,hS3⟩ := pairSquares_symm a b c w hn
  change symmTwo (x 0) (x 1) (x 2) (x 3)=(1-w^2)*traceT a b c w at hS2
  change symmThree (x 0) (x 1) (x 2) (x 3)=(1-w^2)^2*traceA a b c w at hS3
  apply matching_exceptional_no_go (x 0) (x 1) (x 2) (x 3) x0 x1 x2 x3 hsum hm1 hm2
  rw [hS2,hS3]
  linear_combination (1-w^2)^2*hsq

end D5.S3.Quantum.Measurement.HigherUnbiased.EqualKernelMidpointNoGo
