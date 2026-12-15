import NativeSlotArcLimit
import NativeSlotPrimeSeries
namespace NativeSlotPrimeArc
open Real Filter NativeSlotOffset NativeSlotAllAngles NativeSlotCycle NativeSlotArcLimit
open NativeSlotPrimeSeries D5.S3.Weil.Mertens.IntegratedExplicit
open D5.S3.Weil.ZeroData.ActualReciprocalSquareBounds
open D5.S3.Weil.ZetaBridge.RhLocatesZeroData
open scoped Topology
noncomputable section

def sample (y h : ℝ) : V := fun i => prime (y+i.val*h)
def response (y h : ℝ) (k : ℕ) :=
  (∑ i : Fin 18, mode (y+i.val*h) k * alt i)/18

theorem spectral (rh : RiemannHypothesis) (y h : ℝ) (a : 0 < y) (b : 0 ≤ h) :
    HasSum (response y h) (dot (sample y h) alt / 18) := by
  have g (i : Fin 18) := (series rh (y+i.val*h) (by positivity)).mul_right (alt i)
  exact (hasSum_sum fun i (_ : i ∈ Finset.univ) => g i).div_const 18

theorem bridge (rh : RiemannHypothesis) (y h : ℝ) (a : 0 < y) (b : 0 ≤ h)
    (p : ℕ → List ℝ) (total : ∀ n, (p n).sum = π/9)
    (small : Tendsto (fun n => energy (p n)) atTop (𝓝 0)) :
    Tendsto (fun n => path (p n) (sample y h)) atTop
      (𝓝 (step (sample y h) + (2*(∑' k, response y h k)) • alt)) := by
  rw [(spectral rh y h a b).tsum_eq]
  exact slot p _ total small

theorem resonance (y h : ℝ) (k : ℕ) (a : h*(actualZero k).im = π) :
    response y h k = mode y k := by
  have e (i : Fin 18) : mode (y+i.val*h) k * alt i = mode y k := by
    unfold mode alt
    rw [add_mul,mul_assoc,a,Real.cos_add_nat_mul_pi]
    have r : ((-1:ℝ)^i.val)^2 = 1 := by rw [← pow_mul,mul_comm, pow_mul]; norm_num
    rw [div_mul_eq_mul_div]
    congr 1
    nlinarith [congrArg (fun x => x*cos (y*(actualZero k).im)) r]
  unfold response
  simp_rw [e]
  simp

theorem cancellation (y h : ℝ) (k : ℕ) (a : h*(actualZero k).im = 2*π) :
    response y h k = 0 := by
  have e (i : Fin 18) : mode (y+i.val*h) k = mode y k := by
    unfold mode
    rw [add_mul,mul_assoc,a,Real.cos_add_nat_mul_two_pi]
  have z : (∑ i : Fin 18, alt i) = 0 := by
    norm_num [alt,Fin.sum_univ_succ]
  unfold response
  simp_rw [e]
  rw [← Finset.mul_sum,z,mul_zero,zero_div]

#print axioms cancellation

#print axioms spectral
#print axioms bridge
#print axioms resonance
end
end NativeSlotPrimeArc
