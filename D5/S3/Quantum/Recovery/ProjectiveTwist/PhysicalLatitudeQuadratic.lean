/- GID: D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeQuadratic
   generality: I
   mirror-B: D5/B/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeQuadratic
   mirror-E: none(waiver:fixed-original-four-source-chart)
   anchors: []
   utility: none
   digest: Actual odd Fourier spinors give a quadratic upper threshold near the balanced latitude. -/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators ComplexConjugate

namespace D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeQuadratic

abbrev F := Fin 4
abbrev Mat := F → F → ℂ
local notation "cc" => starRingEnd ℂ

noncomputable section
def phase : F → ℂ := ![1,Complex.I,-1,-Complex.I]
def source (b : ℝ) (i j : F) : ℂ := ((1-b:ℝ):ℂ)+(b:ℂ)*phase i*cc (phase j)
def comp (a d : F → ℂ) (i j : F) : ℂ := cc (a i)*(a j)+cc (d i)*(d j)
def calibrated (b t : ℝ) (C : Mat) (i j : F) : ℂ :=
  2*source b i j^2*C i j - (if i=j then 1 else 0) - ((1-t:ℝ):ℂ)
def test (A : Mat) (z : F → ℂ) : ℂ :=
  ∑ i:F, ∑ j:F, cc (z i)*A i j*z j
def Positive (A : Mat) : Prop := ∀ z, 0 ≤ (test A z).re

def physical (b t : ℝ) : Prop :=
  ∃ a d : F → ℂ, (∀ i,comp a d i i=1) ∧ Positive (calibrated b t (comp a d))

private theorem phase_unit (i : F) : phase i*cc (phase i)=1 := by
  fin_cases i <;> norm_num [phase,Complex.I_sq]

def kernel (w : F → ℂ) (i j : F) : ℂ := cc (w i)*w j

private theorem kernel_psd (w z : F → ℂ) :
    0 ≤ (test (kernel w) z).re := by
  have h : test (kernel w) z = cc (∑ i:F,w i*z i)*(∑ i:F,w i*z i) := by
    simp only [test,kernel,map_sum,map_mul,Finset.sum_mul_sum]
    congr 1
    funext i
    congr 1
    funext j
    ring
  rw [h]
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  nlinarith only [sq_nonneg (∑ i:F,w i*z i).re,sq_nonneg (∑ i:F,w i*z i).im]

private theorem matrix_mode (b t p : ℝ) (i j : F) :
    calibrated b t (fun i j => (p:ℂ)*kernel (fun k => cc (phase k)) i j +
                    ((1-p:ℝ):ℂ)*kernel phase i j) i j =
       (((4*b*(1-b)*(1-p)-5/4+t:ℝ):ℂ))*kernel (fun _ => 1) i j +
       (((2*((1-b)^2*p+b^2*(1-p))-1/4:ℝ):ℂ))*kernel (fun k => cc (phase k)) i j +
       (((4*b*(1-b)*p-1/4:ℝ):ℂ))*kernel (fun k => phase k^2) i j +
       (((2*((1-b)^2*(1-p)+b^2*p)-1/4:ℝ):ℂ))*kernel phase i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [kernel,calibrated,source,phase,Complex.ofReal_sub,Complex.ofReal_add,
      Complex.ofReal_mul,Complex.ofReal_pow] <;> ring_nf <;> norm_num [Complex.I_sq] <;> ring

private theorem positive_modes (b t p : ℝ)
    (h0 : 0≤4*b*(1-b)*(1-p)-5/4+t)
    (h1 : 0≤2*((1-b)^2*p+b^2*(1-p))-1/4)
    (h2 : 0≤4*b*(1-b)*p-1/4)
    (h3 : 0≤2*((1-b)^2*(1-p)+b^2*p)-1/4) :
    Positive (calibrated b t (fun i j => (p:ℂ)*kernel (fun k => cc (phase k)) i j +
                    ((1-p:ℝ):ℂ)*kernel phase i j)) := by
  intro z
  let w0 : F → ℂ := fun _ => 1
  let w1 : F → ℂ := fun k => cc (phase k)
  let w2 : F → ℂ := fun k => phase k^2
  let w3 := phase
  let c0 := 4*b*(1-b)*(1-p)-5/4+t
  let c1 := 2*((1-b)^2*p+b^2*(1-p))-1/4
  let c2 := 4*b*(1-b)*p-1/4
  let c3 := 2*((1-b)^2*(1-p)+b^2*p)-1/4
  have htest : test (calibrated b t (fun i j => (p:ℂ)*kernel w1 i j +
        ((1-p:ℝ):ℂ)*kernel w3 i j)) z =
      (c0:ℂ)*test (kernel w0) z+(c1:ℂ)*test (kernel w1) z+
      (c2:ℂ)*test (kernel w2) z+(c3:ℂ)*test (kernel w3) z := by
    simp only [test,matrix_mode,w0,w1,w2,w3,c0,c1,c2,c3]
    simp only [Finset.mul_sum, ←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [htest]
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]
  exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg h0 (kernel_psd w0 z))
      (mul_nonneg h1 (kernel_psd w1 z))) (mul_nonneg h2 (kernel_psd w2 z)))
      (mul_nonneg h3 (kernel_psd w3 z))

private theorem construct_odd (b t p : ℝ) (hp : 0≤p) (hq : p≤1)
    (h0 : 0≤4*b*(1-b)*(1-p)-5/4+t)
    (h1 : 0≤2*((1-b)^2*p+b^2*(1-p))-1/4)
    (h2 : 0≤4*b*(1-b)*p-1/4)
    (h3 : 0≤2*((1-b)^2*(1-p)+b^2*p)-1/4) :
    physical b t := by
  let a : F → ℂ := fun i => (Real.sqrt p:ℂ)*cc (phase i)
  let d : F → ℂ := fun i => (Real.sqrt (1-p):ℂ)*phase i
  have hs : ((Real.sqrt p:ℝ):ℂ)^2=(p:ℂ) := by rw [←Complex.ofReal_pow,Real.sq_sqrt hp]
  have hr : ((Real.sqrt (1-p):ℝ):ℂ)^2=((1-p:ℝ):ℂ) := by
    rw [←Complex.ofReal_pow,Real.sq_sqrt (by linarith)]
  have hc (i j : F) : comp a d i j = (p:ℂ)*kernel (fun k => cc (phase k)) i j +
        ((1-p:ℝ):ℂ)*kernel phase i j := by
    simp only [comp,kernel,a,d,map_mul,starRingEnd_self_apply,Complex.conj_ofReal]
    calc
      _ = ((Real.sqrt p:ℝ):ℂ)^2*phase i*cc (phase j) +
        ((Real.sqrt (1-p):ℝ):ℂ)^2*cc (phase i)*phase j := by ring
      _ = _ := by rw [hs,hr]; ring
  refine ⟨a,d,?_,?_⟩
  · intro i
    rw [hc]
    simp only [kernel,starRingEnd_self_apply]
    rw [phase_unit,mul_comm (cc (phase i)),phase_unit]
    push_cast
    ring
  · have he : comp a d = (fun i j => (p:ℂ)*kernel (fun k => cc (phase k)) i j +
        ((1-p:ℝ):ℂ)*kernel phase i j) := by funext i j; exact hc i j
    rw [he]
    exact positive_modes b t p h0 h1 h2 h3

/-- An actual rank-two companion at a quadratic threshold on an interval around
the balanced latitude. No Fourier rank transfer or PSD relaxation is used. -/
theorem quadratic_feasible (b t : ℝ) (hl : 3/8≤b) (hu : b≤5/8)
    (ht : 1/2+(1-2*b)^2≤t) : physical b t := by
  let q := 4*b*(1-b)
  have hq : 15/16≤q := by
    have hh : 0≤(b-3/8)*(5/8-b) := mul_nonneg (by linarith) (by linarith)
    dsimp [q]; nlinarith only [hh]
  have hqp : 0<q := by linarith
  let p := (1/4)/q
  have hp : 0≤p := by dsimp [p]; positivity
  have hpu : p≤1 := by dsimp [p]; exact (div_le_iff₀ hqp).mpr (by linarith)
  have hqp4 : q*p=1/4 := by dsimp [p]; field_simp
  have hs1 : 9/64≤b^2 := by
    have z : 0≤(b-3/8)*(b+3/8) := mul_nonneg (by linarith) (by linarith)
    nlinarith only [z]
  have hs2 : 9/64≤(1-b)^2 := by
    have z : 0≤(1-b-3/8)*(1-b+3/8) := mul_nonneg (by linarith) (by linarith)
    nlinarith only [z]
  refine construct_odd b t p hp hpu ?_ ?_ ?_ ?_
  · change 0≤q*(1-p)-5/4+t
    dsimp [q] at hqp4 ⊢
    dsimp [q] at hq
    nlinarith only [ht,hqp4]
  · have u := mul_le_mul_of_nonneg_right hs2 hp
    have v := mul_le_mul_of_nonneg_right hs1 (sub_nonneg.mpr hpu)
    nlinarith only [u,v]
  · change 0≤q*p-1/4
    rw [hqp4,sub_self]
  · have u := mul_le_mul_of_nonneg_right hs1 hp
    have v := mul_le_mul_of_nonneg_right hs2 (sub_nonneg.mpr hpu)
    nlinarith only [u,v]

end
end D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeQuadratic
#print axioms D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeQuadratic.quadratic_feasible
