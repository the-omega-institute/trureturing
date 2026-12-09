/- GID: D5/S3/Quantum/FourierCircuit/ArrowheadEnergyExclusion
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/ArrowheadEnergyExclusion
   mirror-E: none(waiver:literal-cyclic-arrowhead-bell-and-three-mode-energy-obstruction)
   anchors: []
   utility: none
   digest: The literal cyclic-arrowhead frame energy forces an original site pair that cannot pass both physical Fourier flatness tests under the sharp shear and Bell inequalities. -/
import Mathlib.Analysis.Complex.Norm
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace D5.S3.Quantum.FourierCircuit.ArrowheadEnergyExclusion
open Matrix
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 600000

abbrev M4 := Matrix (Fin 4) (Fin 4) ℝ
def A (a t : ℝ) : M4 := !![0,0,0,0;0,a,0,t;0,0,3-a,-t;0,t,-t,1]
def B (a t : ℝ) : M4 := !![3-a,0,0,-t;0,0,0,0;0,0,a,t;-t,0,t,1]
def C (a t : ℝ) : M4 := !![a,0,0,t;0,3-a,0,-t;0,0,0,0;t,-t,0,1]
def castFrame (H J : M4) : M4 := H*J*Hᵀ
def U (x y z : ℝ) : ℝ := x^2+y^2+z^2

def total (G : M4) : ℝ := ∑ i, ∑ j, (G i j)^2

theorem total_eq_trace (G : M4) : total G = trace (G*Gᵀ) := by
  simp [total, trace, diag, Matrix.mul_apply, pow_two]

theorem total_orthogonal (G H : M4) (hh : H*Hᵀ=1) : total (castFrame H G)=total G := by
  rw [total_eq_trace, total_eq_trace]
  have h' : Hᵀ*H=1 := mul_eq_one_comm.mp hh
  simp only [castFrame, Matrix.transpose_mul, Matrix.transpose_transpose]
  have e : H * G * Hᵀ * (H * (Gᵀ * Hᵀ)) = H * (G*Gᵀ) * Hᵀ := by
    calc
      _ = H * G * (Hᵀ*H) * Gᵀ * Hᵀ := by noncomm_ring
      _ = _ := by rw [h',mul_one]; noncomm_ring
  rw [e, trace_mul_comm (H*(G*Gᵀ)) Hᵀ, ← mul_assoc, h',one_mul]

def edges (G : M4) : ℝ := (G 0 1)^2+(G 0 2)^2+(G 0 3)^2+
  (G 1 2)^2+(G 1 3)^2+(G 2 3)^2

theorem total_diagonal_split (G : M4) (hSym : Gᵀ=G) (hD : ∀ i, G i i=1) :
    total G = 4+2*edges G := by
  have h (i j : Fin 4) : G j i = G i j := congrFun (congrFun hSym i) j
  simp only [total, edges, Fin.sum_univ_succ, Finset.univ_unique, Finset.sum_singleton]
  change (G 0 0)^2+((G 0 1)^2+((G 0 2)^2+(G 0 3)^2))+
    ((G 1 0)^2+((G 1 1)^2+((G 1 2)^2+(G 1 3)^2))+
      ((G 2 0)^2+((G 2 1)^2+((G 2 2)^2+(G 2 3)^2))+
        ((G 3 0)^2+((G 3 1)^2+((G 3 2)^2+(G 3 3)^2))))) = _
  rw [hD 0,hD 1,hD 2,hD 3, h 0 1,h 0 2,h 0 3,h 1 2,h 1 3,h 2 3]
  ring

private theorem source_totals (a t : ℝ) :
    total (A a t)=10-2*(a*(3-a))+4*t^2 ∧
    total (B a t)=10-2*(a*(3-a))+4*t^2 ∧
    total (C a t)=10-2*(a*(3-a))+4*t^2 := by
  refine ⟨?_,?_,?_⟩ <;>
    norm_num [total, A, B, C, Fin.sum_univ_succ, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_succ] <;> ring

private theorem source_sym (a t : ℝ) :
    (A a t)ᵀ=A a t ∧ (B a t)ᵀ=B a t ∧ (C a t)ᵀ=C a t := by
  refine ⟨?_,?_,?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> rfl

theorem actual_total_energy (H : M4) (a t : ℝ) (hh : H*Hᵀ=1)
    (hA : ∀ i, castFrame H (A a t) i i=1)
    (hB : ∀ i, castFrame H (B a t) i i=1)
    (hC : ∀ i, castFrame H (C a t) i i=1) :
    edges (castFrame H (A a t))+edges (castFrame H (B a t))+
      edges (castFrame H (C a t))=9-3*(a*(3-a))+6*t^2 := by
  have hsym (J : M4) (hJ : Jᵀ=J) : (castFrame H J)ᵀ = castFrame H J := by
    simp only [castFrame, Matrix.transpose_mul, transpose_transpose, hJ, mul_assoc]
  obtain ⟨sA,sB,sC⟩ := source_sym a t
  obtain ⟨eA,eB,eC⟩ := source_totals a t
  have kA := total_diagonal_split (castFrame H (A a t)) (hsym _ sA) hA
  have kB := total_diagonal_split (castFrame H (B a t)) (hsym _ sB) hB
  have kC := total_diagonal_split (castFrame H (C a t)) (hsym _ sC) hC
  rw [total_orthogonal _ _ hh,eA] at kA
  rw [total_orthogonal _ _ hh,eB] at kB
  rw [total_orthogonal _ _ hh,eC] at kC
  linarith

private theorem source_sum (a t : ℝ) : A a t+B a t+C a t=(3:ℝ) • (1:M4) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [A,B,C, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_succ]

theorem actual_pair_zero_sum (H : M4) (a t : ℝ) (hh : H*Hᵀ=1)
    (i j : Fin 4) (h : i ≠ j) :
    castFrame H (A a t) i j + castFrame H (B a t) i j +
      castFrame H (C a t) i j = 0 := by
  have eq : castFrame H (A a t) +castFrame H (B a t)+castFrame H (C a t) = (3:ℝ) • (1:M4) := by
    simp only [castFrame, ← add_mul, ← mul_add, source_sum, Matrix.mul_smul,
      Matrix.smul_mul, mul_one, hh]
  have e := congrFun (congrFun eq i) j
  simpa [Matrix.smul_apply, Matrix.one_apply_ne h] using e

def Heron (p q r : ℝ) : ℝ := 2*(p*q+q*r+r*p)-(p^2+q^2+r^2)
def OverlapTriangle (x y z : ℝ) : Prop :=
  ∃ a b c : ℂ, Complex.normSq a=(1+x)/2 ∧ Complex.normSq b=(1+y)/2 ∧
    Complex.normSq c=(1+z)/2 ∧ a*conj b+b*conj c+c*conj a=0

theorem complex_triangle_heron (a b c : ℂ) (h : a+b+c=0) :
    0 ≤ Heron (Complex.normSq a) (Complex.normSq b) (Complex.normSq c) := by
  have hc : c=-(a+b) := by linear_combination h
  rw [hc]
  simp only [Heron, Complex.normSq_apply, Complex.neg_re, Complex.neg_im,
    Complex.add_re, Complex.add_im]
  nlinarith [sq_nonneg (a.re*b.im-a.im*b.re)]

theorem spinor_triangle_polynomial (x y z : ℝ) (h : x+y+z=0)
    (ht : OverlapTriangle x y z) :
    0 ≤ 12-12*U x y z-(U x y z)^2+48*x*y*z := by
  obtain ⟨a,b,c,ha,hb,hc,hs⟩ := ht
  have he := complex_triangle_heron _ _ _ hs
  simp only [Complex.normSq_mul, Complex.normSq_conj, ha,hb,hc] at he
  have hz : z= -x-y := by linarith
  subst z
  unfold Heron at he
  unfold U
  nlinarith only [he]

theorem paired_triangle_energy (x y z : ℝ) (h : x+y+z=0)
    (hp : OverlapTriangle x y z) (hm : OverlapTriangle (-x) (-y) (-z)) :
    U x y z < 15/16 := by
  have e1 := spinor_triangle_polynomial x y z h hp
  have e2 := spinor_triangle_polynomial (-x) (-y) (-z) (by linarith) hm
  have es : 0 ≤ 12-12*U x y z-(U x y z)^2 := by
    unfold U at *
    nlinarith only [e1,e2]
  by_contra! contra
  have esq : (15/16:ℝ)^2 ≤ (U x y z)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr contra) (show 0 ≤ U x y z+15/16 by linarith)]
  nlinarith only [es,esq,contra]

theorem physical_gate_forces_pair (u x : ℝ) (hmax : u≤9/4)
    (hs : 4*u*x≤(3-u)^2) (hg : (u-1)*(9-u)≤4*(6-u)*x) :
    15/8 < 3-u+2*x := by
  have hi : u<2 := by
    by_contra! hl
    have h1 := mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ 4*(6-u) by linarith)
    have h2 := mul_nonneg (sub_nonneg.mpr hg) (show 0 ≤ 4*u by linarith)
    have h3 := mul_nonneg (show 0 ≤ u-2 by linarith) (show 0 ≤ 16-u by linarith)
    nlinarith only [h1,h2,h3]
  by_contra! hc
  have h1 := mul_nonneg (sub_nonneg.mpr hg) (show 0 ≤ (1:ℝ) by norm_num)
  have h2 := mul_nonneg (sub_nonneg.mpr hc) (show 0 ≤ 2*(6-u) by linarith)
  have h3 := mul_pos (show 0 < 2-u by linarith) (show 0 < 9/4-u by linarith)
  nlinarith only [h1,h2,h3]

theorem actual_pair_energy_witness (H : M4) (a t : ℝ) (hh : H*Hᵀ=1)
    (hA : ∀ i, castFrame H (A a t) i i=1)
    (hB : ∀ i, castFrame H (B a t) i i=1)
    (hC : ∀ i, castFrame H (C a t) i i=1)
    (hS : 4*(a*(3-a))*t^2 ≤ (3-a*(3-a))^2)
    (hG : (a*(3-a)-1)*(9-a*(3-a)) ≤ 4*(6-a*(3-a))*t^2) :
    ∃ i j : Fin 4, i ≠ j ∧ 15/16 <
      U (castFrame H (A a t) i j) (castFrame H (B a t) i j) (castFrame H (C a t) i j) := by
  by_contra! hc
  have h01 := hc 0 1 (by decide)
  have h02 := hc 0 2 (by decide)
  have h03 := hc 0 3 (by decide)
  have h12 := hc 1 2 (by decide)
  have h13 := hc 1 3 (by decide)
  have h23 := hc 2 3 (by decide)
  have hu : a*(3-a)≤9/4 := by nlinarith [sq_nonneg (a-3/2)]
  have lo := physical_gate_forces_pair (a*(3-a)) (t^2) hu hS hG
  have et := actual_total_energy H a t hh hA hB hC
  unfold edges at et
  unfold U at h01 h02 h03 h12 h13 h23
  linarith only [h01,h02,h03,h12,h13,h23,lo,et]

theorem signed_heron_gap (x y z : ℝ) (h : 15/16 < U x y z) :
    12-12*U x y z-(U x y z)^2+48*x*y*z < -(33/256) ∨
      12-12*U x y z-(U x y z)^2-48*x*y*z < -(33/256) := by
  have hs : (15/16:ℝ)^2 ≤ (U x y z)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h.le) (show 0 ≤ U x y z+15/16 by linarith)]
  by_contra! hc
  nlinarith only [hc.1,hc.2,h,hs]

/-- No simultaneous Bell cap and flat paired spinor triangles on the entire
cyclic rank-three arrowhead chart with the sharp row-energy shear cap. -/
theorem arrowhead_not_all_paired_flat (H : M4) (a t : ℝ) (hh : H*Hᵀ=1)
    (hA : ∀ i, castFrame H (A a t) i i=1)
    (hB : ∀ i, castFrame H (B a t) i i=1)
    (hC : ∀ i, castFrame H (C a t) i i=1)
    (hS : 4*(a*(3-a))*t^2 ≤ (3-a*(3-a))^2)
    (hG : (a*(3-a)-1)*(9-a*(3-a)) ≤ 4*(6-a*(3-a))*t^2) :
    ∃ i j : Fin 4, i ≠ j ∧
      let x := castFrame H (A a t) i j
      let y := castFrame H (B a t) i j
      let z := castFrame H (C a t) i j
      ¬ (OverlapTriangle x y z ∧ OverlapTriangle (-x) (-y) (-z)) := by
  obtain ⟨i,j,hn,hhi⟩ := actual_pair_energy_witness H a t hh hA hB hC hS hG
  refine ⟨i,j,hn,?_⟩
  let x := castFrame H (A a t) i j
  let y := castFrame H (B a t) i j
  let z := castFrame H (C a t) i j
  change ¬ (OverlapTriangle x y z ∧ OverlapTriangle (-x) (-y) (-z))
  intro ht
  exact (not_lt_of_ge hhi.le)
    (paired_triangle_energy _ _ _ (actual_pair_zero_sum H a t hh i j hn) ht.1 ht.2)

/-- Unnormalised three Fourier amplitudes; a common Born factor of 1/9
does not affect their equality. -/
def fourierPlus (a b c : ℂ) : ℂ :=
  a+(⟨-1/2,Real.sqrt 3/2⟩ : ℂ)*b+(⟨-1/2,-Real.sqrt 3/2⟩ : ℂ)*c
def fourierMinus (a b c : ℂ) : ℂ :=
  a+(⟨-1/2,-Real.sqrt 3/2⟩ : ℂ)*b+(⟨-1/2,Real.sqrt 3/2⟩ : ℂ)*c

def ThreeDFTFlat (a b c : ℂ) : Prop :=
  Complex.normSq (a+b+c)=Complex.normSq (fourierPlus a b c) ∧
  Complex.normSq (a+b+c)=Complex.normSq (fourierMinus a b c)

/-- Work with both character readouts, including the sign of the imaginary
autocorrelation, rather than assuming an abstract triangle. -/
theorem dft_flat_closes_autocorrelation (a b c : ℂ) (h : ThreeDFTFlat a b c) :
    a*conj b+b*conj c+c*conj a=0 := by
  obtain ⟨hp,hm⟩ := h
  have hq : (Real.sqrt (3:ℝ))^2=3 := Real.sq_sqrt (by norm_num)
  have hq0 : 0 < Real.sqrt (3:ℝ) := Real.sqrt_pos.2 (by norm_num)
  simp only [fourierPlus,fourierMinus,Complex.normSq_apply, Complex.add_re,
    Complex.add_im,Complex.mul_re, Complex.mul_im] at hp hm
  apply Complex.ext
  · simp only [Complex.add_re,Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.zero_re]
    linear_combination (hp+hm)/6 +
      ((2*(b.re^2+b.im^2+c.re^2+c.im^2)-4*(b.re*c.re+b.im*c.im))/24)*hq
  · simp only [Complex.add_im,Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.zero_im]
    apply (mul_eq_zero.mp (show Real.sqrt 3* _ = 0 by
      linear_combination (hm-hp)/2)).resolve_left hq0.ne'

/-- A literal pair of overlap arrays witnesses flatness only if its two
physical rows both satisfy the three-mode Fourier equalities. -/
def DoubleDFTReadout (x y z : ℝ) : Prop :=
  ∃ a b c s v w : ℂ, Complex.normSq a=(1+x)/2 ∧ Complex.normSq b=(1+y)/2 ∧
    Complex.normSq c=(1+z)/2 ∧ Complex.normSq s=(1-x)/2 ∧
    Complex.normSq v=(1-y)/2 ∧ Complex.normSq w=(1-z)/2 ∧
    ThreeDFTFlat a b c ∧ ThreeDFTFlat s v w

theorem double_dft_to_triangles (x y z : ℝ) (h : DoubleDFTReadout x y z) :
    OverlapTriangle x y z ∧ OverlapTriangle (-x) (-y) (-z) := by
  obtain ⟨a,b,c,s,v,w,ha,hb,hc,hs,hv,hw,hp,hm⟩ := h
  exact ⟨⟨a,b,c,ha,hb,hc,dft_flat_closes_autocorrelation _ _ _ hp⟩,
    ⟨s,v,w,hs,hv,hw,dft_flat_closes_autocorrelation _ _ _ hm⟩⟩

theorem actual_fourier_Born_exclusion (H : M4) (a t : ℝ) (hh : H*Hᵀ=1)
    (hA : ∀ i, castFrame H (A a t) i i=1)
    (hB : ∀ i, castFrame H (B a t) i i=1)
    (hC : ∀ i, castFrame H (C a t) i i=1)
    (hS : 4*(a*(3-a))*t^2 ≤ (3-a*(3-a))^2)
    (hG : (a*(3-a)-1)*(9-a*(3-a)) ≤ 4*(6-a*(3-a))*t^2) :
    ∃ i j : Fin 4, i ≠ j ∧ ¬ DoubleDFTReadout (castFrame H (A a t) i j)
      (castFrame H (B a t) i j) (castFrame H (C a t) i j) := by
  obtain ⟨i,j,hn,h⟩ := arrowhead_not_all_paired_flat H a t hh hA hB hC hS hG
  exact ⟨i,j,hn,fun hf => h (double_dft_to_triangles _ _ _ hf)⟩


end
end D5.S3.Quantum.FourierCircuit.ArrowheadEnergyExclusion
