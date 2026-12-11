/- GID: D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalCompanionRankGap
   generality: I
   mirror-B: D5/B/S3/Quantum/Recovery/ProjectiveTwist/PhysicalCompanionRankGap
   mirror-E: none(waiver:scoped-research-bridge)
   anchors: []
   utility: none
   digest: The original two-spinor Gram obeys an exact three-mode Frobenius exclusion. -/
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Fin.Basic

open scoped BigOperators ComplexConjugate
namespace D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalCompanionRankGap
abbrev F := Fin 4
abbrev Mat := F → F → ℂ

-- Local standard linear-algebra helpers adapted from #42242,
-- but no pending module is imported.
theorem two_rows_have_kernel (a b c d e f : ℂ) :
    ∃ x y z : ℂ, (x≠0 ∨ y≠0 ∨ z≠0) ∧
      a*x+b*y+c*z=0 ∧ d*x+e*y+f*z=0 := by
  by_cases hx : b*f-c*e=0 <;> by_cases hy : c*d-a*f=0 <;> by_cases hz : a*e-b*d=0
  all_goals try
    first
    | exact ⟨b*f-c*e,c*d-a*f,a*e-b*d,Or.inl hx,by ring,by ring⟩
    | exact ⟨b*f-c*e,c*d-a*f,a*e-b*d,Or.inr (Or.inl hy),by ring,by ring⟩
    | exact ⟨b*f-c*e,c*d-a*f,a*e-b*d,Or.inr (Or.inr hz),by ring,by ring⟩
  by_cases ha : a=0
  · by_cases hb : b=0
    · by_cases hc : c=0
      · by_cases hd : d=0
        · exact ⟨1,0,0,Or.inl one_ne_zero,by simp [ha],by simp [hd]⟩
        · exact ⟨e,-d,0,Or.inr (Or.inl (neg_ne_zero.mpr hd)),by simp [ha,hb],by ring⟩
      · exact ⟨c,0,-a,Or.inl hc,by ring,by linear_combination hy⟩
    · exact ⟨b,-a,0,Or.inl hb,by ring,by linear_combination -hz⟩
  · exact ⟨b,-a,0,Or.inr (Or.inl (neg_ne_zero.mpr ha)),by ring,by linear_combination -hz⟩

theorem quadratic_frobenius {α : Type*} [Fintype α]
    (D : α → α → ℂ) (u : α → ℂ) (s : ℝ)
    (hs : 0≤s) (hD : (∑ p : α×α, ‖D p.1 p.2‖^2) ≤ s^2) :
    (∑ p : α×α, conj (u p.1) * D p.1 p.2 * u p.2).re ≤
      s * (∑ i : α, ‖u i‖^2) := by
  let a : α×α → ℝ := fun p => ‖D p.1 p.2‖
  let b : α×α → ℝ := fun p => ‖u p.1‖*‖u p.2‖
  have hb : (∑ p : α×α, b p ^ 2) = (∑ i : α, ‖u i‖^2)^2 := by
    simp only [b,mul_pow]
    rw [← Finset.univ_product_univ, Finset.sum_product]
    change (∑ i : α, ∑ j : α, ‖u i‖ ^ 2 * ‖u j‖ ^ 2) = (∑ i : α, ‖u i‖ ^ 2) ^ 2
    rw [← Finset.sum_mul_sum, pow_two]
  have hnorm : ‖∑ p : α×α, conj (u p.1) * D p.1 p.2 * u p.2‖ ≤
      ∑ p : α×α, a p*b p := by
    convert norm_sum_le Finset.univ (fun p : α×α => conj (u p.1)*D p.1 p.2*u p.2) using 1
    simp only [a,b,Complex.norm_mul,Complex.norm_conj]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  rw [hb] at hCS
  have hq : (∑ p : α×α, a p * b p)^2 ≤ (s*(∑ i : α, ‖u i‖^2))^2 := by
    rw [mul_pow]
    exact hCS.trans (mul_le_mul_of_nonneg_right hD (sq_nonneg _))
  have htot : 0≤s*(∑ i : α, ‖u i‖^2) :=
    mul_nonneg hs (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hpow : (∑ p : α×α, a p * b p) ≤ s*(∑ i : α, ‖u i‖^2) := by
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) htot hq
  exact (Complex.re_le_norm _).trans (hnorm.trans hpow)

noncomputable def root : F → ℂ := ![1,Complex.I,-1,-Complex.I]
noncomputable def mode (k i : F) : ℂ := root (k*i)
noncomputable def witness (x y z : ℂ) (i : F) : ℂ :=
  x + y*mode 2 i + z*mode 3 i
noncomputable def row (a : F → ℂ) (k : F) : ℂ :=
  ∑ j:F, a j*mode k j
noncomputable def comp (a b : F → ℂ) (i j : F) : ℂ :=
  conj (a i)*a j + conj (b i)*b j
noncomputable def ref (r s t : ℝ) (i j : F) : ℂ :=
  (1/4:ℂ)*((r:ℂ)+(s:ℂ)*mode 2 i*conj (mode 2 j)+(t:ℂ)*mode 3 i*conj (mode 3 j))
noncomputable def energy (x y z : ℂ) : ℝ := ‖x‖^2+‖y‖^2+‖z‖^2
noncomputable def test (C : Mat) (u : F → ℂ) : ℝ :=
  (∑ p:F×F, conj (u p.1)*C p.1 p.2*u p.2).re
noncomputable def frobSq (C : Mat) : ℝ := ∑ i:F,∑ j:F,‖C i j‖^2

theorem witness_energy (x y z : ℂ) :
    (∑ i:F,‖witness x y z i‖^2)=4*energy x y z := by
  norm_num [Fin.sum_univ_four,witness,mode,root,energy,Complex.sq_norm,
    Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im]
  ring

theorem witness_row (a : F → ℂ) (x y z : ℂ) :
    (∑ j:F,a j*witness x y z j)=row a 0*x+row a 2*y+row a 3*z := by
  norm_num [Fin.sum_univ_four,witness,row,mode,root]
  ring

set_option maxHeartbeats 2000000 in
theorem literal_comp_test (a b u : F → ℂ) :
    test (comp a b) u = ‖∑ i:F,a i*u i‖^2+‖∑ i:F,b i*u i‖^2 := by
  unfold test
  rw [← Finset.univ_product_univ, Finset.sum_product]
  norm_num [Fin.sum_univ_four,comp,Complex.sq_norm,Complex.normSq_apply,
    Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.conj_re,Complex.conj_im]
  ring

set_option maxHeartbeats 2000000 in
theorem literal_ref_test (r s t : ℝ) (x y z : ℂ) :
    test (ref r s t) (witness x y z)=4*(r*‖x‖^2+s*‖y‖^2+t*‖z‖^2) := by
  unfold test
  rw [← Finset.univ_product_univ, Finset.sum_product]
  norm_num [Fin.sum_univ_four,ref,witness,mode,root,Complex.sq_norm,Complex.normSq_apply,
    Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.conj_re,Complex.conj_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem literal_difference_test (C D : Mat) (u : F → ℂ) :
    test (fun i j=>C i j-D i j) u = test C u-test D u := by
  simp only [test,mul_sub,sub_mul,Finset.sum_sub_distrib,Complex.sub_re]

theorem actual_three_mode_frobenius (a b : F → ℂ) (r s t m : ℝ)
    (hm : 0<m) (hr : m≤r) (hs : m≤s) (ht : m≤t) :
    m^2 ≤ frobSq (fun i j => ref r s t i j-comp a b i j) := by
  obtain ⟨x,y,z,hn,ha,hb⟩ := two_rows_have_kernel
    (row a 0) (row a 2) (row a 3) (row b 0) (row b 2) (row b 3)
  let u := witness x y z
  let D : Mat := fun i j => ref r s t i j-comp a b i j
  let f := frobSq D
  have hf : 0≤f := Finset.sum_nonneg fun _ _=>Finset.sum_nonneg fun _ _=>sq_nonneg _
  have hE : 0<energy x y z := by
    unfold energy
    rcases hn with h|h|h
    · exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr h)) (sq_nonneg _)) (sq_nonneg _)
    · exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr h))) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_pos_of_pos (norm_pos_iff.mpr h))
  have hker : test (comp a b) u=0 := by
    unfold u
    rw [literal_comp_test,witness_row,witness_row,ha,hb]
    norm_num
  have htest : test D u=4*(r*‖x‖^2+s*‖y‖^2+t*‖z‖^2) := by
    rw [show D = fun i j => ref r s t i j-comp a b i j from rfl,
      literal_difference_test,hker,sub_zero]
    exact literal_ref_test r s t x y z
  have hF : (∑ p:F×F,‖D p.1 p.2‖^2) ≤ (Real.sqrt f)^2 := by
    rw [Real.sq_sqrt hf,← Finset.univ_product_univ,Finset.sum_product]
    exact le_refl _
  have hCS : test D u ≤ Real.sqrt f*(4*energy x y z) := by
    have h := quadratic_frobenius D u (Real.sqrt f) (Real.sqrt_nonneg _) hF
    rw [show (∑ i:F,‖u i‖^2)=4*energy x y z from witness_energy x y z] at h
    exact h
  have hlow : m*(4*energy x y z) ≤ test D u := by
    rw [htest]
    unfold energy
    have h1 := mul_le_mul_of_nonneg_right hr (sq_nonneg ‖x‖)
    have h2 := mul_le_mul_of_nonneg_right hs (sq_nonneg ‖y‖)
    have h3 := mul_le_mul_of_nonneg_right ht (sq_nonneg ‖z‖)
    linarith
  have hsqrt : m≤Real.sqrt f := le_of_mul_le_mul_right (hlow.trans hCS) (by positivity)
  have hsq := (sq_le_sq₀ hm.le (Real.sqrt_nonneg f)).2 hsqrt
  rw [Real.sq_sqrt hf] at hsq
  exact hsq

#print axioms witness_energy
#print axioms literal_comp_test
#print axioms literal_ref_test
#print axioms actual_three_mode_frobenius

def scale (b : ℝ) : ℝ := (1-b)*(2*b^3+2*b^2-3*b+1)
def pN (b : ℝ) : ℝ := 2*(1-b)*(-4*b^3+12*b^2-10*b+3)
def yN (b : ℝ) : ℝ := (1-2*b)^2*(1+2*b-2*b^2)
def zN (b : ℝ) : ℝ := -16*b^4+16*b^3+2*b^2-4*b+1
noncomputable def literalRef (b : ℝ) (i j : F) : ℂ :=
  (pN b:ℂ)/(8*(scale b:ℂ))+
  (yN b:ℂ)/(8*(scale b:ℂ))*mode 2 i*conj (mode 2 j)+
  (zN b:ℂ)/(8*(scale b:ℂ))*mode 3 i*conj (mode 3 j)

theorem literal_reference_bridge (b : ℝ) (h : scale b≠0) (i j : F) :
    literalRef b i j =
      ref (pN b/(2*scale b)) (yN b/(2*scale b)) (zN b/(2*scale b)) i j := by
  have hc : (scale b:ℂ)≠0 := by exact_mod_cast h
  simp only [literalRef,ref,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat]
  field_simp [hc] <;> ring

theorem strip_actual_rank_supplier (a d : F → ℂ) (b : ℝ) (hb : 0<scale b)
    (hp : 24*scale b≤25*pN b) (hy : 24*scale b≤25*yN b)
    (hz : 24*scale b≤25*zN b) :
    (12/25:ℝ)^2 ≤ frobSq (fun i j => comp a d i j-literalRef b i j) := by
  have hcoef (x : ℝ) (h : 24*scale b≤25*x) : (12/25:ℝ)≤x/(2*scale b) := by
    apply (le_div_iff₀ (by positivity : 0<2*scale b)).2
    linarith
  have heq : (fun i j => comp a d i j-literalRef b i j) =
      (fun i j => -(ref (pN b/(2*scale b)) (yN b/(2*scale b)) (zN b/(2*scale b)) i j-comp a d i j)) := by
    funext i j
    rw [literal_reference_bridge b (ne_of_gt hb)]
    ring
  rw [heq]
  simp only [frobSq,norm_neg]
  exact actual_three_mode_frobenius a d _ _ _ _ (by norm_num)
    (hcoef _ hp) (hcoef _ hy) (hcoef _ hz)

#print axioms literal_reference_bridge
#print axioms strip_actual_rank_supplier
end D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalCompanionRankGap
