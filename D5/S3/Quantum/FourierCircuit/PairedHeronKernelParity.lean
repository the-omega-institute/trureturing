/- GID: D5/S3/Quantum/FourierCircuit/PairedHeronKernelParity
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/PairedHeronKernelParity
   mirror-E: none(waiver:paired-heron-raw-site-symmetry)
   anchors: []
   utility: none
   digest: Actual paired Heron constraints force the raw simultaneous double transposition from parity-stable kernel lines, rather than assuming Gram symmetry. -/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

open Matrix

namespace D5.S3.Quantum.FourierCircuit.PairedHeronKernelParity

abbrev M4 := Matrix (Fin 4) (Fin 4) ℝ

def PairHeron (x y z : ℝ) : Prop :=
  x+y+z=0 ∧
  0 ≤ 12-12*(x^2+y^2+z^2)-(x^2+y^2+z^2)^2-48*x*y*z ∧
  0 ≤ 12-12*(x^2+y^2+z^2)-(x^2+y^2+z^2)^2+48*x*y*z

private theorem paired_nonsaturation (x y z : ℝ) (h : PairHeron x y z) : x^2 < 1 := by
  obtain ⟨hs,hm,hp⟩ := h
  have hE : x^2+y^2+z^2 ≤ 1 := by nlinarith only [hm,hp,sq_nonneg (x^2+y^2+z^2)]
  have heq : (y+z)^2=x^2 := by rw [show y+z = -x by linarith]; ring
  nlinarith only [hE,heq,sq_nonneg (y-z)]

def swapSites : Fin 4 → Fin 4 := ![1,0,3,2]
def SwapInvariant (G : M4) := ∀ i j, G (swapSites i) (swapSites j) = G i j
def unitDiagonal (G : M4) := ∀ i, G i i = 1
def IsSymmetric (G : M4) := ∀ i j, G i j = G j i

private theorem symmetry_of_cross_equalities (G : M4) (hs : IsSymmetric G)
    (hu : unitDiagonal G) (h₁ : G 0 2=G 1 3) (h₂ : G 0 3=G 1 2) :
    SwapInvariant G := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [swapSites, Matrix.cons_val_zero, Matrix.cons_val_succ,
      hu 0,hu 1,hu 2,hu 3,h₁,h₂,hs 1 0,hs 2 0,hs 3 0,hs 2 1,hs 3 1,hs 3 2]

private theorem actual_kernel_equations (G : M4) (k : Fin 4 → ℝ)
    (h : G *ᵥ k = 0) (i : Fin 4) :
    G i 0*k 0 + G i 1*k 1 + G i 2*k 2 + G i 3*k 3 = 0 := by
  have hi := congrArg (fun v : Fin 4 → ℝ => v i) h
  simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ,add_assoc] using hi

private theorem parity_kernel_forces_swap (G : M4) (s a b : ℝ)
    (hs : IsSymmetric G) (hu : unitDiagonal G)
    (h01 : (G 0 1)^2 < 1) (h23 : (G 2 3)^2 < 1)
    (hsgn : s = 1 ∨ s = -1) (hnz : a ≠ 0 ∨ b ≠ 0)
    (hk : G *ᵥ ![a,s*a,b,s*b] = 0) : SwapInvariant G := by
  have H (i : Fin 4) : G i 0*a+G i 1*(s*a)+G i 2*b+G i 3*(s*b)=0 := by
    simpa [Matrix.cons_val_zero, Matrix.cons_val_succ] using actual_kernel_equations G ![a,s*a,b,s*b] hk i
  have h0 := H 0
  have h1 := H 1
  have h2 := H 2
  have h3 := H 3
  rw [hu 0] at h0
  rw [hu 1,hs 1 0] at h1
  rw [hu 2,hs 2 0,hs 2 1] at h2
  rw [hu 3,hs 3 0,hs 3 1,hs 3 2] at h3
  have ha : a ≠ 0 := by
    intro hz
    have hb : b ≠ 0 := hnz.resolve_left (not_not.mpr hz)
    have hmul : (1+G 2 3*s)*b=0 := by linear_combination h2-(G 0 2+G 1 2*s)*hz
    have he := (mul_eq_zero.mp hmul).resolve_right hb
    rcases hsgn with h|h <;> rw [h] at he <;> nlinarith only [h23,he]
  have hb : b ≠ 0 := by
    intro hz
    have ha' : a ≠ 0 := hnz.resolve_right (not_not.mpr hz)
    have hmul : (1+G 0 1*s)*a=0 := by linear_combination h0-(G 0 2+G 0 3*s)*hz
    have he := (mul_eq_zero.mp hmul).resolve_right ha'
    rcases hsgn with h|h <;> rw [h] at he <;> nlinarith only [h01,he]
  rcases hsgn with hsign|hsign <;> rw [hsign] at h0 h1 h2 h3
  · have hB : b*(G 0 2+G 0 3-G 1 2-G 1 3)=0 := by linear_combination h0-h1
    have hA : a*(G 0 2+G 1 2-G 0 3-G 1 3)=0 := by linear_combination h2-h3
    have hhB := (mul_eq_zero.mp hB).resolve_left hb
    have hhA := (mul_eq_zero.mp hA).resolve_left ha
    exact symmetry_of_cross_equalities G hs hu (by linarith only [hhB,hhA]) (by linarith only [hhB,hhA])
  · have hB : b*(G 0 2+G 1 2-G 0 3-G 1 3)=0 := by linear_combination h0+h1
    have hA : a*(G 0 2+G 0 3-G 1 2-G 1 3)=0 := by linear_combination h2+h3
    have hhB := (mul_eq_zero.mp hB).resolve_left hb
    have hhA := (mul_eq_zero.mp hA).resolve_left ha
    exact symmetry_of_cross_equalities G hs hu (by linarith only [hhB,hhA]) (by linarith only [hhB,hhA])

/-- Physical paired tests on just the two matched edges force the actual
raw Gram symmetry from one genuine parity kernel. No triple isotropy,
positivity, frame closeness, or rank assumption is needed. -/
theorem actual_paired_heron_forces_swap (G : M4) (v : Fin 4 → ℝ)
    (hs : IsSymmetric G) (hu : unitDiagonal G)
    (y z r t : ℝ) (h01 : PairHeron (G 0 1) y z) (h23 : PairHeron (G 2 3) r t)
    (hk : G *ᵥ v=0) (hn : ∃ i, v i ≠ 0)
    (hpar : ∃ s : ℝ, (s=1 ∨ s= -1) ∧ ∀ i, v (swapSites i)=s*v i) :
    SwapInvariant G := by
  obtain ⟨s,hsgn,hv⟩ := hpar
  have hv1 : v 1=s*v 0 := hv 0
  have hv3 : v 3=s*v 2 := hv 2
  have v_eq : v = ![v 0,s*v 0,v 2,s*v 2] := by
    funext i
    fin_cases i <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_succ,hv1,hv3]
  have hne : v 0 ≠ 0 ∨ v 2 ≠ 0 := by
    by_contra! h
    obtain ⟨i,hi⟩ := hn
    apply hi
    conv_lhs => rw [v_eq]
    fin_cases i <;> simp [Matrix.cons_val_zero,h.1,h.2]
  exact parity_kernel_forces_swap G s (v 0) (v 2) hs hu
    (paired_nonsaturation _ _ _ h01) (paired_nonsaturation _ _ _ h23)
    hsgn hne (v_eq ▸ hk)

private theorem rotate_Heron (x y z : ℝ) (h : PairHeron x y z) : PairHeron y z x := by
  simpa only [PairHeron,add_comm,add_left_comm,add_assoc,mul_comm,mul_left_comm] using h

/-- The two shared raw-site paired tests enforce symmetry on the whole literal
Gram triple if the three corresponding genuine kernel lines are parity-stable. -/
theorem actual_triple_forces_swap
    (G : Fin 3 → M4) (v : Fin 3 → Fin 4 → ℝ)
    (hs : ∀ s, IsSymmetric (G s)) (hu : ∀ s, unitDiagonal (G s))
    (h01 : PairHeron (G 0 0 1) (G 1 0 1) (G 2 0 1))
    (h23 : PairHeron (G 0 2 3) (G 1 2 3) (G 2 2 3))
    (hk : ∀ s, G s *ᵥ v s=0)
    (hn : ∀ s, ∃ i, v s i ≠ 0)
    (hpar : ∀ s, ∃ t : ℝ, (t=1 ∨ t= -1) ∧ ∀ i, v s (swapSites i)=t*v s i) :
    ∀ s, SwapInvariant (G s) := by
  intro s
  fin_cases s
  · exact actual_paired_heron_forces_swap (G 0) (v 0) (hs 0) (hu 0) _ _ _ _ h01 h23 (hk 0) (hn 0) (hpar 0)
  · exact actual_paired_heron_forces_swap (G 1) (v 1) (hs 1) (hu 1) _ _ _ _
      (rotate_Heron _ _ _ h01) (rotate_Heron _ _ _ h23) (hk 1) (hn 1) (hpar 1)
  · exact actual_paired_heron_forces_swap (G 2) (v 2) (hs 2) (hu 2) _ _ _ _
      (rotate_Heron _ _ _ (rotate_Heron _ _ _ h01)) (rotate_Heron _ _ _ (rotate_Heron _ _ _ h23))
      (hk 2) (hn 2) (hpar 2)

end D5.S3.Quantum.FourierCircuit.PairedHeronKernelParity
