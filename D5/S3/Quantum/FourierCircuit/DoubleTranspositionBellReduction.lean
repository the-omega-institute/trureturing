/- GID: D5/S3/Quantum/FourierCircuit/DoubleTranspositionBellReduction
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/DoubleTranspositionBellReduction
   mirror-E: none(waiver:literal-real-sector-parity-reduction)
   anchors: []
   utility: none
   digest: Literal double-transposition Grammian parity blocks and the shared trace eliminate orientation from the two Bell caps. -/
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace D5.S3.Quantum.FourierCircuit.DoubleTranspositionBellReduction
open Matrix
noncomputable section

def P : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1,0,1,0; 1,0,-1,0; 0,1,0,1; 0,1,0,-1]

def raw (a b x y : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1,a,x,y; a,1,y,x; x,y,1,b; y,x,b,1]

def parity (a b x y : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1+a,x+y,0,0; x+y,1+b,0,0; 0,0,1-a,x-y; 0,0,x-y,1-b]

def swapSites : Fin 4 → Fin 4 := ![1,0,3,2]

/-- Every symmetric unit-diagonal sector fixed by the actual double
transposition has the literal four-entry form, with no commuting-sector assumption. -/
theorem actual_site_symmetry (G : Matrix (Fin 4) (Fin 4) ℝ)
    (hd : ∀ i, G i i=1) (hs : ∀ i j, G i j=G j i)
    (hp : ∀ i j, G (swapSites i) (swapSites j) = G i j) :
    G = raw (G 0 1) (G 2 3) (G 0 2) (G 0 3) := by
  have h02 := hp 0 2
  have h03 := hp 0 3
  simp [swapSites] at h02 h03
  ext i j
  fin_cases i <;> fin_cases j <;> simp [raw,hd,h02,h03] <;>
    first | exact hs _ _ | rw [hs]; simp [h02,h03]

theorem swapSites_involutive (i : Fin 4) : swapSites (swapSites i)=i := by
  fin_cases i <;> decide

/-- The symmetry transports an actual kernel, not just a proxy parity label. -/
theorem actual_kernel_stable (G : Matrix (Fin 4) (Fin 4) ℝ) (v : Fin 4 → ℝ)
    (hp : ∀ i j, G (swapSites i) (swapSites j) = G i j)
    (hk : G *ᵥ v = 0) : G *ᵥ (v ∘ swapSites) = 0 := by
  funext i
  have hi := congrFun hk (swapSites i)
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_four,Pi.zero_apply,Function.comp_apply] at hi ⊢
  have a := hp i 0
  have b := hp i 1
  have c := hp i 2
  have d := hp i 3
  change G (swapSites i) 1 = G i 0 at a
  change G (swapSites i) 0 = G i 1 at b
  change G (swapSites i) 3 = G i 2 at c
  change G (swapSites i) 2 = G i 3 at d
  rw [a,b,c,d] at hi
  simp [swapSites]
  linarith only [hi]

/-- Uniqueness of the kernel line means the physical involution acts by one
of the two fixed signs. -/
theorem actual_kernel_sign (v : Fin 4 → ℝ) (hn : ∃ i, v i ≠ 0)
    (c : ℝ) (h : ∀ i, v (swapSites i)=c*v i) : c=1 ∨ c= -1 := by
  obtain ⟨i,hi⟩ := hn
  have hh := h (swapSites i)
  rw [swapSites_involutive,h i] at hh
  have hzero : (c*c-1)*v i=0 := by linear_combination -hh
  have hsq := (mul_eq_zero.mp hzero).resolve_right hi
  have hz : (c-1)*(c+1)=0 := by linear_combination hsq
  rcases mul_eq_zero.mp hz with h|h
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- The literal transform uses actual raw site entries, with no choice of
relative sector eigenframe. The factor 2 comes from the unnormalised P. -/
theorem raw_parity_gram (a b x y : ℝ) :
    Pᵀ * raw a b x y * P = (2:ℝ) • parity a b x y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P,raw,parity,Matrix.mul_apply,Fin.sum_univ_four] <;> ring

theorem parity_isometry : Pᵀ * P = (2:ℝ) • (1:Matrix (Fin 4) (Fin 4) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [P,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_four]

/-- A normalized kernel forces the entire real symmetric parity block to be
the trace times its complementary line. No eigenvector orientation is assumed. -/
theorem rank_one_from_real_kernel (a b c x y : ℝ)
    (hunit : x^2+y^2=1) (h0 : a*x+b*y=0) (h1 : b*x+c*y=0) :
    a=(a+c)*y^2 ∧ b=-(a+c)*x*y ∧ c=(a+c)*x^2 := by
  refine ⟨?_,?_,?_⟩
  · linear_combination x*h0-y*h1-a*hunit
  · linear_combination y*h0+x*h1-b*hunit
  · linear_combination y*h1-x*h0-c*hunit

/-- Two orthogonal fixed-parity kernels force the two live lines in that
parity to be complementary; the third block is supplied by the actual sum. -/
theorem even_block_parameters (lamb mu x y a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : ℝ)
    (hunit : x^2+y^2=1)
    (h10 : a₁*(-y)+b₁*x=0) (h11 : b₁*(-y)+c₁*x=0)
    (h20 : a₂*x+b₂*y=0) (h21 : b₂*x+c₂*y=0)
    (hlamb : lamb=a₁+c₁) (hmu : mu=a₂+c₂)
    (ha : a₁+a₂+a₃=3) (hb : b₁+b₂+b₃=0) (hc : c₁+c₂+c₃=3) :
    a₁=lamb*x^2 ∧ b₁=lamb*x*y ∧ c₁=lamb*y^2 ∧
    a₂=mu*y^2 ∧ b₂= -mu*x*y ∧ c₂=mu*x^2 ∧
    a₃=3-lamb*x^2-mu*y^2 ∧ b₃=(mu-lamb)*x*y ∧ c₃=3-lamb*y^2-mu*x^2 := by
  obtain ⟨k0,k1,k2⟩ := rank_one_from_real_kernel a₁ b₁ c₁ (-y) x (by nlinarith only [hunit]) h10 h11
  obtain ⟨l0,l1,l2⟩ := rank_one_from_real_kernel a₂ b₂ c₂ x y hunit h20 h21
  rw [←hlamb] at k0 k1 k2
  rw [←hmu] at l0 l1 l2
  simp only [neg_sq,mul_neg] at k0 k1 k2 l0 l1 l2
  refine ⟨k0,?_,k2,l0,l1,l2,?_,?_,?_⟩
  · linear_combination k1
  · linarith only [ha,k0,l0]
  · linear_combination hb-k1-l1
  · linarith only [hc,k2,l2]

/-- The common two-dimensional even parity is diagonal on the two
complementary real lines. Opposite live lines give zero overlap, and the
remaining meetings supply the exact squared singular amplitudes. -/
theorem even_block_traces (lamb mu x y : ℝ) (h : x*x+y*y=1) :
    (lamb*x*x)*(mu*y*y)+(lamb*y*y)*(mu*x*x)+2*(lamb*x*y)*(-mu*x*y)=0 ∧
    (lamb*x*x)*(3-lamb*x*x-mu*y*y)+(lamb*y*y)*(3-lamb*y*y-mu*x*x)+
      2*(lamb*x*y)*((mu-lamb)*x*y)=lamb*(3-lamb) ∧
    (mu*y*y)*(3-lamb*x*x-mu*y*y)+(mu*x*x)*(3-lamb*y*y-mu*x*x)+
      2*(-mu*x*y)*((mu-lamb)*x*y)=mu*(3-mu) := by
  refine ⟨by ring,?_,?_⟩
  · linear_combination (3*lamb-lamb*lamb*(x*x+y*y+1))*h
  · linear_combination (3*mu-mu*mu*(x*x+y*y+1))*h

/-- Simultaneously bounding the two raw cross entries is exactly a sum of
absolute values in the parity blocks. -/
theorem paired_raw_cap (u v R : ℝ) :
    (|(u+v)/2|≤R ∧ |(u-v)/2|≤R) ↔ |u|+|v|≤2*R := by
  constructor
  · rintro ⟨h0,h1⟩
    obtain ⟨l0,h0⟩ := abs_le.mp h0
    obtain ⟨l1,h1⟩ := abs_le.mp h1
    rcases le_total 0 u with hu|hu <;> rcases le_total 0 v with hv|hv
    · rw [abs_of_nonneg hu,abs_of_nonneg hv]; linarith
    · rw [abs_of_nonneg hu,abs_of_nonpos hv]; linarith
    · rw [abs_of_nonpos hu,abs_of_nonneg hv]; linarith
    · rw [abs_of_nonpos hu,abs_of_nonpos hv]; linarith
  · intro h
    rw [abs_div, abs_of_pos (show (0:ℝ)<2 by norm_num), abs_div,
      abs_of_pos (show (0:ℝ)<2 by norm_num)]
    refine ⟨(div_le_iff₀ (by norm_num)).2 ?_,(div_le_iff₀ (by norm_num)).2 ?_⟩
    · have h₁ := abs_add_le u v
      linarith
    · have h₁ : |u-v|≤|u|+|v| := by simpa only [sub_eq_add_neg,abs_neg] using abs_add_le u (-v)
      linarith

/-- The two contractions with the rank-one odd block sum to a single
orientation-free quadratic. -/
theorem aggregate_contraction (a b c d e f z w u ν : ℝ)
    (hdiag₀ : a+c+e=3) (hdiag₁ : b+d+f=3) (hoff : z+w+u=0)
    (hrank : u^2=e*f) (htrace : ν=e+f) :
    (a*e+b*f+2*z*u)+(c*e+d*f+2*w*u)=ν*(3-ν) := by
  rw [htrace]
  linear_combination e*hdiag₀+f*hdiag₁+2*u*hoff-2*hrank

/-- From the actual two singular amplitudes with one fixed even component. -/
theorem rank_one_cap_sq (x y : ℝ) (_hx : 0≤x) (hy : 0≤y) (hcap : x+y≤2) :
    y^2≤(2-x)^2 := by
  have hm := mul_nonneg (show 0≤2-x-y by linarith) (show 0≤2-x+y by linarith)
  nlinarith only [hm]

/-- General two-dimensional odd overlap: trace plus twice the product of the
singular amplitudes, written in determinant form without dividing by a pivot. -/
theorem cross_two_sq (u v X Y : ℝ) (hu : 0≤u) (hv : 0≤v)
    (htrace : u^2+v^2=X) (hprod : (u*v)^2=Y) (hcap : u+v≤2) :
    X+2*Real.sqrt Y≤4 := by
  rw [←hprod, Real.sqrt_sq (mul_nonneg hu hv)]
  have hm := mul_nonneg (show 0≤2-u-v by linarith) (show 0≤2+u+v by linarith)
  nlinarith only [hm,htrace]

def sym (a b z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![a,z;z,b]

/-- The exact trace and determinant of the literal product of two odd blocks.
These are the two nonzero squared singular invariants in the 2+1 chart. -/
theorem odd_overlap_invariants (a b c d z w : ℝ) :
    (sym a b z * sym c d w) 0 0 + (sym a b z * sym c d w) 1 1=a*c+b*d+2*z*w ∧
    Matrix.det (sym a b z * sym c d w)=(a*b-z^2)*(c*d-w^2) := by
  constructor
  · simp [sym,Matrix.mul_apply,Fin.sum_univ_two]
    ring
  · rw [Matrix.det_mul]
    simp [sym,Matrix.det_fin_two]
    ring

/-- Fixed radius shell gives the exact inequality needed by the replay, using
paired cross caps without treating the odd shear as an independent orientation. -/
theorem aggregate_raw_cap (s lamb mu z w u R : ℝ)
    (hs : 0≤s) (hlamb : 0≤lamb) (hmu : 0≤mu)
    (h1 : |lamb*s|+|z|≤2*R) (h2 : |mu*s|+|w|≤2*R)
    (hoff : z+w+u=0) (hu : 0≤u) :
    u + lamb*s + mu*s ≤ 4*R := by
  rw [abs_of_nonneg (mul_nonneg hlamb hs)] at h1
  rw [abs_of_nonneg (mul_nonneg hmu hs)] at h2
  have h := abs_add_le z w
  rw [show z+w = -u by linarith, abs_neg, abs_of_nonneg hu] at h
  linarith

end
end D5.S3.Quantum.FourierCircuit.DoubleTranspositionBellReduction
