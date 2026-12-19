/- GID: D5/S3/Quantum/FourierCircuit/HadamardCommutingObstruction
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/HadamardCommutingObstruction
   mirror-E: none(waiver:literal-commuting-hadamard-bell-born-branch)
   anchors: []
   utility: none
   digest: The paired Born Heron readout forces every nonzero Hadamard-frame eigenvalue above one half, contradicting a physical two-mode Bell cap. -/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace D5.S3.Quantum.FourierCircuit.HadamardCommutingObstruction
open Matrix
noncomputable section

def energy (x y z : ℝ) : ℝ := x^2+y^2+z^2
def core (x y z : ℝ) : ℝ := 12-12*energy x y z-(energy x y z)^2

/-- Necessary signed Heron tests of the two orthogonal qubit rows. -/
def PairedHeron (x y z : ℝ) : Prop :=
  0 ≤ core x y z + 48*x*y*z ∧ 0 ≤ core x y z - 48*x*y*z

/-- A coordinate bound, not the total pair-energy average. The two signs
and the exact zero-sum relation together rule out a large individual dot. -/
theorem paired_coordinate_cap (x y z : ℝ) (hsum : x+y+z=0)
    (h : PairedHeron x y z) : |x| < 3/4 := by
  obtain ⟨hp,hm⟩ := h
  have er : energy x y z ≤ 1 := by
    dsimp [core] at hp hm
    nlinarith only [hp,hm,sq_nonneg (energy x y z)]
  have aux (a b c : ℝ) (ha : 3/4 ≤ a) (habc : a+b+c=0)
      (he : energy a b c ≤ 1) (hm' : 0 ≤ core a b c-48*a*b*c) : False := by
    have e1 : (9:ℝ)/16 ≤ a^2 := by
      nlinarith only [mul_nonneg (show 0≤a-3/4 by linarith)
        (show 0≤a+3/4 by linarith)]
    have hE : (27:ℝ)/32 ≤ energy a b c := by
      have e : 2*energy a b c = 3*a^2+(b-c)^2 := by
        dsimp [energy]
        linear_combination -(a-b-c)*(habc)
      linarith only [e,e1,sq_nonneg (b-c)]
    have hpq : (1:ℝ)/16 ≤ b*c := by
      have e : energy a b c = 2*a^2-2*b*c := by
        dsimp [energy]
        linear_combination -(a-b-c)*(habc)
      linarith only [e,e1,he]
    have hmul := mul_nonneg (show 0≤a by linarith) (show 0≤b*c-1/16 by linarith)
    dsimp [core] at hm'
    nlinarith only [hm',hE,hmul,ha,sq_nonneg (energy a b c)]
  rw [abs_lt]
  constructor
  · by_contra! hh
    apply aux (-x) (-y) (-z) (by linarith) (by linarith)
    · simpa [energy] using er
    · simpa [core,energy,mul_neg,neg_mul,sub_eq_add_neg] using hp
  · by_contra! hx
    exact aux x y z hx hsum er hm

def H : Matrix (Fin 4) (Fin 4) ℝ :=
  (1/2:ℝ) • !![1,1,1,1;1,1,-1,-1;1,-1,1,-1;1,-1,-1,1]

def gram (a : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  H * Matrix.diagonal a * Hᵀ

private theorem diag_read (a : Fin 4 → ℝ) :
    gram a 0 0 = (a 0+a 1+a 2+a 3)/4 := by
  rw [gram, Matrix.mul_apply]
  simp_rw [Matrix.mul_diagonal]
  simp [H, Fin.sum_univ_succ]
  ring

private theorem site1 (a : Fin 4 → ℝ) :
    gram a 0 1 = (a 0+a 1-a 2-a 3)/4 := by
  rw [gram, Matrix.mul_apply]
  simp_rw [Matrix.mul_diagonal]
  simp [H, Fin.sum_univ_succ]
  ring

private theorem site2 (a : Fin 4 → ℝ) :
    gram a 0 2 = (a 0-a 1+a 2-a 3)/4 := by
  rw [gram, Matrix.mul_apply]
  simp_rw [Matrix.mul_diagonal]
  simp [H, Fin.sum_univ_succ]
  ring

private theorem site3 (a : Fin 4 → ℝ) :
    gram a 0 3 = (a 0-a 1-a 2+a 3)/4 := by
  rw [gram, Matrix.mul_apply]
  simp_rw [Matrix.mul_diagonal]
  simp [H, Fin.sum_univ_succ]
  ring

/-- Every nonkernel spectral coordinate is paired with the zero coordinate
in one of the three literal Walsh output entries. -/
theorem visible_eigenvalue_floor (a : Fin 4 → ℝ) (hdiag : gram a 0 0=1)
    (h : ∀ j : Fin 4, j ≠ 0 → |gram a 0 j| < 3/4)
    (i j : Fin 4) (hij : i ≠ j) (hi : a i=0) : 1/2 < a j := by
  have hd := diag_read a
  have h1 := abs_lt.mp (h 1 (by decide))
  have h2 := abs_lt.mp (h 2 (by decide))
  have h3 := abs_lt.mp (h 3 (by decide))
  rw [site1] at h1
  rw [site2] at h2
  rw [site3] at h3
  obtain ⟨h1l,h1r⟩ := h1
  obtain ⟨h2l,h2r⟩ := h2
  obtain ⟨h3l,h3r⟩ := h3
  fin_cases i <;> fin_cases j
  all_goals first
    | exact (hij rfl).elim
    | (first | change a 0=0 at hi | change a 1=0 at hi | change a 2=0 at hi | change a 3=0 at hi)
      (first | change 1/2<a 0 | change 1/2<a 1 | change 1/2<a 2 | change 1/2<a 3)
      linarith only [hd,hdiag,hi,h1l,h1r,h2l,h2r,h3l,h3r]

/-- Actual joint diagonal data of three rank-three Grams: each distinct
kernel axis carries a pair summing to three; trace fixes the fourth entries. -/
def eig0 (y z : ℝ) : Fin 4 → ℝ := ![0,3-y,z,1+y-z]
def eig1 (x z : ℝ) : Fin 4 → ℝ := ![x,0,3-z,1+z-x]
def eig2 (x y : ℝ) : Fin 4 → ℝ := ![3-x,y,0,1+x-y]

def G0 (y z : ℝ) := gram (eig0 y z)
def G1 (x z : ℝ) := gram (eig1 x z)
def G2 (x y : ℝ) := gram (eig2 x y)

private theorem diagonal0 (y z : ℝ) : G0 y z 0 0 = 1 := by
  change gram (eig0 y z) 0 0=1
  rw [diag_read]
  simp [eig0]
  ring
private theorem diagonal1 (x z : ℝ) : G1 x z 0 0 = 1 := by
  change gram (eig1 x z) 0 0=1
  rw [diag_read]
  simp [eig1]
  ring
private theorem diagonal2 (x y : ℝ) : G2 x y 0 0 = 1 := by
  change gram (eig2 x y) 0 0=1
  rw [diag_read]
  simp [eig2]
  ring

private theorem zero_sum_readout (x y z : ℝ) (j : Fin 4) (hj : j ≠ 0) :
    G0 y z 0 j + G1 x z 0 j + G2 x y 0 j=0 := by
  unfold G0 G1 G2
  fin_cases j
  · exact (hj rfl).elim
  · change gram (eig0 y z) 0 1 + gram (eig1 x z) 0 1 + gram (eig2 x y) 0 1 = 0
    simp [site1,eig0,eig1,eig2]
    ring
  · change gram (eig0 y z) 0 2 + gram (eig1 x z) 0 2 + gram (eig2 x y) 0 2 = 0
    simp [site2,eig0,eig1,eig2]
    ring
  · change gram (eig0 y z) 0 3 + gram (eig1 x z) 0 3 + gram (eig2 x y) 0 3 = 0
    simp [site3,eig0,eig1,eig2]
    ring

private theorem PairedHeron.cycle {x y z : ℝ} (h : PairedHeron x y z) :
    PairedHeron y z x := by
  unfold PairedHeron core energy at *
  exact ⟨by nlinarith only [h.1], by nlinarith only [h.2]⟩

private theorem large_two_products (a b c : ℝ) (ha : 1/2<a) (hb : 1/2<b) (hc : 1/2<c)
    (hs : a+b+c=3) : 1 ≤ b*c ∨ 1 ≤ c*a ∨ 1 ≤ a*b := by
  have step (u v w : ℝ) (hu : 1 ≤ u) (hv : 1/2<v) (hw : 1/2<w)
      (hs' : u+v+w=3) : 1 ≤ u*v ∨ 1 ≤ u*w := by
    by_contra! hn
    have h2 : 0 ≤ (u-1)*(2-u) := mul_nonneg (by linarith) (by linarith)
    have h3 : u*v+u*w=u*(3-u) := by linear_combination u*hs'
    nlinarith only [h2,h3,hn.1,hn.2]
  by_cases ia : 1 ≤ a
  · rcases step a b c ia hb hc hs with k|k
    · exact Or.inr (Or.inr k)
    · exact Or.inr (Or.inl (by simpa [mul_comm] using k))
  by_cases ib : 1 ≤ b
  · rcases step b c a ib hc ha (by linarith) with k|k
    · exact Or.inl k
    · exact Or.inr (Or.inr (by simpa [mul_comm] using k))
  have ic : 1 ≤ c := by linarith
  rcases step c a b ic ha hb (by linarith) with k|k
  · exact Or.inr (Or.inl k)
  · exact Or.inl (by simpa [mul_comm] using k)

/-- A cap supplied by positivity of the literal rank-two Bell complement:
P,Q are the two squared singular values, not trace surrogate variables. -/
def BellTwo (P Q : ℝ) : Prop :=
  ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a^2=P ∧ b^2=Q ∧ a+b ≤ 2

private theorem incompatible_cap (x r s : ℝ) (h1 : 1/2<x) (h2 : 1/2<3-x)
    (h3 : 1 ≤ r*s) (h : BellTwo (x*(3-x)) (r*s)) : False := by
  obtain ⟨a,b,ha,hb,ha2,hb2,hcap⟩ := h
  have hp := mul_pos (show 0<x-1/2 by linarith) (show 0<3-x-1/2 by linarith)
  have ha1 : 1<a := by
    by_contra! hc
    have hm := mul_nonneg (show 0≤1-a by linarith) (show 0≤1+a by linarith)
    nlinarith only [hp,ha2,hm]
  have hb1 : 1≤b := by
    by_contra! hc
    have hm := mul_pos (show 0<1-b by linarith) (show 0<1+b by linarith)
    nlinarith only [h3,hb2,hm]
  linarith only [hcap,ha1,hb1]

/-- Exclusion of arbitrary trace-normalized commuting spectra with
distinct kernel axes and this actual Hadamard site diagonalization. -/
theorem commuting_Hadamard_exclusion (x y z : ℝ)
    (born : ∀ j : Fin 4, j ≠ 0 → PairedHeron (G0 y z 0 j) (G1 x z 0 j) (G2 x y 0 j))
    (B12 : BellTwo (x*(3-x)) ((1+z-x)*(1+x-y)))
    (B20 : BellTwo (y*(3-y)) ((1+x-y)*(1+y-z)))
    (B01 : BellTwo (z*(3-z)) ((1+y-z)*(1+z-x))) : False := by
  have h0 (j : Fin 4) (hj : j ≠ 0) : |G0 y z 0 j| < 3/4 :=
    paired_coordinate_cap _ _ _ (zero_sum_readout x y z j hj) (born j hj)
  have h1 (j : Fin 4) (hj : j ≠ 0) : |G1 x z 0 j| < 3/4 :=
    paired_coordinate_cap _ _ _ (by linarith only [zero_sum_readout x y z j hj])
      ((born j hj).cycle)
  have h2 (j : Fin 4) (hj : j ≠ 0) : |G2 x y 0 j| < 3/4 :=
    paired_coordinate_cap _ _ _ (by linarith only [zero_sum_readout x y z j hj])
      ((born j hj).cycle.cycle)
  have E0 (j : Fin 4) (hj : j ≠ 0) := visible_eigenvalue_floor (eig0 y z)
    (diagonal0 y z) h0 0 j (Ne.symm hj) rfl
  have E1 (j : Fin 4) (hj : j ≠ 1) := visible_eigenvalue_floor (eig1 x z)
    (diagonal1 x z) h1 1 j (Ne.symm hj) rfl
  have E2 (j : Fin 4) (hj : j ≠ 2) := visible_eigenvalue_floor (eig2 x y)
    (diagonal2 x y) h2 2 j (Ne.symm hj) rfl
  have r0 : 1/2 < 1+y-z := E0 3 (by decide)
  have r1 : 1/2 < 1+z-x := E1 3 (by decide)
  have r2 : 1/2 < 1+x-y := E2 3 (by decide)
  rcases large_two_products _ _ _ r0 r1 r2 (by ring_nf) with h|h|h
  · exact incompatible_cap x _ _ (E1 0 (by decide)) (E2 0 (by decide)) h B12
  · exact incompatible_cap y _ _ (E2 1 (by decide)) (E0 1 (by decide)) h B20
  · exact incompatible_cap z _ _ (E0 2 (by decide)) (E1 2 (by decide)) h B01

theorem hadamard_orthogonal : H*Hᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [H, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ]

private theorem hadamard_symmetric : Hᵀ=H := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

abbrev Bloch4 := Matrix (Fin 3) (Fin 4) ℝ

def transformed (U : Bloch4) : Bloch4 := U*H

/-- The mode Gram is exactly diagonal on the literal physical Bloch factor;
there is no need to choose or compare any eigenspinors. -/
theorem actual_mode_gram (U : Bloch4) (a : Fin 4 → ℝ) (h : Uᵀ*U = gram a) :
    (transformed U)ᵀ*(transformed U) = Matrix.diagonal a := by
  have e : Hᵀ*H=1 := by
    have k := hadamard_orthogonal
    rw [hadamard_symmetric] at k ⊢
    exact k
  calc
    (transformed U)ᵀ*(transformed U) = Hᵀ*(Uᵀ*U)*H := by
      simp only [transformed, Matrix.transpose_mul, Matrix.mul_assoc]
    _ = (Hᵀ*H)*Matrix.diagonal a*(Hᵀ*H) := by simp only [h,gram,Matrix.mul_assoc]
    _ = _ := by rw [e,one_mul,mul_one]

/-- Cross correlations retain the original Bloch factors, with no singular-vector
choice or transposition of raw site labels. -/
theorem actual_cross_modes (U V : Bloch4) :
    U*Vᵀ = (transformed U)*(transformed V)ᵀ := by
  unfold transformed
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc H, hadamard_orthogonal]
  simp

theorem actual_mode_column (U : Bloch4) (a : Fin 4 → ℝ) (h : Uᵀ*U = gram a)
    (i j : Fin 4) :
    (∑ k, (transformed U) k i * (transformed U) k j) =
      (if i=j then a i else 0) := by
  simpa [Matrix.mul_apply, Matrix.diagonal_apply] using
    congrFun (congrFun (actual_mode_gram U a h) i) j

theorem actual_kernel_column_zero (U : Bloch4) (a : Fin 4 → ℝ) (h : Uᵀ*U = gram a)
    (i : Fin 4) (ha : a i=0) (k : Fin 3) : (transformed U) k i=0 := by
  have e := actual_mode_column U a h i i
  simp only [Fin.sum_univ_three, ite_true, ha, ← pow_two] at e
  have zero0 : (transformed U) 0 i=0 := by
    nlinarith only [e, sq_nonneg ((transformed U) 1 i), sq_nonneg ((transformed U) 2 i)]
  have zero1 : (transformed U) 1 i=0 := by
    nlinarith only [e, sq_nonneg ((transformed U) 0 i), sq_nonneg ((transformed U) 2 i)]
  have zero2 : (transformed U) 2 i=0 := by
    nlinarith only [e, sq_nonneg ((transformed U) 0 i), sq_nonneg ((transformed U) 1 i)]
  fin_cases k <;> assumption

theorem actual_cross_12 (U V : Bloch4) (x y z : ℝ)
    (hU : Uᵀ*U=G1 x z) (hV : Vᵀ*V=G2 x y) (i j : Fin 3) :
    (U*Vᵀ) i j =
      (transformed U) i 0 * (transformed V) j 0 +
      (transformed U) i 3 * (transformed V) j 3 := by
  rw [actual_cross_modes, Matrix.mul_apply, Fin.sum_univ_succ]
  have h1 := actual_kernel_column_zero U (eig1 x z) hU 1 rfl i
  have h2 := actual_kernel_column_zero V (eig2 x y) hV 2 rfl j
  simp [Fin.sum_univ_succ,h1,h2]

theorem actual_cross_20 (U V : Bloch4) (x y z : ℝ)
    (hU : Uᵀ*U=G2 x y) (hV : Vᵀ*V=G0 y z) (i j : Fin 3) :
    (U*Vᵀ) i j =
      (transformed U) i 1 * (transformed V) j 1 +
      (transformed U) i 3 * (transformed V) j 3 := by
  rw [actual_cross_modes, Matrix.mul_apply, Fin.sum_univ_succ]
  have h0 := actual_kernel_column_zero V (eig0 y z) hV 0 rfl j
  have h2 := actual_kernel_column_zero U (eig2 x y) hU 2 rfl i
  simp [Fin.sum_univ_succ,h0,h2]

theorem actual_cross_01 (U V : Bloch4) (x y z : ℝ)
    (hU : Uᵀ*U=G0 y z) (hV : Vᵀ*V=G1 x z) (i j : Fin 3) :
    (U*Vᵀ) i j =
      (transformed U) i 2 * (transformed V) j 2 +
      (transformed U) i 3 * (transformed V) j 3 := by
  rw [actual_cross_modes, Matrix.mul_apply, Fin.sum_univ_succ]
  have h0 := actual_kernel_column_zero U (eig0 y z) hU 0 rfl i
  have h1 := actual_kernel_column_zero V (eig1 x z) hV 1 rfl j
  simp [Fin.sum_univ_succ,h0,h1]

end
end D5.S3.Quantum.FourierCircuit.HadamardCommutingObstruction
