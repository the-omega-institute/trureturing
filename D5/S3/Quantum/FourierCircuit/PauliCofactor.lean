/- GID: D5/S3/Quantum/FourierCircuit/PauliCofactor
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/PauliCofactor
   mirror-E: none(waiver:literal-pauli-cofactor-and-determinant)
   anchors: []
   utility: none
   digest: The ordered Pauli square encodes the cofactor, and the literal four-dimensional determinant gives a split-spectrum sign certificate. -/
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace MUB.PauliCofactor
open Matrix
abbrev R3 := Matrix (Fin 3) (Fin 3) ℝ
abbrev C4 := Matrix (Fin 4) (Fin 4) ℂ

def pauli (x y z : ℝ) (i j : Fin 2) : ℂ :=
  ![![↑z,↑x-↑y*Complex.I],![↑x+↑y*Complex.I,-↑z]] i j

def pairIndex (i : Fin 4) : Fin 2 × Fin 2 :=
  (![0,0,1,1] i, ![0,1,0,1] i)

def axis (a : Fin 3) (i j : Fin 2) : ℂ :=
  pauli (if a=0 then 1 else 0) (if a=1 then 1 else 0) (if a=2 then 1 else 0) i j

def P (C : R3) : C4 :=
  Matrix.of fun i j => ∑ a : Fin 3, ∑ b : Fin 3, (C a b : ℂ) *
    axis a (pairIndex i).1 (pairIndex j).1 * axis b (pairIndex i).2 (pairIndex j).2

def cof (C : R3) : R3 :=
  !![C 1 1*C 2 2-C 1 2*C 2 1, C 1 2*C 2 0-C 1 0*C 2 2, C 1 0*C 2 1-C 1 1*C 2 0;
    C 0 2*C 2 1-C 0 1*C 2 2, C 0 0*C 2 2-C 0 2*C 2 0, C 0 1*C 2 0-C 0 0*C 2 1;
    C 0 1*C 1 2-C 0 2*C 1 1, C 0 2*C 1 0-C 0 0*C 1 2, C 0 0*C 1 1-C 0 1*C 1 0]

def sqNorm (C : R3) : ℝ := ∑ a : Fin 3, ∑ b : Fin 3, C a b * C a b

set_option maxHeartbeats 15000000 in
/-- In the fixed ordered X,Y,Z convention, the square retains the cofactor, including orientation. -/
theorem pauli_square_cofactor (C : R3) :
    P C * P C = (sqNorm C : ℂ) • (1 : C4) - 2 • P (cof C) := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [P,cof,sqNorm,axis,pairIndex,pauli,Matrix.mul_apply,
      Fin.sum_univ_three,Fin.sum_univ_four,Complex.add_re,Complex.add_im,
      Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im] <;> ring


def shifted (x : ℝ) (C : R3) : C4 := ((x+2:ℝ):ℂ) • (1 : C4) + P C

def scalar (x : ℝ) (C : R3) : ℝ :=
  x^4 + 8*x^3 + (24-2*sqNorm C)*x^2 + (32-8*sqNorm C-8*C.det)*x +
    ((4-sqNorm C)^2-4*sqNorm (cof C)-16*C.det)

private theorem above00 : (0 : Fin 4).succAbove (0 : Fin 3) = (1 : Fin 4) := by decide
private theorem above01 : (0 : Fin 4).succAbove (1 : Fin 3) = (2 : Fin 4) := by decide
private theorem above02 : (0 : Fin 4).succAbove (2 : Fin 3) = (3 : Fin 4) := by decide
private theorem above10 : (1 : Fin 4).succAbove (0 : Fin 3) = (0 : Fin 4) := by decide
private theorem above11 : (1 : Fin 4).succAbove (1 : Fin 3) = (2 : Fin 4) := by decide
private theorem above12 : (1 : Fin 4).succAbove (2 : Fin 3) = (3 : Fin 4) := by decide
private theorem above20 : (2 : Fin 4).succAbove (0 : Fin 3) = (0 : Fin 4) := by decide
private theorem above21 : (2 : Fin 4).succAbove (1 : Fin 3) = (1 : Fin 4) := by decide
private theorem above22 : (2 : Fin 4).succAbove (2 : Fin 3) = (3 : Fin 4) := by decide
private theorem above30 : (3 : Fin 4).succAbove (0 : Fin 3) = (0 : Fin 4) := by decide
private theorem above31 : (3 : Fin 4).succAbove (1 : Fin 3) = (1 : Fin 4) := by decide
private theorem above32 : (3 : Fin 4).succAbove (2 : Fin 3) = (2 : Fin 4) := by decide

set_option maxHeartbeats 20000000 in
/-- Exact determinant of the literal shifted Pauli operator, with no output frame. -/
theorem shifted_det (x : ℝ) (C : R3) : (shifted x C).det = (scalar x C : ℂ) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, above00, above01, above02, above10, above11, above12, above20, above21, above22, above30, above31, above32,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  have hs : (2 : Fin 3).succ = (3:Fin 4) := by decide
  simp only [hs]
  apply Complex.ext <;>
    simp [shifted,scalar,P,cof,sqNorm,axis,pairIndex,pauli,Matrix.det_fin_three,
      Fin.sum_univ_three,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
      Complex.mul_re,Complex.mul_im,pow_succ] <;> ring

theorem shifted_det_ne_zero (x : ℝ) (C : R3) (hx : 0 < x)
    (h2 : 0 ≤ 24-2*sqNorm C) (h1 : 0 ≤ 32-8*sqNorm C-8*C.det)
    (h0 : 0 ≤ (4-sqNorm C)^2-4*sqNorm (cof C)-16*C.det) :
    (shifted x C).det ≠ 0 := by
  rw [shifted_det]
  have h : 0 < scalar x C := by unfold scalar; positivity
  exact_mod_cast h.ne'


def gate (C : R3) : Prop :=
  0 ≤ 24-2*sqNorm C ∧ 0 ≤ 32-8*sqNorm C-8*C.det ∧
    0 ≤ (4-sqNorm C)^2-4*sqNorm (cof C)-16*C.det

theorem rank_two_gate (C : R3) (h : C.det = 0) :
    gate C ↔ sqNorm C ≤ 4 ∧ 4*sqNorm (cof C) ≤ (4-sqNorm C)^2 := by
  unfold gate
  rw [h]
  constructor
  · rintro ⟨_, h1, h0⟩
    constructor <;> linarith
  · rintro ⟨h1, h0⟩
    exact ⟨by linarith, by linarith, by linarith⟩

/-- If the determinant is split into four real eigenvalue factors, the three coefficient
    inequalities are necessary and sufficient for simultaneous nonnegativity of the factors. -/
theorem split_gate (C : R3) (e : Fin 4 → ℝ)
    (hs : ∀ x : ℝ, scalar x C = ∏ j, (x + e j)) :
    gate C ↔ ∀ j, 0 ≤ e j := by
  constructor
  · rintro ⟨h2,h1,h0⟩ j
    by_contra! h
    have hc := hs (-e j)
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (neg_add_cancel _)] at hc
    have hp : 0 < scalar (-e j) C := by
      have hp' : 0 < -e j := neg_pos.mpr h
      unfold scalar
      positivity
    exact hp.ne' hc
  · intro he
    generalize ha : e 0 = a
    generalize hb : e 1 = b
    generalize hc : e 2 = c
    generalize hd : e 3 = d
    have hna : 0 ≤ a := ha ▸ he 0
    have hnb : 0 ≤ b := hb ▸ he 1
    have hnc : 0 ≤ c := hc ▸ he 2
    have hnd : 0 ≤ d := hd ▸ he 3
    simp only [Fin.prod_univ_four, ha, hb, hc, hd] at hs
    have h0 := hs 0
    have h1 := hs 1
    have hm1 := hs (-1)
    have h2 := hs 2
    unfold scalar at h0 h1 hm1 h2
    have Q : 24-2*sqNorm C = a*b+a*c+a*d+b*c+b*d+c*d := by
      linear_combination (h1+hm1)/2-h0
    have L : 32-8*sqNorm C-8*C.det = a*b*c+a*b*d+a*c*d+b*c*d := by
      linear_combination (2/3:ℝ)*(h1-hm1) - (h2 - 4*((h1+hm1)/2-h0)-h0)/6
    have K : (4-sqNorm C)^2-4*sqNorm (cof C)-16*C.det = a*b*c*d := by
      simpa using h0
    unfold gate
    rw [Q,L,K]
    exact ⟨by positivity, by positivity, by positivity⟩


#print axioms split_gate
#print axioms rank_two_gate
#print axioms pauli_square_cofactor
#print axioms shifted_det
#print axioms shifted_det_ne_zero
end MUB.PauliCofactor
