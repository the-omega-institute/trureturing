/- GID: D5/S3/QuadraticForms/LaurentRationalPsdCounterexample
   generality: I
   mirror-B: D5/B/S3/QuadraticForms/LaurentRationalPsdCounterexample
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Literal partial integer Gram with unique irrational positive semidefinite completion. -/
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

noncomputable section
open scoped Matrix BigOperators
open Matrix
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace D5.S3.QuadraticForms.LaurentRationalPsdCounterexample

/-- The entries marked none are free, independently of one another. -/
def specified : Matrix (Fin 9) (Fin 9) (Option ℚ) :=
  !![some (1), none, some (0), some (0), some (0), some (0), some (1), none, none;
     none, some (5), some (0), some (0), some (0), some (0), none, some (5), some (5);
     some (0), some (0), some (3), none, some (1), some (1), some (4), none, some (-1);
     some (0), some (0), none, some (3), some (1), some (1), none, some (-3), some (-1);
     some (0), some (0), some (1), some (1), some (3), none, some (4), some (-1), none;
     some (0), some (0), some (1), some (1), none, some (3), none, some (-1), some (-3);
     some (1), none, some (4), none, some (4), none, some (9), some (1), some (3);
     none, some (5), none, some (-3), some (-1), some (-1), some (1), some (8), some (6);
     none, some (5), some (-1), some (-1), none, some (-3), some (3), some (6), some (8)]

def Agrees (A : Matrix (Fin 9) (Fin 9) ℝ) : Prop :=
  ∀ i j q, specified i j = some q → A i j = (q : ℝ)

def full (x : ℝ) : Matrix (Fin 9) (Fin 9) ℝ :=
  !![1,x,0,0,0,0,1,x,x;
     x,5,0,0,0,0,x,5,5;
     0,0,3,x-2,1,1,4,2-x,-1;
     0,0,x-2,3,1,1,x-1,-3,-1;
     0,0,1,1,3,x-4,4,-1,4-x;
     0,0,1,1,x-4,3,x-3,-1,-3;
     1,x,4,x-1,4,x-3,9,1,3;
     x,5,2-x,-3,-1,-1,1,8,6;
     x,5,-1,-1,4-x,-3,3,6,8]

def relP : Fin 9 → ℝ := ![-1,0,-1,0,-1,0,1,0,0]
def relQ : Fin 9 → ℝ := ![0,-1,0,1,0,0,0,1,0]
def relR : Fin 9 → ℝ := ![0,-1,0,0,0,1,0,0,1]

/-- Every PSD completion lies on the explicit one-parameter affine line. -/
theorem completion_line (A : Matrix (Fin 9) (Fin 9) ℝ)
    (hA : A.PosSemidef) (hAgree : Agrees A) : A = full (A 0 1) := by
  have h00 : A 0 0 = 1 := by simpa using hAgree 0 0 (1) (by decide)
  have h02 : A 0 2 = 0 := by simpa using hAgree 0 2 (0) (by decide)
  have h03 : A 0 3 = 0 := by simpa using hAgree 0 3 (0) (by decide)
  have h04 : A 0 4 = 0 := by simpa using hAgree 0 4 (0) (by decide)
  have h05 : A 0 5 = 0 := by simpa using hAgree 0 5 (0) (by decide)
  have h06 : A 0 6 = 1 := by simpa using hAgree 0 6 (1) (by decide)
  have h11 : A 1 1 = 5 := by simpa using hAgree 1 1 (5) (by decide)
  have h12 : A 1 2 = 0 := by simpa using hAgree 1 2 (0) (by decide)
  have h13 : A 1 3 = 0 := by simpa using hAgree 1 3 (0) (by decide)
  have h14 : A 1 4 = 0 := by simpa using hAgree 1 4 (0) (by decide)
  have h15 : A 1 5 = 0 := by simpa using hAgree 1 5 (0) (by decide)
  have h17 : A 1 7 = 5 := by simpa using hAgree 1 7 (5) (by decide)
  have h18 : A 1 8 = 5 := by simpa using hAgree 1 8 (5) (by decide)
  have h20 : A 2 0 = 0 := by simpa using hAgree 2 0 (0) (by decide)
  have h21 : A 2 1 = 0 := by simpa using hAgree 2 1 (0) (by decide)
  have h22 : A 2 2 = 3 := by simpa using hAgree 2 2 (3) (by decide)
  have h24 : A 2 4 = 1 := by simpa using hAgree 2 4 (1) (by decide)
  have h25 : A 2 5 = 1 := by simpa using hAgree 2 5 (1) (by decide)
  have h26 : A 2 6 = 4 := by simpa using hAgree 2 6 (4) (by decide)
  have h28 : A 2 8 = -1 := by simpa using hAgree 2 8 (-1) (by decide)
  have h30 : A 3 0 = 0 := by simpa using hAgree 3 0 (0) (by decide)
  have h31 : A 3 1 = 0 := by simpa using hAgree 3 1 (0) (by decide)
  have h33 : A 3 3 = 3 := by simpa using hAgree 3 3 (3) (by decide)
  have h34 : A 3 4 = 1 := by simpa using hAgree 3 4 (1) (by decide)
  have h35 : A 3 5 = 1 := by simpa using hAgree 3 5 (1) (by decide)
  have h37 : A 3 7 = -3 := by simpa using hAgree 3 7 (-3) (by decide)
  have h38 : A 3 8 = -1 := by simpa using hAgree 3 8 (-1) (by decide)
  have h40 : A 4 0 = 0 := by simpa using hAgree 4 0 (0) (by decide)
  have h41 : A 4 1 = 0 := by simpa using hAgree 4 1 (0) (by decide)
  have h42 : A 4 2 = 1 := by simpa using hAgree 4 2 (1) (by decide)
  have h43 : A 4 3 = 1 := by simpa using hAgree 4 3 (1) (by decide)
  have h44 : A 4 4 = 3 := by simpa using hAgree 4 4 (3) (by decide)
  have h46 : A 4 6 = 4 := by simpa using hAgree 4 6 (4) (by decide)
  have h47 : A 4 7 = -1 := by simpa using hAgree 4 7 (-1) (by decide)
  have h50 : A 5 0 = 0 := by simpa using hAgree 5 0 (0) (by decide)
  have h51 : A 5 1 = 0 := by simpa using hAgree 5 1 (0) (by decide)
  have h52 : A 5 2 = 1 := by simpa using hAgree 5 2 (1) (by decide)
  have h53 : A 5 3 = 1 := by simpa using hAgree 5 3 (1) (by decide)
  have h55 : A 5 5 = 3 := by simpa using hAgree 5 5 (3) (by decide)
  have h57 : A 5 7 = -1 := by simpa using hAgree 5 7 (-1) (by decide)
  have h58 : A 5 8 = -3 := by simpa using hAgree 5 8 (-3) (by decide)
  have h60 : A 6 0 = 1 := by simpa using hAgree 6 0 (1) (by decide)
  have h62 : A 6 2 = 4 := by simpa using hAgree 6 2 (4) (by decide)
  have h64 : A 6 4 = 4 := by simpa using hAgree 6 4 (4) (by decide)
  have h66 : A 6 6 = 9 := by simpa using hAgree 6 6 (9) (by decide)
  have h67 : A 6 7 = 1 := by simpa using hAgree 6 7 (1) (by decide)
  have h68 : A 6 8 = 3 := by simpa using hAgree 6 8 (3) (by decide)
  have h71 : A 7 1 = 5 := by simpa using hAgree 7 1 (5) (by decide)
  have h73 : A 7 3 = -3 := by simpa using hAgree 7 3 (-3) (by decide)
  have h74 : A 7 4 = -1 := by simpa using hAgree 7 4 (-1) (by decide)
  have h75 : A 7 5 = -1 := by simpa using hAgree 7 5 (-1) (by decide)
  have h76 : A 7 6 = 1 := by simpa using hAgree 7 6 (1) (by decide)
  have h77 : A 7 7 = 8 := by simpa using hAgree 7 7 (8) (by decide)
  have h78 : A 7 8 = 6 := by simpa using hAgree 7 8 (6) (by decide)
  have h81 : A 8 1 = 5 := by simpa using hAgree 8 1 (5) (by decide)
  have h82 : A 8 2 = -1 := by simpa using hAgree 8 2 (-1) (by decide)
  have h83 : A 8 3 = -1 := by simpa using hAgree 8 3 (-1) (by decide)
  have h85 : A 8 5 = -3 := by simpa using hAgree 8 5 (-3) (by decide)
  have h86 : A 8 6 = 3 := by simpa using hAgree 8 6 (3) (by decide)
  have h87 : A 8 7 = 6 := by simpa using hAgree 8 7 (6) (by decide)
  have h88 : A 8 8 = 8 := by simpa using hAgree 8 8 (8) (by decide)
  have hP : A *ᵥ relP = 0 := hA.dotProduct_mulVec_zero_iff.mp (by
    norm_num [relP, dotProduct, Matrix.mulVec, Fin.sum_univ_succ, h00,h02,h03,h04,h05,h06,h11,h12,h13,h14,h15,h17,h18,h20,h21,h22,h24,h25,h26,h28,h30,h31,h33,h34,h35,h37,h38,h40,h41,h42,h43,h44,h46,h47,h50,h51,h52,h53,h55,h57,h58,h60,h62,h64,h66,h67,h68,h71,h73,h74,h75,h76,h77,h78,h81,h82,h83,h85,h86,h87,h88])
  have hQ : A *ᵥ relQ = 0 := hA.dotProduct_mulVec_zero_iff.mp (by
    norm_num [relQ, dotProduct, Matrix.mulVec, Fin.sum_univ_succ, h00,h02,h03,h04,h05,h06,h11,h12,h13,h14,h15,h17,h18,h20,h21,h22,h24,h25,h26,h28,h30,h31,h33,h34,h35,h37,h38,h40,h41,h42,h43,h44,h46,h47,h50,h51,h52,h53,h55,h57,h58,h60,h62,h64,h66,h67,h68,h71,h73,h74,h75,h76,h77,h78,h81,h82,h83,h85,h86,h87,h88])
  have hR : A *ᵥ relR = 0 := hA.dotProduct_mulVec_zero_iff.mp (by
    norm_num [relR, dotProduct, Matrix.mulVec, Fin.sum_univ_succ, h00,h02,h03,h04,h05,h06,h11,h12,h13,h14,h15,h17,h18,h20,h21,h22,h24,h25,h26,h28,h30,h31,h33,h34,h35,h37,h38,h40,h41,h42,h43,h44,h46,h47,h50,h51,h52,h53,h55,h57,h58,h60,h62,h64,h66,h67,h68,h71,h73,h74,h75,h76,h77,h78,h81,h82,h83,h85,h86,h87,h88])
  have hs (i j : Fin 9) : A i j = A j i := by
    have he := congrFun (congrFun hA.isHermitian.eq j) i
    simpa [Matrix.conjTranspose_apply] using he
  have hQ0 := congrFun hQ (0 : Fin 9)
  have hR0 := congrFun hR (0 : Fin 9)
  have hP1 := congrFun hP (1 : Fin 9)
  have hQ2 := congrFun hQ (2 : Fin 9)
  have hP3 := congrFun hP (3 : Fin 9)
  have hR4 := congrFun hR (4 : Fin 9)
  have hP5 := congrFun hP (5 : Fin 9)
  have hQ6 := congrFun hQ (6 : Fin 9)
  have hR6 := congrFun hR (6 : Fin 9)
  norm_num [Matrix.mulVec,dotProduct,relP,relQ,relR,Fin.sum_univ_succ,h00,h02,h03,h04,h05,h06,h11,h12,h13,h14,h15,h17,h18,h20,h21,h22,h24,h25,h26,h28,h30,h31,h33,h34,h35,h37,h38,h40,h41,h42,h43,h44,h46,h47,h50,h51,h52,h53,h55,h57,h58,h60,h62,h64,h66,h67,h68,h71,h73,h74,h75,h76,h77,h78,h81,h82,h83,h85,h86,h87,h88] at hQ0 hR0 hP1 hQ2 hP3 hR4 hP5 hQ6 hR6
  have h07 : A 0 7 = A 0 1 := by linarith only [hQ0]
  have h08 : A 0 8 = A 0 1 := by linarith only [hR0]
  have h16 : A 1 6 = A 0 1 := by linarith only [hP1,hs 1 0]
  have h36' : A 3 6 = A 2 3+1 := by linarith only [hP3,hs 3 2]
  have h56' : A 5 6 = A 4 5+1 := by linarith only [hP5,hs 5 4]
  have h23 : A 2 3 = A 0 1-2 := by linarith only [hQ6,h16,h36',hs 6 1,hs 6 3]
  have h45 : A 4 5 = A 0 1-4 := by linarith only [hR6,h16,h56',hs 6 1,hs 6 5]
  have h27 : A 2 7 = 2-A 0 1 := by linarith only [hQ2,h23]
  have h36 : A 3 6 = A 0 1-1 := by linarith only [h36',h23]
  have h48 : A 4 8 = 4-A 0 1 := by linarith only [hR4,h45]
  have h56 : A 5 6 = A 0 1-3 := by linarith only [h56',h45]
  have h10 := hs 1 0
  have h70 := (hs 7 0).trans h07
  have h80 := (hs 8 0).trans h08
  have h61 := (hs 6 1).trans h16
  have h32 := (hs 3 2).trans h23
  have h72 := (hs 7 2).trans h27
  have h63 := (hs 6 3).trans h36
  have h54 := (hs 5 4).trans h45
  have h84 := (hs 8 4).trans h48
  have h65 := (hs 6 5).trans h56
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [full,h00,h02,h03,h04,h05,h06,h11,h12,h13,h14,h15,h17,h18,h20,h21,h22,h24,h25,h26,h28,h30,h31,h33,h34,h35,h37,h38,h40,h41,h42,h43,h44,h46,h47,h50,h51,h52,h53,h55,h57,h58,h60,h62,h64,h66,h67,h68,h71,h73,h74,h75,h76,h77,h78,h81,h82,h83,h85,h86,h87,h88,h07,h08,h16,h23,h27,h36,h45,h48,h56,h10,h70,h80,h61,h32,h72,h63,h54,h84,h65]


theorem full_parameter (x : ℝ) (h : (full x).PosSemidef) : x = Real.sqrt 5 := by
  have h1 := h.dotProduct_mulVec_nonneg ![-x,1,0,0,0,0,0,0,0]
  have h2 := h.dotProduct_mulVec_nonneg ![0,0,0,0,1,1,0,0,0]
  have h3 := h.dotProduct_mulVec_nonneg ![0,0,2,2,-(x+1),-(x+1),0,0,0]
  norm_num [full, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h1 h2 h3
  have hu : x^2 ≤ 5 := by nlinarith only [h1]
  have hx : 1 ≤ x := by linarith only [h2]
  have hp : 0 < 2*(x+1) := by linarith
  have hn : 0 ≤ (2*(x+1))*(x^2-5) := by nlinarith only [h3]
  have hl : 5 ≤ x^2 := by
    have hh := nonneg_of_mul_nonneg_right hn hp
    linarith
  have hsq : x^2 = 5 := le_antisymm hu hl
  have h5 : 0 ≤ (5:ℝ) := by norm_num
  calc
    x = Real.sqrt (x^2) := (Real.sqrt_sq (by linarith)).symm
    _ = Real.sqrt 5 := by rw [hsq]

/-- Literal full completion obeys every specified entry. -/
theorem full_agrees (x : ℝ) : Agrees (full x) := by
  intro i j q hq
  fin_cases i <;> fin_cases j
  all_goals norm_num [specified] at hq
  all_goals subst q
  all_goals norm_num [full]


/-- Actual real 9 by 4 factor, with the three prescribed auxiliary vectors. -/
def factor (t u v w k : ℝ) : Matrix (Fin 9) (Fin 4) ℝ :=
  !![1,0,0,0;
     t,0,0,0;
     0,u,v,0;
     0,u,-v,0;
     0,k,0,w;
     0,k,0,-w;
     1,u+k,v,w;
     t,-u,v,0;
     t,-k,0,w]


private theorem full_gram_row0 (t u v w k : ℝ)
    (_ht : t^2=5) (_hu : u^2=(t+1)/2) (_hv : v^2=(5-t)/2) (_hw : w^2=(7-t)/2) (_hk : k^2=(t-1)/2) (_huk : u*k=1) (j : Fin 9) :
    full t 0 j = (factor t u v w k * (factor t u v w k)ᵀ) 0 j := by
  fin_cases j <;>
    norm_num [full,factor,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_four]

private theorem full_gram_row1 (t u v w k : ℝ)
    (ht : t^2=5) (_hu : u^2=(t+1)/2) (_hv : v^2=(5-t)/2) (_hw : w^2=(7-t)/2) (_hk : k^2=(t-1)/2) (_huk : u*k=1) (j : Fin 9) :
    full t 1 j = (factor t u v w k * (factor t u v w k)ᵀ) 1 j := by
  fin_cases j <;>
    norm_num [full,factor,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_four] <;>
    nlinarith only [ht]

private theorem full_gram_row2 (t u v w k : ℝ)
    (_ht : t^2=5) (hu : u^2=(t+1)/2) (hv : v^2=(5-t)/2) (_hw : w^2=(7-t)/2) (_hk : k^2=(t-1)/2) (huk : u*k=1) (j : Fin 9) :
    full t 2 j = (factor t u v w k * (factor t u v w k)ᵀ) 2 j := by
  fin_cases j <;>
    norm_num [full,factor,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_four] <;>
    nlinarith only [hu,hv,huk]

private theorem full_gram_row3 (t u v w k : ℝ)
    (_ht : t^2=5) (hu : u^2=(t+1)/2) (hv : v^2=(5-t)/2) (_hw : w^2=(7-t)/2) (_hk : k^2=(t-1)/2) (huk : u*k=1) (j : Fin 9) :
    full t 3 j = (factor t u v w k * (factor t u v w k)ᵀ) 3 j := by
  fin_cases j <;>
    norm_num [full,factor,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_four] <;>
    nlinarith only [hu,hv,huk]

private theorem full_gram_row4 (t u v w k : ℝ)
    (_ht : t^2=5) (_hu : u^2=(t+1)/2) (_hv : v^2=(5-t)/2) (hw : w^2=(7-t)/2) (hk : k^2=(t-1)/2) (huk : u*k=1) (j : Fin 9) :
    full t 4 j = (factor t u v w k * (factor t u v w k)ᵀ) 4 j := by
  fin_cases j <;>
    norm_num [full,factor,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_four] <;>
    nlinarith only [hw,hk,huk]

private theorem full_gram_row5 (t u v w k : ℝ)
    (_ht : t^2=5) (_hu : u^2=(t+1)/2) (_hv : v^2=(5-t)/2) (hw : w^2=(7-t)/2) (hk : k^2=(t-1)/2) (huk : u*k=1) (j : Fin 9) :
    full t 5 j = (factor t u v w k * (factor t u v w k)ᵀ) 5 j := by
  fin_cases j <;>
    norm_num [full,factor,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_four] <;>
    nlinarith only [hw,hk,huk]

private theorem full_gram_row6 (t u v w k : ℝ)
    (_ht : t^2=5) (hu : u^2=(t+1)/2) (hv : v^2=(5-t)/2) (hw : w^2=(7-t)/2) (hk : k^2=(t-1)/2) (huk : u*k=1) (j : Fin 9) :
    full t 6 j = (factor t u v w k * (factor t u v w k)ᵀ) 6 j := by
  fin_cases j <;>
    norm_num [full,factor,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_four] <;>
    nlinarith only [hu,hv,hw,hk,huk]

private theorem full_gram_row7 (t u v w k : ℝ)
    (ht : t^2=5) (hu : u^2=(t+1)/2) (hv : v^2=(5-t)/2) (_hw : w^2=(7-t)/2) (_hk : k^2=(t-1)/2) (huk : u*k=1) (j : Fin 9) :
    full t 7 j = (factor t u v w k * (factor t u v w k)ᵀ) 7 j := by
  fin_cases j <;>
    norm_num [full,factor,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_four] <;>
    nlinarith only [ht,hu,hv,huk]

private theorem full_gram_row8 (t u v w k : ℝ)
    (ht : t^2=5) (_hu : u^2=(t+1)/2) (_hv : v^2=(5-t)/2) (hw : w^2=(7-t)/2) (hk : k^2=(t-1)/2) (huk : u*k=1) (j : Fin 9) :
    full t 8 j = (factor t u v w k * (factor t u v w k)ᵀ) 8 j := by
  fin_cases j <;>
    norm_num [full,factor,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_four] <;>
    nlinarith only [ht,hw,hk,huk]

theorem full_gram (t u v w k : ℝ) (ht : t^2=5)
    (hu : u^2=(t+1)/2) (hv : v^2=(5-t)/2) (hw : w^2=(7-t)/2)
    (hk : k^2=(t-1)/2) (huk : u*k=1) :
    full t = factor t u v w k * (factor t u v w k)ᵀ := by
  ext i j
  fin_cases i
  · exact full_gram_row0 t u v w k ht hu hv hw hk huk j
  · exact full_gram_row1 t u v w k ht hu hv hw hk huk j
  · exact full_gram_row2 t u v w k ht hu hv hw hk huk j
  · exact full_gram_row3 t u v w k ht hu hv hw hk huk j
  · exact full_gram_row4 t u v w k ht hu hv hw hk huk j
  · exact full_gram_row5 t u v w k ht hu hv hw hk huk j
  · exact full_gram_row6 t u v w k ht hu hv hw hk huk j
  · exact full_gram_row7 t u v w k ht hu hv hw hk huk j
  · exact full_gram_row8 t u v w k ht hu hv hw hk huk j

theorem full_sqrt_psd : (full (Real.sqrt 5)).PosSemidef := by
  let t := Real.sqrt 5
  have ht : t^2=5 := Real.sq_sqrt (by norm_num)
  have ht0 : 0≤t := Real.sqrt_nonneg _
  have ht5 : t<5 := by
    by_contra! h
    nlinarith only [ht,ht0,h]
  let u := Real.sqrt ((t+1)/2)
  let v := Real.sqrt ((5-t)/2)
  let w := Real.sqrt ((7-t)/2)
  let k := u⁻¹
  have hu : u^2=(t+1)/2 := Real.sq_sqrt (by linarith)
  have hv : v^2=(5-t)/2 := Real.sq_sqrt (by linarith)
  have hw : w^2=(7-t)/2 := Real.sq_sqrt (by linarith)
  have hupos : 0<u := Real.sqrt_pos.2 (by linarith)
  have huk : u*k=1 := mul_inv_cancel₀ (ne_of_gt hupos)
  have hk : k^2=(t-1)/2 := by
    calc
      _ = (u^2)⁻¹ := by simp only [k,inv_pow]
      _ = ((t+1)/2)⁻¹ := by rw [hu]
      _ = _ := by
        field_simp [show t+1≠0 by linarith]
        nlinarith only [ht]
  change (full t).PosSemidef
  rw [full_gram t u v w k ht hu hv hw hk huk]
  have he : (factor t u v w k)ᴴ = (factor t u v w k)ᵀ := by
    ext i j
    simp [Matrix.conjTranspose_apply,Matrix.transpose_apply]
  rw [← he]
  exact Matrix.posSemidef_self_mul_conjTranspose (factor t u v w k)


/-- The literal partial matrix has exactly one real PSD completion. -/
theorem unique_psd_completion (A : Matrix (Fin 9) (Fin 9) ℝ)
    (hA : A.PosSemidef) (hAgree : Agrees A) : A = full (Real.sqrt 5) := by
  have he := completion_line A hA hAgree
  have hx := full_parameter (A 0 1) (he ▸ hA)
  rwa [hx] at he

theorem exists_psd_completion :
    ∃ A : Matrix (Fin 9) (Fin 9) ℝ, A.PosSemidef ∧ Agrees A :=
  ⟨_,full_sqrt_psd,full_agrees _⟩

def realMatrix (Q : Matrix (Fin 9) (Fin 9) ℚ) : Matrix (Fin 9) (Fin 9) ℝ :=
  fun i j => (Q i j : ℝ)
theorem no_rational_completion :
    ¬ ∃ Q : Matrix (Fin 9) (Fin 9) ℚ, (realMatrix Q).PosSemidef ∧ Agrees (realMatrix Q) := by
  rintro ⟨Q,hQ,hAgree⟩
  have he := congrFun (congrFun (unique_psd_completion (realMatrix Q) hQ hAgree) 0) 1
  have h' : (↑(Q 0 1):ℝ)=Real.sqrt 5 := by simpa [realMatrix,full] using he
  have hi : Irrational (Real.sqrt 5) := by
    simpa using (show Nat.Prime 5 by decide).irrational_sqrt
  exact hi ⟨Q 0 1,h'⟩

end D5.S3.QuadraticForms.LaurentRationalPsdCounterexample
