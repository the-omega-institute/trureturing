/- GID: D5/S3/LinearAlgebra/RationalCPOrderElevenReal
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/RationalCPOrderElevenReal
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Exact nonnegative real weighted and ordinary Gram factors for the order-eleven obstruction. -/
import D5.S3.LinearAlgebra.RationalCPOrderEleven

noncomputable section
open scoped Matrix BigOperators
set_option autoImplicit false
namespace D5.S3.LinearAlgebra.RationalCPOrderElevenReal
open D5.S3.LinearAlgebra.RationalCPOrderEleven

abbrev Pair := ℚ × ℚ
def pairMul (a b : Pair) : Pair :=
  (a.1*b.1 + 3/16*a.2*b.2, a.1*b.2 + a.2*b.1)
def t : ℝ := Real.sqrt 3/4

theorem t_square : t^2 = 3/16 := by
  unfold t
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  nlinarith
theorem t_lower : (2:ℝ)/5 < t := by
  have h := Real.sqrt_nonneg (3:ℝ)
  have hs := t_square
  unfold t at *
  nlinarith
theorem t_upper : t < 1/2 := by
  have h := Real.sqrt_nonneg (3:ℝ)
  have hs := t_square
  unfold t at *
  nlinarith

def eval (a : Pair) : ℝ := (a.1 : ℝ)+(a.2 : ℝ)*t

theorem eval_add (a b : Pair) : eval (a+b) = eval a+eval b := by
  simp [eval, Rat.cast_add]
  ring
theorem eval_mul (a b : Pair) : eval (pairMul a b) = eval a*eval b := by
  simp only [eval,pairMul,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat]
  have h := t_square
  calc
    (a.1:ℝ)*b.1 + 3/16*a.2*b.2 + ((a.1:ℝ)*b.2 + (a.2:ℝ)*b.1)*t =
        (a.1:ℝ)*b.1 + t^2*a.2*b.2 + ((a.1:ℝ)*b.2 + (a.2:ℝ)*b.1)*t := by rw [h]
    _ = ((a.1:ℝ)+(a.2:ℝ)*t)*((b.1:ℝ)+(b.2:ℝ)*t) := by ring

theorem eval_sum {ι : Type*} (s : Finset ι) (f : ι → Pair) :
    eval (∑ i ∈ s, f i) = ∑ i ∈ s, eval (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [eval]
  | @insert a s ha ih => rw [Finset.sum_insert ha,eval_add,Finset.sum_insert ha,ih]

/-- Weights are already scaled by 624, so the Gram equals the integer target. -/
def weights : Fin 13 → Pair := ![(52,52),(52,-52),(52,52),(52,-52),(52,52),(52,-52),(52,-52),(52,52),(52,-52),(52,52),(52,-52),(52,52),(-48,152)]
/-- One row per nonnegative atom, in the exact eleven target coordinates. -/
def atoms : Matrix (Fin 13) (Fin 11) Pair :=
  !![(1,0),(0,0),(1,0),(1,0),(0,0),(0,0),(0,0),(0,0),(142/13,-12/13),(134/13,-4/13),(0,0);
    (1,0),(0,0),(0,0),(1,0),(1,0),(0,0),(0,0),(0,0),(10,0),(10,0),(0,0);
    (1,0),(0,0),(0,0),(0,0),(1,0),(1,0),(0,0),(0,0),(110/13,20/13),(158/13,-28/13),(0,0);
    (1,0),(0,0),(0,0),(0,0),(0,0),(1,0),(1,0),(0,0),(10,0),(10,0),(0,0);
    (1,0),(0,0),(0,0),(0,0),(0,0),(0,0),(1,0),(1,0),(138/13,-8/13),(98/13,32/13),(0,0);
    (1,0),(0,0),(1,0),(0,0),(0,0),(0,0),(0,0),(1,0),(10,0),(10,0),(0,0);
    (0,0),(1,0),(1,0),(1,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(142/13,12/13);
    (0,0),(1,0),(0,0),(1,0),(1,0),(0,0),(0,0),(0,0),(0,0),(0,0),(142/13,-12/13);
    (0,0),(1,0),(0,0),(0,0),(1,0),(1,0),(0,0),(0,0),(0,0),(0,0),(118/13,-12/13);
    (0,0),(1,0),(0,0),(0,0),(0,0),(1,0),(1,0),(0,0),(0,0),(0,0),(118/13,12/13);
    (0,0),(1,0),(0,0),(0,0),(0,0),(0,0),(1,0),(1,0),(0,0),(0,0),(10,0);
    (0,0),(1,0),(1,0),(0,0),(0,0),(0,0),(0,0),(1,0),(0,0),(0,0),(10,0);
    (0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(1,0),(0,4),(0,0)]

def pairGram (i j : Fin 11) : Pair :=
  ∑ k : Fin 13, pairMul (weights k) (pairMul (atoms k i) (atoms k j))

/-- All 121 Gram coefficients equal the literal rational target, with zero irrational coefficient. -/
theorem pairGram_eq (i j : Fin 11) : pairGram i j = (witness i j,0) := by
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem weights_nonneg (k : Fin 13) : 0 ≤ eval (weights k) := by
  have hlo := t_lower
  have hhi := t_upper
  fin_cases k <;> norm_num [weights,eval] <;> linarith

theorem atoms_nonneg (k : Fin 13) (i : Fin 11) : 0 ≤ eval (atoms k i) := by
  have hlo := t_lower
  have hhi := t_upper
  fin_cases k <;> fin_cases i <;> norm_num [atoms,eval] <;> linarith

theorem weighted_gram (i j : Fin 11) :
    (witness i j : ℝ) = ∑ k : Fin 13, eval (weights k)*eval (atoms k i)*eval (atoms k j) := by
  calc
    (witness i j : ℝ) = eval (pairGram i j) := by rw [pairGram_eq]; simp [eval]
    _ = ∑ k : Fin 13, eval (pairMul (weights k) (pairMul (atoms k i) (atoms k j))) := by
      unfold pairGram
      rw [eval_sum]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      simp only [eval_mul]
      ring

/-- Nonnegative real matrix factor, obtained by absorbing square roots of the weights. -/
def realFactor : Matrix (Fin 11) (Fin 13) ℝ :=
  fun i k => Real.sqrt (eval (weights k)) * eval (atoms k i)

theorem realFactor_nonneg (i : Fin 11) (k : Fin 13) : 0 ≤ realFactor i k :=
  mul_nonneg (Real.sqrt_nonneg _) (atoms_nonneg k i)

/-- The ordinary nonnegative real Gram is the very matrix with no rational factor. -/
theorem realFactor_gram : realFactor * realFactorᵀ = witness.map (Rat.cast : ℚ → ℝ) := by
  ext i j
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.map_apply,realFactor]
  rw [weighted_gram]
  apply Finset.sum_congr rfl
  intro k _
  have h := Real.sq_sqrt (weights_nonneg k)
  calc
    Real.sqrt (eval (weights k))*eval (atoms k i) *
      (Real.sqrt (eval (weights k))*eval (atoms k j)) =
      (Real.sqrt (eval (weights k)))^2 * eval (atoms k i) * eval (atoms k j) := by ring
    _ = _ := by rw [h]

/-- Both halves of the explicit rational complete-positivity counterexample. -/
theorem counterexample :
    (∃ F : Matrix (Fin 11) (Fin 13) ℝ,
      (∀ i k, 0 ≤ F i k) ∧ F * Fᵀ = witness.map (Rat.cast : ℚ → ℝ)) ∧
    (∀ n : ℕ, ∀ F : Matrix (Fin 11) (Fin n) ℚ,
      (∀ i k, 0 ≤ F i k) → F * Fᵀ ≠ witness) :=
  ⟨⟨realFactor,realFactor_nonneg,realFactor_gram⟩,
    fun _ F h => no_nonnegative_rational_matrix_factor F h⟩

end D5.S3.LinearAlgebra.RationalCPOrderElevenReal
