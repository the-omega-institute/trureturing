/- GID: D5/S3/Quantum/Measurement/Dephasing/PellPureMemoryGate
   generality: G
   mirror-B: D5/B/S3/Quantum/Measurement/Dephasing/PellPureMemoryGate
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact height, sharp pure-memory return, and read schedules for a rational Pell joint gate. -/

import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-! A pure memory can implement the half-fidelity data turn at finite height.
The Pell family attains the exact miss bound, and the observed return depends on the parity
of the gaps between intermediate memory measurements. -/

open Matrix
open scoped BigOperators Kronecker

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Measurement.Dephasing.PellPureMemoryGate

section

private theorem no_single_slot (u H : ℤ) (positive : 0 < H) :
    2 * u^2 ≠ H^2 := by
  intro h
  have sq : 2 * (u : ℝ)^2 = (H : ℝ)^2 := by exact_mod_cast h
  have hH : 0 < (H : ℝ) := by exact_mod_cast positive
  have un : (u : ℝ) ≠ 0 := by
    intro z
    rw [z] at sq
    nlinarith
  have abs_pos : 0 < (|u| : ℝ) := abs_pos.mpr un
  have aeq : (|u| : ℝ)^2 = (u : ℝ)^2 := sq_abs _
  have ratio_nonneg : 0 ≤ (H : ℝ) / (|u| : ℝ) :=
    div_nonneg hH.le abs_pos.le
  have ratio_sq : ((H : ℝ) / (|u| : ℝ))^2 = 2 := by
    rw [div_pow, div_eq_iff (pow_ne_zero _ abs_pos.ne'), aeq]
    exact sq.symm
  have rational : Real.sqrt 2 = (H : ℝ) / (|u| : ℝ) := by
    rw [← ratio_sq, Real.sqrt_sq ratio_nonneg]
  apply irrational_sqrt_two.ne_rational H |u|
  simpa only [Int.cast_abs] using rational

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Clearing a column with exact data ray (1,1) forces at least one integer
square outside the original memory slot. -/
private theorem off_slot_integer_mass (H : ℤ) (positive : 0 < H) (initial : I)
    (coordinate : I → ℤ) (normalized : 2 * (∑ i, (coordinate i)^2) = H^2) :
    1 ≤ ∑ i ∈ Finset.univ.erase initial, (coordinate i)^2 := by
  have decomposition :
      (∑ i ∈ Finset.univ.erase initial, (coordinate i)^2) + (coordinate initial)^2 =
        ∑ i, (coordinate i)^2 :=
    Finset.sum_erase_add _ _ (Finset.mem_univ initial)
  have nonneg : 0 ≤ ∑ i ∈ Finset.univ.erase initial, (coordinate i)^2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  by_contra! low
  have erased : (∑ i ∈ Finset.univ.erase initial, (coordinate i)^2) = 0 := by omega
  rw [erased, zero_add] at decomposition
  rw [← decomposition] at normalized
  exact no_single_slot _ _ positive normalized

/-- The measured miss probability for the normalized column is bounded below by 2/H². -/
private theorem miss_lower_bound (H : ℤ) (positive : 0 < H) (initial : I)
    (coordinate : I → ℤ) (normalized : 2 * (∑ i, (coordinate i)^2) = H^2) :
    2 / (H : ℚ)^2 ≤
      ∑ i ∈ Finset.univ.erase initial, 2 * ((coordinate i : ℚ) / H)^2 := by
  have hH : 0 < (H : ℚ) := by exact_mod_cast positive
  have mass : (1 : ℚ) ≤ (∑ i ∈ Finset.univ.erase initial, (coordinate i : ℚ)^2) := by
    exact_mod_cast (off_slot_integer_mass H positive initial coordinate normalized)
  simp_rw [div_pow, ← mul_div_assoc]
  rw [← Finset.sum_div, ← Finset.mul_sum]
  exact div_le_div_of_nonneg_right (by linarith only [mass]) (sq_nonneg (H : ℚ))

end

section

abbrev Bit := Fin 2

private def memory (a : ℚ) : Matrix Bit Bit ℚ := !![a, 1; 1, -a]
private def data : Matrix Bit Bit ℚ := !![1, -1; 1, 1]
def turn : Matrix Bit Bit ℚ := !![0, -1; 1, 0]

def gate (a d : ℤ) : Matrix (Bit × Bit) (Bit × Bit) ℚ :=
  (2 * (d : ℚ))⁻¹ • (memory a ⊗ₖ data)

private theorem memory_symmetric (a : ℚ) : (memory a).transpose = memory a := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem memory_squared (a : ℚ) :
    memory a * memory a = (a^2+1) • (1 : Matrix Bit Bit ℚ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [memory, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;> ring

private theorem data_gram : data.transpose * data = (2 : ℚ) • (1 : Matrix Bit Bit ℚ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [data, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

private theorem data_squared : data * data = (2 : ℚ) • turn := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [data, turn, Matrix.mul_apply, Fin.sum_univ_two]

private theorem normalized_scale (a d : ℤ) (positive : 0 < d) (pell : a^2+1 = 2*d^2) :
    (2 * (d : ℚ))⁻¹ * (2 * (d : ℚ))⁻¹ * ((a : ℚ)^2+1) * 2 = 1 := by
  have d_ne : (d : ℚ) ≠ 0 := by exact_mod_cast positive.ne'
  have law : (a : ℚ)^2+1 = 2*(d : ℚ)^2 := by exact_mod_cast pell
  rw [law]
  field_simp

private theorem pell_step (a d : ℤ) (pell : a^2+1=2*d^2) :
    (3*a+4*d)^2+1=2*(2*a+3*d)^2 := by nlinarith

/-- The rational joint gate is orthogonal and its square turns the data
by a quarter turn while fixing the memory register. -/
theorem gate_norm_and_square (a d : ℤ) (positive : 0 < d) (pell : a^2+1 = 2*d^2) :
    (gate a d).transpose * gate a d = 1 ∧
    gate a d * gate a d = (1 : Matrix Bit Bit ℚ) ⊗ₖ turn := by
  have rescale : ∀ X : Matrix (Bit × Bit) (Bit × Bit) ℚ,
      (2 * (d : ℚ))⁻¹ • ((2 * (d : ℚ))⁻¹ •
        (((a : ℚ)^2 + 1) • ((2 : ℚ) • X))) = X := by
    intro X
    simp only [smul_smul, ← mul_assoc, normalized_scale a d positive pell, one_smul]
  constructor
  · unfold gate
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.kroneckerMap_transpose,
      ← Matrix.mul_kronecker_mul, memory_symmetric, memory_squared, data_gram,
      Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one]
    exact rescale 1
  · unfold gate
    rw [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_kronecker_mul, memory_squared, data_squared,
      Matrix.smul_kronecker, Matrix.kronecker_smul]
    exact rescale _

def clears (k : ℕ) (M : Matrix (Bit × Bit) (Bit × Bit) ℚ) : Prop :=
  ∀ i j, ∃ z : ℤ, (k : ℚ) * M i j = (z : ℚ)

private def memoryZ (a : ℤ) : Matrix Bit Bit ℤ := !![a,1;1,-a]
private def dataZ : Matrix Bit Bit ℤ := !![1,-1;1,1]

private theorem numerator_int (a : ℤ) (i j : Bit × Bit) :
    (memory a ⊗ₖ data) i j = (((memoryZ a ⊗ₖ dataZ) i j : ℤ) : ℚ) := by
  rcases i with ⟨i,k⟩
  rcases j with ⟨j,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [memory, data, memoryZ, dataZ, Matrix.kronecker_apply]

/-- The entry between different memory slots has numerator one.
The exact least common denominator is 2d. -/
private theorem gate_height (a d : ℤ) (positive : 0 < d) :
    IsLeast {k : ℕ | 0 < k ∧ clears k (gate a d)} (2*d.toNat) := by
  have hn : (d.toNat : ℤ) = d := Int.toNat_of_nonneg positive.le
  have dq : ((d.toNat : ℕ) : ℚ) = (d : ℚ) := by exact_mod_cast hn
  have qpos : (0 : ℚ) < (d : ℚ) := by exact_mod_cast positive
  have scale_ne : (2 * (d : ℚ)) ≠ 0 := by positivity
  constructor
  · refine ⟨by omega, ?_⟩
    intro i j
    refine ⟨(memoryZ a ⊗ₖ dataZ) i j, ?_⟩
    simp only [Nat.cast_mul, Nat.cast_ofNat, dq, gate, Matrix.smul_apply, smul_eq_mul,
      mul_inv_cancel_left₀ scale_ne, numerator_int]
  · intro k hk
    rcases hk with ⟨kpos, clear⟩
    obtain ⟨z,entry⟩ := clear (1,0) (0,0)
    have one_entry : gate a d (1,0) (0,0) = (2 * (d : ℚ))⁻¹ := by
      norm_num [gate, memory, data, Matrix.kronecker_apply, Matrix.smul_apply]
    rw [one_entry, ← div_eq_mul_inv, div_eq_iff scale_ne] at entry
    have iz : (k : ℤ) = z * (2*d) := by exact_mod_cast entry
    have zpos : 0 < z := by
      by_contra! low
      have hnon := mul_nonpos_of_nonpos_of_nonneg low (show 0 ≤ 2*d by omega)
      omega
    have bound : 2*d ≤ (k : ℤ) := by
      rw [iz]
      nlinarith
    omega

end

section

/-- The transition rows record the new memory slot conditional on the old one. -/
private def slotTransition (ε : ℚ) (gap : ℕ) : Matrix (Fin 2) (Fin 2) ℚ :=
  if gap % 2 = 0 then 1 else !![1-ε, ε; ε, 1-ε]

/-- The initial memory is in slot zero. -/
private def initialSlots : Fin 2 → ℚ := ![1,0]

/-- Average the intermediate outcomes using the transition matrix for each gap. -/
private def readSlots (ε : ℚ) : List ℕ → (Fin 2 → ℚ) → (Fin 2 → ℚ)
  | [], distribution => distribution
  | gap :: rest, distribution => readSlots ε rest (Matrix.vecMul distribution (slotTransition ε gap))

def oddGapCount : List ℕ → ℕ
  | [] => 0
  | gap :: rest => if gap % 2 = 0 then oddGapCount rest else oddGapCount rest + 1

private theorem odd_transition (ε : ℚ) (gap : ℕ) (odd : gap % 2 ≠ 0) (p : ℚ) :
    Matrix.vecMul ![1-p,p] (slotTransition ε gap) =
      ![1-(ε+(1-2*ε)*p), ε+(1-2*ε)*p] := by
  ext i
  fin_cases i <;>
    simp [slotTransition, odd, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> ring

private theorem arbitrary_distribution (ε p : ℚ) (gaps : List ℕ) :
    readSlots ε gaps ![1-p,p] 1 =
      (1-(1-2*p)*(1-2*ε)^oddGapCount gaps)/2 := by
  induction gaps generalizing p with
  | nil =>
    simp [readSlots, oddGapCount]
  | cons gap rest ih =>
    by_cases even : gap % 2 = 0
    · simpa [readSlots, oddGapCount, slotTransition, even] using ih p
    · rw [readSlots, odd_transition ε gap even p, ih]
      simp only [oddGapCount, ite_eq_right even, pow_succ]
      ring

/-- Exactly the odd gaps affect the final miss probability. -/
private theorem read_schedule (ε : ℚ) (gaps : List ℕ) :
    readSlots ε gaps initialSlots 1 = (1-(1-2*ε)^oddGapCount gaps)/2 := by
  simpa [initialSlots] using arbitrary_distribution ε 0 gaps

end

section

private theorem turn_gram : turn.transpose * turn = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [turn, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

private theorem dot_norm (B : Matrix Bit Bit ℚ) (v : Bit → ℚ) (scale : ℚ)
    (gram : B.transpose * B = scale • 1) :
    ∑ i, ((B *ᵥ v) i)^2 = scale * ∑ i, (v i)^2 := by
  simp only [pow_two]
  change (B *ᵥ v) ⬝ᵥ (B *ᵥ v) = scale * (v ⬝ᵥ v)
  rw [← Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, gram,
    Matrix.smul_mulVec, Matrix.one_mulVec]
  simp [dotProduct, ← Finset.mul_sum, mul_left_comm]

private theorem turn_pow_gram (n : ℕ) : ((turn ^ n).transpose) * turn ^ n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Matrix.transpose_mul, mul_assoc, ← mul_assoc (turn ^ n).transpose,
      ih, one_mul, turn_gram]

private theorem odd_data_gram (n : ℕ) :
    (data * turn^n).transpose * (data * turn^n) =
      (2 : ℚ) • (1 : Matrix Bit Bit ℚ) := by
  rw [Matrix.transpose_mul, mul_assoc, ← mul_assoc data.transpose, data_gram,
    Matrix.smul_mul, Matrix.mul_smul, one_mul, turn_pow_gram]

private theorem even_factor (a d : ℤ) (positive : 0 < d) (pell : a^2+1=2*d^2) (n : ℕ) :
    gate a d ^ (2*n) = (1 : Matrix Bit Bit ℚ) ⊗ₖ (turn^n) := by
  rw [pow_mul, pow_two, (gate_norm_and_square a d positive pell).2]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, ← Matrix.mul_kronecker_mul, one_mul, ← pow_succ]

private theorem odd_factor (a d : ℤ) (positive : 0 < d) (pell : a^2+1=2*d^2) (n : ℕ) :
    gate a d ^ (2*n+1) =
      (((2*(d : ℚ))⁻¹) • memory a) ⊗ₖ (data * turn^n) := by
  rw [Nat.add_comm, pow_add, pow_one, even_factor a d positive pell n]
  unfold gate
  rw [Matrix.smul_mul,
    ← Matrix.mul_kronecker_mul (memory a) (1 : Matrix Bit Bit ℚ) data (turn^n),
    mul_one, Matrix.smul_kronecker]

/-- The probability of the next memory outcome for the actual joint unitary,
summing over the data result and conditioning on the old memory slot. -/
private def slotRead (M : Matrix (Bit × Bit) (Bit × Bit) ℚ) (i : Bit)
    (v : Bit → ℚ) (j : Bit) : ℚ :=
  ∑ k : Bit, (∑ l : Bit, M (j,k) (i,l) * v l)^2

private theorem read_tensor (A B : Matrix Bit Bit ℚ) (i j : Bit) (v : Bit → ℚ) :
    slotRead (A ⊗ₖ B) i v j = (A j i)^2 * ∑ k, ((B *ᵥ v) k)^2 := by
  unfold slotRead
  simp only [Matrix.kronecker_apply, mul_assoc, ← Finset.mul_sum, mul_pow,
    Matrix.mulVec, dotProduct]

/-- One actual observation interval either preserves the memory slot or
flips it with probability 2/(2d)², according to the parity of its length. -/
private theorem gate_gap_transition (a d : ℤ) (positive : 0 < d) (pell : a^2+1=2*d^2)
    (gap : ℕ) (v : Bit → ℚ) (i j : Bit) :
    slotRead (gate a d ^ gap) i v j =
      slotTransition (2/(2*(d : ℚ))^2) gap i j * ∑ k, (v k)^2 := by
  have d_ne : (d : ℚ) ≠ 0 := by exact_mod_cast positive.ne'
  have law : (a : ℚ)^2+1 = 2*(d : ℚ)^2 := by exact_mod_cast pell
  let n := gap/2
  by_cases even : gap % 2=0
  · have form : gap=2*n := by dsimp [n]; omega
    have trans : slotTransition (2/(2*(d : ℚ))^2) gap i j = (1 : Matrix Bit Bit ℚ) i j := by
      simp [slotTransition, even]
    calc
      slotRead (gate a d ^ gap) i v j =
          ((1 : Matrix Bit Bit ℚ) j i)^2 * ∑ k, ((turn^n *ᵥ v) k)^2 := by
        simp only [form, even_factor a d positive pell n, read_tensor]
      _ = _ := by
        rw [dot_norm _ v 1 (by rw [turn_pow_gram n, one_smul]), one_mul, trans]
        have symmetric : ((1 : Matrix Bit Bit ℚ) j i)^2 = (1 : Matrix Bit Bit ℚ) i j := by
          fin_cases i <;> fin_cases j <;> decide
        rw [symmetric]
  · have form : gap=2*n+1 := by dsimp [n]; omega
    have trans : slotTransition (2/(2*(d : ℚ))^2) gap i j =
        !![1-2/(2*(d : ℚ))^2, 2/(2*(d : ℚ))^2;
           2/(2*(d : ℚ))^2, 1-2/(2*(d : ℚ))^2] i j := by
      simp [slotTransition, even]
    rw [form, odd_factor a d positive pell n, read_tensor, dot_norm _ v 2 (odd_data_gram n)]
    rw [← form, trans, ← mul_assoc]
    congr 1
    fin_cases i <;> fin_cases j <;>
      simp [memory, Matrix.smul_apply, smul_eq_mul] <;>
      field_simp <;> nlinarith

end

section

abbrev DataVector := Bit → ℚ
abbrev OutcomeBranches := Bit → List DataVector

private def dataWeight (v : DataVector) : ℚ := ∑ k, (v k)^2

private def branchData (M : Matrix (Bit × Bit) (Bit × Bit) ℚ) (old newSlot : Bit)
    (v : DataVector) : DataVector :=
  fun k => ∑ l, M (newSlot,k) (old,l) * v l

/-- Forget the preceding memory outcome and retain every weighted data branch. -/
private def readGap (a d : ℤ) (gap : ℕ) (branches : OutcomeBranches) : OutcomeBranches :=
  fun j =>
    (branches 0).map (branchData (gate a d ^ gap) 0 j) ++
    (branches 1).map (branchData (gate a d ^ gap) 1 j)

/-- Total Born weight recorded at a memory slot. -/
def slotWeights (branches : OutcomeBranches) : Bit → ℚ :=
  fun j => ((branches j).map dataWeight).sum

/-- Each read refines the recorded branches, with intermediate outcomes averaged. -/
def readActual (a d : ℤ) : List ℕ → OutcomeBranches → OutcomeBranches
  | [], branches => branches
  | gap :: rest, branches => readActual a d rest (readGap a d gap branches)

private theorem branch_sum (a d : ℤ) (positive : 0 < d) (pell : a^2+1=2*d^2)
    (gap : ℕ) (i j : Bit) (vectors : List DataVector) :
    ((vectors.map (branchData (gate a d ^ gap) i j)).map dataWeight).sum =
      (vectors.map dataWeight).sum * slotTransition (2/(2*(d : ℚ))^2) gap i j := by
  induction vectors with
  | nil => simp
  | cons v tail ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    change slotRead (gate a d ^ gap) i v j +
      (tail.map dataWeight).sum * slotTransition (2/(2*(d : ℚ))^2) gap i j =
      (dataWeight v + (tail.map dataWeight).sum) * _
    rw [gate_gap_transition a d positive pell]
    unfold dataWeight
    ring

private theorem actual_transition (a d : ℤ) (positive : 0 < d) (pell : a^2+1=2*d^2)
    (gap : ℕ) (branches : OutcomeBranches) :
    slotWeights (readGap a d gap branches) =
      Matrix.vecMul (slotWeights branches) (slotTransition (2/(2*(d : ℚ))^2) gap) := by
  ext j
  simp only [slotWeights, readGap, List.map_append, List.sum_append,
    branch_sum a d positive pell, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

private theorem actual_weights (a d : ℤ) (positive : 0 < d) (pell : a^2+1=2*d^2)
    (gaps : List ℕ) (branches : OutcomeBranches) :
    slotWeights (readActual a d gaps branches) =
      readSlots (2/(2*(d : ℚ))^2) gaps (slotWeights branches) := by
  induction gaps generalizing branches with
  | nil => rfl
  | cons gap rest ih =>
    rw [readActual, readSlots, ih, actual_transition a d positive pell]

def prepareSlotZero (v : DataVector) : OutcomeBranches :=
  fun i => if i=0 then [v] else []

/-- For the actual rational joint gate, the miss probability after a schedule
depends only on the number of odd gaps between memory observations. -/
theorem actual_schedule_miss (a d : ℤ) (positive : 0 < d) (pell : a^2+1=2*d^2)
    (gaps : List ℕ) (v : DataVector) (unit : ∑ k, (v k)^2 = 1) :
    slotWeights (readActual a d gaps (prepareSlotZero v)) 1 =
      (1-(1-2*(2/(2*(d : ℚ))^2))^oddGapCount gaps)/2 := by
  have init : slotWeights (prepareSlotZero v) = initialSlots := by
    ext i
    fin_cases i <;> simp [slotWeights, prepareSlotZero, initialSlots, dataWeight, unit]
  rw [actual_weights a d positive pell, init, read_schedule]

/-- At the Pell pair (7,5), an intermediate read gives exactly 49/1250,
where two uninterrupted uses leave zero probability in the other slot. -/
theorem actual_height_ten_midpoint (v : DataVector) (unit : ∑ k, (v k)^2 = 1) :
    slotWeights (readActual 7 5 [2] (prepareSlotZero v)) 1 = 0 ∧
    slotWeights (readActual 7 5 [1,1] (prepareSlotZero v)) 1 = 49/1250 := by
  rw [actual_schedule_miss 7 5 (by decide) (by decide) [2] v unit,
    actual_schedule_miss 7 5 (by decide) (by decide) [1,1] v unit]
  norm_num [oddGapCount]

end

section

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Squared amplitude away from the prepared memory slot after a joint gate. -/
def matrixMiss (U : Matrix (I × Bit) (I × Bit) ℚ) (initial : I) : ℚ :=
  ∑ i ∈ Finset.univ.erase initial, ∑ k : Bit, (U (i,k) (initial,0))^2

/-- Any rational orthogonal joint gate whose output data ray is (1,1) on the
specified prepared column has miss probability at least 2/H² at height H. -/
theorem joint_gate_lower (U : Matrix (I × Bit) (I × Bit) ℚ) (initial : I)
    (orthogonal : U.transpose * U = 1) (H : ℕ) (positive : 0 < H)
    (clearsColumn : ∀ i : I, ∃ z : ℤ, (H : ℚ) * U (i,0) (initial,0) = z)
    (ray : ∀ i : I, U (i,1) (initial,0) = U (i,0) (initial,0)) :
    2/(H : ℚ)^2 ≤ matrixMiss U initial := by
  classical
  choose coordinate coord using clearsColumn
  have norm : ∑ p : I × Bit, (U p (initial,0))^2 = 1 := by
    have diagonal := congrFun (congrFun orthogonal (initial,0)) (initial,0)
    simpa [Matrix.mul_apply, pow_two] using diagonal
  have posQ : (0 : ℚ) < H := by exact_mod_cast positive
  have posZ : (0 : ℤ) < H := by exact_mod_cast positive
  have hcoord (i : I) (k : Bit) : (coordinate i : ℚ) = (H : ℚ) * U (i,k) (initial,0) := by
    fin_cases k
    · exact (coord i).symm
    · change (coordinate i : ℚ) = (H : ℚ) * U (i,1) (initial,0)
      rw [ray i, coord i]
  have integer_norm : 2 * (∑ i, (coordinate i)^2) = (H : ℤ)^2 := by
    have rational_norm : 2 * (∑ i, (coordinate i : ℚ)^2) = (H : ℚ)^2 := calc
      2 * (∑ i, (coordinate i : ℚ)^2) =
          ∑ p : I × Bit, ((H : ℚ) * U p (initial,0))^2 := by
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        simp only [Fin.sum_univ_two, ← hcoord]
        ring
      _ = (H : ℚ)^2 := by
        simp only [mul_pow, ← Finset.mul_sum, norm, mul_one]
    exact_mod_cast rational_norm
  have inColumn (i : I) : U (i,0) (initial,0) = (coordinate i : ℚ) / H := by
    apply (eq_div_iff posQ.ne').mpr
    rw [mul_comm, coord i]
  have same : matrixMiss U initial =
      ∑ i ∈ Finset.univ.erase initial, 2 * ((coordinate i : ℚ)/H)^2 := by
    unfold matrixMiss
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Fin.sum_univ_two, ray i, inColumn i]
    ring
  have bound := miss_lower_bound (H : ℤ) posZ initial coordinate integer_norm
  rw [same]
  simpa only [Int.cast_natCast] using bound

/-- Integer parameters of the Pell family used by the observer. -/
def pellPair : ℕ → ℤ × ℤ
  | 0 => (1,1)
  | n+1 =>
    let p := pellPair n
    (3*p.1+4*p.2, 2*p.1+3*p.2)

private theorem pell_pair_law (n : ℕ) :
    0 < (pellPair n).1 ∧ 0 < (pellPair n).2 ∧
      (pellPair n).1^2+1 = 2*(pellPair n).2^2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨a,d,h⟩ := ih
    simp only [pellPair]
    exact ⟨by omega, by omega, pell_step _ _ h⟩

private theorem gap_one_matrix (a d : ℤ) :
    matrixMiss (gate a d) (0 : Bit) = slotRead (gate a d ^ 1) 0 ![1,0] 1 := by
  have other : (Finset.univ.erase (0 : Bit)) = {1} := by decide
  simp [matrixMiss, slotRead, Fin.sum_univ_two, other]

/-- The actual Pell family reaches the lower bound with its exact least
denominator and the prescribed output ray. -/
theorem pell_family_attains (n : ℕ) :
    let a := (pellPair n).1
    let d := (pellPair n).2
    let U := gate a d
    let H := 2*d.toNat
    U.transpose * U = 1 ∧
      IsLeast {k : ℕ | 0 < k ∧ clears k U} H ∧
      (∀ i : Bit, U (i,1) (0,0) = U (i,0) (0,0)) ∧
      matrixMiss U (0 : Bit) = 2/(H : ℚ)^2 := by
  dsimp only
  let a := (pellPair n).1
  let d := (pellPair n).2
  obtain ⟨_,pos,pell⟩ := pell_pair_law n
  have hr (i : Bit) : gate a d (i,1) (0,0) = gate a d (i,0) (0,0) := by
    rfl
  have height : ((pellPair n).2.toNat : ℚ) = (d : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg pos.le
  refine ⟨(gate_norm_and_square a d pos pell).1, gate_height a d pos, hr, ?_⟩
  rw [gap_one_matrix, gate_gap_transition a d pos pell]
  norm_num [slotTransition, Fin.sum_univ_two, height]

end

end D5.S3.Quantum.Measurement.Dephasing.PellPureMemoryGate
