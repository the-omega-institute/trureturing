/- GID: D5/S3/Quantum/Matrix/QuadraticModulus/CompatibleFiber
   generality: G
   mirror-B: D5/B/S3/Quantum/Matrix/QuadraticModulus/CompatibleFiber
   mirror-E: none(waiver:no-numerical-evidence)
   anchors: []
   utility: none
   digest: Compatible complex block fibers retain the actual quadratic modulus. -/

module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NormNum

/-!
# Compatible Hermitian block fibers

The off-diagonal array has two columns. Its covariance acts on the whole
complementary space. Equality of that covariance, together with the full
complex cancellation equation, preserves the actual Hermitian square sum.
No rank or invertibility hypothesis is imposed on the ambient modulus.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped ComplexConjugate ComplexOrder Matrix.Norms.L2Operator MatrixOrder

namespace D5.S3.Quantum.Matrix.QuadraticModulus

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A scalar mode and its full complementary Hermitian block. -/
def hermitianBlock (h : ℝ) (B : Matrix ι ι ℂ) (w : ι → ℂ) :
    Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ :=
  fun i j => match i, j with
    | Sum.inl _, Sum.inl _ => (h : ℂ)
    | Sum.inl _, Sum.inr j => star (w j)
    | Sum.inr i, Sum.inl _ => w i
    | Sum.inr i, Sum.inr j => B i j

/-- The actual two-column off-diagonal covariance, square on the complement. -/
def columnCovariance (W : Matrix ι (Fin 2) ℂ) : Matrix ι ι ℂ := W * Wᴴ

/-- Both full complex-vector cancellation equations are retained together. -/
def blockCancellation (h : Fin 2 → ℝ) (B : Fin 2 → Matrix ι ι ℂ)
    (W : Matrix ι (Fin 2) ℂ) : ι → ℂ :=
  ∑ a : Fin 2, ((B a) *ᵥ (fun i => W i a) + (h a : ℂ) • (fun i => W i a))

/-- The square sum of the two actual Hermitian blocks. -/
def blockSquareSum (h : Fin 2 → ℝ) (B : Fin 2 → Matrix ι ι ℂ)
    (W : Matrix ι (Fin 2) ℂ) : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ :=
  ∑ a : Fin 2, hermitianBlock (h a) (B a) (fun i => W i a) ^ 2

/-- Covariance and cancellation are literal matrix/vector conditions. -/
def compatibleFiber (h : Fin 2 → ℝ) (B : Fin 2 → Matrix ι ι ℂ)
    (C : Matrix ι ι ℂ) : Set (Matrix ι (Fin 2) ℂ) :=
  {W | columnCovariance W = C ∧ blockCancellation h B W = 0}

/-- Zero matrix covariance forces BOTH actual complex columns to vanish. -/
theorem columnCovariance_eq_zero_iff (W : Matrix ι (Fin 2) ℂ) :
    columnCovariance W = 0 ↔ W = 0 := by
  constructor
  · intro h
    apply Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp
    simpa only [columnCovariance, Matrix.trace_zero] using
      congrArg Matrix.trace h
  · rintro rfl
    simp [columnCovariance]

/-- The zero-covariance fiber is a singleton, independently of whether
the complementary blocks or the original modulus are faithful. -/
theorem compatibleFiber_zero (h : Fin 2 → ℝ) (B : Fin 2 → Matrix ι ι ℂ) :
    compatibleFiber h B 0 = {0} := by
  ext W
  constructor
  · intro hW
    exact (columnCovariance_eq_zero_iff W).mp hW.1
  · intro hW
    have h : W = 0 := hW
    subst W
    constructor
    · simp [columnCovariance]
    · ext i
      simp [blockCancellation, Matrix.mulVec, dotProduct]

omit [Fintype ι] [DecidableEq ι] in
theorem hermitianBlock_isHermitian (h : ℝ) {B : Matrix ι ι ℂ}
    (hB : B.IsHermitian) (w : ι → ℂ) : (hermitianBlock h B w).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  cases i <;> cases j <;> simp [hermitianBlock, hB.apply]

private theorem blockSquareSum_isHermitian (h : Fin 2 → ℝ)
    {B : Fin 2 → Matrix ι ι ℂ} (hB : ∀ a, (B a).IsHermitian)
    (W : Matrix ι (Fin 2) ℂ) : (blockSquareSum h B W).IsHermitian := by
  change (blockSquareSum h B W)ᴴ = blockSquareSum h B W
  simp only [blockSquareSum, Matrix.conjTranspose_sum, Matrix.conjTranspose_pow]
  congr 1
  funext a
  rw [(hermitianBlock_isHermitian (h a) (hB a) _).eq]

private theorem blockSquareSum_top (h : Fin 2 → ℝ)
    (B : Fin 2 → Matrix ι ι ℂ) (W : Matrix ι (Fin 2) ℂ) :
    blockSquareSum h B W (Sum.inl ()) (Sum.inl ()) =
      (∑ a : Fin 2, (h a : ℂ) ^ 2) + (columnCovariance W).trace := by
  simp only [blockSquareSum, Matrix.sum_apply, pow_two, Matrix.mul_apply,
    Fintype.sum_sum_type, hermitianBlock,
    Fintype.sum_unique, columnCovariance, Matrix.trace, Matrix.diag_apply,
    Matrix.conjTranspose_apply]
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro a _
  exact mul_comm _ _

private theorem blockSquareSum_lower (h : Fin 2 → ℝ)
    (B : Fin 2 → Matrix ι ι ℂ) (W : Matrix ι (Fin 2) ℂ) (i : ι) :
    blockSquareSum h B W (Sum.inr i) (Sum.inl ()) = blockCancellation h B W i := by
  simp only [blockSquareSum, Matrix.sum_apply, pow_two, Matrix.mul_apply,
    Fintype.sum_sum_type, hermitianBlock,
    Fintype.sum_unique, blockCancellation, Finset.sum_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro a _
  ring

private theorem blockSquareSum_plane (h : Fin 2 → ℝ)
    (B : Fin 2 → Matrix ι ι ℂ) (W : Matrix ι (Fin 2) ℂ) (i j : ι) :
    blockSquareSum h B W (Sum.inr i) (Sum.inr j) =
      ((∑ a : Fin 2, (B a) ^ 2) + columnCovariance W) i j := by
  simp only [blockSquareSum, Matrix.sum_apply, pow_two, Matrix.mul_apply,
    Fintype.sum_sum_type, hermitianBlock,
    Fintype.sum_unique, columnCovariance, Matrix.conjTranspose_apply,
    Matrix.add_apply, Finset.sum_add_distrib]
  ring

/-- The actual square is preserved by the SAME covariance and cancellation.
The cancellation value need not be zero for this equality. -/
theorem blockSquareSum_eq_of_covariance_cancellation (h : Fin 2 → ℝ)
    {B : Fin 2 → Matrix ι ι ℂ} (hB : ∀ a, (B a).IsHermitian)
    {W W₀ : Matrix ι (Fin 2) ℂ}
    (hC : columnCovariance W = columnCovariance W₀)
    (hL : blockCancellation h B W = blockCancellation h B W₀) :
    blockSquareSum h B W = blockSquareSum h B W₀ := by
  ext i j
  cases i with
  | inl u =>
    cases u
    cases j with
    | inl u => cases u; simp only [blockSquareSum_top, hC]
    | inr j =>
      rw [← (blockSquareSum_isHermitian h hB W).apply (Sum.inl ()) (Sum.inr j),
        ← (blockSquareSum_isHermitian h hB W₀).apply (Sum.inl ()) (Sum.inr j),
        blockSquareSum_lower, blockSquareSum_lower, hL]
  | inr i =>
    cases j with
    | inl u => cases u; simp only [blockSquareSum_lower, hL]
    | inr j => simp only [blockSquareSum_plane, hC]

/-- The converse reads the full covariance and cancellation back from the
actual square. Neither condition is replaced by a scalar trace condition. -/
theorem blockSquareSum_eq_iff_covariance_cancellation (h : Fin 2 → ℝ)
    {B : Fin 2 → Matrix ι ι ℂ} (hB : ∀ a, (B a).IsHermitian)
    (W W₀ : Matrix ι (Fin 2) ℂ) :
    blockSquareSum h B W = blockSquareSum h B W₀ ↔
      columnCovariance W = columnCovariance W₀ ∧
        blockCancellation h B W = blockCancellation h B W₀ := by
  constructor
  · intro hs
    constructor
    · ext i j
      have hij := congrArg (fun S => S (Sum.inr i) (Sum.inr j)) hs
      simp only [blockSquareSum_plane, Matrix.add_apply] at hij
      exact add_left_cancel hij
    · ext i
      have hi := congrArg (fun S => S (Sum.inr i) (Sum.inl ())) hs
      simpa only [blockSquareSum_lower] using hi
  · rintro ⟨hC, hL⟩
    exact blockSquareSum_eq_of_covariance_cancellation h hB hC hL

/-- Every point of the actual compatible fiber has exactly the original square. -/
theorem compatibleFiber_square (h : Fin 2 → ℝ)
    {B : Fin 2 → Matrix ι ι ℂ} (hB : ∀ a, (B a).IsHermitian)
    {W₀ W : Matrix ι (Fin 2) ℂ} (h₀ : blockCancellation h B W₀ = 0)
    (hW : W ∈ compatibleFiber h B (columnCovariance W₀)) :
    blockSquareSum h B W = blockSquareSum h B W₀ :=
  blockSquareSum_eq_of_covariance_cancellation h hB hW.1 (hW.2.trans h₀.symm)

/-- The compatible fiber is exactly the full fixed-square fiber of the actual
initial blocks when their cancellation vanishes. -/
theorem compatibleFiber_iff_square (h : Fin 2 → ℝ)
    {B : Fin 2 → Matrix ι ι ℂ} (hB : ∀ a, (B a).IsHermitian)
    {W₀ W : Matrix ι (Fin 2) ℂ} (h₀ : blockCancellation h B W₀ = 0) :
    W ∈ compatibleFiber h B (columnCovariance W₀) ↔
      blockSquareSum h B W = blockSquareSum h B W₀ := by
  constructor
  · exact compatibleFiber_square h hB h₀
  · intro hs
    obtain ⟨hC, hL⟩ := (blockSquareSum_eq_iff_covariance_cancellation h hB W W₀).mp hs
    exact ⟨hC, hL.trans h₀⟩

omit [DecidableEq ι] in
theorem trace_hermitianBlock (h : ℝ) (B : Matrix ι ι ℂ) (w : ι → ℂ) :
    (hermitianBlock h B w).trace = (h : ℂ) + B.trace := by
  simp [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type, hermitianBlock]

/-- The quadratic modulus is the positive CFC square root of the original square. -/
def quadraticModulus {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ ℂ) : Matrix κ κ ℂ :=
  CFC.sqrt ((1 / 2 : ℂ) • (Aᴴ * A + A * Aᴴ))

/-- The actual complex original reconstructed from its two Hermitian parts. -/
def blockOriginal (h : Fin 2 → ℝ) (B : Fin 2 → Matrix ι ι ℂ)
    (W : Matrix ι (Fin 2) ℂ) : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ :=
  hermitianBlock (h 0) (B 0) (fun i => W i 0) +
    Complex.I • hermitianBlock (h 1) (B 1) (fun i => W i 1)

omit [DecidableEq ι] in
/-- Changing the actual coupling preserves both component traces and hence
the complex original trace. -/
theorem blockOriginal_trace_eq (h : Fin 2 → ℝ)
    (B : Fin 2 → Matrix ι ι ℂ) (W W₀ : Matrix ι (Fin 2) ℂ) :
    (blockOriginal h B W).trace = (blockOriginal h B W₀).trace := by
  simp [blockOriginal, Matrix.trace_add, Matrix.trace_smul, trace_hermitianBlock]

private theorem cartesian_square {κ : Type*} [Fintype κ] [DecidableEq κ]
    {H₁ H₂ : Matrix κ κ ℂ} (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian) :
    (1 / 2 : ℂ) • ((H₁ + Complex.I • H₂)ᴴ * (H₁ + Complex.I • H₂) +
      (H₁ + Complex.I • H₂) * (H₁ + Complex.I • H₂)ᴴ) = H₁ ^ 2 + H₂ ^ 2 := by
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, h₁.eq, h₂.eq]
  have hI : star Complex.I = -Complex.I := Complex.conj_I
  simp only [hI, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
    smul_add, neg_mul, Complex.I_mul_I, pow_two]
  match_scalars <;> norm_num [Complex.I_sq]

theorem quadraticModulus_blockOriginal (h : Fin 2 → ℝ)
    {B : Fin 2 → Matrix ι ι ℂ} (hB : ∀ a, (B a).IsHermitian)
    (W : Matrix ι (Fin 2) ℂ) :
    quadraticModulus (blockOriginal h B W) = CFC.sqrt (blockSquareSum h B W) := by
  unfold quadraticModulus blockOriginal
  rw [cartesian_square (hermitianBlock_isHermitian _ (hB 0) _)
    (hermitianBlock_isHermitian _ (hB 1) _)]
  simp only [blockSquareSum, Fin.sum_univ_two]

/-- A compatible factor reconstructs an actual complex original with the SAME
quadratic modulus, including singular and zero originals. -/
theorem compatibleFiber_modulus (h : Fin 2 → ℝ)
    {B : Fin 2 → Matrix ι ι ℂ} (hB : ∀ a, (B a).IsHermitian)
    {W₀ W : Matrix ι (Fin 2) ℂ} (h₀ : blockCancellation h B W₀ = 0)
    (hW : W ∈ compatibleFiber h B (columnCovariance W₀)) :
    quadraticModulus (blockOriginal h B W) = quadraticModulus (blockOriginal h B W₀) := by
  rw [quadraticModulus_blockOriginal h hB, quadraticModulus_blockOriginal h hB,
    compatibleFiber_square h hB h₀ hW]

end D5.S3.Quantum.Matrix.QuadraticModulus
