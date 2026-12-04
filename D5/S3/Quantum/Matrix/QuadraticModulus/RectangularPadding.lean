/- GID: D5/S3/Quantum/Matrix/QuadraticModulus/RectangularPadding
   generality: G
   mirror-B: D5/B/S3/Quantum/Matrix/QuadraticModulus/RectangularPadding
   mirror-E: none(waiver:no-numerical-evidence)
   anchors: []
   utility: none
   digest: Literal rectangular zero padding preserves the full Gram and complex trace pairing. -/

module

public import D5.S3.Quantum.Matrix.QuadraticModulus.CompatibleFiber

/-!
# The literal rectangular carrier adapter

The padding is an off-diagonal rectangle on the sum carrier. Its adjoint
product is the original rectangular Gram in a diagonal corner, with zero
on the additional carrier. The complete complex trace pairing is preserved.
These are carrier identities for the direct same-exponent Schatten proof.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped ComplexConjugate

namespace D5.S3.Quantum.Matrix.QuadraticModulus

variable {m n : Type*} [Fintype m] [Fintype n]

/-- A literal rectangular matrix, padded with zeros on a square sum carrier. -/
def rectangularPad (Z : Matrix m n ℂ) : Matrix (m ⊕ n) (m ⊕ n) ℂ :=
  Matrix.fromBlocks 0 Z 0 0

/-- The right Gram corner includes precisely the extra zero carrier. -/
def rightGramCorner (G : Matrix n n ℂ) : Matrix (m ⊕ n) (m ⊕ n) ℂ :=
  Matrix.fromBlocks 0 0 0 G

/-- Rectangular padding preserves the entire cross Gram, not just its trace. -/
theorem rectangularPad_crossGram (Y Z : Matrix m n ℂ) :
    (rectangularPad Y)ᴴ * rectangularPad Z = rightGramCorner (m := m) (Yᴴ * Z) := by
  simp only [rectangularPad, rightGramCorner, Matrix.fromBlocks_conjTranspose,
    Matrix.conjTranspose_zero, Matrix.fromBlocks_multiply,
    Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero]

/-- The full complex trace pairing survives padding exactly. -/
theorem rectangularPad_trace_pairing (Y Z : Matrix m n ℂ) :
    ((rectangularPad Y)ᴴ * rectangularPad Z).trace = (Yᴴ * Z).trace := by
  rw [rectangularPad_crossGram]
  simp [rightGramCorner, Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type,
    Matrix.fromBlocks]

omit [Fintype m] [Fintype n] in
theorem rectangularPad_eq_zero_iff (Z : Matrix m n ℂ) :
    rectangularPad Z = 0 ↔ Z = 0 := by
  constructor
  · intro h
    funext i j
    exact congrArg (fun A => A (Sum.inl i) (Sum.inr j)) h
  · rintro rfl
    ext i j
    cases i <;> cases j <;> rfl

/-- The full two-component Cartesian stack retains every output row. -/
def hermitianStack (H : Fin 2 → Matrix n n ℂ) : Matrix (Fin 2 × n) n ℂ :=
  fun i j => H i.1 i.2 j

/-- The actual Cartesian stack Gram is the SAME sum of component Grams. -/
theorem hermitianStack_gram (H : Fin 2 → Matrix n n ℂ) :
    (hermitianStack H)ᴴ * hermitianStack H = ∑ a : Fin 2, (H a)ᴴ * H a := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hermitianStack,
    Fintype.sum_prod_type, Matrix.sum_apply]

/-- Actual Hermitian components identify the stack Gram with their
original square equation, without equating rank(A) and rank(Q(A)). -/
variable [DecidableEq n] in
theorem hermitianStack_gram_of_isHermitian (H : Fin 2 → Matrix n n ℂ)
    (hH : ∀ a, (H a).IsHermitian) :
    (hermitianStack H)ᴴ * hermitianStack H = ∑ a : Fin 2, H a ^ 2 := by
  rw [hermitianStack_gram]
  apply Finset.sum_congr rfl
  intro a _
  rw [(hH a).eq, pow_two]

end D5.S3.Quantum.Matrix.QuadraticModulus
