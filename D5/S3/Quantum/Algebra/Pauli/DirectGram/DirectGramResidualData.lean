import D5.S3.Quantum.Algebra.Pauli.DirectGram.DirectGramSemantic

/- Large-block alternative: only `n` factor products per matrix entry;
absolute off-diagonal sums are checked once per residual row. -/

open scoped BigOperators

namespace PauliDirectGramDraft

structure RawResidualBlock where
  dimension : Nat
  gramDenominator : Nat
  gramNumerators : Array Int
  factorDenominator : Nat
  factorNumerators : Array Int
  residualDenominator : Nat
  residualNumerators : Array Int
  deriving Repr

def RawResidualBlock.gram (b : RawResidualBlock) : Matrix (Fin b.dimension) (Fin b.dimension) ℚ :=
  fun i j => (b.gramNumerators[i.val * b.dimension + j.val]! : ℚ) /
    (b.gramDenominator : ℚ)

def RawResidualBlock.factor (b : RawResidualBlock) : Matrix (Fin b.dimension) (Fin b.dimension) ℚ :=
  fun i j => (b.factorNumerators[i.val * b.dimension + j.val]! : ℚ) /
    (b.factorDenominator : ℚ)

def RawResidualBlock.residual (b : RawResidualBlock) : Matrix (Fin b.dimension) (Fin b.dimension) ℚ :=
  fun i j => (b.residualNumerators[i.val * b.dimension + j.val]! : ℚ) /
    (b.residualDenominator : ℚ)

def RawResidualBlock.Shape (b : RawResidualBlock) : Prop :=
  0 < b.dimension ∧ 0 < b.gramDenominator ∧ 0 < b.factorDenominator ∧
    0 < b.residualDenominator ∧
    b.gramNumerators.size = b.dimension * b.dimension ∧
    b.factorNumerators.size = b.dimension * b.dimension ∧
    b.residualNumerators.size = b.dimension * b.dimension

def RawResidualBlock.RowReconstructs (b : RawResidualBlock) (i : Fin b.dimension) : Prop :=
  ∀ j : Fin b.dimension,
    b.gram i j = (∑ k, b.factor i k * b.factor j k) + b.residual i j

def RawResidualBlock.Symmetric (b : RawResidualBlock) : Prop :=
  ∀ i j : Fin b.dimension, b.residual i j = b.residual j i

def RawResidualBlock.RowDominates (b : RawResidualBlock) (i : Fin b.dimension) : Prop :=
  (1 / 200 : ℚ) +
      (∑ j, if i = j then 0 else |b.residual i j|) ≤ b.residual i i

def RawResidualBlock.Check (b : RawResidualBlock) : Prop :=
  b.Shape ∧ (∀ i, b.RowReconstructs i) ∧ b.Symmetric ∧ (∀ i, b.RowDominates i)

instance (b : RawResidualBlock) : Decidable b.Shape := by
  unfold RawResidualBlock.Shape
  infer_instance

instance (b : RawResidualBlock) (i : Fin b.dimension) : Decidable (b.RowReconstructs i) := by
  unfold RawResidualBlock.RowReconstructs
  infer_instance

instance (b : RawResidualBlock) : Decidable b.Symmetric := by
  unfold RawResidualBlock.Symmetric
  unfold RawResidualBlock.residual
  infer_instance

instance (b : RawResidualBlock) (i : Fin b.dimension) : Decidable (b.RowDominates i) := by
  unfold RawResidualBlock.RowDominates
  infer_instance

instance (b : RawResidualBlock) : Decidable b.Check := by
  unfold RawResidualBlock.Check
  infer_instance

theorem RawResidualBlock.complexQuadratic_lower_bound
    (b : RawResidualBlock) (h : b.Check) (v : Fin b.dimension → ℂ) :
    (1 / 200 : ℝ) * (∑ i, Complex.normSq (v i)) ≤ complexQuadratic b.gram v := by
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
    PauliDirectGramDraft.complexQuadratic_lower_bound_of_residual_dominance
      b.gram b.factor b.residual (1 / 200) h.2.1 h.2.2.1 h.2.2.2 v

end PauliDirectGramDraft
