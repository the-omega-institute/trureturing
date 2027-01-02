/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/DirectResidualInt
   generality: I
   mirror-B: none(waiver:Parameterized checking and soundness consumed on the actual input by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; instance=D5/S3/Quantum/Algebra/Pauli/DirectGram/IntegerResidualGenerated/K0.K0
   digest: Checking and soundness on the named actual input for the same complex four-qubit moment theorem. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.DirectGramSemantic
import D5.S3.Quantum.Algebra.Pauli.DirectGram.DirectQuarticCheck
import Mathlib.Tactic

/- Integer dot products and diagonal-dominance rows, with a generic exact
bridge back to the same rational residual semantics. Uncompiled draft. -/

open scoped BigOperators

namespace PauliDirectGramDraft

structure IntegerResidualBlock where
  dimension : Nat
  gramDenominator : Nat
  factorDenominator : Nat
  commonDenominator : Nat
  gramMultiplier : Nat
  factorSquareMultiplier : Nat
  gramNumerators : Array Int
  factorNumerators : Array Int
  residualNumerators : Array Int
  deriving Repr

def IntegerResidualBlock.gnum (b : IntegerResidualBlock) (i j : Fin b.dimension) : Int :=
  b.gramNumerators[i.val*b.dimension+j.val]!

def IntegerResidualBlock.cnum (b : IntegerResidualBlock) (i j : Fin b.dimension) : Int :=
  b.factorNumerators[i.val*b.dimension+j.val]!

def IntegerResidualBlock.rnum (b : IntegerResidualBlock) (i j : Fin b.dimension) : Int :=
  b.residualNumerators[i.val*b.dimension+j.val]!

def IntegerResidualBlock.gram (b : IntegerResidualBlock) :
    Matrix (Fin b.dimension) (Fin b.dimension) ℚ :=
  fun i j => (b.gnum i j : ℚ)/(b.gramDenominator : ℚ)

def IntegerResidualBlock.factor (b : IntegerResidualBlock) :
    Matrix (Fin b.dimension) (Fin b.dimension) ℚ :=
  fun i j => (b.cnum i j : ℚ)/(b.factorDenominator : ℚ)

def IntegerResidualBlock.residual (b : IntegerResidualBlock) :
    Matrix (Fin b.dimension) (Fin b.dimension) ℚ :=
  fun i j => (b.rnum i j : ℚ)/(b.commonDenominator : ℚ)

def IntegerResidualBlock.ScaleValid (b : IntegerResidualBlock) : Prop :=
  0 < b.gramDenominator ∧ 0 < b.factorDenominator ∧ 0 < b.commonDenominator ∧
    b.commonDenominator = b.gramDenominator*b.gramMultiplier ∧
    b.commonDenominator = b.factorDenominator^2*b.factorSquareMultiplier

def IntegerResidualBlock.EntryIdentity (b : IntegerResidualBlock)
    (i j : Fin b.dimension) : Prop :=
  (b.gramMultiplier : Int)*b.gnum i j =
    (b.factorSquareMultiplier : Int)*(∑ k, b.cnum i k*b.cnum j k) + b.rnum i j

def IntegerResidualBlock.RowDominates (b : IntegerResidualBlock) (i : Fin b.dimension) : Prop :=
  (b.commonDenominator : Int) +
    200*(∑ j, if i = j then 0 else |b.rnum i j|) ≤ 200*b.rnum i i

def IntegerResidualBlock.Symmetric (b : IntegerResidualBlock) : Prop :=
  ∀ i j : Fin b.dimension, b.rnum i j = b.rnum j i

instance (b : IntegerResidualBlock) : Decidable b.ScaleValid := by
  unfold IntegerResidualBlock.ScaleValid
  infer_instance

instance (b : IntegerResidualBlock) (i j : Fin b.dimension) :
    Decidable (b.EntryIdentity i j) := by
  unfold IntegerResidualBlock.EntryIdentity
  infer_instance

instance (b : IntegerResidualBlock) (i : Fin b.dimension) :
    Decidable (b.RowDominates i) := by
  unfold IntegerResidualBlock.RowDominates
  infer_instance

instance (b : IntegerResidualBlock) : Decidable b.Symmetric := by
  unfold IntegerResidualBlock.Symmetric
  infer_instance

theorem IntegerResidualBlock.entry_sound (b : IntegerResidualBlock)
    (hs : b.ScaleValid) (i j : Fin b.dimension) (h : b.EntryIdentity i j) :
    b.gram i j = (∑ k, b.factor i k*b.factor j k) + b.residual i j := by
  have hg : (b.gramDenominator : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hs.1)
  have hc : (b.factorDenominator : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hs.2.1)
  have he : (b.commonDenominator : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hs.2.2.1)
  have heg : (b.commonDenominator : ℚ) =
      (b.gramDenominator : ℚ)*(b.gramMultiplier : ℚ) := by exact_mod_cast hs.2.2.2.1
  have hec : (b.commonDenominator : ℚ) =
      (b.factorDenominator : ℚ)^2*(b.factorSquareMultiplier : ℚ) := by
    exact_mod_cast hs.2.2.2.2
  have hi := congrArg (fun z : Int => (z : ℚ)) h
  push_cast at hi
  have hsum :
      (∑ k, b.factor i k*b.factor j k) =
        (∑ k, (b.cnum i k : ℚ)*(b.cnum j k : ℚ))/(b.factorDenominator : ℚ)^2 := by
    simp only [IntegerResidualBlock.factor]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    field_simp [hc] <;> ring
  have hgclear : (b.commonDenominator : ℚ)*b.gram i j =
      (b.gramMultiplier : ℚ)*(b.gnum i j : ℚ) := by
    unfold IntegerResidualBlock.gram
    rw [heg]
    field_simp [hg] <;> ring
  have hcclear : (b.commonDenominator : ℚ)*(∑ k, b.factor i k*b.factor j k) =
      (b.factorSquareMultiplier : ℚ)*
        (∑ k, (b.cnum i k : ℚ)*(b.cnum j k : ℚ)) := by
    rw [hsum,hec]
    field_simp [hc] <;> ring
  have hrclear : (b.commonDenominator : ℚ)*b.residual i j = (b.rnum i j : ℚ) := by
    unfold IntegerResidualBlock.residual
    field_simp [he]
  apply mul_left_cancel₀ he
  rw [mul_add,hgclear,hcclear,hrclear]
  exact hi

theorem IntegerResidualBlock.row_sound (b : IntegerResidualBlock)
    (hs : b.ScaleValid) (i : Fin b.dimension) (h : b.RowDominates i) :
    (1/200 : ℚ) + (∑ j, if i = j then 0 else |b.residual i j|) ≤ b.residual i i := by
  have he : (0 : ℚ) < b.commonDenominator := by exact_mod_cast hs.2.2.1
  have hsum :
      (∑ j, if i = j then (0 : ℚ) else |b.residual i j|) =
        ((∑ j, if i = j then (0 : Int) else |b.rnum i j| : Int) : ℚ) /
          (b.commonDenominator : ℚ) := by
    push_cast
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i = j
    · simp [hij]
    · simp [hij,IntegerResidualBlock.residual,abs_div,abs_of_pos he]
  have hcast : (b.commonDenominator : ℚ) +
      200*((∑ j, if i = j then (0 : Int) else |b.rnum i j| : Int) : ℚ) ≤
        200*(b.rnum i i : ℚ) := by exact_mod_cast h
  rw [hsum]
  unfold IntegerResidualBlock.residual
  apply (le_div_iff₀ he).2
  calc
    _ = (b.commonDenominator : ℚ)/200 +
        ((∑ j, if i = j then (0 : Int) else |b.rnum i j| : Int) : ℚ) := by
      field_simp [ne_of_gt he] <;> ring
    _ ≤ _ := by linarith

theorem IntegerResidualBlock.complexQuadratic_lower_bound
    (b : IntegerResidualBlock) (hs : b.ScaleValid)
    (hentry : ∀ i j, b.EntryIdentity i j) (hsymm : b.Symmetric)
    (hrow : ∀ i, b.RowDominates i) (v : Fin b.dimension → ℂ) :
    (1/200 : ℝ)*(∑ i, Complex.normSq (v i)) ≤ complexQuadratic b.gram v := by
  have hbound := complexQuadratic_lower_bound_of_residual_dominance
    b.gram b.factor b.residual (1 / 200)
  simp only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at hbound
  apply hbound
  · intro i j
    exact b.entry_sound hs i j (hentry i j)
  · intro i j
    unfold IntegerResidualBlock.residual
    rw [hsymm i j]
  · intro i
    exact b.row_sound hs i (hrow i)

end PauliDirectGramDraft
