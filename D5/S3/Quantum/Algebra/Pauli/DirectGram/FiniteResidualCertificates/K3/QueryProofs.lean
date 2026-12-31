import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K3.QueryData
import Mathlib.Algebra.BigOperators.Fin

/- Complete original entry, symmetry and dominance claims from actual lookup facts. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K3Queries

local instance : NeZero IntegerResidualGenerated.K3.dimension := ⟨by decide⟩

private theorem entry_of_queries {b : IntegerResidualBlock}
    (G C R : Fin b.dimension → Fin b.dimension → Int)
    (hg : ∀ i j, b.gnum i j = G i j)
    (hc : ∀ i j, b.cnum i j = C i j)
    (hr : ∀ i j, b.rnum i j = R i j) (i j : Fin b.dimension)
    (h : (b.gramMultiplier : Int) * G i j =
      (b.factorSquareMultiplier : Int) *
        (List.ofFn (fun k => C i k * C j k)).sum + R i j) :
    b.EntryIdentity i j := by
  have hdot : (∑ k, b.cnum i k * b.cnum j k) =
      (List.ofFn (fun k => C i k * C j k)).sum := by
    rw [Fin.sum_ofFn]
    exact Finset.sum_congr rfl (fun k _ => by rw [hc, hc])
  unfold IntegerResidualBlock.EntryIdentity
  rw [hg i j, hr i j, hdot]
  exact h

private theorem row_of_queries {b : IntegerResidualBlock}
    (R : Fin b.dimension → Fin b.dimension → Int)
    (hr : ∀ i j, b.rnum i j = R i j) (i : Fin b.dimension)
    (h : (b.commonDenominator : Int) +
      200 * (List.ofFn (fun j => if i = j then 0 else |R i j|)).sum ≤
        200 * R i i) : b.RowDominates i := by
  have hsum : (∑ j, if i = j then 0 else |b.rnum i j|) =
      (List.ofFn (fun j => if i = j then 0 else |R i j|)).sum := by
    rw [Fin.sum_ofFn]
    exact Finset.sum_congr rfl (fun j _ => by rw [hr])
  unfold IntegerResidualBlock.RowDominates
  rw [hsum, hr i i]
  exact h

theorem entry (i j : Index) : IntegerResidualGenerated.K3.EntryIdentity i j := by
  apply entry_of_queries (b := IntegerResidualGenerated.K3)
    gramValues factorValues residualValues gram_query factor_query residual_query i j
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem symmetric (i j : Index) :
    IntegerResidualGenerated.K3.rnum i j = IntegerResidualGenerated.K3.rnum j i := by
  simp only [residual_query]
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem dominates (i : Index) : IntegerResidualGenerated.K3.RowDominates i := by
  apply row_of_queries (b := IntegerResidualGenerated.K3) residualValues residual_query i
  fin_cases i <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K3Queries
