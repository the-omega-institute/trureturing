/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/CachedQueries
   generality: I
   mirror-B: none(waiver:Internal FiniteResidualCertificates/CachedQueries definitions or conditional support imported on the Consumer proof path; no independent exposition claim.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: none
   digest: Parameterized definitions and conditional proof composition; no fixed numerical certificate is asserted by this source role. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.DirectResidualInt
import Mathlib.Algebra.BigOperators.Fin

/- Existing exact cached-query composition, shared by the residual certificate consumers. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.CachedQueries

theorem entry_of_queries {b : IntegerResidualBlock}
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

theorem row_of_queries {b : IntegerResidualBlock}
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

end PauliDirectGramDraft.FiniteResidualCertificates.CachedQueries
