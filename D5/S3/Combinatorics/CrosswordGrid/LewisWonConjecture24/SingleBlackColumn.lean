/- GID: D5/S3/Combinatorics/CrosswordGrid/LewisWonConjecture24/SingleBlackColumn
   generality: I
   mirror-B: none(waiver:covered-by-lewis-won-conjecture-2-4-blueprint)
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Transfer the single-black geometry to columns by transposition. -/

import D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.Definitions
import D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.SingleBlackGeometry

namespace D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24
open D5.S3.Combinatorics.CrosswordRookCounts

variable {n : ℕ} {W : Finset (Cell n)}

def transposeGrid (W : Finset (Cell n)) : Finset (Cell n) :=
  W.map (Equiv.prodComm (Fin n) (Fin n)).toEmbedding

@[simp] private theorem mem_transposeGrid {i j : Fin n} :
    (i, j) ∈ transposeGrid W ↔ (j, i) ∈ W := by
  rw [transposeGrid, Finset.mem_map_equiv]
  rfl

@[simp] private theorem transposeGrid_transposeGrid (W : Finset (Cell n)) :
    transposeGrid (transposeGrid W) = W := by
  ext ⟨i, j⟩
  simp

@[simp] private theorem transpose_ordinaryRow (W : Finset (Cell n)) (i : Fin n) :
    OrdinaryRow (transposeGrid W) i ↔ OrdinaryCol W i := by
  simp [OrdinaryRow, OrdinaryCol]

@[simp] private theorem transpose_ordinaryCol (W : Finset (Cell n)) (i : Fin n) :
    OrdinaryCol (transposeGrid W) i ↔ OrdinaryRow W i := by
  simp [OrdinaryRow, OrdinaryCol]

@[simp] private theorem transpose_ordinaryCols (W : Finset (Cell n)) :
    ordinaryCols (transposeGrid W) = ordinaryRows W := by
  ext i
  simp

end D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24
