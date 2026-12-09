/- GID: D5/S3/Combinatorics/Poset/PreorderPolytope/VertexWords
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Poset/PreorderPolytope/VertexWords
   mirror-E: none(waiver:symbolic-preorder-polytope-proof)
   anchors: []
   utility: none
   digest: Read a canonical column word from an extreme point and reconstruct the point. -/

import D5.S3.Combinatorics.Poset.PreorderPolytope.ColumnWords
import Mathlib.Logic.Equiv.Fin.Basic

namespace ClarkeDavisHigashitani

/-- The vertices in Remark 4.4, with the inequalities of Definition 1.1. -/
abbrev Vertices (n : ℕ) :=
  ↥((Q : Set (Grid n → ℝ)).extremePoints ℝ)

def gridPoints (n : ℕ) : List (Grid n) :=
  (List.finRange (n * 2)).map finProdFinEquiv.symm

theorem gridPoints_nodup (n : ℕ) : (gridPoints n).Nodup :=
  (List.nodup_finRange _).map finProdFinEquiv.symm.injective

@[simp] theorem mem_gridPoints {n : ℕ} (p : Grid n) : p ∈ gridPoints n := by
  exact List.mem_map.mpr ⟨finProdFinEquiv p, List.mem_finRange _, finProdFinEquiv.symm_apply_apply p⟩

/-- Form the tight-normal weights, sort the positive boxes, discard steps
that add no boxes, and classify and normalize the surviving moves. -/
noncomputable def vertexMoves {n : ℕ} (x : Grid n → ℝ) : List (Move n) :=
  normalize (movesOf 0 0 (prune ∅ (sortPositive (exposureWeights x) (gridPoints n))))

theorem vertexMoves_spec {n : ℕ} {x : Grid n → ℝ}
    (hx : x ∈ (Q : Set (Grid n → ℝ)).extremePoints ℝ) :
    Canonical false 0 0 (vertexMoves x) ∧ rowVector 0 0 (vertexMoves x) = x := by
  let w := exposureWeights x
  let ps := sortPositive w (gridPoints n)
  let g := greedy ∅ ps
  have hg : g ∈ Q := greedy_feasible ps
  have hmax : objective w x ≤ objective w g := by
    apply greedy_maximizes_ordered w x hx.1 ps
    · exact sortPositive_nodup _ (gridPoints_nodup n)
    · exact sortPositive_decreasing _ _
    · intro p
      simp [ps]
  have ht := exposureWeights_spec hx g hg
  have hgx : g = x := ht.2 (le_antisymm ht.1 hmax)
  obtain ⟨hpr, hgreedy⟩ := prune_spec ∅ lower_empty ps
  have hpr' : Strict (cells n 0 0) (prune ∅ ps) := by simpa using hpr
  obtain ⟨hvalid, hmap⟩ := movesOf_spec le_rfl (Nat.zero_le n) hpr'
  obtain ⟨hcan, hnorm⟩ := normalize_spec hvalid
  refine ⟨hcan, hnorm.trans ?_⟩
  rw [rowVector_eq_greedy le_rfl (Nat.zero_le n) hvalid, hmap, cells_zero, hgreedy]
  exact hgx

noncomputable def vertexToMoves {n : ℕ} (x : Vertices n) : CanonicalMoves n :=
  ⟨vertexMoves x.val, (vertexMoves_spec x.property).1⟩

noncomputable def movesToVertex {n : ℕ} (ms : CanonicalMoves n) : Vertices n :=
  ⟨rowVector 0 0 ms.val, rowVector_extreme ms.property.valid⟩

@[simp] theorem movesToVertex_vertexToMoves {n : ℕ} (x : Vertices n) :
    movesToVertex (vertexToMoves x) = x :=
  Subtype.ext (vertexMoves_spec x.property).2

@[simp] theorem vertexToMoves_movesToVertex {n : ℕ} (ms : CanonicalMoves n) :
    vertexToMoves (movesToVertex ms) = ms := by
  apply Subtype.ext
  exact canonical_rowVector_injective le_rfl (Nat.zero_le n)
    (vertexToMoves (movesToVertex ms)).property ms.property
    (vertexMoves_spec (movesToVertex ms).property).2

/-- Encode the real extreme point by the marks of its canonical chain. -/
noncomputable def encodeVertex {n : ℕ} (x : Vertices n) : Words n :=
  encodeMoves (vertexToMoves x)

/-- Decode the accepted word into row moves, then assign their ideal increments. -/
noncomputable def decodeVertex {n : ℕ} (w : Words n) : Vertices n :=
  movesToVertex (decodeWord w)

theorem decode_encodeVertex {n : ℕ} (x : Vertices n) :
    decodeVertex (encodeVertex x) = x := by
  simp only [encodeVertex, decodeVertex, decode_encodeMoves, movesToVertex_vertexToMoves]

theorem encode_decodeVertex {n : ℕ} (w : Words n) :
    encodeVertex (decodeVertex w) = w := by
  simp only [encodeVertex, decodeVertex, vertexToMoves_movesToVertex, encode_decodeWord]

/-- The explicit extreme-point side of the bijection in Remark 4.4. -/
noncomputable def vertexWordEquiv (n : ℕ) :
    ↥((Q : Set ((Fin n × Fin 2) → ℝ)).extremePoints ℝ) ≃
      {ws : List Symbol // ws.length = n ∧ Accept false ws} where
  toFun := encodeVertex
  invFun := decodeVertex
  left_inv := decode_encodeVertex
  right_inv := encode_decodeVertex

theorem encodeVertex_zero (x : Vertices 0) : (encodeVertex x).val = [] :=
  List.length_eq_zero_iff.mp (encodeVertex x).property.1

theorem decodeVertex_zero (w : Words 0) : (decodeVertex w).val = 0 := by
  funext p
  exact Fin.elim0 p.1

end ClarkeDavisHigashitani
