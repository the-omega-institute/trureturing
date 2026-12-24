/- GID: D5/S3/Combinatorics/Graph/UniDomination/Machine/PaddingEmission
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Padding Emission for the binary uni-domination reduction. -/

import D5.S3.Combinatorics.Graph.UniDomination.EncodedPadding

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace GraphDomination45946.MachinePadding

open scoped Matrix

/-- The integer coordinates in the three successive point blocks. -/
def integerCoords (q : Nat) : NormalizedPoint q → Fin 3 → Nat
  | .inl (a, b) => ![1, a.val, b.val]
  | .inr (.inl a) => ![0, 1, a.val]
  | .inr (.inr _) => ![0, 0, 1]

theorem cast_integerCoords (q : Nat) (p : NormalizedPoint q) (i : Fin 3) :
    (integerCoords q p i : ZMod q) = normalizedCoords q p i := by
  rcases p with ⟨a,b⟩ | a | a <;> fin_cases i <;> simp [integerCoords, normalizedCoords]

def integerDot (q : Nat) (p r : NormalizedPoint q) : Nat :=
  integerCoords q p 0 * integerCoords q r 0 +
    integerCoords q p 1 * integerCoords q r 1 +
    integerCoords q p 2 * integerCoords q r 2

def polarityCell (q : Nat) (p r : NormalizedPoint q) : Bool :=
  decide (p ≠ r) && decide (integerDot q p r % q = 0)

theorem polarityCell_eq_true (q : Nat) (p r : NormalizedPoint q) :
    polarityCell q p r = true ↔ (normalizedPolarityGraph q).Adj p r := by
  have hcast : (integerDot q p r : ZMod q) =
      normalizedCoords q p ⬝ᵥ normalizedCoords q r := by
    simp [integerDot, dotProduct, Fin.sum_univ_three, Nat.cast_add, Nat.cast_mul, cast_integerCoords]
  simp only [polarityCell, Bool.and_eq_true, decide_eq_true_eq, Nat.dvd_iff_mod_eq_zero.symm]
  change (p ≠ r ∧ q ∣ integerDot q p r) ↔ (p ≠ r ∧ _)
  rw [← ZMod.natCast_eq_zero_iff, hcast]

/-- The split at m and then at m + polarityOrder q, with the native vertex
ordering inside each block. The nested sums exactly match EncodedPadding. -/
def blockAt (m q t : Nat) (i : Fin (paddedOrder m q t)) : PaddedVertex m q t :=
  if h : i.val < m then .inl (.inl ⟨i.val, h⟩)
  else if hq : i.val < m + polarityOrder q then
    .inl (.inr ((normalizedPointEquivFin q).symm ⟨i.val-m, by omega⟩))
  else .inr ⟨i.val-m-polarityOrder q, by have := i.isLt; unfold paddedOrder at this; omega⟩

theorem blockAt_eq (m q t : Nat) (i : Fin (paddedOrder m q t)) :
    blockAt m q t i = (paddedVertexEquivFin m q t).symm i := by
  apply (paddedVertexEquivFin m q t).injective
  rw [Equiv.apply_symm_apply]
  unfold blockAt
  split
  · rfl
  · split
    · rename_i h₀ h₁
      apply Fin.ext
      let j : Fin (polarityOrder q) := ⟨i.val-m, by omega⟩
      change m + ((normalizedPointEquivFin q) ((normalizedPointEquivFin q).symm j)).val = i.val
      rw [Equiv.apply_symm_apply]
      dsimp [j]
      omega
    · apply Fin.ext
      change m + polarityOrder q + (i.val-m-polarityOrder q) = i.val
      omega

/-- A flat point index first runs over the q by q coordinate grid, then
the q points with first coordinate zero, then the final point. -/
def pointCoordsAt (q index : Nat) : Fin 3 → Nat :=
  if index < q*q then ![1, index/q, index%q]
  else if index < q*q+q then ![0, 1, index-q*q]
  else ![0, 0, 1]

theorem pointCoordsAt_eq (q : Nat) (i : Fin (polarityOrder q)) :
    pointCoordsAt q i.val = integerCoords q ((normalizedPointEquivFin q).symm i) := by
  obtain ⟨p, rfl⟩ := (normalizedPointEquivFin q).surjective i
  rw [Equiv.symm_apply_apply]
  rcases p with ⟨x,y⟩ | x | x
  · have hval : (normalizedPointEquivFin q (.inl (x,y))).val =
        (finProdFinEquiv (x,y)).val := by simp [normalizedPointEquivFin]
    rw [hval]
    have hlt := (finProdFinEquiv (x,y)).isLt
    have hback := finProdFinEquiv.symm_apply_apply (x,y)
    have hx : (finProdFinEquiv (x,y)).val / q = x.val := congrArg (fun p : Fin q × Fin q => p.1.val) hback
    have hy : (finProdFinEquiv (x,y)).val % q = y.val := congrArg (fun p : Fin q × Fin q => p.2.val) hback
    simp only [pointCoordsAt, hlt, ite_true, hx, hy, integerCoords]
  · have hval : (normalizedPointEquivFin q (.inr (.inl x))).val = q*q+x.val := by
      simp [normalizedPointEquivFin]
    rw [hval]
    have hx := x.isLt
    have hx' : q*q+x.val < q*q+q := by omega
    simp [pointCoordsAt, Nat.not_lt_of_ge (Nat.le_add_right _ _), hx', integerCoords]
  · have hval : (normalizedPointEquivFin q (.inr (.inr x))).val = q*q+q := by
      simp [normalizedPointEquivFin, show x.val = 0 by have := x.isLt; omega]
    rw [hval]
    have hge : q*q ≤ q*q+q := Nat.le_add_right _ _
    simp [pointCoordsAt, Nat.not_lt_of_ge hge, integerCoords]

/-- The cell interface for row-major emission. Cross-block and isolate cells
are zero, and the input block keeps its original row and column indices. -/
def paddedCell {m : Nat} (A : AdjacencyMatrix m) (q t : Nat)
    (i j : Fin (paddedOrder m q t)) : Bool :=
  match blockAt m q t i, blockAt m q t j with
  | .inl (.inl u), .inl (.inl v) => A.edge u v
  | .inl (.inr u), .inl (.inr v) => polarityCell q u v
  | _, _ => false

theorem paddedCell_eq_edge {m : Nat} (A : AdjacencyMatrix m) (q t : Nat)
    (i j : Fin (paddedOrder m q t)) :
    paddedCell A q t i j = (normalizedPaddingMatrix A q t).edge i j := by
  apply Bool.eq_iff_iff.mpr
  simp only [paddedCell, blockAt_eq, AdjacencyMatrix.edge, normalizedPaddingMatrix,
    AdjacencyMatrix.ofGraph, Equiv.symm_apply_apply, decide_eq_true_eq]
  change _ ↔ (normalizedPaddedGraph A q t).Adj
    ((paddedVertexEquivFin m q t).symm i) ((paddedVertexEquivFin m q t).symm j)
  generalize (paddedVertexEquivFin m q t).symm i = u
  generalize (paddedVertexEquivFin m q t).symm j = v
  rcases u with (u | u) | u <;> rcases v with (v | v) | v <;>
    simp [normalizedPaddedGraph, AdjacencyMatrix.graph, polarityCell_eq_true, AdjacencyMatrix.edge]

/-- Flat row-major emission, with the exact unary header of the public encoding. -/
def emitPadded {m : Nat} (A : AdjacencyMatrix m) (q t : Nat) : List Bool :=
  let n := paddedOrder m q t
  List.replicate n true ++ false :: List.ofFn (fun k : Fin (n*n) =>
    let (i,j) := finProdFinEquiv.symm k
    paddedCell A q t i j)

theorem emitPadded_eq_encode {m : Nat} (A : AdjacencyMatrix m) (q t : Nat) :
    emitPadded A q t = (normalizedPaddingMatrix A q t).encode := by
  unfold emitPadded AdjacencyMatrix.encode
  dsimp only
  apply congrArg (fun bits : Fin (paddedOrder m q t * paddedOrder m q t) → Bool =>
    List.replicate (paddedOrder m q t) true ++ false :: List.ofFn bits)
  funext k
  rcases h : (finProdFinEquiv.symm k :
    Fin (paddedOrder m q t) × Fin (paddedOrder m q t)) with ⟨i,j⟩
  simp only [paddedCell_eq_edge, AdjacencyMatrix.edge]
  have he := finProdFinEquiv.apply_symm_apply k
  rw [h] at he
  simp only [he]

theorem padWord_eq_emitPadded (a d : Nat) (hd : 0 < d)
    (h₁ : 1 < (a : ℚ) / d) (h₄ : (a : ℚ) / d < 4) (word : List Bool) :
    padWord a d hd h₁ h₄ word =
      match AdjacencyMatrix.decode word with
      | none => []
      | some ⟨m,A⟩ => emitPadded A (paddingPrime d m) (paddingIsolates a d m hd h₁ h₄) := by
  cases h : AdjacencyMatrix.decode word with
  | none => simp [padWord, h]
  | some entry =>
    obtain ⟨m, A⟩ := entry
    simp [padWord, h, padMatrix, emitPadded_eq_encode]

end GraphDomination45946.MachinePadding
