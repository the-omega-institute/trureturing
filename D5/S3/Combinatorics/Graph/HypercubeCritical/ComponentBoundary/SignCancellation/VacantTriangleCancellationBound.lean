/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/SignCancellation/VacantTriangleCancellationBound
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/SignCancellation/VacantTriangleCancellationBound
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Algebra.BigOperators.Group.Finset.Basic, mathlib/module/Mathlib.Algebra.Order.BigOperators.Group.Finset]
   utility: none
   digest: A monotone potential bounds all uncovered oriented triangles by the total vacant-row cancellation budget. -/

import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Order.Basic

/-! A global combinatorial bound for the order-102 Huang triangle reduction.
Vertices are ordered by nondecreasing potential, with ties broken arbitrarily.
Every directed triangle has a forward boundary arrow. An uncovered triangle
therefore belongs to a forward incidence finset at a vacant row. The signed
count equation makes the forward count the minority at each such row, so the
finite union bound charges every uncovered triangle to cancellation.
There is no restriction on the number of rows, triangles, or cancellations.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.SignCancellation.VacantTriangleCancellationBound

open scoped BigOperators

variable {Vertex : Type*} [LinearOrder Vertex]

/-- The directed cyclic boundary of the ordered triple `(a, b, c)`. -/
def boundary (triangle : Vertex × Vertex × Vertex) : Finset (Vertex × Vertex) :=
  {(triangle.1, triangle.2.1), (triangle.2.1, triangle.2.2),
    (triangle.2.2, triangle.1)}

/-- The canonical row of a directed edge, forgetting its orientation. -/
def edgeRow (edge : Vertex × Vertex) : Vertex × Vertex :=
  (min edge.1 edge.2, max edge.1 edge.2)

/-- Triangles whose boundary contains the row's forward arrow. -/
def forwardIncidence (triangles : Finset (Vertex × Vertex × Vertex))
    (row : Vertex × Vertex) : Finset (Vertex × Vertex × Vertex) :=
  triangles.filter fun triangle => row ∈ boundary triangle

/-- Triangles whose boundary contains the row's reverse arrow. -/
def backwardIncidence (triangles : Finset (Vertex × Vertex × Vertex))
    (row : Vertex × Vertex) : Finset (Vertex × Vertex × Vertex) :=
  triangles.filter fun triangle => (row.2, row.1) ∈ boundary triangle

/-- Triangles none of whose normalized boundary rows is occupied. -/
def uncoveredTriangles (triangles : Finset (Vertex × Vertex × Vertex))
    (occupied : Finset (Vertex × Vertex)) : Finset (Vertex × Vertex × Vertex) :=
  triangles.filter fun triangle => ∀ edge ∈ boundary triangle, edgeRow edge ∉ occupied

/-- For any finite family of oriented triangles on distinct vertices, the number
of triangles avoiding all occupied rows is at most the sum of the minority
incidence counts on vacant rows. Rows are canonically ascending, contain every
normalized boundary edge, and have signed incidence `F(x) - F(y)` when vacant,
where `F` is monotone in the vertex order. -/
theorem card_uncovered_le_cancellation_budget
    (rows occupied : Finset (Vertex × Vertex))
    (triangles : Finset (Vertex × Vertex × Vertex)) (F : Vertex → ℤ)
    (hrows : ∀ row ∈ rows, row.1 < row.2)
    (hdistinct : ∀ triangle ∈ triangles,
      triangle.1 ≠ triangle.2.1 ∧ triangle.2.1 ≠ triangle.2.2 ∧
        triangle.2.2 ≠ triangle.1)
    (hboundary : ∀ triangle ∈ triangles, ∀ edge ∈ boundary triangle,
      edgeRow edge ∈ rows)
    (hF : Monotone F)
    (hsigned : ∀ row ∈ rows \ occupied,
      ((forwardIncidence triangles row).card : ℤ) -
        ((backwardIncidence triangles row).card : ℤ) = F row.1 - F row.2) :
    (uncoveredTriangles triangles occupied).card ≤
      ∑ row ∈ rows \ occupied,
        min (forwardIncidence triangles row).card
          (backwardIncidence triangles row).card := by
  classical
  have hminority (row : Vertex × Vertex) (hrow : row ∈ rows \ occupied) :
      (forwardIncidence triangles row).card ≤
        (backwardIncidence triangles row).card := by
    have horder := hrows row (Finset.mem_sdiff.mp hrow).1
    have hmon := hF horder.le
    have hcount := hsigned row hrow
    omega
  have hcover : uncoveredTriangles triangles occupied ⊆
      (rows \ occupied).biUnion (forwardIncidence triangles) := by
    intro triangle htriangle
    obtain ⟨ht, hunoccupied⟩ := Finset.mem_filter.mp htriangle
    obtain ⟨edge, hedge, hforward⟩ :
        ∃ edge ∈ boundary triangle, edge.1 < edge.2 := by
      rcases lt_or_gt_of_ne (hdistinct triangle ht).1 with hab | hba
      · exact ⟨(triangle.1, triangle.2.1), by simp [boundary], hab⟩
      · by_cases hbc : triangle.2.1 < triangle.2.2
        · exact ⟨(triangle.2.1, triangle.2.2), by simp [boundary], hbc⟩
        · exact ⟨(triangle.2.2, triangle.1), by simp [boundary],
            (le_of_not_gt hbc).trans_lt hba⟩
    have hnormalize : edgeRow edge = edge := by
      simp only [edgeRow, min_eq_left hforward.le, max_eq_right hforward.le]
    have hrow : edge ∈ rows := by
      simpa only [hnormalize] using hboundary triangle ht edge hedge
    have hvacant : edge ∈ rows \ occupied := by
      refine Finset.mem_sdiff.mpr ⟨hrow, ?_⟩
      simpa only [hnormalize] using hunoccupied edge hedge
    exact Finset.mem_biUnion.mpr
      ⟨edge, hvacant, Finset.mem_filter.mpr ⟨ht, hedge⟩⟩
  calc
    (uncoveredTriangles triangles occupied).card ≤
        ((rows \ occupied).biUnion (forwardIncidence triangles)).card :=
      Finset.card_le_card hcover
    _ ≤ ∑ row ∈ rows \ occupied, (forwardIncidence triangles row).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ row ∈ rows \ occupied,
        min (forwardIncidence triangles row).card
          (backwardIncidence triangles row).card := by
      exact Finset.sum_le_sum fun row hrow => le_min le_rfl (hminority row hrow)

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.SignCancellation.VacantTriangleCancellationBound
