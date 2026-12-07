/- GID: D5/S3/Geometry/AngularReadouts/ThreeLiteralOrderedGraph
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ThreeLiteralOrderedGraph
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A computable occurrence ordering and dense signed adjacency table realize both the satisfying-count and marked polynomial identities. -/
import D5.S3.Geometry.AngularReadouts.ThreeLiteralSymbolicPermanent
import Mathlib.Logic.Equiv.Fin.Basic

namespace D5.S3.Geometry.AngularReadouts.ThreeLiteralOrderedGraph
open ThreeLiteralWireContraction ThreeLiteralSourceMatrix ThreeLiteralGraphCount ThreeLiteralClauseFactors
open ThreeLiteralWitnessPolynomial ThreeLiteralSymbolicPermanent
set_option autoImplicit false
variable {n m : ℕ}

private def positions (m : ℕ) : List (Occ m) :=
  (List.finRange (m*3)).map finProdFinEquiv.symm

def occurrences (F : Formula n m) (p : Lit n) := (positions m).filter fun o => decide (F o = p)

private theorem contains (F : Formula n m) (o : Occ m) (p : Lit n) :
    o ∈ occurrences F p ↔ F o = p := by
  have mem : o ∈ positions m :=
    List.mem_map.mpr ⟨finProdFinEquiv o,List.mem_finRange _,Equiv.symm_apply_apply _ _⟩
  simp [occurrences,mem]

private def index (F : Formula n m) (p : Lit n) :
    {o : Occ m // F o = p} ≃ Fin (occurrences F p).length :=
  (Equiv.subtypeEquivRight (fun o => (contains F o p).symm)).trans
    (List.Nodup.getEquiv (occurrences F p) (by
      apply List.Nodup.filter
      exact (List.nodup_finRange _).map finProdFinEquiv.symm.injective)).symm

/-- Scan in clause order, then position order. An occurrence is placed at its index
in the list filtered for its variable and polarity. -/
def layout (F : Formula n m) : Layout n m where
  len p := (occurrences F p).length
  slot := (Equiv.sigmaFiberEquiv F).symm.trans (Equiv.sigmaCongrRight (index F))

def number (n m : ℕ) : Vertex n m ≃ Fin (n+m*7) :=
  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv

/-- Dense, variable-first and then clause-major integer adjacency. -/
def table (F : Formula n m) : Matrix (Fin (n+m*7)) (Fin (n+m*7)) ℤ := Matrix.of fun i j =>
  adjacency (layout F) ((number n m).symm i) ((number n m).symm j)

theorem ordered_count (F : Formula n m) :
    (table F).permanent = (12 : ℤ)^m * Fintype.card {a : Assignment n // (toCNF F).eval a = true} := by
  classical
  have reindex := matching_reindex (number n m).symm (number n m).symm
    (fun i j => adjacency (layout F) i j)
  calc
    _ = (adjacency (layout F)).permanent := reindex.symm
    _ = _ := by
      rw [graph_contraction,contraction_count]
      congr 2
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun a => (eval_iff F a).symm)

theorem ordered_symbolic (F : Formula n m) :
    (symbolic (layout F)).permanent = (12 : Poly n)^m * witnesses F := by
  exact (symbolic_contraction _).trans (marked_layout (layout F))

end D5.S3.Geometry.AngularReadouts.ThreeLiteralOrderedGraph
