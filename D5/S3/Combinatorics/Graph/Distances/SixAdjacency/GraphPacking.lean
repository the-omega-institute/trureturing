/- GID: D5/S3/Combinatorics/Graph/Distances/SixAdjacency/GraphPacking
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Distances/SixAdjacency/GraphPacking
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Count transverse blocks remaining when a recursive packing is applied to the graph copies. -/

module

public import D5.S3.Combinatorics.Graph.Distances.SixAdjacency.RecursivePacking
public import D5.S3.Combinatorics.Graph.Distances.SixAdjacency.TransverseBlocks
import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

open D5.S3.Combinatorics.Graph.Distances.SixAdjacency.BlockGraph

namespace D5.S3.Combinatorics.Graph.Distances.SixAdjacency.Packing

namespace FourPacking

theorem inter_card_le_one {V : Type} [DecidableEq V] (P : FourPacking V)
    {b c : P.Index} (hbc : b ≠ c) : (P.blocks b ∩ P.blocks c).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x hx y hy
  by_contra hxy
  exact hbc (P.shared_pair hxy (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hy).1
    (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hy).2)

end FourPacking

noncomputable def depthPackingOn (V : Type) [Fintype V] (d : ℕ) : FourPacking V :=
  (depthPacking d (Fintype.card V)).map (Fintype.equivFin V).symm.toEmbedding

private theorem depthPackingOn_uncovered (V : Type) [Fintype V] (d : ℕ) :
    ((depthPackingOn V d).uncovered.card : ℚ) ≤
      7 * d * Fintype.card V + (Fintype.card V : ℚ)^2 / (2 * 4^d) := by
  let n := Fintype.card V
  have h := (depthPackingOn V d).uncovered_add_covered
  have hf := (depthPacking d n).uncovered_add_covered
  rw [Fintype.card_fin] at hf
  have heq : (depthPackingOn V d).uncovered.card = (depthPacking d n).uncovered.card := by
    change (depthPackingOn V d).uncovered.card + 6 * (depthPacking d n).count = n.choose 2 at h
    omega
  rw [heq]
  exact depthPacking_uncovered d n

theorem oldPacking_for_depth (ι : Type) [DecidableEq ι] [Fintype ι] (d : ℕ) :
    D5.S3.Combinatorics.Graph.Distances.SixAdjacency.BlockGraph.Packing (depthPackingOn (Old ι) d).blocks := by
  intro b c hbc
  exact (depthPackingOn (Old ι) d).inter_card_le_one hbc

theorem keptOldPacking_finite_bound (ι : Type) [DecidableEq ι] [Fintype ι] (d : ℕ) :
    let P := depthPackingOn (Old ι) d
    let _ : Fintype P.Index := P.finite
    ((9 * Fintype.card ι).choose 2 : ℚ) ≤
      6 * (transverseBlocks P.blocks).card
      + 216 * Fintype.card ι + 7 * d * (9 * Fintype.card ι)
      + (9 * Fintype.card ι : ℚ)^2 / (2 * 4^d) := by
  classical
  let P := depthPackingOn (Old ι) d
  let _ := P.finite
  have hv : Fintype.card (Old ι) = 9 * Fintype.card ι := by
    simp [Old, Fintype.card_prod, Nat.mul_comm]
  have h := depthPackingOn_uncovered (Old ι) d
  rw [hv] at h
  push_cast at h
  have hs := P.uncovered_add_covered
  rw [hv] at hs
  have hsQ : (P.uncovered.card : ℚ) + 6 * P.count = ((9 * Fintype.card ι).choose 2 : ℚ) := by
    exact_mod_cast hs
  have hl := discarded_blocks_bound P.blocks (oldPacking_for_depth ι d)
  have hlQ : (P.count : ℚ) ≤ (transverseBlocks P.blocks).card + 36 * Fintype.card ι := by
    exact_mod_cast hl
  change (P.uncovered.card : ℚ) ≤ _ at h
  change _ ≤ 6 * ((transverseBlocks P.blocks).card : ℚ) + _ + _ + _
  linarith

end D5.S3.Combinatorics.Graph.Distances.SixAdjacency.Packing
