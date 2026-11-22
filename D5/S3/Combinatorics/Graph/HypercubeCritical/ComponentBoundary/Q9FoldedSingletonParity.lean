/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Q9FoldedSingletonParity
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Q9FoldedSingletonParity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.ZMod.Basic]
   utility: none
   digest: Singleton neighbours occur in even numbers under every fold of a balanced cubic support. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.BalancedCubeGirth
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9PureBoundaryBinaryTransport

/-! Adding the binary boundary equations at the two endpoints of a fold
cancels the contribution of the fold axis. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9FoldedSingletonParity

open scoped BigOperators
open Finset
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open BalancedCriticalSpectrum (Q IsBalanced flip)
open BalancedCubeComponentBoundary (regular_directions exterior_even)
open Q9PureBoundaryBinaryTransport (adjacency boundary indicator)
open private boundary_indicator from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9PureBoundaryBinaryTransport

/-- The binary sum of the two endpoint values of each transverse neighbouring
fibre, summed over the transverse directions. -/
def foldedNeighborSum (a : Fin 9) (x : Q 9) (f : Q 9 → ZMod 2) : ZMod 2 :=
  ∑ i ∈ univ.erase a, (f (flip x i) + f (flip (flip x i) a))

/-- Adding the closed-neighbourhood equations at both endpoints of the fold
gives zero transverse sum for the folded word. -/
theorem foldedNeighborSum_eq_zero (a : Fin 9) (x : Q 9) (f : Q 9 → ZMod 2)
    (h : boundary f = 0) : foldedNeighborSum a x f = 0 := by
  have hrow (y : Q 9) :
      (∑ i ∈ univ.erase a, f (flip y i)) = f y + f (flip y a) := by
    have hy : f y + (∑ i : Fin 9, f (flip y i)) = 0 := congrFun h y
    rw [← sum_erase_add univ (fun i => f (flip y i)) (mem_univ a), add_left_comm] at hy
    calc
      _ = ((∑ i ∈ univ.erase a, f (flip y i)) + (f y + f (flip y a))) +
          (f y + f (flip y a)) := by rw [add_assoc, ZModModule.add_self, add_zero]
      _ = _ := by rw [hy, zero_add]
  unfold foldedNeighborSum
  rw [sum_add_distrib, hrow x]
  have hcomm : (∑ i ∈ univ.erase a, f (flip (flip x i) a)) =
      ∑ i ∈ univ.erase a, f (flip (flip x a) i) :=
    sum_congr rfl fun i _ => congrArg f (BalancedCubeGirth.flip_comm x i a)
  rw [hcomm, hrow, BalancedCriticalSpectrum.flip_flip, add_comm (f (flip x a)) (f x),
    ZModModule.add_self]

/-- Among the fibres reached by a transverse flip, count those with exactly
one endpoint in the support. -/
def singletonNeighborCount (a : Fin 9) (x : Q 9) (S : Finset (Q 9)) : ℕ :=
  ((univ.erase a).filter fun i =>
    let y := flip x i
    (y ∈ S ∧ flip y a ∉ S) ∨ (y ∉ S ∧ flip y a ∈ S)).card

open Classical in
/-- For every fold axis and every cube vertex, a balanced induced cubic
support has an even number of transverse singleton neighbouring fibres. -/
theorem even_singletonNeighborCount (a : Fin 9) (x : Q 9) (S : Finset (Q 9))
    (hr : ((hypercube 9).induce (S : Set (Q 9))).IsRegularOfDegree 3)
    (hb : IsBalanced S) : Even (singletonNeighborCount a x S) := by
  have hboundary : boundary (indicator S) = 0 := by
    funext y
    change boundary (indicator S) y = 0
    rw [boundary_indicator]
    by_cases hy : y ∈ S
    · simp only [indicator, hy, ↓reduceIte, regular_directions S hr hy]
      decide
    · simp [indicator, hy, (exterior_even S hr hb y hy).natCast_zmod_two]
  have hsum : (singletonNeighborCount a x S : ZMod 2) =
      foldedNeighborSum a x (indicator S) := by
    unfold singletonNeighborCount foldedNeighborSum
    rw [card_filter, Nat.cast_sum]
    apply sum_congr rfl
    intro i _
    by_cases h₀ : flip x i ∈ S <;> by_cases h₁ : flip (flip x i) a ∈ S <;>
      simp [indicator, h₀, h₁, ZModModule.add_self]
  exact ZMod.natCast_eq_zero_iff_even.mp
    (hsum.trans (foldedNeighborSum_eq_zero a x (indicator S) hboundary))

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9FoldedSingletonParity
