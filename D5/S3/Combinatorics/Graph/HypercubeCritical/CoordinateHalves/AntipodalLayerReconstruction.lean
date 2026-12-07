/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/CoordinateHalves/AntipodalLayerReconstruction
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/HypercubeCritical/CoordinateHalves/AntipodalLayerReconstruction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Algebra.BigOperators.Group.Finset.Basic]
   utility: none
   digest: Reconstruct antipodal layers and complementary differences from the common syndrome. -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel

/-! Omega original.

The two shores of the three-cube are joined by every edge except the four
antipodal pairs. Over characteristic two this geometry gives an exact layer
reconstruction and a second constraint on the differences used in the
equal-cost search for Hong–Wu–Xia Problem 2.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.CoordinateHalves.AntipodalLayerReconstruction

open scoped BigOperators
open Finset

variable {ι M : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup M]

private theorem sum_erase_eq (htwo : ∀ x : M, x + x = 0) (a : ι → M) (i : ι) :
    (∑ j ∈ univ.erase i, a j) = a i + ∑ j, a j := by
  rw [← sum_erase_add univ a (mem_univ i)]
  calc
    _ = (∑ j ∈ univ.erase i, a j) + (a i + a i) := by rw [htwo, add_zero]
    _ = _ := by abel

/-- An even number of paired layers with crown adjacency is reconstructed
from either shore when the local operator is an involution in characteristic two. -/
theorem crown_equations_iff_reconstruct
    (B : M →+ M) (hB : Function.Involutive B) (htwo : ∀ x : M, x + x = 0)
    (heven : Even (Fintype.card ι)) (a b : ι → M) :
    (∀ i, B (a i) = ∑ j ∈ univ.erase i, b j ∧
      B (b i) = ∑ j ∈ univ.erase i, a j) ↔
    ∀ i, b i = B (a i + ∑ j, a j) := by
  constructor
  · intro h i
    rw [← sum_erase_eq htwo a i, ← (h i).2, hB]
  · intro h i
    have hsum : (∑ j, b j) = B (∑ j, a j) := by
      calc
        _ = ∑ j, B (a j + ∑ v, a v) := sum_congr rfl fun j _ => h j
        _ = B (∑ j, (a j + ∑ v, a v)) := (map_sum B _ _).symm
        _ = _ := by
          rw [sum_add_distrib, sum_const, card_univ]
          obtain ⟨k, hk⟩ := heven
          rw [hk, add_nsmul, ← nsmul_add, htwo, nsmul_zero, add_zero]
    refine ⟨?_, ?_⟩
    · rw [sum_erase_eq htwo b i, hsum, h i, ← map_add, add_assoc, htwo, add_zero]
    · rw [h i, hB, sum_erase_eq htwo a i]

/-- In four paired layers, both differences lie on the graph of the local
involution. Their first coordinates differ by the sum of the first shore. -/
theorem complementary_layer_differences
    (B : M →+ M) (hB : Function.Involutive B) (htwo : ∀ x : M, x + x = 0)
    (a b : Fin 4 → M)
    (h : ∀ i, B (a i) = ∑ j ∈ univ.erase i, b j ∧
      B (b i) = ∑ j ∈ univ.erase i, a j) :
    let z := ∑ i, a i
    let d := a 0 + a 1
    b 0 + b 1 = B d ∧ (a 2 + a 3, b 2 + b 3) = (z + d, B (z + d)) := by
  dsimp only
  have heven : Even (Fintype.card (Fin 4)) := by decide
  have hr := (crown_equations_iff_reconstruct B hB htwo heven a b).mp h
  have hpair (i j : Fin 4) : b i + b j = B (a i + a j) := by
    rw [hr i, hr j, ← map_add]
    congr 1
    calc
      _ = (a i + a j) + ((∑ v, a v) + ∑ v, a v) := by abel
      _ = _ := by rw [htwo, add_zero]
  have hlast : (∑ i, a i) + (a 0 + a 1) = a 2 + a 3 := by
    rw [Fin.sum_univ_four]
    calc
      _ = (a 2 + a 3) + ((a 0 + a 1) + (a 0 + a 1)) := by abel
      _ = _ := by rw [htwo, add_zero]
  exact ⟨hpair 0 1, Prod.ext hlast.symm (by rw [hlast, hpair])⟩

end D5.S3.Combinatorics.Graph.HypercubeCritical.CoordinateHalves.AntipodalLayerReconstruction
