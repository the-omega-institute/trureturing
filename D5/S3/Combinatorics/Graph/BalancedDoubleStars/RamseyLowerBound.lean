/- GID: D5/S3/Combinatorics/Graph/BalancedDoubleStars/RamseyLowerBound
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/BalancedDoubleStars/RamseyLowerBound
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling]
   utility: none
   digest: The sixteen-class coloring gives a balanced Ramsey ratio lower bound. -/

module

public import D5.S3.Combinatorics.Graph.BalancedDoubleStars.RamseyLimit
public import D5.S3.Combinatorics.Graph.DoubleStars.StarDominantThreeColor

/-!
# A lower bound for the balanced double-star Ramsey ratio

The residue classes of the Greenwood–Gleason coloring give two full classes
of unavailable leaves for every center edge that omits a color. This gives
an integer lower bound on the forcing threshold and a real lower bound on
the limit in Khamseh–Safareh, arXiv:2612.18292v1, Problem 9.2.
-/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.BalancedDoubleStars

open Finset Filter SimpleGraph
open scoped Topology
open D5.S3.Combinatorics.Graph.DoubleStars (exists_coloring_common_neighbors)

private theorem exists_coloring_avoids_balanced {a n q : Nat} (hroom : 16 * q ≤ n)
    (hslack : n < 2 * a + 2 + 2 * q) :
    ∃ χ : TopEdgeLabeling (Fin n) (Fin 3), ¬ HasCopy a χ := by
  classical
  obtain ⟨χ, hcommon⟩ := exists_coloring_common_neighbors n q hroom
  refine ⟨χ, ?_⟩
  intro hcopy
  obtain ⟨c, x, y, hxy, _, _, hleaves⟩ := (hasCopy_iff_leaf_counts χ).mp hcopy
  let G := χ.labelGraph c
  obtain ⟨W, hWcard, hW⟩ := hcommon c x y hxy
  have hxW : x ∉ W := fun hx => (hW x hx).1.ne rfl
  have hyW : y ∉ W := fun hy => (hW y hy).2.ne rfl
  let L := availableLeaves Gᶜ x y ∪ availableLeaves Gᶜ y x
  have hdisjoint : Disjoint L (insert x (insert y W)) := by
    rw [Finset.disjoint_left]
    intro z hz hother
    rcases mem_insert.mp hother with rfl | hother
    · simp [L, availableLeaves] at hz
    rcases mem_insert.mp hother with rfl | hzW
    · simp [L, availableLeaves] at hz
    obtain ⟨hxz, hyz⟩ := hW z hzW
    change G.Adj x z at hxz
    change G.Adj y z at hyz
    simp [L, availableLeaves, SimpleGraph.compl_adj, hxz, hyz] at hz
  have hbound := card_le_univ (s := L ∪ insert x (insert y W))
  have hxinsert : x ∉ insert y W := by simp [hxy.ne, hxW]
  rw [card_union_of_disjoint hdisjoint, card_insert_of_notMem hxinsert,
    card_insert_of_notMem hyW, hWcard, Fintype.card_fin] at hbound
  change 2 * a ≤ L.card at hleaves
  omega

/-- For every balanced leaf count at least seven, the sixteen-class coloring
avoids the target at one vertex below this lower bound. -/
theorem ramsey_ge_sixteen_class (a : Nat) (ha : 7 ≤ a) :
    2 * a + 2 + 2 * ((2 * a + 1) / 14) ≤ ramsey a := by
  let q := (2 * a + 1) / 14
  let n := 2 * a + 1 + 2 * q
  have hq : 0 < q := by
    dsimp [q]
    omega
  have hroom : 16 * q ≤ n := by
    dsimp [q, n]
    omega
  have horder : n = 2 * a + 2 + (2 * q - 1) := by
    dsimp [n]
    omega
  obtain ⟨χ, havoid⟩ := exists_coloring_avoids_balanced (a := a) hroom (by omega)
  by_contra! h
  have hforces : ramsey a ≤ n := by dsimp [n, q]; omega
  exact havoid (ramsey_le_iff_forces.mp hforces χ)

/-- The sixteen-class lower bound gives a lower endpoint for the supremum
in the convergence theorem for balanced double stars. -/
theorem sixteen_sevenths_le_ramsey_ratio_sup :
    (16 : ℝ) / 7 ≤ sSup ((fun m : Nat => (↑(ramsey (m - 1) - 1) : ℝ) / m) '' Set.Ici 2) := by
  apply ge_of_tendsto ramsey_ratio_tendsto
  filter_upwards [eventually_ge_atTop (7 : Nat)] with a ha
  have h := ramsey_ge_sixteen_class a ha
  have hscaled : 16 * a ≤ 7 * ramsey a := by omega
  have hreal : (16 : ℝ) * (a : ℝ) ≤ 7 * (ramsey a : ℝ) := by exact_mod_cast hscaled
  apply (le_div_iff₀ (show 0 < (a : ℝ) by exact_mod_cast (show 0 < a by omega))).mpr
  linarith

end D5.S3.Combinatorics.Graph.BalancedDoubleStars
