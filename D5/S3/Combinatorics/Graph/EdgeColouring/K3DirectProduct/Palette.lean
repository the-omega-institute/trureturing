/- GID: D5/S3/Combinatorics/Graph/EdgeColouring/K3DirectProduct/Palette
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/EdgeColouring/K3DirectProduct/Palette
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A palette lower bound and a six-color total coloring for three columns. -/

import D5.S3.Combinatorics.Graph.EdgeColouring.K3DirectProduct.Foundations
import D5.S3.Combinatorics.Graph.EdgeColouring.OddLexCycle.CycleTemplate

/-! The degree obstruction for the direct product and its sharp three-column case. -/

namespace K3DirectProduct

open SimpleGraph OddLexCycle

/-- Every AVD total coloring of the direct product requires at least twice the number of columns. -/
theorem avd_lower_bound {n q : ℕ} (hn : 3 ≤ n)
    (hc : AVDColorable (directProduct n) q) : 2 * n ≤ q := by
  let _ : NeZero n := ⟨by omega⟩
  let _ : Fact (1 < n) := ⟨by omega⟩
  let u : Fin 3 × ZMod n := (1, 1)
  let v : Fin 3 × ZMod n := (0, 0)
  have h : (directProduct n).Adj u v :=
    ⟨show (1 : Fin 3) ≠ 0 by decide, one_ne_zero⟩
  have hq := avd_adjacent_degree_lower_bound h
    ((directProduct_degree u).trans (directProduct_degree v).symm) hc
  rw [directProduct_degree] at hq
  omega

private abbrev Vertex := Fin 3 × ZMod 3

private def rowColor (i : Fin 3) : Fin 6 := i.castAdd 3

def columnColor (j : ZMod 3) : Fin 6 := Fin.natAdd 3 j

/-- Agreeing cyclic directions use the third row's color. Opposing directions use
the third column's color. The value on a nonedge is immaterial. -/
private def edgeColor (x y : Vertex) : Fin 6 :=
  if (directProduct 3).Adj x y then
    if y.1 = x.1 + 1 ↔ y.2 = x.2 + 1 then
      rowColor (-(x.1 + y.1))
    else
      columnColor (-(x.2 + y.2))
  else 0

/-- A proper total coloring of the three-by-three product in the native carrier. -/
def threeTotal : Total (directProduct 3) (Fin 6) :=
  Total.ofNeighbors _ (Coloring.mk (fun x => rowColor x.1) (by
    have check : ∀ x y : Vertex, (directProduct 3).Adj x y →
        rowColor x.1 ≠ rowColor y.1 := by decide
    exact fun {_ _} h => check _ _ h))
    edgeColor (by decide)
    (by
      have check : ∀ x y z : Vertex, (directProduct 3).Adj x y →
          (directProduct 3).Adj x z → edgeColor x y = edgeColor x z → y = z := by decide
      intro x y hy z hz he
      exact check x y z hy hz he)
    (by
      have check : ∀ x y : Vertex, (directProduct 3).Adj x y →
          rowColor x.1 ≠ edgeColor x y := by decide
      exact fun {_ _} h => check _ _ h)

/-- Each vertex sees exactly the five colors other than its column color. -/
theorem threeTotal_colors (x : Fin 3 × ZMod 3) :
    threeTotal.colors x = ({columnColor x.2} : Set (Fin 6))ᶜ := by
  have check : ∀ (x : Vertex) (a : Fin 6),
      (a = rowColor x.1 ∨ ∃ y : Vertex, (directProduct 3).Adj x y ∧ edgeColor x y = a) ↔
        a ≠ columnColor x.2 := by decide
  unfold threeTotal
  refine (Total.colors_ofNeighbors _ _ _ _ _ (fun h => threeTotal.incident h) x).trans ?_
  exact Set.ext (check x)

/-- The exceptional three-column product attains the necessary palette size. -/
theorem avd_three : AVDColorable (directProduct 3) 6 := by
  refine ⟨threeTotal, ?_⟩
  intro x y h he
  rw [threeTotal_colors, threeTotal_colors] at he
  have hcol := Set.singleton_injective (compl_injective he)
  exact h.2 (Fin.natAdd_injective 3 3 hcol)

end K3DirectProduct
