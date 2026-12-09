/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantPaletteWitnesses
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantPaletteWitnesses
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Every winner and every terminal pair of the copy link admits a half-integral nonnegative extension or a signed integer extension in the respective mode. Finite certificates specify the four vertex states; all slack entries are computed. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantPaletteLink

namespace D5.S3.Geometry.AngularReadouts.KleinOctantPaletteWitnesses
open KleinOctantPaletteLink ExactOneRookBlocks
set_option autoImplicit false

/-- Half mode stores twice the rational value; signed mode stores the integer value itself. -/
def scale (half : Bool) : ℤ := if half then 2 else 1
abbrev End (half : Bool) := Fin (if half then 3 else 2)
def endVal {half : Bool} (u : End half) : ℤ := u.val
def inBox (half : Bool) (x : ℤ) := (if half then 0 else -1) ≤ x ∧ x≤scale half
def good {v m : ℕ} (half : Bool) (F : Formula v m) (z : Fin v → ℤ) :=
  (∀ x, inBox half (z x)) ∧ ∀ c, z (F c 0)+z (F c 1)+z (F c 2)=scale half
def fixed {v m : ℕ} (half : Bool) (F : Formula v m) (z : Fin v → ℤ) (c : Fin m) (j : Fin 3) :=
  ∀ i, z (F c i)=if i=j then scale half else 0

private abbrev Quad := Fin 6 × Fin 6 × Fin 6 × Fin 6
private def coordinates : Fin 6 → Color → ℤ := ![![0,0,2],![0,1,1],![0,2,0],![1,0,1],![1,1,0],![2,0,0]]
private def realize (half : Bool) (g : Quad) : Fin 29 → ℤ :=
  let h (v : Vertex) := (![g.1,g.2.1,g.2.2.1,g.2.2.2] : Vertex → Fin 6) v
  let f (v i) := if half then coordinates (h v) i else coordinates (h v) i / 2
  pack f (fun e => scale half-f (forbid e).1 (forbid e).2.2-f (forbid e).2.1 (forbid e).2.2) ∘ reorder

/-- In vertex order, each entry selects a row of the six-state coordinate table. -/
private def pairs : (half : Bool) → End half → End half → Quad
  | false => ![![(0,0,5,5),(0,0,5,0)],
     ![(0,0,0,5),(0,0,0,0)]]
  | true => ![![(3,1,3,3),(3,1,3,1),(1,1,5,1)],
     ![(3,1,1,3),(0,4,4,4),(1,1,3,1)],
     ![(1,1,1,5),(1,1,1,3),(1,1,1,1)]]

private def winners : Bool → Fin 21 → Fin 3 → Quad
  | false => ![![(5,0,0,0),(2,0,0,0),(0,0,0,0)],
     ![(0,5,0,0),(0,2,0,0),(0,0,0,0)],
     ![(0,0,5,0),(0,0,2,0),(0,0,0,0)],
     ![(0,0,0,5),(0,0,0,2),(0,0,0,0)],
     ![(5,0,0,0),(0,5,0,0),(0,0,0,0)],
     ![(2,0,0,0),(0,2,0,0),(0,0,0,0)],
     ![(0,2,0,0),(2,0,0,0),(2,2,0,0)],
     ![(5,0,0,0),(0,0,5,0),(0,0,0,0)],
     ![(2,0,0,0),(0,0,2,0),(0,0,0,0)],
     ![(0,0,2,0),(2,0,0,0),(2,0,2,0)],
     ![(5,0,0,0),(0,0,0,5),(0,0,0,0)],
     ![(2,0,0,0),(0,0,0,2),(0,0,0,0)],
     ![(0,0,0,2),(2,0,0,0),(2,0,0,2)],
     ![(0,5,0,0),(0,0,5,0),(0,0,0,0)],
     ![(0,2,0,0),(0,0,2,0),(0,0,0,0)],
     ![(0,0,2,0),(0,2,0,0),(0,2,2,0)],
     ![(0,5,0,0),(0,0,0,5),(0,0,0,0)],
     ![(0,2,0,0),(0,0,0,2),(0,0,0,0)],
     ![(0,0,0,2),(0,2,0,0),(0,2,0,2)],
     ![(0,0,5,0),(0,0,0,5),(0,0,0,0)],
     ![(0,0,2,0),(0,0,0,2),(0,0,0,0)]]
  | true => ![![(5,1,1,1),(2,3,3,3),(0,4,4,4)],
     ![(1,5,1,1),(3,2,3,3),(4,0,4,4)],
     ![(1,1,5,1),(3,3,2,3),(2,5,0,0)],
     ![(1,1,1,5),(3,3,3,2),(2,5,0,0)],
     ![(5,1,1,1),(1,5,1,1),(1,1,1,1)],
     ![(2,3,3,3),(3,2,3,3),(3,3,1,1)],
     ![(0,4,4,4),(4,0,4,4),(2,5,0,0)],
     ![(5,1,1,1),(1,1,5,1),(1,1,1,1)],
     ![(2,3,3,3),(3,3,2,3),(3,1,3,1)],
     ![(0,4,4,4),(2,5,0,0),(4,0,4,4)],
     ![(5,1,1,1),(1,1,1,5),(1,1,1,1)],
     ![(2,3,3,3),(3,3,3,2),(3,1,1,3)],
     ![(0,4,4,4),(2,5,0,0),(4,0,4,4)],
     ![(1,5,1,1),(1,1,5,1),(1,1,1,1)],
     ![(3,2,3,3),(3,3,2,3),(1,3,3,1)],
     ![(4,0,4,4),(2,5,0,0),(0,4,4,4)],
     ![(1,5,1,1),(1,1,1,5),(1,1,1,1)],
     ![(3,2,3,3),(3,3,3,2),(1,3,1,3)],
     ![(4,0,4,4),(2,5,0,0),(0,4,4,4)],
     ![(1,1,5,1),(1,1,1,5),(1,1,1,1)],
     ![(3,3,2,3),(3,3,3,2),(1,1,3,3)]]

theorem pair (half : Bool) (u v : End half) : ∃ z, good half link z ∧ z 0=endVal u ∧ z 18=endVal v := by
  refine ⟨realize half (pairs half u v),?_⟩
  revert u v; cases half <;> unfold good inBox <;> decide +kernel

theorem winner (half : Bool) (c : Fin 21) (j : Fin 3) :
    ∃ (u v : End half) (z : Fin 29 → ℤ), good half link z ∧ z 0=endVal u ∧ z 18=endVal v ∧ fixed half link z c j := by
  let z := realize half (winners half c j)
  refine ⟨⟨(z 0).toNat % (if half then 3 else 2),Nat.mod_lt _ (by cases half <;> decide)⟩,
    ⟨(z 18).toNat % (if half then 3 else 2),Nat.mod_lt _ (by cases half <;> decide)⟩,z,?_⟩
  dsimp only [z]; revert c j; cases half <;> unfold good inBox fixed <;> decide +kernel

end D5.S3.Geometry.AngularReadouts.KleinOctantPaletteWitnesses
