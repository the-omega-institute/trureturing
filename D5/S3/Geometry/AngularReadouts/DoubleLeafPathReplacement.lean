/- GID: D5/S3/Geometry/AngularReadouts/DoubleLeafPathReplacement
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/DoubleLeafPathReplacement
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Five uniform physical edge blocks with two shared private residues have exactly two completions on each of the three allowed displacements of a repeated nonzero step. -/
import D5.S3.Geometry.AngularReadouts.SixFrameResidueLifts
import D5.S3.Geometry.AngularReadouts.UniformSupportCatalog

namespace D5.S3.Geometry.AngularReadouts.DoubleLeafPathReplacement
open TwoStepLiftMultiplicity SixFrameResidueLifts GapStarEdges PartialSlotFeasibility FreeSlotPolynomial
set_option autoImplicit false

private def name (a : Fin 5) : Name := ⟨(0,⟨a.val,by omega⟩),by decide +revert⟩
abbrev Pair := Fin 5 × Fin 5

/-- The five edges are x-u, u-y, x-v, v-y and u-v, in that order. -/
def template : Fin 5 → Fin 5 → Pair := ![
  ![(0,0),(0,0),(0,0),(0,0),(0,0)],
  ![(0,4),(1,4),(1,2),(0,1),(1,3)],
  ![(0,4),(2,3),(2,4),(0,2),(1,2)],
  ![(0,4),(1,3),(1,3),(2,3),(3,4)],
  ![(0,4),(1,4),(0,4),(1,4),(0,1)]]

def magnitude (a : Z) : Fin 5 := ⟨min a.val (9-a.val), by have := a.isLt; omega⟩
def names (a : Z) (i : Fin 5) : Names :=
  let p := template (magnitude a) i
  (some (name p.1),some (name p.2))

def sources (u v : Z) : Fin 5 → Z := ![0,u,0,v,u]
def sinks (z u v : Z) : Fin 5 → Z := ![u,z,v,z,v]

/-- v and u are measured relative to the original left endpoint. -/
def good (a z : Z) (uv : Z × Z) : Bool :=
  decide (∀ i : Fin 5, permits (names a i) (sources uv.1 uv.2 i) (sinks z uv.1 uv.2 i))

def completions (a z : Z) := Finset.univ.filter (fun uv => good a z uv=true)

private theorem unitFactors : ∀ a i z, lifts (((names a i).1).map delta) (((names a i).2).map delta) z=1 := by decide +kernel

theorem table : ∀ a z : Z, a≠0 → (completions a z).card =
    if UniformSupportCatalog.target a z then 2 else 0 := by decide +kernel

/-- The center h and absolute left endpoint h+x may be arbitrary. -/
abbrev Paths (a h x z : Z) := (uv : Z × Z) × ((i : Fin 5) →
  Chunk (names a i) h (x+sources uv.1 uv.2 i) (x+sinks z uv.1 uv.2 i))

private noncomputable instance (s : Names) (h x y : Z) : Fintype (Chunk s h x y) :=
  Fintype.ofEquiv _ (middleEquiv s h x y).symm

theorem path_count (a h x z : Z) (ha : a≠0) :
    Nat.card (Paths a h x z) = if UniformSupportCatalog.target a z then 2 else 0 := by
  classical
  change Nat.card ((uv : Z × Z) × ((i : Fin 5) → Chunk _ _ _ _))=_
  rw [Nat.card_eq_fintype_card,Fintype.card_sigma]
  simp only [← Nat.card_eq_fintype_card,board_count,add_sub_add_left_eq_sub,unitFactors]
  rw [← table a z ha, completions, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro uv _
  change (∏ i : Fin 5, if permits (names a i) (sources uv.1 uv.2 i) (sinks z uv.1 uv.2 i) then 1 else 0) = _
  by_cases h : good a z uv=true <;> simp_all [good, Finset.prod_boole]

end D5.S3.Geometry.AngularReadouts.DoubleLeafPathReplacement
