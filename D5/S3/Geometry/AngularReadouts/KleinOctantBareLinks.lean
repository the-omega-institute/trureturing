/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantBareLinks
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantBareLinks
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: In the unthickened eight-face chart with four lower collars each coarse edge has a detached upper-face germ. At each coarse vertex three upper-triangle link edges have no incident link triangle. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantExactOne

namespace D5.S3.Geometry.AngularReadouts.KleinOctantBareLinks
open Finset KleinOctantExactOne
set_option autoImplicit false

/-- Horizontal, vertical and diagonal edges, with their square addresses.
    Parallel edges with identical quotient endpoints keep distinct addresses. -/
abbrev Edge := Fin 3 × Site

def corners (upper : Bool) (s : Site) : Fin 3 → Site :=
  if upper then ![s,(!s.1,!s.2),(s.1,!s.2)] else ![s,(!s.1,s.2),(!s.1,!s.2)]

/-- Unoriented edge identities in the order ab, bc, ac. The top horizontal
    edge of a top-row square reappears in the reflected bottom column. -/
def edges (upper : Bool) (s : Site) : Fin 3 → Edge :=
  if upper then ![(2,s),(0,if s.2 then (!s.1,false) else (s.1,true)),(1,s)]
  else ![(0,s),(1,(!s.1,s.2)),(2,s)]

def edgeValue {A : Type*} (e : KleinOctantFaceCochain.Edges A) (k : Edge) : A :=
  ![e.horizontal,e.vertical,e.diagonal] k.1 k.2.1 k.2.2

theorem original_measure {A : Type*} [AddCommGroup A] (e : KleinOctantFaceCochain.Edges A) (s : Site) :
    let l := fun i => edgeValue e (edges false s i)
    let u := fun i => edgeValue e (edges true s i)
    (KleinOctantFaceCochain.measure e).lower s.1 s.2=l 0+l 1-l 2 ∧
    (KleinOctantFaceCochain.measure e).upper s.1 s.2=u 0-(if s.2 then -u 1 else u 1)-u 2 := by
  rcases s with ⟨x,y⟩
  cases y <;> exact ⟨rfl,rfl⟩

theorem edge_charts (e : Edge) (upper : Bool) : ∃! z : Site × Fin 3, edges upper z.1 z.2=e := by
  unfold ExistsUnique
  revert e upper
  decide +kernel

def boundaryEdges (upper : Bool) (s : Site) := univ.image (edges upper s)

/-- A face carrying only core vertices is either an upper triangle, or the
    bottom triangle of one lower collar. Other collar faces contain a new vertex. -/
def coreIncidence (upper : Bool) (s t : Site) (c j : Fin 3) (k : Fin 4) : Prop :=
  boundaryEdges upper s=boundaryEdges false t ∧
    TriangularPortCollar.cells c (k.succAbove j)=j.castAdd 3

instance (upper : Bool) (s t : Site) (c j : Fin 3) (k : Fin 4) :
    Decidable (coreIncidence upper s t c j k) := by
  unfold coreIncidence
  infer_instance

theorem core_face_tetrahedra (upper : Bool) (s : Site) :
    (univ.filter (fun z : Site × Fin 3 × Fin 4 => ∀ j, coreIncidence upper s z.1 z.2.1 j z.2.2)).card =
      if upper then 0 else 1 := by
  revert upper s
  decide +kernel

/-- The link edges supplied by the lower collar around its bottom edge.
    Each tetrahedron contributes the edge between its two other vertices. -/
def pairs (j : Fin 3) : Finset (Fin 6 × Fin 6) := by
  let bottom : Fin 3 → Fin 6 × Fin 6 := ![(0,1),(1,2),(0,2)]
  exact univ.filter (fun pair => pair.1<pair.2 ∧ pair.1≠(bottom j).1 ∧ pair.1≠(bottom j).2 ∧
    pair.2≠(bottom j).1 ∧ pair.2≠(bottom j).2 ∧ ∃ c : Fin 3,
      ∀ v∈([(bottom j).1,(bottom j).2,pair.1,pair.2] : List (Fin 6)), ∃ k, TriangularPortCollar.cells c k=v)

theorem link_paths : pairs 0={(2,5),(4,5)} ∧ pairs 1={(0,5)} ∧ pairs 2={(1,5)} := by decide +kernel

/-- Each isolated upper-face germ belongs to exactly one uncollared triangle
    at an edge. At a vertex each such face contributes an uncovered link edge. -/
theorem vertex_upper_germs (v : Site) :
    (univ.filter (fun z : Site × Fin 3 => corners true z.1 z.2=v)).card=3 := by
  revert v
  decide +kernel

end D5.S3.Geometry.AngularReadouts.KleinOctantBareLinks
