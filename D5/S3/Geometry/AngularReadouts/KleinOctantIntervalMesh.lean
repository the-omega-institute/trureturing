/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantIntervalMesh
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantIntervalMesh
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Order the quotient vertices before subdividing the eight product prisms. Both occurrences of every addressed coarse edge induce the same two vertical side triangles, even at the reflected seam. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantBareLinks

namespace D5.S3.Geometry.AngularReadouts.KleinOctantIntervalMesh
open KleinOctantExactOne KleinOctantBareLinks TriangularPortCollar
set_option autoImplicit false

def rank (v : Site) : ℕ := 2*v.1.toNat+v.2.toNat

/-- Endpoints in the original cochain orientation. Parallel edges retain
    their separate edge addresses throughout the product. -/
def ends (e : Edge) : Site × Site :=
  let s := e.2
  (s, ![(!s.1,s.2),(s.1,!s.2),(!s.1,!s.2)] e.1)

def forward (e : Edge) := decide (rank (ends e).1 < rank (ends e).2)
def low (e : Edge) := if forward e then (ends e).1 else (ends e).2
def high (e : Edge) := if forward e then (ends e).2 else (ends e).1

/-- Sort the three old local indices by their quotient vertex names. -/
def order (u : Bool) (s : Site) (i : Fin 3) : Fin 3 :=
  let r := fun k => rank (corners u s k)
  let perm : Fin 3 → Fin 3 :=
    if r 0 < r 1 then
      if r 1 < r 2 then ![0,1,2] else if r 0 < r 2 then ![0,2,1] else ![2,0,1]
    else
      if r 0 < r 2 then ![1,0,2] else if r 1 < r 2 then ![1,2,0] else ![2,1,0]
  perm i

def sideEnds (j : Fin 3) : Fin 3 × Fin 3 := ![(0,1),(1,2),(0,2)] j

private def oldSlot (a b : Fin 3) : Fin 3 :=
  if a≠2 ∧ b≠2 then 0 else if a≠0 ∧ b≠0 then 1 else 2

def side (u : Bool) (s : Site) (j : Fin 3) : Edge :=
  edges u s (oldSlot (order u s (sideEnds j).1) (order u s (sideEnds j).2))

def vertex (u : Bool) (s : Site) (v : Fin 6) : Bool × Site :=
  (decide (3≤v.val),corners u s (order u s ⟨v.val%3,Nat.mod_lt _ (by decide)⟩))

def wall (e : Edge) (h : Bool) : Fin 3 → Bool × Site :=
  if h then ![(false,low e),(true,low e),(true,high e)]
  else ![(false,low e),(false,high e),(true,high e)]

theorem sorted_vertices (u : Bool) (s : Site) :
    Function.Bijective (order u s) ∧ StrictMono (fun i => rank (corners u s (order u s i))) := by
  unfold Function.Bijective Function.Injective Function.Surjective StrictMono
  revert u s
  decide +kernel

theorem walls_agree (u : Bool) (s : Site) (j : Fin 3) (h : Bool) (k : Fin 3) :
    vertex u s (sideFaces j h k)=wall (side u s j) h k := by
  revert u s j h k
  decide +kernel

theorem each_wall (e : Edge) (u : Bool) : ∃! z : Site × Fin 3, side u z.1 z.2=e := by
  unfold ExistsUnique
  revert e u
  decide +kernel

/-- Names of the facets after gluing. Only vertical facets are identified
    between prisms; the two internal triangles retain their prism address. -/
inductive Facet where
  | horizontal (layer : Bool) (upper : Bool) (square : Site)
  | vertical (edge : Edge) (half : Bool)
  | inner (upper : Bool) (square : Site) (second : Bool)
  deriving DecidableEq

def localFacet (c : Fin 3) (k : Fin 4) : Fin 3 → Fin 6 :=
  fun j => cells c (k.succAbove j)

private def classify (u : Bool) (s : Site) (f : Fin 3 → Fin 6) : Option Facet :=
  if f=base then some (.horizontal false u s)
  else if f=lid then some (.horizontal true u s)
  else if f=![0,1,5] then some (.inner u s false)
  else if f=![0,4,5] then some (.inner u s true)
  else ((List.finRange 3).findSome? fun j =>
    if f=sideFaces j false then some (.vertical (side u s j) false)
    else if f=sideFaces j true then some (.vertical (side u s j) true) else none)

def facet (u : Bool) (s : Site) (c : Fin 3) (k : Fin 4) := classify u s (localFacet c k)

theorem all_named (u : Bool) (s : Site) (c : Fin 3) (k : Fin 4) : (facet u s c k).isSome=true := by
  revert u s c k
  decide +kernel

def multiplicity (f : Facet) :=
  (Finset.univ.filter (fun z : Bool × Site × Fin 3 × Fin 4 => facet z.1 z.2.1 z.2.2.1 z.2.2.2=some f)).card

theorem boundary_faces (h u : Bool) (s : Site) : multiplicity (.horizontal h u s)=1 := by
  revert h u s
  decide +kernel

theorem interior_walls (e : Edge) (h : Bool) : multiplicity (.vertical e h)=2 := by
  revert e h
  decide +kernel

theorem inner_faces (u : Bool) (s : Site) (h : Bool) : multiplicity (.inner u s h)=2 := by
  revert u s h
  decide +kernel

end D5.S3.Geometry.AngularReadouts.KleinOctantIntervalMesh
