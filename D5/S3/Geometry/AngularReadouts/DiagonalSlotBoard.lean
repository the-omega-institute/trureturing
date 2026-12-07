/- GID: D5/S3/Geometry/AngularReadouts/DiagonalSlotBoard
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/DiagonalSlotBoard
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: An explicit guarded tape places each rational constant or matrix entry on the single diagonal slot and ties repeated names by windows. -/
import D5.S3.Geometry.AngularReadouts.DiagonalSlotPolynomial
import D5.S3.Geometry.AngularReadouts.DiagonalSlotRooks

namespace D5.S3.Geometry.AngularReadouts.DiagonalSlotBoard
open IntervalTape ThreeLiteralRookClauses DiagonalSlotRooks
set_option autoImplicit false

abbrev Label (k : ℕ) := ℚ ⊕ (Fin k × Fin k)
private abbrev Vars (k : ℕ) := Fin (Area k+k)
private inductive Site (k : ℕ)
  | main (i : Vars k)
  | unary (i : Vars k)
  | ban (p : Vars k × Vars k)
  deriving DecidableEq

/-- An auxiliary domain test has a private vertex for its sum over nine colors. -/
private abbrev Vertex (k : ℕ) := Fin 3 ⊕ (Site k × Bool)
private abbrev Edge (k : ℕ) := Vertex k × Vertex k × Label k
private def F {k : ℕ} : Vertex k := .inl 0
private def T {k : ℕ} : Vertex k := .inl 1
private def D {k : ℕ} : Vertex k := .inl 2
private def node {k : ℕ} (s : Site k) : Vertex k := .inr (s,false)

private def domainEdges {k : ℕ} (s : Site k) (l r : Vertex k) : List (Edge k) :=
  let y : Vertex k := .inr (s,true)
  [(y,l,.inl (-7)),(y,r,.inl (-7)),(node s,y,.inl (-49))]

private def cellLabel {k : ℕ} (i : Vars k) : Label k :=
  match finSumFinEquiv.symm i with
  | .inl c => .inr (finProdFinEquiv.symm c)
  | .inr _ => .inl (-1)

private def variableEdges {k : ℕ} (i : Vars k) : List (Edge k) :=
  let x := node (Site.main i)
  let y := node (Site.unary i)
  domainEdges (.main i) F T ++ domainEdges (.unary i) F D ++
    [(x,y,.inl (-7)),(y,D,.inl (-14)),(y,F,cellLabel i),(x,F,.inl (-8))]

private def exclusionEdges {k : ℕ} (e : Vars k × Vars k) : List (Edge k) :=
  let y := node (Site.ban e)
  domainEdges (.ban e) F D ++
    [(node (.main e.1),y,.inl (-7)),(node (.main e.2),y,.inl (-7)),(y,F,.inl (-14))]

def interactions (k : ℕ) := 10*(Area k+k)+6*(boardEdges k).card+1
def exponent (k : ℕ) := 5*interactions k+11*(Area k+k)+7*(boardEdges k).card

private def orderedEdges (k : ℕ) : List (Vars k × Vars k) :=
  (((boardEdges k).image finProdFinEquiv).sort (· ≤ ·)).map finProdFinEquiv.symm

private theorem ordered_count (k : ℕ) : (orderedEdges k).length=(boardEdges k).card := by
  simp [orderedEdges,Finset.card_image_of_injective _ finProdFinEquiv.injective]

private def edges (k : ℕ) : List (Edge k) :=
  (List.finRange (Area k+k)).flatMap variableEdges ++
    (orderedEdges k).flatMap exclusionEdges ++
    [(F,F,.inl (((7:ℚ)^exponent k)⁻¹-7))]

private theorem edge_count (k : ℕ) : (edges k).length=interactions k := by
  have ten (i : Vars k) : (variableEdges i).length=10 := rfl
  have six (e : Vars k × Vars k) : (exclusionEdges e).length=6 := rfl
  simp [edges,interactions,List.length_flatMap,ten,six,ordered_count,Nat.mul_comm]
  omega

private def names (k : ℕ) : List (Vertex k) :=
  F :: (edges k).flatMap (fun (a,b,_) => [a,b])

private def windows (k : ℕ) : List Window :=
  let ns := names k
  let pins (v : Vertex k) (c : Fin 3) : List Window :=
    if v ∈ ns then [⟨0,ns.idxOf v,c⟩] else []
  ns.mapIdx (fun i v => ⟨ns.idxOf v,i,0⟩) ++ pins T 1 ++ pins D 2

/-- Each graph interaction uses a neutral connecting triple, then a weighted triple. -/
def labels (k : ℕ) : List (Label k) :=
  (edges k).flatMap (fun (_,_,z) => [.inl 0,.inl 0,.inl 0,z,.inl 0,.inl 0])

theorem label_count (k : ℕ) : (labels k).length=3*(2*interactions k) := by
  simp [labels,List.length_flatMap,edge_count]
  omega

def place {k : ℕ} (i : Fin (3*(2*interactions k))) : Label k :=
  (labels k).get (i.cast (label_count k).symm)

def project {k : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R] (A : Matrix (Fin k) (Fin k) R)
    (i : Fin (3*(2*interactions k))) : R :=
  (place i).elim (algebraMap ℚ R) (fun p => A p.1 p.2)

theorem ordinary {k : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]
    (A : Matrix (Fin k) (Fin k) R) (i : Fin (3*(2*interactions k))) :
    (∃ q : ℚ, project A i=algebraMap ℚ R q) ∨ ∃ r c, project A i=A r c := by
  unfold project
  cases place i with
  | inl q => exact Or.inl ⟨q,rfl⟩
  | inr rc => exact Or.inr ⟨rc.1,rc.2,rfl⟩

def rawWindows (k : ℕ) := SlotVisibleFrame.compile (2*interactions k) (windows k)
noncomputable def family (k : ℕ) :=
  DiagonalSlotPolynomial.marked (3*(2*interactions k)) (rawWindows k)

theorem window_bound (k : ℕ) : (rawWindows k).length ≤ 6*interactions k+3 := by
  have count : (names k).length=1+2*interactions k := by
    simp [names,List.length_flatMap,edge_count]; omega
  rw [rawWindows,SlotVisibleFrame.window_count]
  unfold windows
  simp only [List.length_append,List.length_mapIdx,count]
  split_ifs <;> simp <;> omega

end D5.S3.Geometry.AngularReadouts.DiagonalSlotBoard
