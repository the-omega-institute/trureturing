/- GID: D5/S3/Geometry/Gluing/RatcliffeTschantzNonorientable
   generality: I
   mirror-B: D5/B/S3/Geometry/Gluing/RatcliffeTschantzNonorientable
   mirror-E: none(waiver:literal-six-octahedron-instance)
   anchors: [mathlib/module/Mathlib.Data.Fintype.Basic]
   utility: none
   digest: The six-octahedron face involution, edge cycles, cusp-link orientability and nonorientability obstruction are exact finite certificates. -/
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
namespace D5.S3.Geometry.Gluing.RatcliffeTschantzNonorientable

abbrev Cell := Fin 6
abbrev Axis := Fin 3
abbrev Signs := Fin 8
abbrev Dart := Cell × Signs
abbrev EdgeState := Axis × Dart
abbrev Square := Cell × Bool

def axisPerm (g : Cell) (i : Axis) : Axis :=
  ![![0,1,2], ![0,2,1], ![1,0,2], ![1,2,0], ![2,0,1], ![2,1,0]] g i

def mul (p g : Cell) : Cell :=
  ![![0,1,2,3,4,5], ![1,0,4,5,2,3], ![2,3,0,1,5,4],
    ![3,2,5,4,0,1], ![4,5,1,0,3,2], ![5,4,3,2,1,0]] p g

def inv (g : Cell) : Cell := ![0,1,2,4,3,5] g

def bit (f : Signs) (i : Axis) : Bool := (f.val / (2^(2-i.val))) % 2 == 1

def mkSign (b : Axis → Bool) : Signs :=
  ⟨(if b 0 then 4 else 0) + (if b 1 then 2 else 0) +
    (if b 2 then 1 else 0), by split <;> split <;> split <;> decide⟩

def act (g : Cell) (f : Signs) : Signs := mkSign (fun i => bit f (axisPerm (inv g) i))

def left (p : Cell) (d : Dart) : Dart := (mul p d.1, act p d.2)

def mateOrbit (t : Signs) : Signs := ![3,4,7,0,1,6,5,2] t

def shift (t : Signs) : Cell := ![2,3,3,2,4,5,5,4] t

def mate (d : Dart) : Dart :=
  let t := act (inv d.1) d.2
  let g := mul d.1 (shift t)
  (g, act g (mateOrbit t))

def parity (f : Signs) : Bool := xor (bit f 0) (xor (bit f 1) (bit f 2))

def flip (f : Signs) (a : Axis) : Signs := mkSign (fun i => xor (bit f i) (i == a))

def clear (f : Signs) (a : Axis) : Signs := mkSign (fun i => bit f i && !(i == a))

def edgeNext (s : EdgeState) : EdgeState :=
  let d := mate s.2
  (s.1, d.1, flip d.2 s.1)

def edgeOccurrence (s : EdgeState) : EdgeState :=
  (s.1, s.2.1, clear s.2.2 s.1)

def edgeOrbit (s : EdgeState) : List EdgeState :=
  [s, edgeNext s, edgeNext (edgeNext s), edgeNext (edgeNext (edgeNext s))]

def square (a : Axis) (d : Dart) : Square := (d.1,bit d.2 a)

def linkNeighbors (a : Axis) (s : Square) : List Square :=
  (List.finRange 8).filterMap fun f =>
    if bit f a == s.2 then some (square a (mate (s.1,f))) else none

def linkClosure (a : Axis) : Nat → List Square → List Square
  | 0, ss => ss
  | n+1, ss => linkClosure a n ((ss ++ ss.flatMap (linkNeighbors a)).eraseDups)

def squareSign (a : Axis) (s : Square) : Bool :=
  let p := if a == 0 then 0 else if a == 1 then 2 else 4
  let g := mul (inv p) s.1
  (![![false,false],![true,true],![true,false],![true,false],![false,true],![false,true]]
     g) (if s.2 then 1 else 0)

def squareTransition (a : Axis) (d : Dart) : Bool :=
  let e := mate d
  xor true (xor (xor (parity d.2) (bit d.2 a)) (xor (parity e.2) (bit e.2 a)))

def reverseEdge (s : EdgeState) : EdgeState := (s.1,s.2.1,flip s.2.2 s.1)

def edgeKey (s : EdgeState) : Nat := 48*s.1.val+8*s.2.1.val+s.2.2.val

def edgeClass (s : EdgeState) : Nat :=
  ((edgeOrbit s).map (fun t => edgeKey (edgeOccurrence t))).foldl min 144

def edgeStates (a : Axis) : List EdgeState :=
  (List.finRange 6).flatMap fun g => (List.finRange 8).map fun f => (a,g,f)

theorem edge_reverse_same_orbit : ∀ s : EdgeState,
    (edgeOrbit (reverseEdge s) |>.map edgeOccurrence).toFinset =
      (edgeOrbit s |>.map edgeOccurrence).toFinset := by decide +kernel

theorem edge_class_consistency : ∀ s : EdgeState,
    edgeClass (edgeNext s) = edgeClass s ∧
    edgeClass (reverseEdge s) = edgeClass s ∧
    edgeClass s ∈ ((edgeOrbit s).map (fun t => edgeKey (edgeOccurrence t))) := by
  decide +kernel

theorem six_edges_per_axis : ∀ a : Axis,
    ((edgeStates a).map edgeClass).eraseDups.length = 6 := by decide +kernel

/-- Link vertices lie on edges joining the fixed ideal axis to either of the
    other two physical axes; count the corresponding edge classes. -/
def linkVertexClasses (a : Axis) : List Nat :=
  ((List.finRange 3).filter (· != a)).flatMap fun b =>
    ((edgeStates b).map edgeClass).eraseDups

theorem link_cell_counts : ∀ a : Axis,
    (List.finRange 6 |>.flatMap (fun g => [(g,false),(g,true)])).length = 12 ∧
    (List.finRange 6 |>.flatMap (fun g => (List.finRange 8).map (Prod.mk g))).length / 2 = 24 ∧
    (linkVertexClasses a).eraseDups.length = 12 := by decide +kernel

/-- At a chosen ideal axis, each edge sector is exactly a square corner
    tagged by its other physical endpoint. -/
def linkCorner (a : Axis) (s : EdgeState) : Cell × Bool × Axis × Bool :=
  let b : Axis := ⟨(3-a.val-s.1.val)%3, Nat.mod_lt _ (by decide)⟩
  (s.2.1,bit s.2.2 a,b,bit s.2.2 b)

theorem four_corner_links : ∀ a : Axis, ∀ s : EdgeState, a ≠ s.1 →
    (edgeNext (edgeNext (edgeNext (edgeNext s))) = s ∧
      (edgeOrbit s |>.map (linkCorner a)).Nodup) := by decide +kernel

theorem all_cusp_permutations : ∀ a b c : Axis,
    a ≠ b → b ≠ c → a ≠ c →
    ∃ p : Cell, axisPerm p 0 = a ∧ axisPerm p 1 = b ∧ axisPerm p 2 = c := by
  decide +kernel

theorem axis_action : (∀ p g i, axisPerm (mul p g) i = axisPerm p (axisPerm g i)) ∧
    (∀ p i, axisPerm (inv p) (axisPerm p i) = i) := by decide +kernel

theorem face_pairing : (∀ d : Dart, mate (mate d) = d ∧ mate d ≠ d) ∧
    (∀ d : Dart, parity (mate d).2 = parity d.2) := by decide +kernel

theorem four_sector_edges : ∀ s : EdgeState,
    edgeNext (edgeNext (edgeNext (edgeNext s))) = s ∧
    (edgeOrbit s |>.map edgeOccurrence).Nodup := by decide +kernel

theorem link_connectivity : ∀ a : Axis, ∀ s : Square,
    s ∈ linkClosure a 5 [(0,false)] := by decide +kernel

def LinkStep (a : Axis) (s t : Square) : Prop := t ∈ linkNeighbors a s

/-- The finite closure computation certifies actual paths in the side-pairing
    relation, not merely equality of arbitrary vertex labels. -/
theorem linkClosure_sound (a : Axis) (n : Nat) (ss : List Square) (r t : Square)
    (h : ∀ v ∈ ss, Relation.ReflTransGen (LinkStep a) r v)
    (ht : t ∈ linkClosure a n ss) :
    Relation.ReflTransGen (LinkStep a) r t := by
  induction n generalizing ss with
  | zero => exact h t ht
  | succ n ih =>
    apply ih ((ss ++ ss.flatMap (linkNeighbors a)).eraseDups) _ ht
    intro v hv
    rw [List.mem_eraseDups,List.mem_append,List.mem_flatMap] at hv
    rcases hv with hv | ⟨w,hw,hwv⟩
    · exact h v hv
    · exact (h w hw).tail hwv

theorem every_square_reachable (a : Axis) (s : Square) :
    Relation.ReflTransGen (LinkStep a) (0,false) s := by
  apply linkClosure_sound a 5 [(0,false)] (0,false) s _ (link_connectivity a s)
  intro v hv
  simp only [List.mem_singleton] at hv
  subst v
  exact Relation.ReflTransGen.refl

theorem four_link_sides : ∀ a : Axis, ∀ s : Square,
    (linkNeighbors a s).length = 4 := by decide +kernel

theorem oriented_square_links : ∀ a : Axis, ∀ d : Dart,
    squareSign a (square a (mate d)) =
      xor (squareSign a (square a d)) (squareTransition a d) := by decide +kernel

theorem equivariant_faces : ∀ p : Cell, ∀ d : Dart,
    mate (left p d) = left p (mate d) := by decide +kernel

theorem cusp_action : ∀ p : Cell, ∀ a : Axis, ∀ d : Dart,
    square (axisPerm p a) (left p d) =
      (mul p d.1, bit d.2 a) := by decide +kernel

theorem odd_dual_triangle :
    (mate (0, act 0 1)).1 = 3 ∧ (mate (3, act 3 1)).1 = 4 ∧
    (mate (4, act 4 1)).1 = 0 := by decide +kernel

/-- No ambient orientation sign assignment can reverse every paired face;
    the physical ordered face orientation is preserved by parity. -/
theorem no_cell_orientation (s : Cell → Bool)
    (h : ∀ d : Dart, s (mate d).1 = !(s d.1)) : False := by
  have h0 := h (0,act 0 1)
  have h3 := h (3,act 3 1)
  have h4 := h (4,act 4 1)
  rw [odd_dual_triangle.1] at h0
  rw [odd_dual_triangle.2.1] at h3
  rw [odd_dual_triangle.2.2] at h4
  rw [h3,h0] at h4
  cases hS : s 0 <;> simp [hS] at h4

#print axioms four_corner_links
#print axioms all_cusp_permutations
#print axioms edge_reverse_same_orbit
#print axioms edge_class_consistency
#print axioms six_edges_per_axis
#print axioms link_cell_counts
#print axioms axis_action
#print axioms face_pairing
#print axioms four_sector_edges
#print axioms link_connectivity
#print axioms linkClosure_sound
#print axioms every_square_reachable
#print axioms four_link_sides
#print axioms oriented_square_links
#print axioms equivariant_faces
#print axioms cusp_action
#print axioms odd_dual_triangle
#print axioms no_cell_orientation
end D5.S3.Geometry.Gluing.RatcliffeTschantzNonorientable
