/- GID: D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/CellGluing
   generality: G
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/CellGluing
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The literal eight-octant cell gluing has four vertex links and four branched double lifts. -/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.CellGluing

abbrev Vertex := Fin 4
abbrev Face := Fin 8
abbrev Edge := Fin 12
abbrev Corner := Fin 3
abbrev Labels := Edge → Bool

/-- Squares in order (0,0), (0,1), (1,0), (1,1), with the lower face first.
A vertex label records whether each of the two square coordinates is the midpoint. -/
def vertices : Face → Corner → Vertex :=
  ![![0,2,3], ![0,3,1], ![1,3,2], ![1,2,0],
    ![2,0,1], ![2,1,3], ![3,1,0], ![3,0,2]]

/-- Each lower face owns its diagonal, bottom and right edge in that order.
The bottom seam reverses the horizontal coordinate, and the right seam translates it. -/
def lowerFace (e : Edge) : Face := ⟨2 * (e.val / 3), by omega⟩

def upperFace : Edge → Face := ![1,7,5, 3,1,7, 5,3,1, 7,5,3]

def lowerCorners : Edge → Bool → Corner :=
  fun e rightEnd => (![![0,2], ![0,1], ![1,2], ![0,2], ![0,1], ![1,2],
    ![0,2], ![0,1], ![1,2], ![0,2], ![0,1], ![1,2]] : Edge → Fin 2 → Corner) e
      (if rightEnd then 1 else 0)

def upperCorners : Edge → Bool → Corner :=
  fun e rightEnd => (![![0,1], ![1,2], ![0,2], ![0,1], ![2,1], ![0,2],
    ![0,1], ![1,2], ![0,2], ![0,1], ![2,1], ![0,2]] : Edge → Fin 2 → Corner) e
      (if rightEnd then 1 else 0)

def edgeHasVertex (e : Edge) (v : Vertex) : Prop :=
  ∃ b : Bool, vertices (lowerFace e) (lowerCorners e b) = v

/-- Each face corner and edge incidence is read once around the vertex. -/
def linkFaces : Vertex → Fin 6 → Face :=
  ![![0,1,4,3,6,7], ![1,2,3,6,5,4], ![0,7,2,3,4,5], ![0,1,2,7,6,5]]

def linkEdges : Vertex → Fin 6 → Edge :=
  ![![0,8,7,11,9,1], ![4,3,11,10,6,8], ![1,5,3,7,6,2], ![0,4,5,9,10,2]]

theorem edge_glues_matching_vertices :
    ∀ (e : Edge) (b : Bool),
    vertices (lowerFace e) (lowerCorners e b) = vertices (upperFace e) (upperCorners e b) :=
  by decide +kernel

theorem link_is_hexagon :
    (∀ v, Function.Injective (linkFaces v)) ∧
    (∀ v f, (∃ c, vertices f c = v) ↔ ∃ i, linkFaces v i = f) ∧
    (∀ v e, edgeHasVertex e v ↔ ∃ i, linkEdges v i = e) ∧
    (∀ v i, let e := linkEdges v i
      let f := linkFaces v i
      let g := linkFaces v (i+1)
      (lowerFace e = f ∧ upperFace e = g) ∨ (lowerFace e = g ∧ upperFace e = f)) :=
  by
    unfold Function.Injective edgeHasVertex
    decide +kernel

def linkParity (x : Labels) (v : Vertex) : Bool :=
  let e := linkEdges v
  (x (e 0)) ^^ (x (e 1)) ^^ (x (e 2)) ^^ (x (e 3)) ^^ (x (e 4)) ^^ (x (e 5))

def SimplyBranched (x : Labels) : Prop := ∀ v, linkParity x v = true

/-- Renaming the two sheets independently on each face changes the labels by a coboundary. -/
def renameSheets (p : Face → Bool) (x : Labels) (e : Edge) : Bool :=
  x e ^^ p (lowerFace e) ^^ p (upperFace e)

set_option maxHeartbeats 800000 in
theorem linkParity_rename (p : Face → Bool) (x : Labels) (v : Vertex) :
    linkParity (renameSheets p x) v = linkParity x v := by
  fin_cases v <;> simp [linkParity, renameSheets, linkEdges, lowerFace, upperFace,
    Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm]

/-- Four diagonals and three successive bottom edges connect the eight faces. -/
def inTree (e : Edge) : Bool :=
  e == 0 || e == 1 || e == 3 || e == 6 || e == 7 || e == 9 || e == 10

def treeRenaming (x : Labels) : Face → Bool :=
  let n0 := false
  let n1 := x 0
  let n7 := x 1
  let n6 := n7 ^^ x 9
  let n5 := n6 ^^ x 10
  let n4 := n5 ^^ x 6
  let n3 := n4 ^^ x 7
  let n2 := n3 ^^ x 3
  ![n0,n1,n2,n3,n4,n5,n6,n7]

def TreeNormalized (x : Labels) : Prop := ∀ e, inTree e = true → x e = false

theorem treeRenaming_normalizes (x : Labels) : TreeNormalized (renameSheets (treeRenaming x) x) := by
  intro e
  fin_cases e <;> simp [inTree, renameSheets, treeRenaming, lowerFace, upperFace,
    Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm]

def normalLabels (a b : Bool) : Labels := ![false,false,a,false,false,!a,false,false,b,false,false,!b]

theorem normalLabels_properties :
    ∀ a b, TreeNormalized (normalLabels a b) ∧ SimplyBranched (normalLabels a b) :=
  by
    unfold TreeNormalized SimplyBranched
    decide +kernel

private theorem eq_normalLabels (x : Labels) (tree : TreeNormalized x) (branch : SimplyBranched x) :
    x = normalLabels (x 2) (x 8) := by
  have x0 := tree 0 rfl
  have x1 := tree 1 rfl
  have x3 := tree 3 rfl
  have x6 := tree 6 rfl
  have x7 := tree 7 rfl
  have x9 := tree 9 rfl
  have x10 := tree 10 rfl
  have at0 := branch 0
  have at1 := branch 1
  have at2 := branch 2
  change (x 0 ^^ x 8 ^^ x 7 ^^ x 11 ^^ x 9 ^^ x 1) = true at at0
  change (x 4 ^^ x 3 ^^ x 11 ^^ x 10 ^^ x 6 ^^ x 8) = true at at1
  change (x 1 ^^ x 5 ^^ x 3 ^^ x 7 ^^ x 6 ^^ x 2) = true at at2
  simp only [x0, x1, x3, x6, x7, x9, x10, Bool.xor_false, Bool.false_xor] at at0 at1 at2
  have xor_true : ∀ a b : Bool, (a ^^ b) = true ↔ b = !a := by decide +kernel
  have x11 : x 11 = !(x 8) := (xor_true _ _).mp at0
  have x4 : x 4 = false := by
    rw [Bool.xor_assoc, Bool.xor_comm (x 11), at0] at at1
    simpa using at1
  have x5 : x 5 = !(x 2) := (xor_true _ _).mp ((Bool.xor_comm _ _).trans at2)
  funext e
  fin_cases e <;>
    simp [normalLabels, x0, x1, x3, x4, x5, x6, x7, x9, x10, x11]

/-- Four branched gluings, in the unique sheet coordinates with fixed tree transitions. -/
def normalizedBranchedGluings : Bool × Bool ≃ {x : Labels // TreeNormalized x ∧ SimplyBranched x} where
  toFun ab := ⟨normalLabels ab.1 ab.2, normalLabels_properties ab.1 ab.2⟩
  invFun x := (x.val 2, x.val 8)
  left_inv ab := by cases ab <;> rfl
  right_inv x := Subtype.ext (eq_normalLabels x.val x.property.1 x.property.2).symm

theorem every_branch_gluing_has_normal_form (x : Labels) (branch : SimplyBranched x) :
    ∃ (p : Face → Bool) (a b : Bool), p 0 = false ∧ renameSheets p x = normalLabels a b := by
  let y := renameSheets (treeRenaming x) x
  refine ⟨treeRenaming x, y 2, y 8, rfl, eq_normalLabels y (treeRenaming_normalizes x) ?_⟩
  intro v
  rw [linkParity_rename]
  exact branch v


private theorem normalize_unique (x y : Labels) (p : Face → Bool)
    (hx : TreeNormalized x) (hy : TreeNormalized y) (labels : renameSheets p x = y) :
    x = y := by
  have roots (e : Edge) (tree : inTree e = true) : p (lowerFace e) = p (upperFace e) := by
    have eq := congrFun labels e
    change ((x e ^^ p (lowerFace e)) ^^ p (upperFace e)) = y e at eq
    rw [hx e tree, hy e tree, Bool.false_xor] at eq
    exact Bool.xor_left_inj.mp (eq.trans (Bool.xor_self _).symm)
  have h0 : p 0 = p 1 := roots 0 rfl
  have h1 : p 0 = p 7 := roots 1 rfl
  have h3 : p 2 = p 3 := roots 3 rfl
  have h6 : p 4 = p 5 := roots 6 rfl
  have h7 : p 4 = p 3 := roots 7 rfl
  have h9 : p 6 = p 7 := roots 9 rfl
  have h10 : p 6 = p 5 := roots 10 rfl
  have face7 : p 7 = p 0 := h1.symm
  have face6 : p 6 = p 0 := h9.trans face7
  have face5 : p 5 = p 0 := h10.symm.trans face6
  have face4 : p 4 = p 0 := h6.trans face5
  have face3 : p 3 = p 0 := h7.symm.trans face4
  have constant (f : Face) : p f = p 0 := by
    fin_cases f
    · rfl
    · exact h0.symm
    · exact h3.trans face3
    · exact face3
    · exact face4
    · exact face5
    · exact face6
    · exact face7
  funext e
  have eq := congrFun labels e
  change ((x e ^^ p (lowerFace e)) ^^ p (upperFace e)) = y e at eq
  rw [constant (lowerFace e), constant (upperFace e), Bool.xor_assoc,
    Bool.xor_self, Bool.xor_false] at eq
  exact eq

private theorem rename_twice (p : Face → Bool) (x : Labels) :
    renameSheets p (renameSheets p x) = x := by
  funext e
  simp [renameSheets, Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm]

private theorem rename_compose (p q : Face → Bool) (x : Labels) :
    renameSheets q (renameSheets p x) = renameSheets (fun f => p f ^^ q f) x := by
  funext e
  simp [renameSheets, Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm]

/-- Each simple double gluing has a unique ordered pair of sheet choices,
up to renaming the sheets independently on the eight faces. -/
theorem branch_gluing_unique (x : Labels) (branch : SimplyBranched x) :
    ∃! ab : Bool × Bool, ∃ p : Face → Bool, renameSheets p x = normalLabels ab.1 ab.2 := by
  obtain ⟨p,a,b,_,labels⟩ := every_branch_gluing_has_normal_form x branch
  refine ⟨(a,b), ⟨p,labels⟩, ?_⟩
  rintro ⟨c,d⟩ ⟨q,other⟩
  have connection : renameSheets (fun f => p f ^^ q f) (normalLabels a b) = normalLabels c d := by
    rw [← rename_compose, ← labels, rename_twice, other]
  have eq := normalize_unique (normalLabels a b) (normalLabels c d) _
    (normalLabels_properties a b).1 (normalLabels_properties c d).1 connection
  have eq1 : a = c := congrFun eq 2
  have eq2 : b = d := congrFun eq 8
  exact Prod.ext eq1.symm eq2.symm

private def linkCorners : Vertex → Fin 6 → Corner :=
  ![![0,0,1,2,2,1], ![2,0,0,1,1,2], ![1,2,2,1,0,0], ![2,1,1,0,0,2]]

/-- The twelve edge gluings identify the six incident face corners of each base vertex
in cyclic order. This map identifies the positions in those four links with all face corners. -/
def baseCorner (vi : Vertex × Fin 6) : Face × Corner :=
  (linkFaces vi.1 vi.2, linkCorners vi.1 vi.2)

theorem baseCorner_bijective : Function.Bijective baseCorner := by
  unfold Function.Bijective Function.Injective Function.Surjective
  decide +kernel

theorem linkStep_glues_corners :
    ∀ (v : Vertex) (i : Fin 6), let e := linkEdges v i
      ∃ b : Bool,
        ((lowerFace e, lowerCorners e b) = baseCorner (v,i) ∧
          (upperFace e, upperCorners e b) = baseCorner (v,i+1)) ∨
        ((upperFace e, upperCorners e b) = baseCorner (v,i) ∧
          (lowerFace e, lowerCorners e b) = baseCorner (v,i+1)) :=
  by decide +kernel

def nextCorner (x : Labels) (v : Vertex) (p : Fin 6 × Bool) : Fin 6 × Bool :=
  (p.1+1, p.2 ^^ x (linkEdges v p.1))

def walk (x : Labels) (v : Vertex) (b : Bool) : ℕ → Fin 6 × Bool
  | 0 => (0,b)
  | n+1 => nextCorner x v (walk x v b n)

private theorem walk_index (x : Labels) (v : Vertex) (b : Bool) (i : Fin 6) :
    (walk x v b i.val).1 = i := by
  fin_cases i <;> rfl

private theorem walk_other_sheet (x : Labels) (v : Vertex) (b : Bool) (n : ℕ) :
    walk x v (!b) n = ((walk x v b n).1, !(walk x v b n).2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [walk, ih, nextCorner, Bool.not_xor]

private theorem walk_after_link (x : Labels) (v : Vertex) (b : Bool) :
    walk x v b 6 = (0, b ^^ linkParity x v) := by
  apply Prod.ext
  · simp [walk, nextCorner]
  · simp [walk, nextCorner, linkParity]

abbrev LiftedCorner := Vertex × (Fin 6 × Bool)

def gluedCorner (x : Labels) (a b : LiftedCorner) : Prop :=
  b = (a.1, nextCorner x a.1 a.2)

/-- Vertices obtained by gluing actual corners of the two sheets along the edges. -/
abbrev CoverVertex (x : Labels) := Quot (gluedCorner x)

def vertexProjection (x : Labels) : CoverVertex x → Vertex :=
  Quot.lift Prod.fst (by
    intro a b eq
    change b = (a.1, nextCorner x a.1 a.2) at eq
    rw [eq])

private theorem walk_quotient (x : Labels) (v : Vertex) (b : Bool) (n : ℕ) :
    (Quot.mk (gluedCorner x) (v, walk x v b n)) = Quot.mk (gluedCorner x) (v, (0,b)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (Quot.sound (r := gluedCorner x) (a := (v, walk x v b n))
      (b := (v, walk x v b (n+1))) rfl).symm.trans ih

private theorem base_sheets_glued (x : Labels) (branch : SimplyBranched x) (v : Vertex) :
    (Quot.mk (gluedCorner x) (v, (0,true))) = Quot.mk (gluedCorner x) (v, (0,false)) := by
  have h := walk_quotient x v false 6
  rw [walk_after_link, branch v, Bool.false_xor] at h
  exact h

/-- One vertex lies over each base vertex. A six-edge loop around it changes sheets. -/
noncomputable def verticesOfBranched (x : Labels) (branch : SimplyBranched x) :
    CoverVertex x ≃ Vertex where
  toFun := vertexProjection x
  invFun v := Quot.mk (gluedCorner x) (v, (0,false))
  left_inv := by
    intro q
    induction q using Quot.ind with
    | _ c =>
      rcases c with ⟨v,i,b⟩
      change Quot.mk (gluedCorner x) (v, (0,false)) = Quot.mk (gluedCorner x) (v,(i,b))
      let p := walk x v false i.val
      have atIndex : p.1 = i := walk_index x v false i
      by_cases same : p.2 = b
      · have endpoint : p = (i,b) := Prod.ext atIndex same
        change walk x v false i.val = (i,b) at endpoint
        have h := (walk_quotient x v false i.val).symm
        rw [endpoint] at h
        exact h
      · have opposite : (!p.2) = b := by
          cases hp : p.2 <;> cases b <;> simp_all
        have endpoint : walk x v true i.val = (i,b) := by
          have h := walk_other_sheet x v false i.val
          change (walk x v false i.val).1 = i at atIndex
          change (!(walk x v false i.val).2) = b at opposite
          rw [atIndex, opposite] at h
          exact h
        exact (base_sheets_glued x branch v).symm.trans
          (by simpa only [endpoint] using (walk_quotient x v true i.val).symm)
  right_inv := fun _ => rfl

/-- The filled surface carries four vertices, two lifts of each open edge and two lifts
of each open face. This is its alternating cell count. -/
theorem simply_branched_euler (x : Labels) (branch : SimplyBranched x) :
    (Nat.card (CoverVertex x) : ℤ) - Nat.card (Edge × Bool) + Nat.card (Face × Bool) = -4 := by
  rw [Nat.card_congr (verticesOfBranched x branch)]
  simp only [Nat.card_eq_fintype_card]
  decide +kernel

private def increasingEdgeOrientation (corners : Bool → Corner) : Bool :=
  (corners false + 1) == corners true

private def orientationTwist (e : Edge) : Bool :=
  increasingEdgeOrientation (lowerCorners e) == increasingEdgeOrientation (upperCorners e)

/-- Opposite induced orientations on each glued edge characterize an orientation
of the lifted triangles. -/
def ConsistentOrientation (x : Labels) (positive : Face → Bool → Bool) : Prop :=
  ∀ (e : Edge) (sheet : Bool),
    positive (upperFace e) (sheet ^^ x e) = (positive (lowerFace e) sheet ^^ orientationTwist e)

private theorem rename_orientation (x : Labels) (rename : Face → Bool)
    (positive : Face → Bool → Bool) (valid : ConsistentOrientation x positive) :
    ConsistentOrientation (renameSheets rename x) (fun f b => positive f (b ^^ rename f)) := by
  intro e sheet
  have changeSheet :
      ((sheet ^^ renameSheets rename x e) ^^ rename (upperFace e)) =
        ((sheet ^^ rename (lowerFace e)) ^^ x e) := by
    unfold renameSheets
    cases sheet <;> cases (x e) <;> cases (rename (lowerFace e)) <;>
      cases (rename (upperFace e)) <;> rfl
  change positive (upperFace e) ((sheet ^^ renameSheets rename x e) ^^ rename (upperFace e)) =
    (positive (lowerFace e) (sheet ^^ rename (lowerFace e)) ^^ orientationTwist e)
  rw [changeSheet]
  exact valid e (sheet ^^ rename (lowerFace e))

private theorem no_complement_fixed (b : Bool) : b ≠ !b := by
  cases b <;> decide

private theorem normal_no_orientation (a b : Bool) (positive : Face → Bool → Bool) :
    ¬ ConsistentOrientation (normalLabels a b) positive := by
  intro valid
  cases a
  · have along2 := valid 2 false
    have along10 := valid 10 false
    have along9 := valid 9 false
    have along1 := valid 1 false
    change positive 5 false = (positive 0 false ^^ false) at along2
    change positive 5 false = (positive 6 false ^^ false) at along10
    change positive 7 false = (positive 6 false ^^ false) at along9
    change positive 7 false = (positive 0 false ^^ true) at along1
    simp only [Bool.xor_false, Bool.xor_true] at along2 along10 along9 along1
    exact no_complement_fixed _ (along2.symm.trans
      (along10.trans (along9.symm.trans along1)))
  · have along5 := valid 5 false
    have along3 := valid 3 false
    have along7 := valid 7 false
    have along6 := valid 6 false
    have along10 := valid 10 false
    have along9 := valid 9 false
    change positive 7 false = (positive 2 false ^^ false) at along5
    change positive 3 false = (positive 2 false ^^ false) at along3
    change positive 3 false = (positive 4 false ^^ true) at along7
    change positive 5 false = (positive 4 false ^^ false) at along6
    change positive 5 false = (positive 6 false ^^ false) at along10
    change positive 7 false = (positive 6 false ^^ false) at along9
    simp only [Bool.xor_false, Bool.xor_true] at along5 along3 along7 along6 along10 along9
    have endpoint := along9.trans (along10.symm.trans along6)
    have other := along5.trans (along3.symm.trans along7)
    exact no_complement_fixed _ (endpoint.symm.trans other)

/-- Every simply branched double lift of the eight-octant gluing is nonorientable. -/
theorem simply_branched_nonorientable (x : Labels) (branch : SimplyBranched x) :
    ¬ ∃ positive, ConsistentOrientation x positive := by
  rintro ⟨positive, valid⟩
  obtain ⟨rename, a, b, _, standard⟩ := every_branch_gluing_has_normal_form x branch
  have renamed := rename_orientation x rename positive valid
  rw [standard] at renamed
  exact normal_no_orientation a b _ renamed

/-- The ordered corners of all lifted faces which meet one filled vertex. -/
abbrev CornerIncidence {x : Labels} (q : CoverVertex x) :=
  { c : LiftedCorner // Quot.mk (gluedCorner x) c = q }

private noncomputable def cornerIncidenceEquiv (x : Labels) (branch : SimplyBranched x)
    (q : CoverVertex x) : CornerIncidence q ≃ Fin 6 × Bool where
  toFun a := a.val.2
  invFun p := ⟨(vertexProjection x q, p), (verticesOfBranched x branch).injective rfl⟩
  left_inv a := by
    apply Subtype.ext
    change (vertexProjection x q, a.val.2) = a.val
    have base : vertexProjection x q = a.val.1 :=
      congrArg (vertexProjection x) a.property.symm
    exact Prod.ext base rfl
  right_inv _ := rfl

private theorem corner_incidence_count (x : Labels) (branch : SimplyBranched x)
    (q : CoverVertex x) : Nat.card (CornerIncidence q) = 12 := by
  rw [Nat.card_congr (cornerIncidenceEquiv x branch q), Nat.card_eq_fintype_card]
  decide

/-- The total angle at a lifted cone of right-angled spherical octants. -/
theorem octant_cone_angle (x : Labels) (branch : SimplyBranched x)
    (q : CoverVertex x) :
    (Nat.card (CornerIncidence q) : ℝ) * (Real.pi / 2) = 6 * Real.pi := by
  rw [corner_incidence_count x branch q]
  push_cast
  ring

/-- Face spherical excess, total vertex deficit, and their Euler sum for the lift. -/
theorem octant_curvature (x : Labels) (branch : SimplyBranched x) :
    let faceCurvature := (Nat.card (Face × Bool) : ℝ) * (3 * (Real.pi / 2) - Real.pi)
    let vertexDeficit := (Nat.card (CoverVertex x) : ℝ) * (2 * Real.pi - 6 * Real.pi)
    faceCurvature = 8 * Real.pi ∧ vertexDeficit = -16 * Real.pi ∧
      faceCurvature + vertexDeficit = 2 * Real.pi *
        ((Nat.card (CoverVertex x) : ℝ) - Nat.card (Edge × Bool) + Nat.card (Face × Bool)) := by
  dsimp only
  rw [Nat.card_congr (verticesOfBranched x branch)]
  have faceCount : Nat.card (Face × Bool) = 16 := by
    rw [Nat.card_eq_fintype_card]
    decide
  have edgeCount : Nat.card (Edge × Bool) = 24 := by
    rw [Nat.card_eq_fintype_card]
    decide
  have coneCount : Nat.card Vertex = 4 := by
    rw [Nat.card_eq_fintype_card]
    decide
  rw [faceCount, edgeCount, coneCount]
  push_cast
  constructor
  · ring
  constructor <;> ring

end D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.CellGluing
