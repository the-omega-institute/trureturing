/- GID: D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/DevelopingTransport
   generality: G
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/DevelopingTransport
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Lifted edge walks retain the tetrahedral action and kill the squared meridians. -/

import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.CellGluing
import Mathlib.Data.List.OfFn

namespace D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.DevelopingTransport

open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.CellGluing

abbrev Signs := Corner → Bool

private def otherCorner (a b : Corner) : Corner :=
  ⟨(3 - (a.val + b.val)) % 3, Nat.mod_lt _ (by decide)⟩

private def across (source target : Bool → Corner) (signs : Signs) (k : Corner) : Bool :=
  if k = target false then signs (source false)
  else if k = target true then signs (source true)
  else !signs (otherCorner (source false) (source true))

/-- A crossing fixes the signed shared endpoints and negates the opposite signed axis. -/
def cross (e : Edge) (f : Face) (signs : Signs) : Option (Face × Signs) :=
  if f = lowerFace e then some (upperFace e, across (lowerCorners e) (upperCorners e) signs)
  else if f = upperFace e then some (lowerFace e, across (upperCorners e) (lowerCorners e) signs)
  else none

structure Reading where
  face : Face
  sheet : Bool
  signs : Signs

def follow (x : Labels) (start : Reading) : List Edge → Option Reading
  | [] => some start
  | e :: path => do
    let (face, signs) ← cross e start.face start.signs
    follow x ⟨face, start.sheet ^^ x e, signs⟩ path

private theorem follow_append (x : Labels) (r : Reading) (p q : List Edge) :
    follow x r (p ++ q) = (follow x r p).bind (fun next => follow x next q) := by
  induction p generalizing r with
  | nil => rfl
  | cons e p ih =>
    simp only [List.cons_append, follow]
    cases cross e r.face r.signs with
    | none => rfl
    | some next => exact ih ⟨next.1, r.sheet ^^ x e, next.2⟩

private def nextFace : Face → List Edge :=
  ![[], [0], [1,9,10,6,7,3], [1,9,10,6,7],
    [1,9,10,6], [1,9,10], [1,9], [1]]

private def freeEdge : Fin 5 → Edge := ![2,4,5,8,11]

def basisLoop (i : Fin 5) : List Edge :=
  let e := freeEdge i
  nextFace (lowerFace e) ++ [e] ++ (nextFace (upperFace e)).reverse

/-- The four sign assignments of even parity label the positive tetrahedron. -/
def tetrahedron : Vertex → Signs :=
  ![![false,false,false], ![false,true,true], ![true,false,true], ![true,true,false]]

private def signParity (x : Signs) : Bool := x 0 ^^ x 1 ^^ x 2

private def faceParity (f : Face) : Bool := f.val % 2 = 1

private def gradePreserved (e : Edge) (f : Face) (signs : Signs) : Bool :=
  match cross e f signs with
  | none => true
  | some (g,newSigns) => decide
    ((signParity newSigns ^^ faceParity g) = (signParity signs ^^ faceParity f))

private theorem cross_preserves_grade : ∀ e f signs, gradePreserved e f signs = true := by
  decide +kernel

/-- With the starting face fixed, every legal closed walk preserves even parity. -/
theorem closed_walk_preserves_parity (x : Labels) (r endReading : Reading) (p : List Edge)
    (run : follow x r p = some endReading) (closed : endReading.face = r.face) :
    signParity endReading.signs = signParity r.signs := by
  suffices grade : (signParity endReading.signs ^^ faceParity endReading.face) =
      (signParity r.signs ^^ faceParity r.face) by
    rw [closed] at grade
    exact Bool.xor_left_inj.mp grade
  clear closed
  induction p generalizing r with
  | nil =>
    have eq : r = endReading := Option.some.inj run
    simp [eq]
  | cons e p ih =>
    have grade := cross_preserves_grade e r.face r.signs
    simp only [follow] at run
    cases h : cross e r.face r.signs with
    | none => simp [h] at run
    | some next =>
      rcases next with ⟨f,signs⟩
      unfold gradePreserved at grade
      rw [h] at run grade
      exact (ih ⟨f, r.sheet ^^ x e, signs⟩ run).trans (of_decide_eq_true grade)

private def generatorAction : Fin 5 → Vertex → Vertex :=
  ![![2,0,3,1], ![1,0,3,2], ![3,1,2,0], ![0,3,2,1], ![3,0,1,2]]

private def agrees (r : Option Reading) (face : Face) (sheet : Bool) (signs : Signs) : Prop :=
  match r with
  | none => False
  | some actual => actual.face = face ∧ actual.sheet = sheet ∧ actual.signs = signs

private instance (r : Option Reading) (face : Face) (sheet : Bool) (signs : Signs) :
    Decidable (agrees r face sheet signs) := by
  unfold agrees
  split <;> infer_instance

theorem fundamental_loop_transport :
    ∀ a b i v sheet,
    agrees (follow (normalLabels a b) ⟨0,sheet,tetrahedron v⟩ (basisLoop i))
      0 (sheet ^^ normalLabels a b (freeEdge i)) (tetrahedron (generatorAction i v)) := by
  decide +kernel

def meridian (v : Vertex) : List Edge :=
  let path := nextFace (linkFaces v 0)
  path ++ List.ofFn (linkEdges v) ++ path.reverse

private def halfTurns : Vertex → Vertex → Vertex :=
  ![![1,0,3,2], ![2,3,0,1], ![2,3,0,1], ![3,2,1,0]]

/-- A single meridian exchanges the sheets and acts by a nontrivial double transposition. -/
theorem meridian_transport :
    ∀ a b v w sheet,
    agrees (follow (normalLabels a b) ⟨0,sheet,tetrahedron w⟩ (meridian v))
      0 (!sheet) (tetrahedron (halfTurns v w)) := by
  decide +kernel


private def wordAction : List (Fin 5) → Vertex → Vertex
  | [], v => v
  | i :: rest, v => wordAction rest (generatorAction i v)

private def wordSheet (x : Labels) : List (Fin 5) → Bool → Bool
  | [], s => s
  | i :: rest, s => wordSheet x rest (s ^^ x (freeEdge i))

private theorem agrees_iff (r : Option Reading) (f : Face) (s : Bool) (t : Signs) :
    agrees r f s t ↔ r = some ⟨f,s,t⟩ := by
  cases r with
  | none => simp [agrees]
  | some actual =>
    rcases actual with ⟨a,b,c⟩
    simp [agrees, Reading.mk.injEq]

private theorem word_transport (a b : Bool) (word : List (Fin 5)) (v : Vertex) (sheet : Bool) :
    follow (normalLabels a b) ⟨0,sheet,tetrahedron v⟩ (word.flatMap basisLoop) =
      some ⟨0, wordSheet (normalLabels a b) word sheet, tetrahedron (wordAction word v)⟩ := by
  induction word generalizing v sheet with
  | nil => rfl
  | cons i word ih =>
    rw [List.flatMap_cons, follow_append, (agrees_iff _ _ _ _).mp
      (fundamental_loop_transport a b i v sheet)]
    exact ih (generatorAction i v) (sheet ^^ normalLabels a b (freeEdge i))

private def permutationTable : Fin 24 → (Vertex → Vertex) :=
  ![![0,1,2,3], ![0,1,3,2], ![0,2,1,3],
    ![0,2,3,1], ![0,3,1,2], ![0,3,2,1],
    ![1,0,2,3], ![1,0,3,2], ![1,2,0,3],
    ![1,2,3,0], ![1,3,0,2], ![1,3,2,0],
    ![2,0,1,3], ![2,0,3,1], ![2,1,0,3],
    ![2,1,3,0], ![2,3,0,1], ![2,3,1,0],
    ![3,0,1,2], ![3,0,2,1], ![3,1,0,2],
    ![3,1,2,0], ![3,2,0,1], ![3,2,1,0]]

/-- Witness words in the five based face loops, ordered by their tetrahedral permutations. -/
private def permutationWords : Fin 24 → List (Fin 5) :=
  ![[], [0,4,0], [1,0], [0,4,1],
    [4,2], [3], [0,4,2], [1],
    [4,0], [3,1], [1,2], [0,4],
    [0,3], [0], [4,1], [3,0],
    [0,2], [0,3,2], [4], [3,2],
    [0,3,1], [2], [0,3,0], [0,0]]

private theorem table_exhausts_permutations :
    ∀ σ : Vertex → Vertex,
      (∀ i j, σ i = σ j → i = j) →
      ∃ index : Fin 24, permutationTable index = σ := by
  decide +kernel

private theorem permutation_words_match :
    ∀ index v, wordAction (permutationWords index) v = permutationTable index v := by
  decide +kernel

/-- A meridian and the second free loop have the same half-turn.
Only the meridian switches sheets after tree normalization. -/
private def switchLoop : List Edge := meridian 0 ++ basisLoop 1

private theorem switch_loop_transport :
    ∀ a b v sheet, agrees (follow (normalLabels a b) ⟨0,sheet,tetrahedron v⟩ switchLoop)
      0 (!sheet) (tetrahedron v) := by
  decide +kernel

/-- Actual closed paths in every normalized simple double cover realize all of S4. -/
theorem normalized_cover_full_holonomy (a b : Bool) (σ : Equiv.Perm Vertex) :
    ∃ path : List Edge, ∀ v,
      follow (normalLabels a b) ⟨0,false,tetrahedron v⟩ path =
        some ⟨0,false,tetrahedron (σ v)⟩ := by
  obtain ⟨index, label⟩ := table_exhausts_permutations σ (fun _ _ eq => σ.injective eq)
  let word := permutationWords index
  let returns := wordSheet (normalLabels a b) word false
  have action v : wordAction word v = σ v := by
    rw [permutation_words_match index v, label]
  refine ⟨word.flatMap basisLoop ++ (if returns then switchLoop else []), fun v => ?_⟩
  rw [follow_append, word_transport, action]
  change follow (normalLabels a b) ⟨0,returns,tetrahedron (σ v)⟩
    (if returns then switchLoop else []) = some ⟨0,false,tetrahedron (σ v)⟩
  cases h : returns
  · simp [h, follow]
  · simpa [h] using (agrees_iff _ _ _ _).mp (switch_loop_transport a b (σ v) true)

private def renameReading (p : Face → Bool) (r : Reading) : Reading :=
  { r with sheet := r.sheet ^^ p r.face }

private theorem cross_endpoints {e : Edge} {f g : Face} {x y : Signs}
    (h : cross e f x = some (g,y)) :
    (f = lowerFace e ∧ g = upperFace e) ∨ (f = upperFace e ∧ g = lowerFace e) := by
  unfold cross at h
  split at h
  · rename_i lower
    exact Or.inl ⟨lower, congrArg Prod.fst (Option.some.inj h).symm⟩
  · split at h
    · rename_i upper
      exact Or.inr ⟨upper, congrArg Prod.fst (Option.some.inj h).symm⟩
    · contradiction

private theorem follow_rename (x : Labels) (p : Face → Bool) (r : Reading) (path : List Edge) :
    follow (renameSheets p x) (renameReading p r) path =
      (follow x r path).map (renameReading p) := by
  induction path generalizing r with
  | nil => rfl
  | cons e path ih =>
    simp only [follow, renameReading]
    cases step : cross e r.face r.signs with
    | none => rfl
    | some next =>
      rcases next with ⟨g,signs⟩
      have parity :
          (r.sheet ^^ p r.face ^^ renameSheets p x e) = ((r.sheet ^^ x e) ^^ p g) := by
        rcases cross_endpoints step with ⟨hf,hg⟩ | ⟨hf,hg⟩ <;>
          simp [renameSheets, hf, hg, Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm]
      change follow (renameSheets p x) ⟨g,_,signs⟩ path =
        (follow x ⟨g,_,signs⟩ path).map (renameReading p)
      rw [parity]
      exact ih ⟨g,r.sheet ^^ x e,signs⟩

/-- Relabeling faces leaves based lifted walks and their tetrahedral action invariant.
Every simply branched double gluing has full residual tetrahedral holonomy. -/
theorem branched_cover_full_holonomy (x : Labels) (branch : SimplyBranched x)
    (σ : Equiv.Perm Vertex) :
    ∃ path : List Edge, ∀ v, follow x ⟨0,false,tetrahedron v⟩ path =
      some ⟨0,false,tetrahedron (σ v)⟩ := by
  obtain ⟨p,a,b,fixed,labels⟩ := every_branch_gluing_has_normal_form x branch
  obtain ⟨path, action⟩ := normalized_cover_full_holonomy a b σ
  refine ⟨path, fun v => ?_⟩
  have transported := follow_rename x p ⟨0,false,tetrahedron v⟩ path
  rw [labels] at transported
  simp only [renameReading, fixed, Bool.xor_false] at transported
  rw [action v] at transported
  cases outcome : follow x ⟨0,false,tetrahedron v⟩ path with
  | none => simp [outcome] at transported
  | some endReading =>
    rcases endReading with ⟨f,s,signs⟩
    simp only [outcome, Option.map_some] at transported
    have eq := Option.some.inj transported
    have face : 0 = f := congrArg Reading.face eq
    subst f
    have unchanged : (⟨0,false,tetrahedron (σ v)⟩ : Reading) = ⟨0,s,signs⟩ := by
      simpa [renameReading, fixed] using eq
    exact congrArg some unchanged.symm


private def connectingPath (f : Face) (fromSheet toSheet : Bool) : List Edge :=
  (if fromSheet = toSheet then [] else meridian 0) ++ nextFace f

private def reaches (r : Option Reading) (face : Face) (sheet : Bool) : Bool :=
  match r with
  | none => false
  | some actual => decide (actual.face = face ∧ actual.sheet = sheet)

private theorem normalized_cover_connected :
    ∀ a b f fromSheet toSheet,
      reaches (follow (normalLabels a b) ⟨0,fromSheet,tetrahedron 0⟩
        (connectingPath f fromSheet toSheet)) f toSheet = true := by
  decide +kernel

/-- Every lifted face is reached from the basepoint without leaving the open surface. -/
theorem connected_faces (x : Labels) (branch : SimplyBranched x) (f : Face) (sheet : Bool) :
    ∃ path signs, follow x ⟨0,false,tetrahedron 0⟩ path = some ⟨f,sheet,signs⟩ := by
  obtain ⟨p,a,b,fixed,labels⟩ := every_branch_gluing_has_normal_form x branch
  let path := connectingPath f false (sheet ^^ p f)
  have reached := normalized_cover_connected a b f false (sheet ^^ p f)
  refine ⟨path, ?_⟩
  have transport := follow_rename x p ⟨0,false,tetrahedron 0⟩ path
  rw [labels] at transport
  simp only [renameReading, fixed, Bool.xor_false] at transport
  change reaches (follow (normalLabels a b) ⟨0,false,tetrahedron 0⟩ path) f (sheet ^^ p f) = true at reached
  rw [transport] at reached
  cases reading : follow x ⟨0,false,tetrahedron 0⟩ path with
  | none => simp [reading, reaches] at reached
  | some actual =>
    rcases actual with ⟨g,q,signs⟩
    simp only [reading, Option.map_some, reaches, renameReading, decide_eq_true_eq] at reached
    obtain ⟨hf,hq⟩ := reached
    subst g
    have sameSheet := Bool.xor_left_inj.mp hq
    exact ⟨signs, by rw [sameSheet]⟩

private theorem halfTurns_involutive : ∀ v w, halfTurns v (halfTurns v w) = w := by
  decide +kernel

/-- The tetrahedral permutation of the original meridian about vertex v. -/
def meridianPermutation (v : Vertex) : Equiv.Perm Vertex where
  toFun := halfTurns v
  invFun := halfTurns v
  left_inv := halfTurns_involutive v
  right_inv := halfTurns_involutive v

theorem meridian_has_no_fixed_corner : ∀ v w, meridianPermutation v w ≠ w := by
  decide +kernel

/-- At a filled cone of a simple double cover, a meridian is the square
of the base meridian and has trivial developing transport. -/
theorem filled_meridian_transport (x : Labels) (branch : SimplyBranched x) (v w : Vertex) :
    follow x ⟨0,false,tetrahedron w⟩ (meridian v ++ meridian v) =
      some ⟨0,false,tetrahedron w⟩ := by
  obtain ⟨p,a,b,fixed,labels⟩ := every_branch_gluing_has_normal_form x branch
  have first := (agrees_iff _ _ _ _).mp (meridian_transport a b v w false)
  have second := (agrees_iff _ _ _ _).mp (meridian_transport a b v (halfTurns v w) true)
  have normalized : follow (normalLabels a b) ⟨0,false,tetrahedron w⟩ (meridian v ++ meridian v) =
      some ⟨0,false,tetrahedron w⟩ := by
    rw [follow_append, first]
    simpa [halfTurns_involutive] using second
  have transport := follow_rename x p ⟨0,false,tetrahedron w⟩ (meridian v ++ meridian v)
  rw [labels] at transport
  simp only [renameReading, fixed, Bool.xor_false] at transport
  rw [normalized] at transport
  cases outcome : follow x ⟨0,false,tetrahedron w⟩ (meridian v ++ meridian v) with
  | none => simp [outcome] at transport
  | some actual =>
    rcases actual with ⟨f,q,signs⟩
    simp only [outcome, Option.map_some] at transport
    have eq := Option.some.inj transport
    have face : 0 = f := congrArg Reading.face eq
    subst f
    have unchanged : (⟨0,false,tetrahedron w⟩ : Reading) = ⟨0,q,signs⟩ := by
      simpa [renameReading, fixed] using eq
    exact congrArg some unchanged.symm


/-- The bottom-to-top seam reverses the chart orientation. These are the two
lower bottom edges of the cut square. -/
def orientationFlip : List Edge → Bool
  | [] => false
  | e :: rest => (e == 1 || e == 7) ^^ orientationFlip rest

private def orientationLoop (a : Bool) : Fin 5 := if a then 2 else 0

private theorem orientation_loop_closes :
    ∀ a b, orientationFlip (basisLoop (orientationLoop a)) = true ∧
      reaches (follow (normalLabels a b) ⟨0,false,tetrahedron 0⟩
        (basisLoop (orientationLoop a))) 0 false = true := by
  decide +kernel

/-- The connected lifted cell surface contains a sheet-preserving closed walk
that reverses the chart orientation. -/
theorem branched_cover_orientation_reversing_loop (x : Labels) (branch : SimplyBranched x) :
    ∃ path signs, follow x ⟨0,false,tetrahedron 0⟩ path = some ⟨0,false,signs⟩ ∧
      orientationFlip path = true := by
  obtain ⟨p,a,b,fixed,labels⟩ := every_branch_gluing_has_normal_form x branch
  let path := basisLoop (orientationLoop a)
  obtain ⟨flips, reached⟩ := orientation_loop_closes a b
  have transport := follow_rename x p ⟨0,false,tetrahedron 0⟩ path
  rw [labels] at transport
  simp only [renameReading, fixed, Bool.xor_false] at transport
  change reaches (follow (normalLabels a b) ⟨0,false,tetrahedron 0⟩ path) 0 false = true at reached
  rw [transport] at reached
  cases outcome : follow x ⟨0,false,tetrahedron 0⟩ path with
  | none => simp [outcome, reaches] at reached
  | some actual =>
    rcases actual with ⟨f,bits,signs⟩
    simp only [outcome, Option.map_some, reaches, renameReading, decide_eq_true_eq] at reached
    obtain ⟨face,sheet⟩ := reached
    subst f
    have sameSheet : bits = false := by simpa [fixed] using sheet
    exact ⟨path, signs, by simpa [sameSheet] using outcome, flips⟩

end D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.DevelopingTransport
