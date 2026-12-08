/- GID: D5/S3/Geometry/AngularReadouts/BinaryReturnWindow
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/BinaryReturnWindow
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A single bit admits arbitrary binary observations on tetrahedral edges and faces, but existential binary parity constraints cannot implement the three-bit color-one window. -/
import D5.S3.Geometry.AngularReadouts.PortBlockEdgeLift
import D5.S3.Geometry.AngularReadouts.TwoSlotReturnTape

namespace D5.S3.Geometry.AngularReadouts.BinaryReturnWindow
open PortBlockEdgeLift TwoSlotReturnBlock IntervalTape
set_option autoImplicit false

/-- The first two faces read the drive and its XOR with a fixed offset.
    The remaining faces carry the offset and zero. -/
def wireEdges (drive offset : Bool) : Edges :=
  fill ![false,false,false] ![drive,drive ^^ offset,offset,false] false

theorem wire_faces : ∀ drive offset : Bool,
    faces (wireEdges drive offset) = ![drive,drive ^^ offset,offset,false] := by decide

/-- Any selected binary reading of a single straight return path can be exposed
    on face 1. Each drive is either the common source bit or a fixed zero. -/
theorem one_block {O : Type*} (read : FreeSlotPrefixSum.Path 12 → O → Bool)
    (root : Fin 9) (r : Fin 3) :
    ∃ drive offset : O → Bool, ∀ (bit : Bool) (j : O),
      faces (wireEdges (drive j && bit) (offset j)) 1 = read (straight root r bit) j := by
  let off := read (straight root r false)
  let on := read (straight root r true)
  refine ⟨fun j => off j ^^ on j,off,?_⟩
  intro bit j
  rw [wire_faces]
  cases bit
  · change (((off j ^^ on j) && false) ^^ off j) = off j
    cases off j <;> cases on j <;> rfl
  · change (((off j ^^ on j) && true) ^^ off j) = on j
    cases off j <;> cases on j <;> rfl

variable {I H C : Type*}

/-- A row may reuse coordinates. One term pins a bit, two equate bits,
    and four express a triangular face as the parity of its three edges. -/
def row (v : I → Bool) : List I → Bool
  | [] => false
  | j :: js => v j ^^ row v js

def mix (x y z : I → Bool) (j : I) := x j ^^ y j ^^ z j

private theorem row_mix (x y z : I → Bool) (js : List I) :
    row (mix x y z) js = (row x js ^^ row y js ^^ row z js) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    simp only [row, mix, ih]
    generalize x j = a, y j = b, z j = c, row x js = d, row y js = e, row z js = f
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl

/-- Every row is fixed in advance. Only the exposed coordinates are retained. -/
def realizes (rows : C → List (I ⊕ H)) (rhs : C → Bool) (x : I → Bool) : Prop :=
  ∃ h : H → Bool, ∀ c, row (Sum.elim x h) (rows c) = rhs c

theorem realizes_mix (rows : C → List (I ⊕ H)) (rhs : C → Bool) (x y z : I → Bool)
    (hx : realizes rows rhs x) (hy : realizes rows rhs y) (hz : realizes rows rhs z) :
    realizes rows rhs (mix x y z) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  obtain ⟨d,hd⟩ := hz
  refine ⟨mix a b d,fun c => ?_⟩
  have join : Sum.elim (mix x y z) (mix a b d) =
      mix (Sum.elim x a) (Sum.elim y b) (Sum.elim z d) := by
    funext j; cases j <;> rfl
  rw [join,row_mix,ha,hb,hd]
  cases rhs c <;> rfl

/-- Three independent source bits are visible. Color one accepts each singleton
    and rejects their coordinatewise XOR, even if auxiliary bits are free. -/
theorem no_three_bit_window (rows : C → List (Fin 3 ⊕ H)) (rhs : C → Bool) :
    ¬ ∀ x : Fin 3 → Bool, realizes rows rhs x ↔ Pass (List.ofFn x) ⟨0,3,1⟩ := by
  intro exactWindow
  let e : Fin 3 → Fin 3 → Bool := fun i j => decide (j=i)
  have singles : ∀ i, Pass (List.ofFn (e i)) ⟨0,3,1⟩ := by
    unfold Pass; decide +kernel
  have allThree := realizes_mix rows rhs (e 0) (e 1) (e 2)
    ((exactWindow _).mpr (singles 0)) ((exactWindow _).mpr (singles 1))
    ((exactWindow _).mpr (singles 2))
  have reject : ¬ Pass (List.ofFn (mix (e 0) (e 1) (e 2))) ⟨0,3,1⟩ := by
    unfold Pass; decide +kernel
  exact reject ((exactWindow _).mp allThree)

end D5.S3.Geometry.AngularReadouts.BinaryReturnWindow
