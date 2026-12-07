/- GID: D5/S3/Geometry/AngularReadouts/TetrahedralPortBlock
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/TetrahedralPortBlock
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A central tetrahedron with three stacked tetrahedra at each face separates four signal ports while preserving every four-face constraint with unique wire labels. -/
import D5.S3.Geometry.AngularReadouts.PairedFaceSubdivision

namespace D5.S3.Geometry.AngularReadouts.TetrahedralPortBlock
open PairedFaceSubdivision TetrahedralThreeLiteral

set_option autoImplicit false

abbrev Cell := Option (Fin 4 × Fin 3)
abbrev Flag := Cell × Fin 4

private def fresh (p : Fin 4) (s : ℕ) : ℕ := 4 + 3*p.val + s

/-- The vertices of each simplex are in increasing order. Each layer slides a
    three-vertex window and appends a vertex used only in this port branch. -/
def corners : Cell → Fin 4 → ℕ
  | none => fun i => i.val
  | some (p,s) =>
    let a := p.succAbove 0
    let b := p.succAbove 1
    let c := p.succAbove 2
    match s with
    | 0 => ![a.val,b.val,c.val,fresh p 0]
    | 1 => ![b.val,c.val,fresh p 0,fresh p 1]
    | 2 => ![c.val,fresh p 0,fresh p 1,fresh p 2]

def triangle (f : Flag) (i : Fin 3) := corners f.1 (f.2.succAbove i)

def port (p : Fin 4) : Flag := (some (p,2),0)

/-- Stage zero meets the central face; every later stage meets its predecessor.
    Face 3 faces inward and face 0 faces outward. -/
def seam (u v : Flag) : Prop :=
  match u, v with
  | (none,p), (some (q,t),j) => p=q ∧ t=0 ∧ j=3
  | (some (p,s),i), (some (q,t),j) => p=q ∧ t.val=s.val+1 ∧ i=0 ∧ j=3
  | _, _ => False

instance (u v : Flag) : Decidable (seam u v) := by
  unfold seam
  split <;> infer_instance

theorem ordered (c : Cell) : StrictMono (corners c) := by
  revert c
  decide +kernel

/-- This checks all 52 face flags. Sorted triples identify exactly the declared seams. -/
theorem triangle_eq_iff (u v : Flag) :
    triangle u = triangle v ↔ u = v ∨ seam u v ∨ seam v u := by
  revert u v
  decide +kernel

theorem ports_disjoint (p q : Fin 4) (h : p ≠ q) (i j : Fin 3) :
    triangle (port p) i ≠ triangle (port q) j := by
  revert p q
  decide +revert +kernel

/-- The order in which the central cell and the twelve collars are stacked. -/
def position : Cell → ℕ
  | none => 0
  | some (p,s) => 1 + 3*p.val + s.val

def previous (p : Fin 4) (s : Fin 3) : Flag :=
  match s with
  | 0 => (none,p)
  | 1 => (some (p,0),0)
  | 2 => (some (p,1),0)

/-- At each of the twelve stages the base already exists, and the apex is
    strictly larger than every vertex in every preceding tetrahedron. -/
theorem stacking (p : Fin 4) (s : Fin 3) :
    position (previous p s).1 < position (some (p,s)) ∧
    triangle (previous p s) = triangle (some (p,s),3) ∧
    ∀ c : Cell, position c < position (some (p,s)) → ∀ i : Fin 4,
      corners c i < corners (some (p,s)) 3 := by
  revert p s
  decide +kernel

/-- The two other faces of each collar cell are pinned to zero. The three
    layers transmit a central bit to the outer triangle. -/
theorem wire_block_iff (a b : Fin 4 → Bool) (u v : Fin 4 → Bool) :
    (∀ p, wire (a p) (u p) ∧ wire (u p) (v p) ∧ wire (v p) (b p)) ↔
      b = a ∧ u = a ∧ v = a := by
  simp only [wire_iff]
  constructor
  · intro h
    exact ⟨funext fun p => ((h p).1.trans ((h p).2.1.trans (h p).2.2)).symm,
      funext fun p => (h p).1.symm, funext fun p => ((h p).1.trans (h p).2.1).symm⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact fun _ => ⟨rfl,rfl,rfl⟩

end D5.S3.Geometry.AngularReadouts.TetrahedralPortBlock
