/- GID: D5/S3/Geometry/AngularReadouts/PairedFaceSubdivision
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/PairedFaceSubdivision
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two private pinned comparator cells per inner face remove self-adjacency and multiple dual edges with a unique extension of the binary labels. -/
import D5.S3.Geometry.AngularReadouts.PairedFaceCopies
import Mathlib.Tactic.FinCases

namespace D5.S3.Geometry.AngularReadouts.PairedFaceSubdivision
open TetrahedralThreeLiteral TetrahedralPrefixWindow

set_option autoImplicit false

variable {C E : Type*}

/-- Two faces of a straight wire are pinned to zero, one among the
    input pair and one among the output pair. -/
def wire (a z : Bool) := cell a false z false

private theorem wire_iff (a z : Bool) : wire a z ↔ a = z := by
  simp only [wire, cell, face_order_iff]
  cases a <;> cases z <;> decide

/-- Left and right half-face labels are allowed to vary independently at the source.
    The subdivided edge has exactly one extra bit, the middle segment. -/
theorem labels_iff (left right mid : E → Bool) :
    (∀ e, wire (left e) (mid e) ∧ wire (mid e) (right e)) ↔
      left = right ∧ mid = left := by
  simp only [wire_iff]
  constructor
  · intro h
    exact ⟨funext fun e => (h e).1.trans (h e).2, funext fun e => (h e).1.symm⟩
  · rintro ⟨rfl,rfl⟩
    exact fun _ => ⟨rfl,rfl⟩

abbrev Node (C E : Type*) := C ⊕ (E × Bool)

def ends (left right : E → C) (e : E) (j : Fin 3) : Node C E × Node C E :=
  match j with
  | 0 => (.inl (left e), .inr (e,false))
  | 1 => (.inr (e,false), .inr (e,true))
  | 2 => (.inr (e,true), .inl (right e))

theorem no_loop (left right : E → C) (e : E) (j : Fin 3) :
    (ends left right e j).1 ≠ (ends left right e j).2 := by
  fin_cases j <;> simp [ends]

/-- Even a loop on one original node, or many edges with identical endpoints,
    acquires pairwise distinct unordered edges in the subdivided dual graph. -/
theorem no_parallel (left right : E → C) (e f : E) (i j : Fin 3) :
    (ends left right e i = ends left right f j ∨
      ends left right e i = (ends left right f j).swap) → e = f ∧ i = j := by
  fin_cases i <;> fin_cases j <;> simp [ends]
  all_goals tauto

end D5.S3.Geometry.AngularReadouts.PairedFaceSubdivision
