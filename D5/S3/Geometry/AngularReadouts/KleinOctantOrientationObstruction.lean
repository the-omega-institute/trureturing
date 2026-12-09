/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantOrientationObstruction
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantOrientationObstruction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A period-one integral edge cochain detects twice the coefficient of any selected face. The signed eight-triangle mesh has no nonzero integral two-cycle and in particular no coherent choice of face orientations. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantBareLinks

namespace D5.S3.Geometry.AngularReadouts.KleinOctantOrientationObstruction
open KleinOctantExactOne KleinOctantFaceCochain
set_option autoImplicit false

abbrev Face := Bool × Site

def sample (f : Faces ℤ) (i : Face) := if i.1 then f.upper i.2.1 i.2.2 else f.lower i.2.1 i.2.2

def pulse (p : Face) : Faces ℤ where
  lower x y := if (false,x,y)=p then 2 else 0
  upper x y := if (true,x,y)=p then 2 else 0

def probe (p : Face) := reconstruct (pulse p) 0 1

theorem single_face (p : Face) : measure (probe p)=pulse p := by
  apply measure_reconstruct
  revert p
  decide +kernel

/-- Evaluate the boundary of an integer face chain against an edge cochain. -/
def pairing (z : Face → ℤ) (e : Edges ℤ) := ∑ i, z i * sample (measure e) i

theorem detects (z : Face → ℤ) (p : Face) : pairing z (probe p)=z p*2 := by
  have val (i : Face) : sample (pulse p) i=if i=p then 2 else 0 := by
    rcases i with ⟨u,x,y⟩
    cases u <;> rfl
  simp [pairing,single_face,val,mul_ite]

theorem integral_cycle (z : Face → ℤ) : (∀ e, pairing z e=0) ↔ z=0 := by
  constructor
  · intro h
    funext p
    have eq := h (probe p)
    rw [detects] at eq
    change z p=0
    omega
  · rintro rfl
    simp [pairing]

theorem no_orientation : ¬∃ sign : Face → Bool, ∀ e, pairing (fun p => if sign p then 1 else -1) e=0 := by
  rintro ⟨sign,h⟩
  have impossible := congrFun ((integral_cycle _).mp h) (false,false,false)
  cases hs : sign (false,false,false) <;> simp [hs] at impossible

end D5.S3.Geometry.AngularReadouts.KleinOctantOrientationObstruction
