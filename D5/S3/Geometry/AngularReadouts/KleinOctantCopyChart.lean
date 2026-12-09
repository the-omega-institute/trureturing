/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantCopyChart
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantCopyChart
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Changing one prescribed face to zero turns the four-way selector into a four-way equality constraint. For either polarity each admitted word extends uniquely through the interval layer and collars. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantIntervalCochain

namespace D5.S3.Geometry.AngularReadouts.KleinOctantCopyChart
open KleinOctantExactOne KleinOctantFaceCochain KleinOctantBareLinks KleinOctantIntervalCochain TriangularPortCollar
set_option autoImplicit false
abbrev Word := Site → Bool
abbrev Chart := State × Layer (ZMod 4)

def faces (rep neg : Bool) (b : Word) : Faces (ZMod 4) :=
  if rep then {pattern neg b with upper := fun _ _ => 0} else pattern neg b

def accepts (rep : Bool) (b : Word) := if rep then ∀ i, b i=b (false,false) else count b=1

theorem criterion (rep neg : Bool) (b : Word) : total (faces rep neg b)=0 ↔ accepts rep b := by
  cases rep
  · exact four_criterion neg b
  · unfold accepts faces
    revert neg b
    decide +kernel

def fill (rep neg : Bool) (b : Word) : Chart :=
  let e := reconstruct (faces rep neg b) 0 0
  (⟨e,fun i => lift (lowerEdges e i)⟩,copy (edgeValue e))

def fits (rep neg : Bool) (b : Word) (z : Chart) :=
  measure z.1.core=faces rep neg b ∧ Pinned z.1.core ∧ flat (edgeValue z.1.core) z.2 ∧
    ∀ i, Fits (lowerEdges (topEdges z.2) i) (z.1.collars i)

theorem unique_fill (rep neg : Bool) (b : Word) (z : Chart) :
    fits rep neg b z ↔ accepts rep b ∧ z=fill rep neg b := by
  rcases z with ⟨⟨e,cs⟩,a⟩
  constructor
  · rintro ⟨f,p,h,collars⟩
    obtain ⟨sum,he⟩ := (pinned_iff ..).mp ⟨f,p⟩
    obtain rfl : a=copy (edgeValue e) := (flat_iff ..).mp h
    have hc : cs=fun i => lift (lowerEdges e i) := funext (fun i => (fits_iff ..).mp (collars i))
    subst cs
    change e=reconstruct (faces rep neg b) 0 0 at he
    subst e
    exact ⟨(criterion ..).mp sum,rfl⟩
  · rintro ⟨ok,eq⟩
    have he := congrArg (fun w : Chart => w.1.core) eq
    have ha := congrArg Prod.snd eq
    have hc := congrArg (fun w : Chart => w.1.collars) eq
    obtain ⟨f,p⟩ := (pinned_iff ..).mpr ⟨(criterion ..).mpr ok,he⟩
    refine ⟨f,p,(flat_iff ..).mpr (ha.trans (congrArg (fun v => copy (edgeValue v)) he.symm)),?_⟩
    intro i
    apply (fits_iff ..).mpr
    rw [ha]
    exact congrFun hc i

def lid (z : Chart) (i : Site) := (z.1.collars i).top

theorem lid_read {rep neg : Bool} {b : Word} {z : Chart} (h : fits rep neg b z) (i : Site) :
    lid z i=code (signed neg (if b i then (1:ZMod 4) else 0)) := by
  obtain ⟨f,_,flatLayer,side⟩ := h
  have eq := (fits_iff ..).mp (side i)
  rw [top_eq _ flatLayer] at eq
  unfold lid
  rw [eq]
  apply congrArg code
  have read := congrArg (fun v : Faces (ZMod 4) => v.lower i.1 i.2) f
  cases rep <;> exact read

theorem seam_iff {l r : Chart} {p q : Bool} {a b : Word}
    (hl : fits p false a l) (hr : fits q true b r) (i j : Site) :
    lid l i=reverse (lid r j) ↔ a i=b j := by
  rw [lid_read hl,lid_read hr]
  change code (if a i then (1:ZMod 4) else 0)=reverse (code (-(if b j then 1 else 0))) ↔ _
  rw [reversed_seam]
  cases a i <;> cases b j <;> decide

theorem pin_iff {p : Bool} {a : Word} {z : Chart} (h : fits p false a z) (i : Site) :
    lid z i=code 0 ↔ a i=false := by
  rw [lid_read h]
  cases a i <;> decide

end D5.S3.Geometry.AngularReadouts.KleinOctantCopyChart
