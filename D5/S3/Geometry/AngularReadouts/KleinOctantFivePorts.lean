/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantFivePorts
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantFivePorts
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A fifth collar at an upper triangle turns a fixed charge into the homogeneous one-or-five port relation. Zero pins on four terminals force a unique source of one. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantCopyChart

namespace D5.S3.Geometry.AngularReadouts.KleinOctantFivePorts
open KleinOctantExactOne KleinOctantFaceCochain KleinOctantBareLinks KleinOctantIntervalCochain
open TriangularPortCollar
set_option autoImplicit false

/-- The new terminal is the upper triangle at (true,false). -/
abbrev Port := Option Site
abbrev Word := Port → Bool
def faces (neg : Bool) (b : Word) : Faces (ZMod 4) where
  lower x y := signed neg (if b (some (x,y)) then 1 else 0)
  upper x y := signed neg (if (x,y)=(false,false) then -1 else if (x,y)=(true,false) ∧ b none then 1 else 0)

def countOn (b : Word) := (Finset.univ.filter (fun i => b i=true)).card

theorem criterion (neg : Bool) (b : Word) : total (faces neg b)=0 ↔ countOn b=1 ∨ countOn b=5 := by
  revert neg b
  decide +kernel

theorem control (b : Word) : (countOn b=1 ∨ countOn b=5) ↔
    KleinOctantCopyChart.accepts (b none) (b ∘ some) := by
  unfold KleinOctantCopyChart.accepts
  revert b
  decide +kernel

theorem source (b : Word) : (countOn b=1 ∨ countOn b=5) ∧ (∀ s, b (some s)=false) ↔
    b=fun p => p.isNone := by
  constructor
  · have h : ∀ w : Word, (countOn w=1 ∨ countOn w=5) → (∀ s, w (some s)=false) → ∀ p, w p=p.isNone := by
      decide +kernel
    exact fun ⟨ok,pins⟩ => funext (h b ok pins)
  · rintro rfl
    exact ⟨by decide +kernel,fun _ => rfl⟩

abbrev Cochain := Edges (ZMod 4)
def boundary (e : Cochain) : Port → Triangle (ZMod 4)
  | some s => lowerEdges e s
  | none => ![e.diagonal true false,-e.horizontal true true,e.vertical true false]

theorem flux_boundary (e : Cochain) (p : Port) :
    flux (boundary e p)=p.elim ((measure e).upper true false) (fun s => (measure e).lower s.1 s.2) := by
  cases p with
  | some s => rfl
  | none => simp [flux,boundary,KleinOctantFaceCochain.measure,sub_eq_add_neg]

structure Chart where
  core : Cochain
  layer : Layer (ZMod 4)
  collars : Port → Lift (ZMod 4)

def fill (neg : Bool) (b : Word) : Chart :=
  let e := reconstruct (faces neg b) 0 0
  ⟨e,copy (edgeValue e),fun p => lift (boundary e p)⟩

def fits (neg : Bool) (b : Word) (z : Chart) :=
  measure z.core=faces neg b ∧ Pinned z.core ∧ flat (edgeValue z.core) z.layer ∧
    ∀ p, Fits (boundary (topEdges z.layer) p) (z.collars p)

theorem unique_fill (neg : Bool) (b : Word) (z : Chart) :
    fits neg b z ↔ (countOn b=1 ∨ countOn b=5) ∧ z=fill neg b := by
  rcases z with ⟨e,a,cs⟩
  constructor
  · rintro ⟨f,p,h,side⟩
    obtain ⟨sum,he⟩ := (pinned_iff ..).mp ⟨f,p⟩
    obtain rfl : a=copy (edgeValue e) := (flat_iff ..).mp h
    obtain rfl : cs=fun i => lift (boundary e i) := funext fun i => (fits_iff ..).mp (side i)
    change e=reconstruct (faces neg b) 0 0 at he
    subst e
    exact ⟨(criterion ..).mp sum,rfl⟩
  · rintro ⟨ok,h⟩
    have he := congrArg Chart.core h
    have ha := congrArg Chart.layer h
    have hc := congrArg Chart.collars h
    obtain ⟨f,p⟩ := (pinned_iff ..).mpr ⟨(criterion ..).mpr ok,he⟩
    refine ⟨f,p,(flat_iff ..).mpr (ha.trans (congrArg (fun v => copy (edgeValue v)) he.symm)),?_⟩
    intro i
    apply (fits_iff ..).mpr
    rw [ha]
    exact congrFun hc i

def lid (z : Chart) (i : Port) := (z.collars i).top

theorem lid_read {n : Bool} {b : Word} {z : Chart} (h : fits n b z) (i : Port) :
    lid z i=code (signed n (if b i then (1:ZMod 4) else 0)) := by
  obtain ⟨f,_,h,side⟩ := h
  have hc := (fits_iff ..).mp (side i)
  rw [top_eq _ h] at hc
  unfold lid
  rw [hc]
  change code (flux (boundary z.core i))=_
  rw [flux_boundary,f]
  cases i with
  | none => simp [Option.elim,faces]
  | some s => rfl

theorem seam {l r : Chart} {a b : Word} (hl : fits false a l) (hr : fits true b r) (i j : Port) :
    lid l i=reverse (lid r j) ↔ a i=b j := by
  rw [lid_read hl,lid_read hr]
  change code (if a i then (1:ZMod 4) else 0)=reverse (code (-(if b j then 1 else 0))) ↔ _
  rw [reversed_seam]
  cases a i <;> cases b j <;> decide

theorem pin {n : Bool} {a : Word} {z : Chart} (h : fits n a z) (i : Port) :
    lid z i=code 0 ↔ a i=false := by
  rw [lid_read h]
  cases n <;> cases a i <;> decide

end D5.S3.Geometry.AngularReadouts.KleinOctantFivePorts
