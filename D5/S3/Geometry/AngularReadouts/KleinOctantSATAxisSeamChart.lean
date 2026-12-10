/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATAxisSeamChart
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATAxisSeamChart
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: On the cut two-by-two Klein square the eight octant faces have six global axis labellings. The book's horizontal shift and vertical reflection boundary identifications select exactly the labelling x+y modulo three. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisFacePropagation

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisSeamChart
set_option autoImplicit false

open Finset Equiv KleinOctantSATSharedAxisFaces KleinOctantSATAxisFacePropagation
abbrev Vertex := Fin 3 × Fin 3
abbrev Tile := Fin 2 × Fin 2 × Bool

def face (t : Tile) : Face Vertex :=
  let x := t.1
  let y := t.2.1
  if t.2.2 then ![(x.castSucc,y.castSucc),(x.succ,y.succ),(x.castSucc,y.succ)]
  else ![(x.castSucc,y.castSucc),(x.succ,y.castSucc),(x.succ,y.succ)]

def base (v : Vertex) : Axis := v.1+v.2
def seams (a : Vertex → Axis) : Prop :=
  (∀ y,a (2,y)=a (0,y)+2) ∧ (∀ x,a (2-x,0)=1-a (x,2))

private theorem base_legal : ∀ t,Legal (face t) base := by unfold Legal Function.Injective; decide
theorem base_seams : seams base := by unfold seams; decide
private def seed : Tile := (0,0,false)

private instance touchDec (s t : Tile) : Decidable (Touch face s t) := by unfold Touch; infer_instance

private theorem connected (t : Tile) : Relation.ReflTransGen (Touch face) seed t := by
  have reach : ∀ s : Tile,∃ a b,Touch face seed a ∧ Touch face a b ∧ Touch face b s := by
    decide +kernel
  obtain ⟨a,b,first,second,third⟩ := reach t
  exact ((Relation.ReflTransGen.single first).tail second).tail third

private theorem covered : ∀ v,∃ t i,face t i=v := by decide +kernel

noncomputable def cutSolutions : Perm Axis ≃ Solution face := orbit face seed connected covered ⟨base,base_legal⟩

open scoped Classical in
theorem cut_count : Fintype.card (Solution face)=6 :=
  (Fintype.card_congr cutSolutions.symm).trans (by decide)

theorem sewn_iff (a : Vertex → Axis) : ((∀ t,Legal (face t) a) ∧ seams a) ↔ a=base := by
  constructor
  · rintro ⟨legal,glue⟩
    obtain ⟨σ,eq⟩ := cutSolutions.surjective ⟨a,legal⟩
    have colors : σ ∘ base=a := congrArg Subtype.val eq
    have rigid : ∀ g : Axis → Axis, seams (g ∘ base) → ∀ i,g i=i := by unfold seams; decide
    funext v
    rw [←colors]
    exact rigid σ (colors ▸ glue) (base v)
  · rintro rfl
    exact ⟨base_legal,base_seams⟩


end D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisSeamChart
