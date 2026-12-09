/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantPortNetwork
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantPortNetwork
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A system of oppositely labeled charts with matched terminal triangles and optional zero pins realizes the exact-one bit system with one decoration per witness and preserves the original weighted sum. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantExactOne

namespace D5.S3.Geometry.AngularReadouts.KleinOctantPortNetwork
open KleinOctantExactOne TriangularPortCollar
set_option autoImplicit false
variable {L R : Type*}

structure Wiring (L R : Type*) where
  seam : L × Site → R × Site → Prop
  pinLeft : L × Site → Prop
  pinRight : R × Site → Prop

abbrev Bits (L R : Type*) := (L → Site → Bool) × (R → Site → Bool)
abbrev Charts (L R : Type*) := (L → State) × (R → State)

def Admits (w : Wiring L R) (b : Bits L R) : Prop :=
  (∀ l, count (b.1 l)=1) ∧ (∀ r, count (b.2 r)=1) ∧
  (∀ i j, w.seam i j → b.1 i.1 i.2=b.2 j.1 j.2) ∧
  (∀ i, w.pinLeft i → b.1 i.1 i.2=false) ∧ (∀ j, w.pinRight j → b.2 j.1 j.2=false)

private def decorate (b : Bits L R) : Charts L R :=
  (fun l => canonical false (b.1 l),fun r => canonical true (b.2 r))

def FitsNetwork (w : Wiring L R) (b : Bits L R) (c : Charts L R) : Prop :=
  (∀ l, Valid false (b.1 l) (c.1 l)) ∧ (∀ r, Valid true (b.2 r) (c.2 r)) ∧
  (∀ i j, w.seam i j → ((c.1 i.1).collars i.2).top=reverse ((c.2 j.1).collars j.2).top) ∧
  (∀ i, w.pinLeft i → ((c.1 i.1).collars i.2).top=code 0) ∧
  (∀ j, w.pinRight j → ((c.2 j.1).collars j.2).top=code 0)

private theorem zero_iff {s : Bool} {b : Site → Bool} {c : State} (v : Valid s b c) (i : Site) :
    (c.collars i).top=code 0 ↔ b i=false := by
  rw [top_edges v]
  cases s <;> cases b i <;> decide

theorem unique_extension (w : Wiring L R) (b : Bits L R) (c : Charts L R) :
    FitsNetwork w b c ↔ Admits w b ∧ c=decorate b := by
  constructor
  · rintro ⟨vl,vr,links,left,right⟩
    refine ⟨⟨fun l => ((valid_iff ..).mp (vl l)).1,fun r => ((valid_iff ..).mp (vr r)).1,
      fun i j h => (glued_iff (vl i.1) (vr j.1) ..).mp (links i j h),
      fun i h => (zero_iff (vl i.1) i.2).mp (left i h),fun j h => (zero_iff (vr j.1) j.2).mp (right j h)⟩,?_⟩
    exact Prod.ext (funext (fun l => ((valid_iff ..).mp (vl l)).2)) (funext (fun r => ((valid_iff ..).mp (vr r)).2))
  · rintro ⟨⟨ol,orr,links,left,right⟩,rfl⟩
    have vl (l) : Valid false (b.1 l) ((decorate b).1 l) := (valid_iff ..).mpr ⟨ol l,rfl⟩
    have vr (r) : Valid true (b.2 r) ((decorate b).2 r) := (valid_iff ..).mpr ⟨orr r,rfl⟩
    exact ⟨vl,vr,fun i j h => (glued_iff (vl i.1) (vr j.1) ..).mpr (links i j h),
      fun i h => (zero_iff (vl i.1) i.2).mpr (left i h),fun j h => (zero_iff (vr j.1) j.2).mpr (right j h)⟩

def extensions (w : Wiring L R) :
    {v : Bits L R × Charts L R // FitsNetwork w v.1 v.2} ≃ {b : Bits L R // Admits w b} where
  toFun v := ⟨v.val.1,((unique_extension ..).mp v.property).1⟩
  invFun b := ⟨(b.val,decorate b.val),(unique_extension ..).mpr ⟨b.property,rfl⟩⟩
  left_inv v := Subtype.ext (Prod.ext rfl (((unique_extension ..).mp v.property).2.symm))
  right_inv _ := rfl

noncomputable local instance bitsType [Fintype L] [Fintype R] (w : Wiring L R) :
    Fintype {b : Bits L R // Admits w b} := Fintype.ofFinite _

noncomputable local instance chartType [Fintype L] [Fintype R] (w : Wiring L R) :
    Fintype {v : Bits L R × Charts L R // FitsNetwork w v.1 v.2} :=
  Fintype.ofEquiv _ (extensions w).symm

theorem weighted [Fintype L] [Fintype R] {A : Type*} [AddCommMonoid A] (w : Wiring L R) (weight : Bits L R → A) :
    (∑ v : {v : Bits L R × Charts L R // FitsNetwork w v.1 v.2}, weight v.val.1)=
      ∑ b : {b : Bits L R // Admits w b}, weight b.val := by
  classical
  exact (extensions w).sum_comp (fun b => weight b.val)

end D5.S3.Geometry.AngularReadouts.KleinOctantPortNetwork
