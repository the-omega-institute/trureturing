/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATAxisTriangleFan
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATAxisTriangleFan
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Triangles meeting only at a single vertex attain the link-excess bound at every order, yet all vertex-weighted sums factor into three products of two-term local sums. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisLinkExcess

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisTriangleFan

open Finset Equiv KleinOctantSATSharedAxisFaces KleinOctantSATAxisFacePropagation KleinOctantSATAxisSurfaceSupport
set_option autoImplicit false
variable {I : Type}
abbrev Vertex (I : Type) := Option (I × Bool)
def face (i : I) : Face (Vertex I) := ![none,some (i,false),some (i,true)]

def paint (r : Axis) (b : I → Bool) : Vertex I → Axis
  | none => r
  | some (i,c) => if b i = c then r+1 else r+2

private theorem table : ∀ r : Axis, ∀ b : Bool,
    Function.Injective (![r,if b=false then r+1 else r+2,if b=true then r+1 else r+2] : Axis → Axis) := by
  unfold Function.Injective
  decide

private theorem face_legal (g : Vertex I → Axis) (i : I) : Legal (face i) g ↔
    Function.Injective (![g none,g (some (i,false)),g (some (i,true))] : Axis → Axis) := by
  unfold Legal
  rw [show g ∘ face i = ![g none,g (some (i,false)),g (some (i,true))] from
    funext (fun j => by fin_cases j <;> rfl)]

private theorem legal (r : Axis) (b : I → Bool) (i : I) : Legal (face i) (paint r b) :=
  (face_legal _ _).mpr (table r (b i))

private def recover (a : Solution (@face I)) (i : I) : Bool :=
  decide (a.val (some (i,true)) = a.val none + 1)

private theorem decode : ∀ r x y : Axis, Function.Injective (![r,x,y] : Axis → Axis) →
    (if decide (y=r+1)=false then r+1 else r+2)=x ∧
    (if decide (y=r+1)=true then r+1 else r+2)=y := by
  unfold Function.Injective
  decide

def assignments : (Axis × (I → Bool)) ≃ Solution (@face I) where
  toFun p := ⟨paint p.1 p.2,legal p.1 p.2⟩
  invFun a := (a.val none,recover a)
  left_inv p := by
    apply Prod.ext
    · rfl
    · funext i
      change decide ((if p.2 i=true then p.1+1 else p.1+2)=p.1+1)=p.2 i
      have check : ∀ r : Axis, ∀ b : Bool, decide ((if b=true then r+1 else r+2)=r+1)=b := by decide
      exact check _ _
  right_inv a := by
    apply Subtype.ext
    funext v
    cases v with
    | none => rfl
    | some p =>
      obtain ⟨i,b⟩ := p
      have h := (face_legal _ _).mp (a.property i)
      cases b
      · exact (decode _ _ _ h).1
      · exact (decode _ _ _ h).2

theorem center_link {s t : I} (h : LinkStep face none s t) : s=t := by
  obtain ⟨_,j,_,l,_,_,eq,ne⟩ := h
  fin_cases j <;> fin_cases l <;> simp_all [face]

theorem outer_face (i j : I) (b : Bool) : AtVertex face (some (i,b)) j ↔ j=i := by
  constructor
  · rintro ⟨k,h⟩
    fin_cases k <;> simp_all [face]
  · rintro rfl
    cases b
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩

open scoped Classical in
theorem sharp (k : ℕ) : Fintype.card (Solution (@face (Fin (k+1))))=6*2^k := by
  rw [←Fintype.card_congr assignments]
  simp [Axis,pow_succ]
  ring

open scoped Classical in
theorem weighted {R : Type*} [CommSemiring R] [Fintype I] (w : Vertex I → Axis → R) :
    (∑ a : Solution (@face I), ∏ v, w v (a.val v)) =
      ∑ r : Axis, w none r * ∏ i,
        (w (some (i,false)) (r+1) * w (some (i,true)) (r+2) +
         w (some (i,false)) (r+2) * w (some (i,true)) (r+1)) := by
  classical
  rw [←assignments.sum_comp, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro r _
  let term (i : I) (b : Bool) :=
    w (some (i,false)) (if b=false then r+1 else r+2) *
    w (some (i,true)) (if b=true then r+1 else r+2)
  have row (b : I → Bool) :
      (∏ v, w v ((assignments (r,b)).val v)) = w none r * ∏ i, term i (b i) := by
    rw [Fintype.prod_option,Fintype.prod_prod_type]
    apply congrArg (w none r * ·)
    apply prod_congr rfl
    intro i _
    change (∏ c : Bool, w (some (i,c)) (if b i=c then r+1 else r+2))=_
    simp [term,mul_comm]
  simp_rw [row]
  rw [←mul_sum,←Fintype.prod_sum]
  apply congrArg (w none r * ·)
  apply prod_congr rfl
  intro i _
  simp [term,add_comm]

end D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisTriangleFan
