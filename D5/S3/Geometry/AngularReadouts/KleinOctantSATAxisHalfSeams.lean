/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATAxisHalfSeams
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATAxisHalfSeams
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Retaining the horizontal seam of the eight-face square allows exactly the three translations of its reference axes. The vertical seam alone allows identity and reflection. A free square is determined uniquely by two distinct port readings. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisSeamChart

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisHalfSeams
set_option autoImplicit false

open Equiv KleinOctantSATSharedAxisFaces KleinOctantSATAxisFacePropagation KleinOctantSATAxisSeamChart
def port (i : Axis) : Vertex := (i,0)
def H (a : Vertex → Axis) := ∀ y:Axis,a (2,y)=a (0,y)+2
def V (a : Vertex → Axis) := ∀ x:Axis,a (2-x,0)=1-a (x,2)
abbrev Cut := Solution face
abbrev Horizontal := {a : Cut // H a.val}
abbrev Vertical := {a : Cut // V a.val}

private def shift (r : Axis) : Perm Axis := Equiv.addLeft r

theorem cut_read (σ : Perm Axis) (v : Vertex) : (cutSolutions σ).val v=σ (base v) := rfl
@[simp] theorem base_port (i : Axis) : base (port i)=i := by simp [base,port]

def translate (r : Axis) (v : Vertex) : Axis := r+base v

noncomputable def horizontal : Axis ≃ Horizontal where
  toFun r := ⟨cutSolutions (shift r),by
    change H (translate r)
    revert r; unfold H translate base; decide⟩
  invFun a := a.val.val (port 0)
  left_inv r := by change r+base (port 0)=_; simp
  right_inv a := by
    obtain ⟨σ,e⟩ := cutSolutions.surjective a.val
    have form : σ ∘ base=a.val.val := congrArg Subtype.val e
    have classify : ∀ g : Axis → Axis,H (g ∘ base) → ∀ i,g 0+i=g i := by unfold H; decide
    have eq := classify σ (form ▸ a.property)
    apply Subtype.ext; apply Subtype.ext; funext v
    change a.val.val (port 0)+base v=a.val.val v
    simpa only [←form,Function.comp_apply,base_port] using eq (base v)

@[simp] theorem horizontal_read (r : Axis) (v : Vertex) :
    (horizontal r).val.val v=r+base v := rfl

theorem vertical_iff (a : Cut) : V a.val ↔ a.val=base ∨ a.val=fun v => 1-base v := by
  obtain ⟨σ,rfl⟩ := cutSolutions.surjective a
  have classify : ∀ g : Axis → Axis, Function.Injective g →
      (V (g ∘ base) ↔ g ∘ base=base ∨ g ∘ base=fun v => 1-base v) := by
    unfold V Function.Injective; decide
  exact classify σ σ.injective

private theorem pair_rule : ∀ x y : Axis,x≠y →
    Function.Injective (![x,y,complete x y] : Axis → Axis) := by unfold complete Function.Injective; decide

noncomputable def pairChart (x y : Axis) (ne : x≠y) : Cut :=
  let p : Perm Axis := Equiv.ofBijective (![x,y,complete x y]) ⟨pair_rule x y ne,Finite.surjective_of_injective (pair_rule x y ne)⟩
  cutSolutions p

@[simp] theorem pair_zero (x y : Axis) (ne : x≠y) : (pairChart x y ne).val (port 0)=x := rfl
@[simp] theorem pair_one (x y : Axis) (ne : x≠y) : (pairChart x y ne).val (port 1)=y := rfl

theorem ports_ne (a : Cut) : a.val (port 0)≠a.val (port 1) := by
  obtain ⟨σ,rfl⟩ := cutSolutions.surjective a
  simp [cut_read]

theorem ports_determine (a b : Cut) (zero : a.val (port 0)=b.val (port 0))
    (one : a.val (port 1)=b.val (port 1)) : a=b := by
  obtain ⟨σ,rfl⟩ := cutSolutions.surjective a
  obtain ⟨τ,rfl⟩ := cutSolutions.surjective b
  simp only [cut_read,base_port] at zero one
  congr 1
  have unique : ∀ g h : Axis → Axis,Function.Injective g → Function.Injective h →
      g 0=h 0 → g 1=h 1 → g=h := by unfold Function.Injective; decide
  exact Equiv.ext (congrFun (unique σ τ σ.injective τ.injective zero one))


end D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisHalfSeams
