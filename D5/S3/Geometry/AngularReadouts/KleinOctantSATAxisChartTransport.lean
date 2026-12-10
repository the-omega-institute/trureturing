/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATAxisChartTransport
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATAxisChartTransport
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: For horizontally sewn squares, even a fixed permutation of the axis names at each point identification gives a bijective constraint on the two offsets. Transport along chosen root paths reduces all constraints in a connected component to at most three root tests, including its weighted sum. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisChartJoins

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisChartTransport
set_option autoImplicit false

open Equiv Finset KleinOctantSATSharedAxisFaces KleinOctantSATAxisHalfSeams
open KleinOctantSATAxisChartJoins KleinOctantSATAxisSeamChart
variable {I J : Type}

structure Seam (I : Type) extends Join I where
  twist : Perm Axis

def step (e : Seam I) : Perm Axis :=
  ((Equiv.addRight (base e.lport)).trans e.twist).trans (Equiv.addRight (-(base e.rport)))

def agrees (e : Seam I) (a : I → Horizontal) :=
  e.twist ((a e.left).val.val e.lport)=(a e.right).val.val e.rport

theorem step_iff (e : Seam I) (r : I → Axis) :
    agrees e (fun i => horizontal (r i)) ↔ step e (r e.left)=r e.right := by
  change e.twist (r e.left+base e.lport)=r e.right+base e.rport ↔
    e.twist (r e.left+base e.lport)+ -base e.rport=r e.right
  rw [←sub_eq_add_neg,sub_eq_iff_eq_add]

abbrev Compatible (e : J → Seam I) (r : I → Axis) := ∀ j,step (e j) (r (e j).left)=r (e j).right

inductive Path (e : J → Seam I) (root : I) : I → Type
  | nil : Path e root root
  | forward (j : J) : Path e root (e j).left → Path e root (e j).right
  | backward (j : J) : Path e root (e j).right → Path e root (e j).left

def along {e : J → Seam I} {root : I} {i : I} (p : Path e root i) : Perm Axis :=
  match p with
  | .nil => Equiv.refl _
  | .forward j q => (along q).trans (step (e j))
  | .backward j q => (along q).trans (step (e j)).symm

theorem transport {e : J → Seam I} {root i : I} (p : Path e root i) (r : I → Axis) (ok : Compatible e r) :
    along p (r root)=r i := by
  induction p with
  | nil => rfl
  | forward j _ ih => exact (congrArg (step (e j)) ih).trans (ok j)
  | backward j _ ih => exact (congrArg (step (e j)).symm ih).trans ((step (e j)).symm_apply_eq.mpr (ok j).symm)

def offsets {e : J → Seam I} {root : I} (p : (i : I) → Path e root i) (b : Axis) : I → Axis :=
  fun i => along (p i) b

abbrev Glued (e : J → Seam I) := {a : I → Horizontal // ∀ j,agrees (e j) a}
noncomputable def roots (e : J → Seam I) (root : I) (p : (i : I) → Path e root i)
    (atRoot : along (p root)=Equiv.refl _) :
    {b : Axis // Compatible e (offsets p b)} ≃ Glued e where
  toFun b := ⟨fun i => horizontal (offsets p b.val i),fun j => (step_iff ..).mpr (b.property j)⟩
  invFun a := by
    let r := fun i => horizontal.symm (a.val i)
    have ok : Compatible e r := fun j => (step_iff (e j) r).mp (by simpa [r] using a.property j)
    have all : offsets p (r root)=r := funext (fun i => transport (p i) r ok)
    exact ⟨r root,by rw [all]; exact ok⟩
  left_inv b := by
    apply Subtype.ext
    change horizontal.symm (horizontal (along (p root) b.val))=b.val
    simp [atRoot]
  right_inv a := by
    apply Subtype.ext; funext i
    let r := fun j => horizontal.symm (a.val j)
    have ok : Compatible e r := fun j => (step_iff (e j) r).mp (by simpa [r] using a.property j)
    exact (congrArg horizontal (transport (p i) r ok)).trans (horizontal.apply_symm_apply _)

noncomputable local instance : Fintype Horizontal := Fintype.ofEquiv Axis horizontal
open scoped Classical in
theorem weighted {R : Type*} [CommSemiring R] [Fintype I] (e : J → Seam I) (root : I)
    (p : (i : I) → Path e root i) (atRoot : along (p root)=Equiv.refl _)
    (w : I → Axis → R) :
    (∑ a : Glued e,∏ i,w i (horizontal.symm (a.val i))) =
      ∑ b : Axis, if Compatible e (offsets p b) then ∏ i,w i (offsets p b i) else 0 := by
  rw [←(roots e root p atRoot).sum_comp (fun a => ∏ i,w i (horizontal.symm (a.val i))),←sum_filter,
    sum_subtype (p := fun b => Compatible e (offsets p b)) (F := inferInstance) _ (fun _ => by simp)]
  apply sum_congr rfl
  intro b _
  apply prod_congr rfl
  intro i _
  exact congrArg (w i) (horizontal.symm_apply_apply _)


end D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisChartTransport
