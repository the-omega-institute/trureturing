/- GID: D5/S3/Geometry/AngularReadouts/NineResidueReference
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/NineResidueReference
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Every unit-step endomorphism of the nine-cycle is uniquely a translation or a translated reflection, and all physical two-step difference tests respect these eighteen frames. -/
import Mathlib.Data.ZMod.Defs
import D5.S3.Geometry.AngularReadouts.UnitStarEdges

namespace D5.S3.Geometry.AngularReadouts.NineResidueReference
open GapStarEdges UnitStarEdges
set_option autoImplicit false
abbrev Z := Fin 9
open scoped Fin.CommRing
abbrev Frame := Z × Bool

def act (f : Frame) (x : Z) := if f.2 then f.1+x else f.1-x
def undo (f : Frame) (x : Z) := if f.2 then x-f.1 else f.1-x

@[simp] theorem undo_act : ∀ f x, undo f (act f x)=x := by decide
@[simp] theorem act_undo : ∀ f x, act f (undo f x)=x := by decide

theorem preserves (p : Names) (f : Frame) (x y : Z) : permits p (act f x) (act f y) ↔ permits p x y := by
  unfold act permits
  cases f.2 <;> simp only [Bool.false_eq_true,ite_false,ite_true,add_sub_add_left_eq_sub]
  rw [show f.1-y-(f.1-x) = -(y-x) by abel,MixedStarGaps.sign]

def orientation (a : Z → Z) : Frame := (a 0,decide (a 1=a 0+1))

theorem orientation_act : ∀ f, orientation (act f)=f := by decide

private theorem direction (a : Z → Z) (h : ∀ i, Adj (a i) (a (i+1))) :
    (∀ i, a (i+1)=a i+1) ∨ (∀ i, a (i+1)=a i-1) := by
  let positive := Finset.univ.filter (fun i : Z => a (i+1)=a i+1)
  have step (i : Z) : a (i+1)-a i = (if a (i+1)=a i+1 then 1 else 0)*2-1 := by
    rcases h i with f|b
    · rw [ite_eq_left f,f]; simp
    · have ne : a (i+1) ≠ a i+1 := fun eq => (by decide : ∀ x : Z, x-1 ≠ x+1) _ (b.symm.trans eq)
      rw [ite_eq_right ne,b]; simp
  have shift : (∑ i : Z, a (i+1))=∑ i : Z, a i := Equiv.sum_comp (Equiv.addRight (1:Z)) a
  have zero : (∑ i : Z, (a (i+1)-a i))=0 := by rw [Finset.sum_sub_distrib,shift,sub_self]
  simp only [step,Finset.sum_sub_distrib,← Finset.sum_mul,Finset.sum_boole] at zero
  have p : (positive.card : Z)*2=0 := by simpa [positive] using zero
  have size : positive.card≤9 := Finset.card_le_univ _
  have alternatives : ∀ j : Fin 10, (j.val : Z)*2=0 → j.val=0 ∨ j.val=9 := by decide
  rcases alternatives ⟨positive.card,by omega⟩ p with none|all
  · right
    intro i
    apply (h i).resolve_left
    intro hi
    have mem : i ∈ positive := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
    have empty : positive=∅ := Finset.card_eq_zero.mp none
    rw [empty] at mem
    exact Finset.notMem_empty _ mem
  · left
    intro i
    have full : positive=Finset.univ := (Finset.card_eq_iff_eq_univ ..).mp all
    exact (Finset.mem_filter.mp (show i ∈ positive by rw [full]; exact Finset.mem_univ _)).2

theorem rigid (a : Z → Z) (h : ∀ i, Adj (a i) (a (i+1))) : ∀ i, a i=act (orientation a) i := by
  have accumulate (s : Bool) (step : ∀ i, a (i+1)=if s then a i+1 else a i-1) :
      ∀ i, a i=act (a 0,s) i := by
    intro i
    induction i using Fin.induction with
    | zero => cases s <;> simp [act]
    | succ j ih =>
      have idx := (by decide : ∀ j : Fin 8, j.succ=j.castSucc+1) j
      rw [idx,step,ih]
      cases s <;> simp only [act,ite_true,Bool.false_eq_true,ite_false] <;> abel
  rcases direction a h with pos|neg
  · have b : a 1=a 0+1 := pos 0
    simpa [orientation,b] using accumulate true pos
  · have b : a 1≠a 0+1 := fun eq => (by decide : ∀ x : Z, x-1≠x+1) _ ((neg 0).symm.trans eq)
    simpa [orientation,b] using accumulate false neg

end D5.S3.Geometry.AngularReadouts.NineResidueReference
