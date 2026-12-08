/- GID: D5/S3/Geometry/AngularReadouts/RawHubWalk
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/RawHubWalk
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A cyclic hub and endpoint triple for each edge compiles a covered graph to equality windows and sends its eight-colorings bijectively to rooted nine-colorings. -/
import D5.S3.Geometry.AngularReadouts.RawThreeColorPalette
import D5.S3.Geometry.AngularReadouts.RawGateColorCount

namespace D5.S3.Geometry.AngularReadouts.RawHubWalk
open RawThreeColorPalette RawGateColorCount DiagonalSlotTransfer DiagonalSlotWiring
set_option autoImplicit false
variable {V : Type} {m : ℕ}

def word (es : Fin m → V × V) (j : Fin (3*m)) : Option V :=
  let e := es ⟨j.val/3,by omega⟩
  if j.val%3=0 then none else if j.val%3=1 then some e.1 else some e.2

private theorem home (es : Fin m → V × V) (hm : 0<m) (i : ℕ) :
    visit (by omega) (word es) (3*i)=none := by
  simp [visit,word,Nat.mul_mod_mul_left]

private theorem leaf (es : Fin m → V × V) (hm : 0<m) (i : Fin m) :
    visit (by omega) (word es) (3*i.val+1)=some (es i).1 ∧
    visit (by omega) (word es) (3*i.val+2)=some (es i).2 := by
  have ht := i.isLt
  simp [visit,word,Nat.mod_eq_of_lt (by omega : 3*i.val+1<3*m),
    Nat.mod_eq_of_lt (by omega : 3*i.val+2<3*m),Nat.mul_add_div]

def Covers (es : Fin m → V × V) := ∀ v, ∃ i, v=(es i).1 ∨ v=(es i).2

theorem adjacent (es : Fin m → V × V) (hm : 0<m) (c : Option V → Color) :
    proper (by omega) (word es) c ↔ ∀ i, c none≠c (some (es i).1) ∧
      c (some (es i).1)≠c (some (es i).2) ∧ c (some (es i).2)≠c none := by
  have localSteps (i : Fin m) := leaf es hm i
  have next (i : Fin m) : visit (by omega) (word es) (3*i.val+2+1)=none := by
    rw [show 3*i.val+2+1=3*(i.val+1) by omega,home es hm]
  constructor
  · intro h i
    have h0 := h ⟨3*i.val,by omega⟩
    have h1 := h ⟨3*i.val+1,by omega⟩
    have h2 := h ⟨3*i.val+2,by omega⟩
    simpa only [home es hm,(localSteps i).1,(localSteps i).2,next] using And.intro h0 (And.intro h1 h2)
  · intro h j
    let i : Fin m := ⟨j.val/3,by omega⟩
    have cases3 : j.val=3*i.val ∨ j.val=3*i.val+1 ∨ j.val=3*i.val+2 := by dsimp [i]; omega
    rcases cases3 with e|e|e
    · simpa only [e,home es hm,(localSteps i).1] using (h i).1
    · simpa only [e,(localSteps i).1,(localSteps i).2] using (h i).2.1
    · simpa only [e,(localSteps i).2,next] using (h i).2.2

private theorem start (es : Fin m → V × V) (hm : 0<m) : visit (by omega) (word es) 0=none :=
  home es hm 0

def rootedEquiv (es : Fin m → V × V) (hm : 0<m) (cover : Covers es) :
    {c : Option V → Color // c (visit (by omega) (word es) 0)=1 ∧ proper (by omega) (word es) c} ≃
    {c : V → Shade // ∀ i, c (es i).1≠c (es i).2} := by
  let avoid (c : Option V → Color) (h0 : c none=1) (h : proper (by omega) (word es) c)
      (v : V) : c (some v) ≠ 1 := by
    obtain ⟨i,hv|hv⟩ := cover v
    · rw [hv,← h0]; exact ((adjacent es hm c).mp h i).1.symm
    · rw [hv,← h0]; exact ((adjacent es hm c).mp h i).2.2
  refine {
    toFun := fun c => ⟨fun v => ⟨c.val (some v),avoid c.val ((start es hm) ▸ c.property.1) c.property.2 v⟩,
      fun i eq => ((adjacent es hm c.val).mp c.property.2 i).2.1 (congrArg Subtype.val eq)⟩
    invFun := fun c => ⟨fun v => v.elim 1 (fun j => (c.val j).val),?_,?_⟩
    left_inv := ?_
    right_inv := fun _ => rfl }
  · rw [start es hm]; rfl
  · apply (adjacent es hm _).mpr
    exact fun i => ⟨(c.val _).property.symm,fun eq => c.property i (Subtype.ext eq),(c.val _).property⟩
  · intro c
    apply Subtype.ext
    funext j
    cases j with
    | some => rfl
    | none =>
      change (1 : Color)=c.val none
      simpa only [start es hm] using c.property.1.symm

theorem onto (es : Fin m → V × V) (hm : 0<m) (cover : Covers es) : Function.Surjective (word es) := by
  intro v
  cases v with
  | none => exact ⟨⟨0,by omega⟩,rfl⟩
  | some v =>
    obtain ⟨i,h|h⟩ := cover v
    · exact ⟨⟨3*i.val+1,by omega⟩,by simp [word,h,Nat.mul_add_div]⟩
    · exact ⟨⟨3*i.val+2,by omega⟩,by simp [word,h,Nat.mul_add_div]⟩

end D5.S3.Geometry.AngularReadouts.RawHubWalk
