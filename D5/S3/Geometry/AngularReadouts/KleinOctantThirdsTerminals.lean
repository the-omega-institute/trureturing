/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantThirdsTerminals
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantThirdsTerminals
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: All nine full terminal-color pairs have extensions. Prescribing both terminal rows on every occurrence is feasible precisely when the root zero-color indicators agree per source and one leaf selects zero per clause. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantThirdsMatching

namespace D5.S3.Geometry.AngularReadouts.KleinOctantThirdsTerminals
open ExactOneRookBlocks KleinOctantOccurrenceCopy KleinOctantThirdsWitnesses KleinOctantThirdsSupport
open KleinOctantThirdsLink (Color Vertex rows vertexRow copier)
open KleinOctantThirdsMatching (inside)
set_option autoImplicit false

private def states : Color → Color → Vertex → Fin 18 :=
  ![![![17,0,5,0,17,5,0,17,5,0,17,5],
      ![17,6,4,13,9,4,2,5,13,9,9,4],
      ![17,11,1,15,10,1,1,0,15,10,10,1]],
    ![![5,1,14,3,8,14,7,17,3,8,8,14],
      ![5,0,17,0,5,17,0,5,17,0,5,17],
      ![5,5,6,12,10,6,6,0,12,10,10,6]],
    ![![0,0,11,2,9,15,15,17,2,9,9,11],
      ![0,0,11,7,9,11,11,5,7,9,9,11],
      ![0,12,15,12,10,15,15,0,12,10,0,15]]]

theorem full_pair (a b : Color) : ∃ w, good rows w ∧ fixed rows w (vertexRow 0) a ∧ fixed rows w (vertexRow 7) b := by
  refine ⟨realize (states a b),?_⟩
  revert a b; unfold good permitted fixed; decide +kernel

variable {v m : ℕ} (F : Formula v m) (r l : Occ m → Color)
def compatible := ∃ (a : Fin v → Bool) (h : Fin m → Fin 3), ∀ o : Occ m,
  decide ((0 : Color)=r o)=a (F o.1 o.2) ∧ decide ((0 : Color)=l o)=decide (o.2=h o.1)

theorem boundary_iff :
    (∃ z, good (expanded F) z ∧ ∀ o : Occ m, fixed (expanded F) z (inside o (vertexRow 0)) (r o) ∧
        fixed (expanded F) z (inside o (vertexRow 7)) (l o)) ↔ compatible F r l := by
  classical
  constructor
  · rintro ⟨z,ok,pins⟩
    let a (x : Fin v) := decide (z (index (.inl x))=mark true)
    let b (o : Occ m) := decide ((0 : Color)=l o)
    have root (o : Occ m) : z (index (.inl (F o.1 o.2)))=mark (decide ((0 : Color)=r o)) := by
      have e := (pins o).1 0
      simp only [inside,expanded,formula,copier,Equiv.symm_apply_apply,Sum.elim_inr] at e
      exact e
    have tip (o : Occ m) : z (port F o (21 : Fin 107))=mark (b o) := by
      have e := (pins o).2 0
      simp only [inside,expanded,formula,copier,Equiv.symm_apply_apply,Sum.elim_inr] at e
      exact e
    have hasSlot : ∀ f : Fin 3 → Bool, mark (f 0)+mark (f 1)+mark (f 2)=mark true →
        ∃ t : Fin 3, ∀ j, f j=decide (j=t) := by decide +kernel
    have perClause (c : Fin m) : ∃ t : Fin 3, ∀ j, b (c,j)=decide (j=t) := by
      apply hasSlot (fun j => b (c,j))
      simpa only [expanded,formula,copier,Equiv.symm_apply_apply,Sum.elim_inl,tip] using ok.2 (index (.inl c))
    choose h hh using perClause
    refine ⟨a,h,fun o => ⟨?_,hh o.1 o.2⟩⟩
    simp only [a,root]; cases e : decide ((0 : Color)=r o) <;> decide +revert
  · rintro ⟨a,h,ok⟩
    choose w hw using fun o : Occ m => full_pair (r o) (l o)
    have start (o : Occ m) : w o 0=mark (a (F o.1 o.2)) := by rw [←(ok o).1]; exact (hw o).2.1 0
    have tip (o : Occ m) : w o 21=mark (decide (o.2=h o.1)) := by rw [←(ok o).2]; exact (hw o).2.2 0
    refine ⟨_,(KleinOctantThirdsSupport.assemble F a h w start tip (fun o => (hw o).1)).1,?_⟩
    intro o; constructor <;> intro t <;>
      simp only [inside,expanded,formula,copier,Equiv.symm_apply_apply,Sum.elim_inr,at_port F (mark ∘ a) w start]
    · exact (hw o).2.1 t
    · exact (hw o).2.2 t

end D5.S3.Geometry.AngularReadouts.KleinOctantThirdsTerminals
