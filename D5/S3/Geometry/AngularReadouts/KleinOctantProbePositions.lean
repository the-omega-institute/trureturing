/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantProbePositions
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantProbePositions
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: With known polarity, four fixed core-edge samples or three adaptive samples distinguish the six legal five-port words. Four pairs have disjoint distinguishing edge sets, and every possible first query has an unresolved branch after any second query. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSubarcTransport

namespace D5.S3.Geometry.AngularReadouts.KleinOctantProbePositions
open KleinOctantFivePorts KleinOctantBareLinks KleinOctantAffineControls KleinOctantExactOne
set_option autoImplicit false

abbrev Tag := Fin 6
def word (t : Tag) : Word :=
  if t=5 then fun _ => true else fun p => decide (p=(![none,some (false,false),some (false,true),
    some (true,false),some (true,true),none] : Tag → Port) t)

def tag (b : Word) : Tag :=
  if b none then (if b (some (false,false)) then 5 else 0)
  else if b (some (false,false)) then 1 else if b (some (false,true)) then 2
  else if b (some (true,false)) then 3 else 4

theorem allowed (t : Tag) : countOn (word t)=1 ∨ countOn (word t)=5 := by revert t; decide +kernel
theorem tag_word (t : Tag) : tag (word t)=t := by revert t; decide +kernel
theorem word_tag {b : Word} (h : countOn b=1 ∨ countOn b=5) : word (tag b)=b := by
  funext p; revert p; revert h; revert b; decide +kernel

def label (n : Bool) (t : Tag) (e : Edge) := edgeValue (oriented n (input (word t))) e

theorem actual {n : Bool} {b : Word} {z : Chart} (h : fits n b z) (e : Edge) :
    label n (tag b) e=edgeValue z.core e := by
  rw [label,word_tag (((unique_fill ..).mp h).1)]
  have rep := signed_realization n b (((unique_fill ..).mp h).1)
  have left := ((KleinOctantFaceCochain.pinned_iff _ _).mp rep).2
  have right := ((KleinOctantFaceCochain.pinned_iff _ _).mp ⟨h.1,h.2.1⟩).2
  exact congrArg (fun c => edgeValue c e) (left.trans right.symm)

/-- Fixed representatives: upper left horizontal, upper right horizontal,
    upper right vertical, and lower right diagonal. -/
def probe : Fin 4 → Edge := ![(0,false,true),(0,true,true),(1,true,true),(2,true,false)]

theorem fixed {n : Bool} {t u : Tag} : (∀ i, label n t (probe i)=label n u (probe i)) ↔ t=u := by
  revert n t u
  decide +kernel

private def pair : Fin 4 → Tag × Tag := ![(1,2),(0,4),(2,4),(0,3)]
private def group (e : Edge) : Option (Fin 4) :=
  if e=probe 0 ∨ e=(2,false,false) then some 0 else if e=probe 1 then some 1
  else if e=probe 2 ∨ e=(2,true,true) then some 2 else if e=probe 3 then some 3 else none

private theorem localized (n : Bool) (i : Fin 4) (e : Edge) :
    label n (pair i).1 e≠label n (pair i).2 e ↔ group e=some i := by
  revert n i e; decide +kernel

theorem fixed_min (n : Bool) (S : Finset Edge)
    (distinguishes : ∀ t u, (∀ e∈S, label n t e=label n u e) → t=u) : 4≤S.card := by
  have sub : Finset.univ.image (some : Fin 4 → Option (Fin 4)) ⊆ S.image group := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    by_contra missing
    have same := distinguishes (pair i).1 (pair i).2 (fun e he => by
      by_contra unequal
      exact missing (Finset.mem_image.mpr ⟨e,he,(localized n i e).mp unequal⟩))
    exact (show ∀ j, (pair j).1≠(pair j).2 by decide +kernel) i same
  have h := (Finset.card_le_card sub).trans Finset.card_image_le
  simpa [Finset.card_image_of_injective _ (Option.some_injective (Fin 4))] using h

/-- The longest branch reads three edges. The input uses positive-polarity residues. -/
def adaptive (r : Edge → Q) : Tag :=
  let h := r (probe 1)
  if h=2 then 5 else if h=3 then (if r (probe 3)=0 then 0 else 3)
  else if r (probe 0)=0 then 1 else if r (probe 2)=0 then 2 else 4

theorem adaptive_ok (n : Bool) (t : Tag) :
    adaptive (fun e => signed n (label n t e))=t := by revert n t; decide +kernel

theorem two_short (n : Bool) (first : Edge) : ∃ v : Q, ∀ second : Edge, ∃ a b : Tag,
    a≠b ∧ label n a first=v ∧ label n b first=v ∧ label n a second=label n b second := by
  revert n first
  decide +kernel

end D5.S3.Geometry.AngularReadouts.KleinOctantProbePositions
