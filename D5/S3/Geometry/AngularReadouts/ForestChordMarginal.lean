/- GID: D5/S3/Geometry/AngularReadouts/ForestChordMarginal
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ForestChordMarginal
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The cycle rank released by deleting a fixed set of edges increases with the ambient edge set. It equals the number of redundant edges when restoring the deleted entries. -/
import D5.S3.Geometry.AngularReadouts.ForestChordCode

namespace D5.S3.Geometry.AngularReadouts.ForestChordMarginal
open ForestChordCode Finset
set_option autoImplicit false
variable {V A : Type*} [DecidableEq V] (s t : A → V)

private theorem tag_mono {xs ys : List A} (sub : xs⊆ys) {x y : V}
    (same : tag s t xs x=tag s t xs y) : tag s t ys x=tag s t ys y :=
  (components s t ys x y).mpr (Relation.EqvGen.mono
    (fun _ _ ⟨e,he,h,k⟩ => ⟨e,sub he,h,k⟩) _ _ ((components s t xs x y).mp same))

private theorem roots_le [Fintype V] {xs ys : List A} (sub : xs⊆ys) :
    (roots s t ys).card≤(roots s t xs).card := by
  classical
  let X := roots s t xs
  let Y := roots s t ys
  have rep (z : X) : ∃ x, tag s t xs x=z.val := by
    obtain ⟨x,_,eq⟩ := mem_image.mp z.property
    exact ⟨x,eq⟩
  choose pick hp using rep
  let f (z : X) : Y := ⟨tag s t ys (pick z),mem_image_of_mem _ (mem_univ _)⟩
  have surj : Function.Surjective f := by
    intro y
    obtain ⟨x,_,eq⟩ := mem_image.mp y.property
    let z : X := ⟨tag s t xs x,mem_image_of_mem _ (mem_univ _)⟩
    exact ⟨z,Subtype.ext ((tag_mono s t sub (hp z)).trans eq)⟩
  simpa only [Fintype.card_coe] using Fintype.card_le_of_surjective f surj

theorem perm_length [Fintype V] {xs ys : List A} (perm : xs.Perm ys) :
    (chords s t xs).length=(chords s t ys).length := by
  have x := length_eq s t xs
  have y := length_eq s t ys
  have a := roots_le s t perm.subset
  have b := roots_le s t perm.symm.subset
  have c := perm.length_eq
  omega

def redundant (e : A) (es : List A) := if tag s t es (s e)=tag s t es (t e) then 1 else 0

private theorem cons_length (e : A) (es : List A) :
    (chords s t (e::es)).length=(chords s t es).length+redundant s t e es := by
  unfold redundant
  by_cases eq : tag s t es (s e)=tag s t es (t e)
  · simp [chords,tag,scan] at eq ⊢
    simp [eq]
  · simp [chords,tag,scan] at eq ⊢
    simp [eq]

private theorem redundant_mono (e : A) {xs ys : List A} (sub : xs⊆ys) :
    redundant s t e xs≤redundant s t e ys := by
  unfold redundant
  split
  · rename_i h
    rw [ite_eq_left (tag_mono s t sub h)]
  · exact Nat.zero_le _

/-- Restore the front of a partitioned edge list, counting the edges that close cycles. -/
def gain : List A → List A → ℕ
  | [],_ => 0
  | e::front,tail => redundant s t e (front++tail)+gain front tail

theorem gain_le_length (front tail : List A) : gain s t front tail≤front.length := by
  induction front with
  | nil => simp [gain]
  | cons e front ih =>
    simp only [gain,List.length_cons]
    unfold redundant
    split <;> omega

theorem append_length (front tail : List A) :
    (chords s t (front++tail)).length=(chords s t tail).length+gain s t front tail := by
  induction front with
  | nil => simp [gain]
  | cons e front ih => rw [List.cons_append,cons_length,ih,gain]; omega

theorem gain_mono {a b x y : List A} (front : a.Sublist b) (tail : x⊆y) :
    gain s t a x≤gain s t b y := by
  induction front with
  | slnil => simp [gain]
  | cons e sub ih => rw [gain]; omega
  | cons_cons e sub ih =>
    simp only [gain]
    exact Nat.add_le_add (redundant_mono s t e (fun _ h => List.mem_append.mpr ((List.mem_append.mp h).imp (fun z => sub.subset z) (fun z => tail z)))) ih

end D5.S3.Geometry.AngularReadouts.ForestChordMarginal
