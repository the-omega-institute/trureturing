/- GID: D5/S3/Topology/StableCategory/JoinAttachments/CyclicStackedFold
   generality: G
   mirror-B: D5/B/S3/Topology/StableCategory/JoinAttachments/CyclicStackedFold
   mirror-E: none(waiver:no-computational-evidence)
   anchors: []
   utility: none
   digest: Small cyclic supports fold in their original windows one vertex at a time. -/

import D5.S3.Topology.StableCategory.JoinAttachments.CyclicStackedWindows
import D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeNestedCarriers

/-! Contiguous folding of small supports in cyclic windows. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace D5.S3.Topology.StableCategory.JoinAttachments.CyclicStackedFold

open CyclicStackedWindows (window cyclicStacked face_of_small_window apex_fresh)
open RelativeDerivedConeColours (ImagesContiguous)
open RelativeConeNestedCarriers
  (NestedFaceCarriers embeddedSubcone embedded_subcone_categorical)
open D5.S3.Geometry.FiniteRelativeSimplicialCollapse (cone)
open RelativeDerivedContiguity (relativeDerived)
open BarycentricGraphDistance (Face)
open ConnectedCategoryGraft (Categorical)
open Relation (ReflTransGen)

/-- An old vertex map whose choices stay in a common window with each
small source face can be reached by changing one source vertex at a time.
The one extra vertex in each comparison still fits an old facet. -/
theorem fold_in_windows {D n : ℕ} [NeZero n] (hD : 2 ≤ D) (hn : D < n)
    (G : PreAbstractSimplicialComplex (Fin (n + 1))) (f : Fin (n + 1) → Fin (n + 1))
    (hcard : ∀ s ∈ G, s.card ≤ D - 2)
    (hwindow : ∀ s ∈ G, ∃ i : Fin n, ∀ x ∈ s, x ∈ window D i ∧ f x ∈ window D i) :
    ReflTransGen (ImagesContiguous G (cyclicStacked D n)) id f := by
  let V := Fin (n + 1)
  letI : DecidableEq V := Classical.decEq V
  let row (t : Finset V) (x : V) := if x ∈ t then f x else x
  have hstep (a : V) (t : Finset V) :
      ImagesContiguous G (cyclicStacked D n) (row t) (row (insert a t)) := by
    intro s hs
    obtain ⟨i, hi⟩ := hwindow s hs
    let c := s.image (row t) ∪ s.image (row (insert a t))
    change c ∈ cyclicStacked D n
    have hc : c ⊆ insert (f a) (s.image (row t)) := by
      intro y hy
      rcases Finset.mem_union.mp hy with hy | hy
      · exact Finset.mem_insert_of_mem hy
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        by_cases hxa : x = a
        · subst x
          simpa [row] using Finset.mem_insert_self (f a) (s.image (row t))
        · have he : row (insert a t) x = row t x := by simp [row, Finset.mem_insert, hxa]
          rw [he]
          exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem (row t) hx)
    have supported (t : Finset V) : s.image (row t) ⊆ window D i := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      by_cases ht : x ∈ t
      · simpa [row, ht] using (hi x hx).2
      · simpa [row, ht] using (hi x hx).1
    have small : c.card ≤ D - 1 := by
      have h₁ := Finset.card_le_card hc
      have h₂ := Finset.card_insert_le (f a) (s.image (row t))
      have h₃ : (s.image (row t)).card ≤ s.card := Finset.card_image_le
      have h₄ := hcard s hs
      omega
    exact face_of_small_window hD hn ((G.isRelLowerSet_faces hs).1.image (row t)
      |>.mono Finset.subset_union_left) small (Finset.union_subset (supported t) (supported _))
  have path (t : Finset V) :
      ReflTransGen (ImagesContiguous G (cyclicStacked D n)) (row ∅) (row t) := by
    induction t using Finset.induction_on with
    | empty => exact .refl
    | insert a t _ ih => exact ih.tail (hstep a t)
  have hfirst : row ∅ = id := by
    funext x
    simp [row]
  have hlast : row Finset.univ = f := by
    funext x
    simp [row]
  simpa only [hfirst, hlast] using path Finset.univ

noncomputable section

local instance (priority := 2000) (X : Type*) : DecidableEq X := Classical.decEq X

/-- A fold of small source faces in cyclic windows lifts to an ambient
categorical subcone when the endpoint selects from nested carriers. -/
theorem categorical_folded_subcone {D n : ℕ} [NeZero n] (hD : 2 ≤ D) (hn : D < n)
    {G C : PreAbstractSimplicialComplex (Fin (n + 1))}
    (hG : G ≤ cyclicStacked D n) (f : Fin (n + 1) → Fin (n + 1))
    (hcard : ∀ s ∈ G, s.card ≤ D - 2)
    (hwindow : ∀ s ∈ G, ∃ i : Fin n, ∀ x ∈ s, x ∈ window D i ∧ f x ∈ window D i)
    (lands : ∀ s ∈ G, s.image f ∈ C)
    (η : NestedFaceCarriers C (cyclicStacked D n))
    (sel : ∀ v, ({v} : Finset (Fin (n + 1))) ∈ C → v ∈ η.carrier v) :
    let J := cyclicStacked D n
    Categorical {s : Face (relativeDerived (cone (Fin.last n) J) J) |
      s.val ∈ embeddedSubcone G J (Fin.last n)} := by
  let J := cyclicStacked D n
  have image_vertex (x : Fin (n + 1)) (hx : {x} ∈ G) : {f x} ∈ C := by
    simpa using lands {x} hx
  let foldCarriers : NestedFaceCarriers G J :=
    { carrier := η.carrier ∘ f
      face := fun x hx => η.face (f x) (image_vertex x hx)
      nested := fun s hs x hx y hy => η.nested (s.image f) (lands s hs)
        (f x) (Finset.mem_image_of_mem f hx) (f y) (Finset.mem_image_of_mem f hy) }
  exact embedded_subcone_categorical (fun _ hs => apex_fresh hs) hG f
    (fold_in_windows hD hn G f hcard hwindow) foldCarriers
    (fun x hx => sel (f x) (image_vertex x hx))


end

run_cmd do
  for decl in [``fold_in_windows, ``categorical_folded_subcone] do
    let axioms ← Lean.collectAxioms decl
    unless axioms.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError "Unexpected axioms for {decl}: {axioms}"

end D5.S3.Topology.StableCategory.JoinAttachments.CyclicStackedFold
