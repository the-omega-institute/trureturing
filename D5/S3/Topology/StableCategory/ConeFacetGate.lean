/- GID: D5/S3/Topology/StableCategory/ConeFacetGate
   generality: G
   mirror-B: D5/B/S3/Topology/StableCategory/ConeFacetGate
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Minimal missing faces give relative folds across finite facet interfaces. -/

import D5.S3.Topology.StableCategory.ExceptionalEdgeCover

/-! Relative folds across finite facet interfaces after removing defects. -/

set_option autoImplicit false

namespace D5.S3.Topology.StableCategory.ConeFacetGate

open FacetClusterFold (facesIn)
open RelativeCoverNecessity (RelativeOrderFence)

open private trim trim_sup avoids_insert peel_cone from
  D5.S3.Topology.StableCategory.ExceptionalEdgeCover

variable {V : Type*}

/-- A set lying in none of the gates has a subset with the same property,
obtained by choosing one missing vertex per gate. If there is a gate and
every vertex of the original set belongs to some gate, the subset has at
least two vertices. -/
theorem exists_minimal_facet_obstruction [DecidableEq V] {n : ℕ} (F : Fin n → Finset V)
    (hn : 0 < n) {s : Finset V}
    (cover : ∀ v ∈ s, ∃ i, v ∈ F i) (missing : ∀ i, ¬ s ⊆ F i) :
    ∃ e : Finset V, e ⊆ s ∧ 2 ≤ e.card ∧ e.card ≤ n ∧ (∀ i, ¬ e ⊆ F i) ∧
      ∀ v ∈ e, ∃ i, e.erase v ⊆ F i := by
  classical
  have witnesses (i : Fin n) : ∃ v ∈ s, v ∉ F i :=
    Finset.not_subset.mp (missing i)
  choose x hxS hxF using witnesses
  let e := Finset.univ.image x
  have hxE (i : Fin n) : x i ∈ e := Finset.mem_image_of_mem x (Finset.mem_univ i)
  have heS : e ⊆ s := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact hxS i
  have heN : e.card ≤ n := by
    calc
      e.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
      _ = n := Finset.card_fin n
  have witness : ∃ k : ℕ, ∃ u : Finset V,
      u ⊆ s ∧ u.card = k ∧ ∀ i, ¬ u ⊆ F i :=
    ⟨e.card, e, heS, rfl, fun i hi => hxF i (hi (hxE i))⟩
  obtain ⟨u, huS, huCard, hu⟩ := Nat.find_spec witness
  have least (v : Finset V) (hvS : v ⊆ s) (hv : ∀ i, ¬ v ⊆ F i) :
      u.card ≤ v.card := by
    rw [huCard]
    exact Nat.find_min' witness ⟨v, hvS, rfl, hv⟩
  let i₀ : Fin n := ⟨0, hn⟩
  obtain ⟨v, hvu, hvF⟩ := Finset.not_subset.mp (hu i₀)
  obtain ⟨j, hvj⟩ := cover v (huS hvu)
  obtain ⟨z, hzu, hzF⟩ := Finset.not_subset.mp (hu j)
  have hne : z ≠ v := fun h => hzF (h.symm ▸ hvj)
  refine ⟨u, huS, Finset.one_lt_card.mpr ⟨z, hzu, v, hvu, hne⟩,
    (least e heS (fun i hi => hxF i (hi (hxE i)))).trans heN, hu, ?_⟩
  intro x hx
  by_contra hn
  have hsmall := least (u.erase x) (Finset.erase_subset _ _ |>.trans huS)
    (fun i hi => hn ⟨i, hi⟩)
  have hlt := Finset.card_erase_lt_of_mem hx
  exact (not_lt_of_ge hsmall) hlt

/-- The child cone folds into the old complex after trimming. The old gate
faces cover the possible shared vertices. Mark the inclusion-minimal
child faces supported there that lie in none of the gate faces.
The apex is on the support and is absent from every mark realized in the
child. The relative fence fixes every retained old face. -/
theorem relative_fence_of_marked_facet_obstructions [DecidableEq V]
    {A R C : PreAbstractSimplicialComplex V} (hCA : C ≤ A)
    {n : ℕ} (F : Fin n → Finset V) (hn : 0 < n) (W : Finset V) (b : V)
    (E : Set (Finset V)) (old_gate : ∀ i, F i ∈ R)
    (cover : ∀ v ∈ W, ∃ i, v ∈ F i)
    (support : ∀ v : V, ({v} : Finset V) ∈ R → ({v} : Finset V) ∈ C → v ∈ W)
    (hb : b ∈ W) (cone : ∀ s ∈ C, insert b s ∈ C)
    (apex_unmarked : ∀ e ∈ E, e ∈ C → b ∉ e)
    (mark : ∀ e ∈ C, e ⊆ W → 2 ≤ e.card → e.card ≤ n →
      (∀ i, ¬ e ⊆ F i) → (∀ v ∈ e, ∃ i, e.erase v ⊆ F i) → e ∈ E) :
    RelativeOrderFence
      {s : BarycentricGraphDistance.Face A | s.val ∈ R ⊔ C ∧ ExceptionalEdgeCover.Avoids E s.val}
      {s : BarycentricGraphDistance.Face A | s.val ∈ R ∧ ExceptionalEdgeCover.Avoids E s.val} := by
  classical
  change RelativeOrderFence (facesIn A (trim E (R ⊔ C))) (facesIn A (trim E R))
  have trimmed_cone (s : Finset V) (hs : s ∈ trim E C) : insert b s ∈ trim E C := by
    have hbs := cone s hs.1
    refine ⟨hbs, avoids_insert hs.2 (fun e he hes => ?_)⟩
    intro hbe
    exact apex_unmarked e he ((C.isRelLowerSet_faces hbs).2 hes ⟨b, hbe⟩) hbe
  have trimmed_child_le : trim E C ≤ A := fun _ hs => hCA hs.1
  rw [trim_sup]
  refine peel_cone trimmed_child_le W b b
    (fun v hvR hvC => support v hvR.1 hvC.1) trimmed_cone ?_
  intro s hs
  let t := insert b (s ∩ W)
  have htW : t ⊆ W := Finset.insert_subset_iff.mpr ⟨hb, Finset.inter_subset_right⟩
  have htNonempty : t.Nonempty := ⟨b, Finset.mem_insert_self _ _⟩
  have htC : t ∈ trim E C :=
    ((trim E C).isRelLowerSet_faces (trimmed_cone s hs)).2
      (Finset.insert_subset_insert b Finset.inter_subset_left) htNonempty
  have hgate : ∃ i, t ⊆ F i := by
    by_contra h
    obtain ⟨e, het, heTwo, heN, heMissing, heMinimal⟩ :=
      exists_minimal_facet_obstruction F hn (s := t) (fun v hv => cover v (htW hv))
        (fun i hi => h ⟨i, hi⟩)
    have heNonempty := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) heTwo)
    have heC := (C.isRelLowerSet_faces htC.1).2 het heNonempty
    exact htC.2 e (mark e heC (het.trans htW) heTwo heN heMissing heMinimal) het
  obtain ⟨i, hi⟩ := hgate
  exact ⟨⟨(R.isRelLowerSet_faces (old_gate i)).2 hi htNonempty, htC.2⟩, htC⟩

end D5.S3.Topology.StableCategory.ConeFacetGate
