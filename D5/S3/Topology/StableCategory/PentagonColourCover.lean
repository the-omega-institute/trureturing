/- GID: D5/S3/Topology/StableCategory/PentagonColourCover
   generality: G
   mirror-B: D5/B/S3/Topology/StableCategory/PentagonColourCover
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Prescribed colours extend with separate supporting vertices in a pentagonal core. -/

import D5.S3.Topology.BarycentricGraphDistance

/-! Supporting vertices for two colours in a pentagonal overlap core. -/

set_option autoImplicit false

namespace D5.S3.Topology.StableCategory.PentagonColourCover

variable {V : Type*} [DecidableEq V]

private theorem supports_of_opposite
    {K : PreAbstractSimplicialComplex V} {S eligible : Finset V} {wing : V → V}
    (centre : S ∈ K)
    (spoke : ∀ x ∈ S, insert (wing x) (S.erase x) ∈ K)
    (cover : ∀ s ∈ K, ∃ F ∈ K, s ⊆ F ∧
      (F = S ∨ (∃ x ∈ S, F = insert (wing x) (S.erase x)) ∨
        (∃ x ∈ S, ∃ y ∈ S, F = insert (wing x) (insert (wing y) ((S.erase x).erase y))) ∨
        eligible ⊆ F))
    {p : V} (hp : p ∈ eligible) (hpS : p ∈ S) {label : V → Bool} {i : Bool}
    (opposite : label (wing p) ≠ i)
    {s : Finset V} (hs : s ∈ K) (mono : ∀ v ∈ s, label v = i) :
    insert p s ∈ K := by
  have no_wing : wing p ∉ s := fun h => opposite (mono _ h)
  have lift {F : Finset V} (hF : F ∈ K) (hpin : p ∈ F) (hsub : s ⊆ F) :
      insert p s ∈ K :=
    (K.isRelLowerSet_faces hF).2 (Finset.insert_subset_iff.mpr ⟨hpin, hsub⟩)
      ⟨p, Finset.mem_insert_self _ _⟩
  obtain ⟨F, hF, hsub, hshape⟩ := cover s hs
  rcases hshape with rfl | ⟨x, hx, rfl⟩ | ⟨x, hx, y, hy, rfl⟩ | hi
  · exact lift centre hpS hsub
  · by_cases he : p = x
    · subst x
      apply lift centre hpS
      intro v hv
      rcases Finset.mem_insert.mp (hsub hv) with rfl | h
      · exact (no_wing hv).elim
      · exact (Finset.mem_erase.mp h).2
    · exact lift hF (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨he, hpS⟩)) hsub
  · by_cases hex : p = x
    · subst x
      by_cases hey : p = y
      · subst y
        apply lift centre hpS
        intro v hv
        rcases Finset.mem_insert.mp (hsub hv) with rfl | h
        · exact (no_wing hv).elim
        · rcases Finset.mem_insert.mp h with rfl | h'
          · exact (no_wing hv).elim
          · exact (Finset.mem_erase.mp (Finset.mem_erase.mp h').2).2
      · apply lift (spoke y hy) (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hey, hpS⟩))
        intro v hv
        rcases Finset.mem_insert.mp (hsub hv) with rfl | h
        · exact (no_wing hv).elim
        · rcases Finset.mem_insert.mp h with h | h
          · exact Finset.mem_insert.mpr (Or.inl h)
          · have he := Finset.mem_erase.mp h
            exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
              ⟨he.1, (Finset.mem_erase.mp he.2).2⟩)
    · by_cases hey : p = y
      · subst y
        apply lift (spoke x hx) (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hex, hpS⟩))
        intro v hv
        rcases Finset.mem_insert.mp (hsub hv) with h | h
        · exact Finset.mem_insert.mpr (Or.inl h)
        · rcases Finset.mem_insert.mp h with rfl | h'
          · exact (no_wing hv).elim
          · exact Finset.mem_insert_of_mem (Finset.mem_erase.mp h').2
      · exact lift hF (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨hey, Finset.mem_erase.mpr ⟨hex, hpS⟩⟩))) hsub
  · exact lift hF (hi hp) hsub

/-- A pentagonal relative core has a separate ambient supporting vertex for
each colour. A free spoke value and another available spoke value suffice
to extend the prescribed labels. The supporting vertices lie in the centre. -/
theorem exists_separately_supported_colouring
    (K : PreAbstractSimplicialComplex V) (S eligible pinned : Finset V) (wing : V → V)
    (centre : S ∈ K)
    (allowed : eligible ⊆ S)
    (spoke : ∀ x ∈ S, insert (wing x) (S.erase x) ∈ K)
    (cover : ∀ s ∈ K, ∃ F ∈ K, s ⊆ F ∧
      (F = S ∨ (∃ x ∈ S, F = insert (wing x) (S.erase x)) ∨
        (∃ x ∈ S, ∃ y ∈ S, F = insert (wing x) (insert (wing y) ((S.erase x).erase y))) ∨
        eligible ⊆ F))
    (free : ∃ p ∈ eligible, wing p ∉ pinned)
    (other : ∀ p ∈ eligible, ∃ q ∈ eligible, wing q ≠ wing p)
    (old : V → Bool) :
    ∃ label : V → Bool, (∀ x ∈ pinned, label x = old x) ∧
      ∀ i : Bool, ∃ p ∈ eligible, ∀ s ∈ K,
        (∀ x ∈ s, label x = i) → insert p s ∈ K := by
  obtain ⟨p, hp, hp_free⟩ := free
  obtain ⟨q, hq, hqp⟩ := other p hp
  let label (x : V) := if x = wing p then !(old (wing q)) else old x
  have p_colour : label (wing p) = !(old (wing q)) := ite_eq_left rfl
  have q_colour : label (wing q) = old (wing q) := ite_eq_right hqp
  have agree (x : V) (hx : x ∈ pinned) : label x = old x := by
    have different : x ≠ wing p := fun he => hp_free (he ▸ hx)
    exact ite_eq_right different
  refine ⟨label, agree, ?_⟩
  intro i
  by_cases h : old (wing q) = i
  · have hp_opp : label (wing p) ≠ i := by
      rw [p_colour, h]
      cases i <;> decide
    exact ⟨p, hp, fun _ hs hmono =>
      supports_of_opposite centre spoke cover hp (allowed hp) hp_opp hs hmono⟩
  · have hq_opp : label (wing q) ≠ i := q_colour.trans_ne h
    exact ⟨q, hq, fun _ hs hmono =>
      supports_of_opposite centre spoke cover hq (allowed hq) hq_opp hs hmono⟩

end D5.S3.Topology.StableCategory.PentagonColourCover
