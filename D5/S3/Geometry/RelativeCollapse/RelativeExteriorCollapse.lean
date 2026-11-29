/- GID: D5/S3/Geometry/RelativeCollapse/RelativeExteriorCollapse
   generality: G
   mirror-B: D5/B/S3/Geometry/RelativeCollapse/RelativeExteriorCollapse
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Apex toggles on comparable exterior faces give an elementary collapse sequence relative to a retained subcomplex. -/

import D5.S3.Geometry.FiniteRelativeConeCollapse

/-! Relative elementary collapses using an apex on each component of new faces. -/

set_option autoImplicit false

namespace D5.S3.Geometry.RelativeExteriorCollapse

open FiniteElementaryCollapse (CollapsePair)
open FiniteRelativeSimplicialCollapse (Sequence)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Collapse all faces outside the retained complex by toggling an apex.
The apex may vary between comparison components of the new faces. -/
theorem exists_sequence {K L : PreAbstractSimplicialComplex V}
    (hLK : L ≤ K) (apex : Finset V → V)
    (grow : ∀ s ∈ K, s ∉ L → insert (apex s) s ∈ K)
    (cut : ∀ s ∈ K, s ∉ L → (s.erase (apex s)).Nonempty ∧ s.erase (apex s) ∉ L)
    (agree : ∀ ⦃s t⦄, s ∈ K → s ∉ L → t ∈ K → t ∉ L → s ⊆ t → apex s = apex t) :
    Nonempty (Sequence K L) := by
  classical
  suffices claim : ∀ n : ℕ, ∀ M : PreAbstractSimplicialComplex V,
      M.faces.ncard = n → L ≤ M → M ≤ K →
      (∀ s ∈ M, s ∉ L → insert (apex s) s ∈ M) → Nonempty (Sequence M L) from
    claim _ K rfl hLK le_rfl grow
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro M hn hLM hMK growM
    by_cases he : M ≤ L
    · rw [le_antisymm he hLM]
      exact ⟨.refl L⟩
    · have hex : ∃ s : Finset V, s ∈ M ∧ s ∉ L := by
        by_contra h
        apply he
        intro s hs
        by_contra hns
        exact h ⟨s, hs, hns⟩
      obtain ⟨s, hsM, hsL⟩ := hex
      let S : Set (Finset V) := {f | f ∈ M ∧ f ∉ L ∧ apex f ∉ f}
      let t := s.erase (apex s)
      obtain ⟨htne, htL⟩ := cut s (hMK hsM) hsL
      have htM : t ∈ M := (M.isRelLowerSet_faces hsM).2 (Finset.erase_subset _ _) htne
      have htA : apex t = apex s :=
        agree (hMK htM) htL (hMK hsM) hsL (Finset.erase_subset _ _)
      have htS : t ∈ S := ⟨htM, htL, htA ▸ Finset.notMem_erase _ _⟩
      obtain ⟨p, _, hpmax⟩ := (Set.toFinite S).exists_le_maximal htS
      obtain ⟨hpM, hpL, hap⟩ := hpmax.1
      have hpne := (M.isRelLowerSet_faces hpM).1
      have free : ∀ f ∈ M, p ⊂ f → f = insert (apex p) p := by
        intro f hf hpf
        have hpF := (Finset.ssubset_iff_subset_ne.mp hpf).1
        have hfL : f ∉ L := fun h => hpL ((L.isRelLowerSet_faces h).2 hpF hpne)
        have heq := agree (hMK hpM) hpL (hMK hf) hfL hpF
        by_cases hfA : apex p ∈ f
        · have hpe : p ⊆ f.erase (apex p) := Finset.subset_erase.mpr ⟨hpF, hap⟩
          obtain ⟨hfe, hfeL⟩ := cut f (hMK hf) hfL
          rw [← heq] at hfe hfeL
          have hfeM := (M.isRelLowerSet_faces hf).2 (Finset.erase_subset _ _) hfe
          have hfeA := agree (hMK hfeM) hfeL (hMK hf) hfL (Finset.erase_subset _ _)
          have hfeS : f.erase (apex p) ∈ S := ⟨hfeM, hfeL, by
            rw [hfeA, ← heq]
            exact Finset.notMem_erase _ _⟩
          have h : f.erase (apex p) = p := Finset.Subset.antisymm (hpmax.2 hfeS hpe) hpe
          calc
            f = insert (apex p) (f.erase (apex p)) := (Finset.insert_erase hfA).symm
            _ = insert (apex p) p := congrArg (insert (apex p)) h
        · have hfS : f ∈ S := ⟨hf, hfL, heq ▸ hfA⟩
          exact ((Finset.ssubset_iff_subset_ne.mp hpf).2
            (Finset.Subset.antisymm hpF (hpmax.2 hfS hpF))).elim
      let P : CollapsePair V := ⟨M, p, apex p, hpne, hap, growM p hpM hpL, free⟩
      have retainedOld : L ≤ P.retained := by
        intro f hf
        exact ⟨hLM hf, fun h => hpL ((L.isRelLowerSet_faces hf).2 h hpne)⟩
      have growRetained (f : Finset V) (hf : f ∈ P.retained) (hfL : f ∉ L) :
          insert (apex f) f ∈ P.retained := by
        have hg := growM f hf.1 hfL
        refine ⟨hg, ?_⟩
        intro hpG
        have hgL : insert (apex f) f ∉ L := fun h => hpL ((L.isRelLowerSet_faces h).2 hpG hpne)
        have hpA := agree (hMK hpM) hpL (hMK hg) hgL hpG
        have hfA := agree (hMK hf.1) hfL (hMK hg) hgL (Finset.subset_insert _ _)
        have h := hpA.trans hfA.symm
        exact hf.2 (fun v hv => (Finset.mem_insert.mp (hpG hv)).resolve_left
          (fun hvA => hap (by rwa [h, ← hvA])))
      have hlt : P.retained.faces ⊂ M.faces := by
        refine Set.ssubset_iff_subset_ne.mpr ⟨P.retained_le, ?_⟩
        intro h
        have hpR : p ∈ P.retained.faces := h.symm ▸ hpM
        exact hpR.2 (Finset.Subset.refl _)
      have count : P.retained.faces.ncard < n := hn ▸ Set.ncard_lt_ncard hlt (Set.toFinite _)
      obtain ⟨tail⟩ := ih _ count P.retained rfl retainedOld (P.retained_le.trans hMK) growRetained
      exact ⟨.step P tail⟩

end D5.S3.Geometry.RelativeExteriorCollapse
