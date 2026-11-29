/- GID: D5/S3/Geometry/RelativeCollapse/CappedConicalCollapse
   generality: G
   mirror-B: D5/B/S3/Geometry/RelativeCollapse/CappedConicalCollapse
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A capped conical attachment collapses relative to its old complex. -/

import D5.S3.Geometry.RelativeCollapse.RelativeExteriorCollapse

set_option autoImplicit false

namespace D5.S3.Geometry.CappedConicalCollapse

open FiniteRelativeSimplicialCollapse (Sequence)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Collapse a capped conical attachment relative to its old complex.
The bounding hypothesis applied to each marked face places it in its own cap. -/
theorem exists_sequence {I : Type*} {R B C : PreAbstractSimplicialComplex V}
    (hCB : C ≤ B) (W : Finset V) (b : V) (hb : b ∈ W)
    (shared : ∀ v : V, ({v} : Finset V) ∈ R → ({v} : Finset V) ∈ B → v ∈ W)
    (cone : ∀ s ∈ C, insert b s ∈ C)
    (traceOld : ∀ s ∈ B, insert b (s ∩ W) ∈ R)
    (mark cap : I → Finset V) (pivot : I → V)
    (markIn : ∀ i, mark i ∈ B) (markOutside : ∀ i, mark i ∉ R ⊔ C)
    (capIn : ∀ i, cap i ∈ B)
    (outsideCore : ∀ {s : Finset V}, s ∈ B → s ∉ C → ∃ i, mark i ⊆ s)
    (bounded : ∀ i {s : Finset V}, s ∈ B → mark i ⊆ s → s ⊆ cap i)
    (distinct : ∀ i j, mark i ⊆ cap j → i = j)
    (pivotSpec : ∀ i, pivot i ∈ cap i ∧ pivot i ∉ mark i) :
    Nonempty (Sequence (R ⊔ B) R) := by
  classical
  have exterior {s : Finset V} (hs : s ∈ R ⊔ B) (hout : s ∉ R ⊔ C) :
      s ∈ B ∧ ∃ i, mark i ⊆ s := by
    have hsB := (show s ∈ R ∨ s ∈ B from hs).resolve_left (fun h => hout (Or.inl h))
    exact ⟨hsB, outsideCore hsB (fun h => hout (Or.inr h))⟩
  let apex (s : Finset V) : V :=
    if h : ∃ i, mark i ⊆ s then pivot h.choose else b
  have apex_of {s : Finset V} (hs : s ∈ B) (i : I) (hi : mark i ⊆ s) :
      apex s = pivot i := by
    have h : ∃ j, mark j ⊆ s := ⟨i, hi⟩
    have he : h.choose = i := distinct _ _ (h.choose_spec.trans (bounded i hs hi))
    simpa only [apex, dite_eq_left h] using congrArg pivot he
  have removeCaps : Nonempty (Sequence (R ⊔ B) (R ⊔ C)) := by
    refine RelativeExteriorCollapse.exists_sequence (sup_le_sup le_rfl hCB) apex ?_ ?_ ?_
    · intro s hs hout
      obtain ⟨hsB, i, hi⟩ := exterior hs hout
      rw [apex_of hsB i hi]
      exact Or.inr ((B.isRelLowerSet_faces (capIn i)).2
        (Finset.insert_subset_iff.mpr ⟨(pivotSpec i).1, bounded i hsB hi⟩)
        (Finset.insert_nonempty _ _))
    · intro s hs hout
      obtain ⟨hsB, i, hi⟩ := exterior hs hout
      rw [apex_of hsB i hi]
      have hkeep : mark i ⊆ s.erase (pivot i) :=
        Finset.subset_erase.mpr ⟨hi, (pivotSpec i).2⟩
      have hne := (B.isRelLowerSet_faces (markIn i)).1
      exact ⟨hne.mono hkeep, fun he =>
        markOutside i (((R ⊔ C).isRelLowerSet_faces he).2 hkeep hne)⟩
    · intro s t hs hsOut ht htOut hst
      obtain ⟨hsB, i, hi⟩ := exterior hs hsOut
      exact (apex_of hsB i hi).trans (apex_of (exterior ht htOut).1 i (hi.trans hst)).symm
  have removeCore : Nonempty (Sequence (R ⊔ C) R) := by
    refine RelativeExteriorCollapse.exists_sequence le_sup_left (fun _ => b) ?_ ?_ ?_
    · intro s hs hsR
      exact Or.inr (cone s ((show s ∈ R ∨ s ∈ C from hs).resolve_left hsR))
    · intro s hs hsR
      have hsC := (show s ∈ R ∨ s ∈ C from hs).resolve_left hsR
      have hsB := hCB hsC
      have hsTrace := traceOld s hsB
      have hne : (s.erase b).Nonempty := by
        by_contra hempty
        have he := Finset.not_nonempty_iff_eq_empty.mp hempty
        have hbR : ({b} : Finset V) ∈ R :=
          (R.isRelLowerSet_faces hsTrace).2
            (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
            (Finset.singleton_nonempty b)
        have hsub : s ⊆ ({b} : Finset V) := by
          simpa only [he, LawfulSingleton.insert_empty_eq] using Finset.insert_erase_subset b s
        exact hsR ((R.isRelLowerSet_faces hbR).2 hsub (C.isRelLowerSet_faces hsC).1)
      refine ⟨hne, ?_⟩
      intro heR
      have hbs : b ∈ s := by
        by_contra h
        exact hsR (by simpa only [Finset.erase_eq_of_notMem h] using heR)
      have hW : s ⊆ W := by
        intro v hv
        by_cases hvb : v = b
        · simpa only [hvb] using hb
        have hvR := (R.isRelLowerSet_faces heR).2
          (Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨hvb, hv⟩))
          (Finset.singleton_nonempty v)
        have hvB := (B.isRelLowerSet_faces hsB).2
          (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
        exact shared v hvR hvB
      exact hsR (by
        simpa only [Finset.inter_eq_left.mpr hW, Finset.insert_eq_of_mem hbs] using hsTrace)
    · intros
      rfl
  obtain ⟨first⟩ := removeCaps
  obtain ⟨second⟩ := removeCore
  exact ⟨first.append second⟩

end D5.S3.Geometry.CappedConicalCollapse
