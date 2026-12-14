/- GID: D5/S3/Combinatorics/CrosswordGrid/LewisWonConjecture24/MixedChoices
   generality: I
   mirror-B: none(waiver:covered-by-lewis-won-conjecture-2-4-blueprint)
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Split special-word assignments from the ordinary-line residual matching. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.Definitions
import D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.SparseRooks

open D5.S3.Combinatorics.CrosswordRookCounts
open scoped BigOperators Nat

set_option autoImplicit false

open private mem_specialIntersections rookCount_eq_sum_completionCount from
  D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.SparseRooks

namespace D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24

variable {n : ℕ} {W : Finset (Cell n)}

/-- The unmatched special across words choose distinct ordinary columns. -/
structure IsAcrossChoice (W E X : Finset (Cell n)) : Prop where
  white : X ⊆ W
  lines : ∀ c ∈ X, ¬ OrdinaryRow W c.1 ∧ OrdinaryCol W c.2
  injectiveCol : ∀ c ∈ X, ∀ d ∈ X, c.2 = d.2 → c = d
  nonattacking : ∀ c ∈ E ∪ X, ∀ d ∈ E ∪ X, c ≠ d → ¬ SameAcross W c d
  covers : ∀ c ∈ W, ¬ OrdinaryRow W c.1 → ∃ d ∈ E ∪ X, SameAcross W c d

/-- The unmatched special down words choose distinct ordinary rows. -/
structure IsDownChoice (W E Y : Finset (Cell n)) : Prop where
  white : Y ⊆ W
  lines : ∀ c ∈ Y, OrdinaryRow W c.1 ∧ ¬ OrdinaryCol W c.2
  injectiveRow : ∀ c ∈ Y, ∀ d ∈ Y, c.1 = d.1 → c = d
  nonattacking : ∀ c ∈ E ∪ Y, ∀ d ∈ E ∪ Y, c ≠ d → ¬ SameDown W c d
  covers : ∀ c ∈ W, ¬ OrdinaryCol W c.2 → ∃ d ∈ E ∪ Y, SameDown W c d

abbrev AcrossChoices (E : SpecialMatchings W) :=
  {X : Finset (Cell n) // IsAcrossChoice W E.val X}

abbrev DownChoices (E : SpecialMatchings W) :=
  {Y : Finset (Cell n) // IsDownChoice W E.val Y}

noncomputable instance (E : SpecialMatchings W) : Fintype (AcrossChoices E) := Fintype.ofFinite _

noncomputable instance (E : SpecialMatchings W) : Fintype (DownChoices E) := Fintype.ofFinite _

private noncomputable def acrossPart (W U : Finset (Cell n)) : Finset (Cell n) := by
  classical
  exact U.filter fun c => ¬ OrdinaryRow W c.1 ∧ OrdinaryCol W c.2

private noncomputable def downPart (W U : Finset (Cell n)) : Finset (Cell n) := by
  classical
  exact U.filter fun c => OrdinaryRow W c.1 ∧ ¬ OrdinaryCol W c.2

@[simp] private theorem mem_acrossPart {U : Finset (Cell n)} {c : Cell n} :
    c ∈ acrossPart W U ↔ c ∈ U ∧ ¬ OrdinaryRow W c.1 ∧ OrdinaryCol W c.2 := by
  classical
  simp [acrossPart]

@[simp] private theorem mem_downPart {U : Finset (Cell n)} {c : Cell n} :
    c ∈ downPart W U ↔ c ∈ U ∧ OrdinaryRow W c.1 ∧ ¬ OrdinaryCol W c.2 := by
  classical
  simp [downPart]

private theorem mem_matchingOf {E : SpecialMatchings W} (U : SpecialChoices E)
    {c : Cell n} :
    c ∈ E.val ↔ c ∈ U.val.val ∧ ¬ OrdinaryRow W c.1 ∧ ¬ OrdinaryCol W c.2 := by
  have eq : specialIntersections W U.val.val = E.val :=
    congrArg (fun M : SpecialMatchings W => M.val) U.property
  rw [← eq]
  exact mem_specialIntersections

private theorem mem_across_union {E : SpecialMatchings W} (U : SpecialChoices E)
    {c : Cell n} :
    c ∈ E.val ∪ acrossPart W U.val.val ↔ c ∈ U.val.val ∧ ¬ OrdinaryRow W c.1 := by
  classical
  rw [Finset.mem_union, mem_matchingOf U, mem_acrossPart]
  tauto

private theorem mem_down_union {E : SpecialMatchings W} (U : SpecialChoices E)
    {c : Cell n} :
    c ∈ E.val ∪ downPart W U.val.val ↔ c ∈ U.val.val ∧ ¬ OrdinaryCol W c.2 := by
  classical
  rw [Finset.mem_union, mem_matchingOf U, mem_downPart]
  tauto

private noncomputable def acrossChoice {E : SpecialMatchings W} (U : SpecialChoices E) :
    AcrossChoices E := by
  refine ⟨acrossPart W U.val.val, ⟨fun _ hc => U.val.property.white (mem_acrossPart.mp hc).1,
    fun _ hc => (mem_acrossPart.mp hc).2, ?_, ?_, ?_⟩⟩
  · intro c hc d hd heq
    obtain ⟨hc, _, ho⟩ := mem_acrossPart.mp hc
    by_contra ne
    exact (U.val.property.nonattacking c hc d (mem_acrossPart.mp hd).1 ne).2
      ⟨heq, fun i _ _ => ho i⟩
  · intro c hc d hd ne
    exact (U.val.property.nonattacking c ((mem_across_union U).mp hc).1
      d ((mem_across_union U).mp hd).1 ne).1
  · intro c hc hs
    obtain ⟨d, hd, hw⟩ := U.val.property.across c hc hs
    exact ⟨d, (mem_across_union U).mpr ⟨hd, fun ho => hs (hw.1 ▸ ho)⟩, hw⟩

private noncomputable def downChoice {E : SpecialMatchings W} (U : SpecialChoices E) :
    DownChoices E := by
  refine ⟨downPart W U.val.val, ⟨fun _ hc => U.val.property.white (mem_downPart.mp hc).1,
    fun _ hc => (mem_downPart.mp hc).2, ?_, ?_, ?_⟩⟩
  · intro c hc d hd heq
    obtain ⟨hc, ho, _⟩ := mem_downPart.mp hc
    by_contra ne
    exact (U.val.property.nonattacking c hc d (mem_downPart.mp hd).1 ne).1
      ⟨heq, fun j _ _ => ho j⟩
  · intro c hc d hd ne
    exact (U.val.property.nonattacking c ((mem_down_union U).mp hc).1
      d ((mem_down_union U).mp hd).1 ne).2
  · intro c hc hs
    obtain ⟨d, hd, hw⟩ := U.val.property.down c hc hs
    exact ⟨d, (mem_down_union U).mpr ⟨hd, fun ho => hs (hw.1 ▸ ho)⟩, hw⟩

private theorem union_nonattacking {E : SpecialMatchings W}
    (X : AcrossChoices E) (Y : DownChoices E)
    {c d : Cell n} (hc : c ∈ E.val ∪ X.val ∪ Y.val)
    (hd : d ∈ E.val ∪ X.val ∪ Y.val) (ne : c ≠ d) :
    ¬ SameAcross W c d ∧ ¬ SameDown W c d := by
  have mix₁ : ∀ a ∈ E.val ∪ X.val, ¬ OrdinaryRow W a.1 := by
    intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · exact (E.property.special a ha).1
    · exact (X.property.lines a ha).1
  have mix₂ : ∀ a ∈ E.val ∪ Y.val, ¬ OrdinaryCol W a.2 := by
    intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · exact (E.property.special a ha).2
    · exact (Y.property.lines a ha).2
  have regroup : ∀ a : Cell n, a ∈ E.val ∪ X.val ∪ Y.val → a ∈ E.val ∪ Y.val ∪ X.val := by
    intro a ha
    simp only [Finset.mem_union] at ha ⊢
    tauto
  constructor
  · intro hw
    rcases Finset.mem_union.mp hc with hc | hc <;> rcases Finset.mem_union.mp hd with hd | hd
    · exact X.property.nonattacking c hc d hd ne hw
    · exact mix₁ c hc (hw.1 ▸ (Y.property.lines d hd).1)
    · exact mix₁ d hd (hw.1.symm ▸ (Y.property.lines c hc).1)
    · exact ne (Y.property.injectiveRow c hc d hd hw.1)
  · intro hw
    rcases Finset.mem_union.mp (regroup c hc) with hc | hc <;>
      rcases Finset.mem_union.mp (regroup d hd) with hd | hd
    · exact Y.property.nonattacking c hc d hd ne hw
    · exact mix₂ c hc (hw.1 ▸ (X.property.lines d hd).2)
    · exact mix₂ d hd (hw.1.symm ▸ (X.property.lines c hc).2)
    · exact ne (X.property.injectiveCol c hc d hd hw.1)

private noncomputable def assembleChoices {E : SpecialMatchings W}
    (X : AcrossChoices E) (Y : DownChoices E) : SpecialChoices E := by
  let U := E.val ∪ X.val ∪ Y.val
  have hU : IsSpecialPlacement W U := by
    refine ⟨?_, fun _ hc _ hd ne => union_nonattacking X Y hc hd ne, ?_, ?_, ?_⟩
    · exact Finset.union_subset (Finset.union_subset E.property.white X.property.white)
        Y.property.white
    · intro c hc ho
      rcases Finset.mem_union.mp hc with hc | hc
      · rcases Finset.mem_union.mp hc with hc | hc
        · exact (E.property.special c hc).1 ho.1
        · exact (X.property.lines c hc).1 ho.1
      · exact (Y.property.lines c hc).2 ho.2
    · intro c hc hs
      obtain ⟨d, hd, hw⟩ := X.property.covers c hc hs
      exact ⟨d, Finset.mem_union_left _ hd, hw⟩
    · intro c hc hs
      obtain ⟨d, hd, hw⟩ := Y.property.covers c hc hs
      refine ⟨d, ?_, hw⟩
      simpa only [U, Finset.mem_union, or_assoc] using
        (Finset.mem_union.mp hd).imp_right (Or.inr (a := d ∈ X.val))
  refine ⟨⟨U, hU⟩, Subtype.ext ?_⟩
  ext c
  change c ∈ specialIntersections W U ↔ c ∈ E.val
  simp only [mem_specialIntersections, U, Finset.mem_union]
  constructor
  · rintro ⟨(hc | hc) | hc, hr, hd⟩
    · exact hc
    · exact False.elim (hd (X.property.lines c hc).2)
    · exact False.elim (hr (Y.property.lines c hc).1)
  · exact fun hc => ⟨Or.inl (Or.inl hc), E.property.special c hc⟩

/-- Once the special matching is fixed, the across and down choices are independent. -/
noncomputable def specialChoicesEquiv {E : SpecialMatchings W} :
    SpecialChoices E ≃ AcrossChoices E × DownChoices E where
  toFun U := (acrossChoice U, downChoice U)
  invFun choices := assembleChoices choices.1 choices.2
  left_inv U := by
    apply Subtype.ext
    apply Subtype.ext
    ext c
    change c ∈ E.val ∪ acrossPart W U.val.val ∪ downPart W U.val.val ↔ c ∈ U.val.val
    simp only [Finset.mem_union, mem_matchingOf U, mem_acrossPart, mem_downPart]
    have hs := U.val.property.special c
    tauto
  right_inv := by
    rintro ⟨X, Y⟩
    apply Prod.ext
    · apply Subtype.ext
      ext c
      change c ∈ acrossPart W (E.val ∪ X.val ∪ Y.val) ↔ c ∈ X.val
      simp only [mem_acrossPart, Finset.mem_union]
      have he := E.property.special c
      have hx := X.property.lines c
      have hy := Y.property.lines c
      tauto
    · apply Subtype.ext
      ext c
      change c ∈ downPart W (E.val ∪ X.val ∪ Y.val) ↔ c ∈ Y.val
      simp only [mem_downPart, Finset.mem_union]
      have he := E.property.special c
      have hx := X.property.lines c
      have hy := Y.property.lines c
      tauto

noncomputable def ordinaryRows (W : Finset (Cell n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (OrdinaryRow W)

noncomputable def ordinaryCols (W : Finset (Cell n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (OrdinaryCol W)

@[simp] private theorem mem_ordinaryRows (i : Fin n) :
    i ∈ ordinaryRows W ↔ OrdinaryRow W i := by
  classical
  simp [ordinaryRows]

@[simp] private theorem mem_ordinaryCols (j : Fin n) :
    j ∈ ordinaryCols W ↔ OrdinaryCol W j := by
  classical
  simp [ordinaryCols]

private theorem card_free_lines {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → Prop) (line : α → ι) (U B : Finset α) (S : Finset ι)
    (hS : ∀ i, i ∈ S ↔ p i) (hB : ∀ c, c ∈ B ↔ c ∈ U ∧ p (line c))
    (hinj : Set.InjOn line (↑B : Set α)) [Fintype {i // p i ∧ ∀ c ∈ U, line c ≠ i}] :
    Fintype.card {i // p i ∧ ∀ c ∈ U, line c ≠ i} = S.card - B.card := by
  have himage : B.image line ⊆ S := by
    intro i hi
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hi
    exact (hS _).mpr ((hB c).mp hc).2
  have e : {i // p i ∧ ∀ c ∈ U, line c ≠ i} ≃ ↥(S \ B.image line) :=
    Equiv.subtypeEquivRight fun i => by
      rw [Finset.mem_sdiff, hS]
      refine and_congr_right fun hi => ⟨?_, ?_⟩
      · intro h hm
        obtain ⟨c, hc, eq⟩ := Finset.mem_image.mp hm
        exact h c ((hB c).mp hc).1 eq
      · intro h c hc eq
        exact h (Finset.mem_image.mpr ⟨c, (hB c).mpr ⟨hc, eq.symm ▸ hi⟩, eq⟩)
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_sdiff_of_subset himage,
    Finset.card_image_of_injOn hinj]

/-- The ordinary rows used at this stage are exactly the rows of the down choices. -/
private theorem card_freeRows_assemble {E : SpecialMatchings W} (X : AcrossChoices E)
    (Y : DownChoices E) :
    Fintype.card (FreeRows W (assembleChoices X Y).val.val) =
      (ordinaryRows W).card - Y.val.card := by
  apply card_free_lines (OrdinaryRow W) Prod.fst _ Y.val _ mem_ordinaryRows
  · intro c
    change c ∈ Y.val ↔ c ∈ E.val ∪ X.val ∪ Y.val ∧ OrdinaryRow W c.1
    simp only [Finset.mem_union]
    have he := E.property.special c
    have hx := X.property.lines c
    have hy := Y.property.lines c
    tauto
  · exact fun c hc d hd => Y.property.injectiveRow c hc d hd

/-- The ordinary columns used at this stage are exactly the columns of the across choices. -/
private theorem card_freeCols_assemble {E : SpecialMatchings W} (X : AcrossChoices E)
    (Y : DownChoices E) :
    Fintype.card (FreeCols W (assembleChoices X Y).val.val) =
      (ordinaryCols W).card - X.val.card := by
  apply card_free_lines (OrdinaryCol W) Prod.snd _ X.val _ mem_ordinaryCols
  · intro c
    change c ∈ X.val ↔ c ∈ E.val ∪ X.val ∪ Y.val ∧ OrdinaryCol W c.2
    simp only [Finset.mem_union]
    have he := E.property.special c
    have hx := X.property.lines c
    have hy := Y.property.lines c
    tauto
  · exact fun c hc d hd => X.property.injectiveCol c hc d hd

/-- Count all placements by the special matching, the two independent sets of choices,
and the factorial completion of the square residual block. -/
private theorem rookCount_eq_sum_mixedChoices (W : Finset (Cell n)) :
    rookCount W = ∑ E : SpecialMatchings W, ∑ X : AcrossChoices E, ∑ Y : DownChoices E,
      if (ordinaryRows W).card - Y.val.card = (ordinaryCols W).card - X.val.card then
        ((ordinaryRows W).card - Y.val.card)! else 0 := by
  classical
  rw [rookCount_eq_sum_completionCount]
  apply Finset.sum_congr rfl
  intro E _
  rw [← Equiv.sum_comp specialChoicesEquiv.symm, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro X _
  apply Finset.sum_congr rfl
  intro Y _
  change completionCount W (assembleChoices X Y).val.val = _
  rw [completionCount, card_freeRows_assemble, card_freeCols_assemble]

end D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24
