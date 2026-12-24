/- GID: D5/S3/Combinatorics/CrosswordGrid/LewisWonConjecture24/SparseRooks
   generality: I
   mirror-B: none(waiver:covered-by-lewis-won-conjecture-2-4-blueprint)
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: A special matching and its completions partition the complete rook placements. -/

import D5.S3.Combinatorics.CrosswordRookCountsDefs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset

open D5.S3.Combinatorics.CrosswordRookCounts
open scoped BigOperators Nat

set_option autoImplicit false

namespace D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24

variable {n : ℕ}

/-- An ordinary line is entirely white. -/
def OrdinaryRow (W : Finset (Cell n)) (i : Fin n) : Prop := ∀ j, (i, j) ∈ W

def OrdinaryCol (W : Finset (Cell n)) (j : Fin n) : Prop := ∀ i, (i, j) ∈ W

private theorem ordinary_across {W : Finset (Cell n)} {c d : Cell n}
    (h : OrdinaryRow W c.1) (eq : c.1 = d.1) : SameAcross W c d :=
  ⟨eq, fun j _ _ => h j⟩

private theorem ordinary_down {W : Finset (Cell n)} {c d : Cell n}
    (h : OrdinaryCol W c.2) (eq : c.2 = d.2) : SameDown W c d :=
  ⟨eq, fun i _ _ => h i⟩

/-- The rooks at special-row–special-column intersections. -/
noncomputable def specialIntersections (W R : Finset (Cell n)) : Finset (Cell n) := by
  classical
  exact R.filter fun c => ¬ OrdinaryRow W c.1 ∧ ¬ OrdinaryCol W c.2

/-- All rooks incident to at least one special line. -/
noncomputable def onSpecialLines (W R : Finset (Cell n)) : Finset (Cell n) := by
  classical
  exact R.filter fun c => ¬ (OrdinaryRow W c.1 ∧ OrdinaryCol W c.2)

@[simp] private theorem mem_specialIntersections {W R : Finset (Cell n)} {c : Cell n} :
    c ∈ specialIntersections W R ↔
      c ∈ R ∧ ¬ OrdinaryRow W c.1 ∧ ¬ OrdinaryCol W c.2 := by
  classical
  simp [specialIntersections]

@[simp] private theorem mem_onSpecialLines {W R : Finset (Cell n)} {c : Cell n} :
    c ∈ onSpecialLines W R ↔ c ∈ R ∧ ¬ (OrdinaryRow W c.1 ∧ OrdinaryCol W c.2) := by
  classical
  simp [onSpecialLines]

/-- The placement on special lines retains the white-cell and nonattack obligations and
covers every special across and down word. -/
structure IsSpecialPlacement (W U : Finset (Cell n)) : Prop where
  white : U ⊆ W
  nonattacking : ∀ c ∈ U, ∀ d ∈ U, c ≠ d → ¬ SameAcross W c d ∧ ¬ SameDown W c d
  special : ∀ c ∈ U, ¬ (OrdinaryRow W c.1 ∧ OrdinaryCol W c.2)
  across : ∀ c ∈ W, ¬ OrdinaryRow W c.1 → ∃ d ∈ U, SameAcross W c d
  down : ∀ c ∈ W, ¬ OrdinaryCol W c.2 → ∃ d ∈ U, SameDown W c d

private theorem IsSpecialPlacement.of_rookPlacement {W R : Finset (Cell n)}
    (h : IsRookPlacement W R) : IsSpecialPlacement W (onSpecialLines W R) := by
  refine ⟨fun c hc => h.1 (mem_onSpecialLines.mp hc).1, ?_,
    fun c hc => (mem_onSpecialLines.mp hc).2, ?_, ?_⟩
  · intro c hc d hd hcd
    exact h.2.1 c (mem_onSpecialLines.mp hc).1 d (mem_onSpecialLines.mp hd).1 hcd
  · intro c hc hs
    obtain ⟨d, hd, hw⟩ := (h.2.2 c hc).1
    exact ⟨d, mem_onSpecialLines.mpr ⟨hd, fun hOrd => hs (hw.1 ▸ hOrd.1)⟩, hw⟩
  · intro c hc hs
    obtain ⟨d, hd, hw⟩ := (h.2.2 c hc).2
    exact ⟨d, mem_onSpecialLines.mpr ⟨hd, fun hOrd => hs (hw.1 ▸ hOrd.2)⟩, hw⟩

abbrev Placements (W : Finset (Cell n)) := {R : Finset (Cell n) // IsRookPlacement W R}

abbrev SpecialPlacements (W : Finset (Cell n)) :=
  {U : Finset (Cell n) // IsSpecialPlacement W U}

abbrev FreeRows (W U : Finset (Cell n)) :=
  {i : Fin n // OrdinaryRow W i ∧ ∀ c ∈ U, c.1 ≠ i}

abbrev FreeCols (W U : Finset (Cell n)) :=
  {j : Fin n // OrdinaryCol W j ∧ ∀ c ∈ U, c.2 ≠ j}

noncomputable instance (W : Finset (Cell n)) : Fintype (Placements W) :=
  Fintype.ofFinite _

noncomputable instance (W U : Finset (Cell n)) : Fintype (FreeRows W U) :=
  Fintype.ofFinite _

noncomputable instance (W U : Finset (Cell n)) : Fintype (FreeCols W U) :=
  Fintype.ofFinite _

private theorem rookCount_eq_card_placements (W : Finset (Cell n)) :
    rookCount W = Fintype.card (Placements W) := by
  classical
  let s := W.powerset.filter (IsRookPlacement W)
  change s.card = _
  rw [← Fintype.card_coe s]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ => by
    simp only [s, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨And.right, fun h => ⟨h.1, h⟩⟩)

/-- A placement with its rooks on special lines prescribed. -/
abbrev PlacementFiber (W U : Finset (Cell n)) :=
  {R : Placements W // onSpecialLines W R.val = U}

noncomputable instance (W U : Finset (Cell n)) : Fintype (PlacementFiber W U) :=
  Fintype.ofFinite _

/-- A rook on an ordinary line of a complete placement is unique on that line. -/
private theorem ordinary_row_unique {W R : Finset (Cell n)}
    (h : IsRookPlacement W R) {c d : Cell n} (hc : c ∈ R) (hd : d ∈ R)
    (ho : OrdinaryRow W c.1) (eq : c.1 = d.1) : c = d := by
  by_contra ne
  exact (h.2.1 c hc d hd ne).1 (ordinary_across ho eq)

private theorem ordinary_col_unique {W R : Finset (Cell n)}
    (h : IsRookPlacement W R) {c d : Cell n} (hc : c ∈ R) (hd : d ∈ R)
    (ho : OrdinaryCol W c.2) (eq : c.2 = d.2) : c = d := by
  by_contra ne
  exact (h.2.1 c hc d hd ne).2 (ordinary_down ho eq)

private theorem free_row_rook {W U : Finset (Cell n)} (R : PlacementFiber W U)
    (i : FreeRows W U) :
    ∃ c ∈ R.val.val, c.1 = i.val ∧ OrdinaryCol W c.2 := by
  obtain ⟨c, hc, hw⟩ := (R.val.property.2.2 (i.val, i.val) (i.property.1 i.val)).1
  refine ⟨c, hc, hw.1.symm, ?_⟩
  by_contra hs
  have hu : c ∈ U := R.property ▸ mem_onSpecialLines.mpr ⟨hc, fun h => hs h.2⟩
  exact i.property.2 c hu hw.1.symm

private theorem free_col_rook {W U : Finset (Cell n)} (R : PlacementFiber W U)
    (j : FreeCols W U) :
    ∃ c ∈ R.val.val, c.2 = j.val ∧ OrdinaryRow W c.1 := by
  obtain ⟨c, hc, hw⟩ := (R.val.property.2.2 (j.val, j.val) (j.property.1 j.val)).2
  refine ⟨c, hc, hw.1.symm, ?_⟩
  by_contra hs
  have hu : c ∈ U := R.property ▸ mem_onSpecialLines.mpr ⟨hc, fun h => hs h.1⟩
  exact j.property.2 c hu hw.1.symm

private theorem subset_fiber {W U : Finset (Cell n)} (R : PlacementFiber W U) :
    U ⊆ R.val.val := fun _ hc => (mem_onSpecialLines.mp (R.property.symm ▸ hc)).1

private theorem free_row_of_rook {W U : Finset (Cell n)} (R : PlacementFiber W U)
    {c : Cell n} (hc : c ∈ R.val.val) (hr : OrdinaryRow W c.1)
    (hj : OrdinaryCol W c.2) : ∀ d ∈ U, d.1 ≠ c.1 := by
  intro d hd eq
  have : c = d := ordinary_row_unique R.val.property hc (subset_fiber R hd) hr eq.symm
  subst d
  exact (mem_onSpecialLines.mp (R.property.symm ▸ hd)).2 ⟨hr, hj⟩

private theorem free_col_of_rook {W U : Finset (Cell n)} (R : PlacementFiber W U)
    {c : Cell n} (hc : c ∈ R.val.val) (hr : OrdinaryRow W c.1)
    (hj : OrdinaryCol W c.2) : ∀ d ∈ U, d.2 ≠ c.2 := by
  intro d hd eq
  have : c = d := ordinary_col_unique R.val.property hc (subset_fiber R hd) hj eq.symm
  subst d
  exact (mem_onSpecialLines.mp (R.property.symm ▸ hd)).2 ⟨hr, hj⟩

private noncomputable def colOf {W U : Finset (Cell n)} (R : PlacementFiber W U)
    (i : FreeRows W U) : FreeCols W U :=
  let c := (free_row_rook R i).choose
  let h := (free_row_rook R i).choose_spec
  ⟨c.2, h.2.2, free_col_of_rook R h.1 (h.2.1.symm ▸ i.property.1) h.2.2⟩

private theorem mem_colOf {W U : Finset (Cell n)} (R : PlacementFiber W U)
    (i : FreeRows W U) : (i.val, (colOf R i).val) ∈ R.val.val := by
  have h := (free_row_rook R i).choose_spec
  exact (Prod.ext h.2.1 rfl : (free_row_rook R i).choose = (i.val, (colOf R i).val)) ▸ h.1

private noncomputable def completionOf {W U : Finset (Cell n)} (R : PlacementFiber W U) :
    FreeRows W U ≃ FreeCols W U :=
  Equiv.ofBijective (colOf R) ⟨by
    intro i i' eq
    apply Subtype.ext
    exact congrArg Prod.fst (ordinary_col_unique R.val.property (mem_colOf R i)
      (mem_colOf R i') (colOf R i).property.1 (congrArg Subtype.val eq)), by
    intro j
    obtain ⟨c, hc, hcol, hrow⟩ := free_col_rook R j
    let i : FreeRows W U :=
      ⟨c.1, hrow, free_row_of_rook R hc hrow (hcol.symm ▸ j.property.1)⟩
    refine ⟨i, Subtype.ext ?_⟩
    exact (congrArg Prod.snd
      (ordinary_row_unique R.val.property (mem_colOf R i) hc i.property.1 rfl)).trans hcol⟩

private noncomputable def completionGraph {W U : Finset (Cell n)}
    (e : FreeRows W U ≃ FreeCols W U) : Finset (Cell n) :=
  Finset.univ.image fun i => (i.val, (e i).val)

private theorem mem_completionGraph {W U : Finset (Cell n)}
    {e : FreeRows W U ≃ FreeCols W U} {c : Cell n} :
    c ∈ completionGraph e ↔ ∃ i : FreeRows W U, (i.val, (e i).val) = c := by
  simp [completionGraph]

private theorem completionGraph_ordinary {W U : Finset (Cell n)}
    {e : FreeRows W U ≃ FreeCols W U} {c : Cell n} (hc : c ∈ completionGraph e) :
    OrdinaryRow W c.1 ∧ OrdinaryCol W c.2 := by
  obtain ⟨i, rfl⟩ := mem_completionGraph.mp hc
  exact ⟨i.property.1, (e i).property.1⟩

private theorem completionGraph_disjoint_words {W U : Finset (Cell n)}
    {e : FreeRows W U ≃ FreeCols W U} {c d : Cell n} (hc : c ∈ U)
    (hd : d ∈ completionGraph e) : c.1 ≠ d.1 ∧ c.2 ≠ d.2 := by
  obtain ⟨i, rfl⟩ := mem_completionGraph.mp hd
  exact ⟨i.property.2 c hc, (e i).property.2 c hc⟩

private theorem completionGraph_nonattacking {W U : Finset (Cell n)}
    {e : FreeRows W U ≃ FreeCols W U} {c d : Cell n}
    (hc : c ∈ completionGraph e) (hd : d ∈ completionGraph e) (ne : c ≠ d) :
    ¬ SameAcross W c d ∧ ¬ SameDown W c d := by
  obtain ⟨i, rfl⟩ := mem_completionGraph.mp hc
  obtain ⟨j, rfl⟩ := mem_completionGraph.mp hd
  have ne' : i ≠ j := fun eq => ne (by rw [eq])
  exact ⟨fun h => ne' (Subtype.ext h.1),
    fun h => ne' (e.injective (Subtype.ext h.1))⟩

private theorem complete_union {W U : Finset (Cell n)} (h : IsSpecialPlacement W U)
    (e : FreeRows W U ≃ FreeCols W U) : IsRookPlacement W (U ∪ completionGraph e) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    rcases Finset.mem_union.mp hc with hc | hc
    · exact h.white hc
    · exact (completionGraph_ordinary hc).1 c.2
  · intro c hc d hd ne
    rcases Finset.mem_union.mp hc with hc | hc <;> rcases Finset.mem_union.mp hd with hd | hd
    · exact h.nonattacking c hc d hd ne
    · exact ⟨fun hw => (completionGraph_disjoint_words hc hd).1 hw.1,
        fun hw => (completionGraph_disjoint_words hc hd).2 hw.1⟩
    · exact ⟨fun hw => (completionGraph_disjoint_words hd hc).1 hw.1.symm,
        fun hw => (completionGraph_disjoint_words hd hc).2 hw.1.symm⟩
    · exact completionGraph_nonattacking hc hd ne
  · intro c hc
    constructor
    · by_cases ho : OrdinaryRow W c.1
      · by_cases hex : ∃ d ∈ U, d.1 = c.1
        · obtain ⟨d, hd, eq⟩ := hex
          exact ⟨d, Finset.mem_union_left _ hd, ordinary_across ho eq.symm⟩
        · let i : FreeRows W U := ⟨c.1, ho, fun d hd eq => hex ⟨d, hd, eq⟩⟩
          exact ⟨(i.val, (e i).val), Finset.mem_union_right _ (mem_completionGraph.mpr ⟨i, rfl⟩),
            ordinary_across ho rfl⟩
      · obtain ⟨d, hd, hw⟩ := h.across c hc ho
        exact ⟨d, Finset.mem_union_left _ hd, hw⟩
    · by_cases ho : OrdinaryCol W c.2
      · by_cases hex : ∃ d ∈ U, d.2 = c.2
        · obtain ⟨d, hd, eq⟩ := hex
          exact ⟨d, Finset.mem_union_left _ hd, ordinary_down ho eq.symm⟩
        · let j : FreeCols W U := ⟨c.2, ho, fun d hd eq => hex ⟨d, hd, eq⟩⟩
          exact ⟨((e.symm j).val, j.val), Finset.mem_union_right _
            (mem_completionGraph.mpr ⟨e.symm j, by simp⟩), ordinary_down ho rfl⟩
      · obtain ⟨d, hd, hw⟩ := h.down c hc ho
        exact ⟨d, Finset.mem_union_left _ hd, hw⟩

private noncomputable def complete {W U : Finset (Cell n)} (h : IsSpecialPlacement W U)
    (e : FreeRows W U ≃ FreeCols W U) : PlacementFiber W U :=
  ⟨⟨U ∪ completionGraph e, complete_union h e⟩, by
    ext c
    simp only [mem_onSpecialLines, Finset.mem_union]
    exact ⟨fun ⟨hc, hs⟩ => hc.resolve_right (fun hg => hs (completionGraph_ordinary hg)),
      fun hc => ⟨Or.inl hc, h.special c hc⟩⟩⟩

/-- After fixing all rooks incident to special lines, the remaining choices are
exactly the bijections between unused ordinary rows and unused ordinary columns. -/
noncomputable def completionEquiv {W U : Finset (Cell n)} (h : IsSpecialPlacement W U) :
    PlacementFiber W U ≃ (FreeRows W U ≃ FreeCols W U) where
  toFun := completionOf
  invFun := complete h
  left_inv R := by
    apply Subtype.ext
    apply Subtype.ext
    ext c
    change c ∈ U ∪ completionGraph (completionOf R) ↔ c ∈ R.val.val
    rw [Finset.mem_union, mem_completionGraph]
    constructor
    · rintro (hc | ⟨i, rfl⟩)
      · exact subset_fiber R hc
      · exact mem_colOf R i
    · intro hc
      by_cases ho : OrdinaryRow W c.1 ∧ OrdinaryCol W c.2
      · let i : FreeRows W U := ⟨c.1, ho.1, free_row_of_rook R hc ho.1 ho.2⟩
        exact Or.inr ⟨i, ordinary_row_unique R.val.property (mem_colOf R i) hc ho.1 rfl⟩
      · exact Or.inl (R.property ▸ mem_onSpecialLines.mpr ⟨hc, ho⟩)
  right_inv e := by
    apply Equiv.ext
    intro i
    apply Subtype.ext
    have hc : (i.val, (e i).val) ∈ (complete h e).val.val :=
      Finset.mem_union_right _ (mem_completionGraph.mpr ⟨i, rfl⟩)
    exact congrArg Prod.snd (ordinary_row_unique (complete h e).val.property
      (mem_colOf (complete h e) i) hc i.property.1 rfl)

/-- Possible special-intersection matchings, including those with no completion. -/
structure IsSpecialMatching (W E : Finset (Cell n)) : Prop where
  white : E ⊆ W
  nonattacking : ∀ c ∈ E, ∀ d ∈ E, c ≠ d → ¬ SameAcross W c d ∧ ¬ SameDown W c d
  special : ∀ c ∈ E, ¬ OrdinaryRow W c.1 ∧ ¬ OrdinaryCol W c.2

abbrev SpecialMatchings (W : Finset (Cell n)) :=
  {E : Finset (Cell n) // IsSpecialMatching W E}

noncomputable instance (W : Finset (Cell n)) : Fintype (SpecialMatchings W) :=
  Fintype.ofFinite _

noncomputable def matchingOf {W : Finset (Cell n)} (U : SpecialPlacements W) :
    SpecialMatchings W :=
  ⟨specialIntersections W U.val, ⟨
    fun _ hc => U.property.white (mem_specialIntersections.mp hc).1,
    fun c hc d hd ne =>
      U.property.nonattacking c (mem_specialIntersections.mp hc).1
        d (mem_specialIntersections.mp hd).1 ne,
    fun _ hc => (mem_specialIntersections.mp hc).2⟩⟩

private theorem matchingOf_onSpecialLines {W R : Finset (Cell n)} (h : IsRookPlacement W R) :
    (matchingOf ⟨onSpecialLines W R, IsSpecialPlacement.of_rookPlacement h⟩).val =
      specialIntersections W R := by
  ext c
  change c ∈ specialIntersections W (onSpecialLines W R) ↔ _
  simp only [mem_specialIntersections, mem_onSpecialLines]
  exact ⟨fun ⟨⟨hc, _⟩, hr, hd⟩ => ⟨hc, hr, hd⟩,
    fun ⟨hc, hr, hd⟩ => ⟨⟨hc, fun hOrd => hr hOrd.1⟩, hr, hd⟩⟩

abbrev SpecialChoices {W : Finset (Cell n)} (E : SpecialMatchings W) :=
  {U : SpecialPlacements W // matchingOf U = E}

noncomputable instance {W : Finset (Cell n)} (E : SpecialMatchings W) :
    Fintype (SpecialChoices E) := Fintype.ofFinite _

private noncomputable def placementCompletionEquiv (W : Finset (Cell n)) :
    Placements W ≃
      (Σ U : SpecialPlacements W, FreeRows W U.val ≃ FreeCols W U.val) :=
  (Equiv.sigmaFiberEquiv (fun R : Placements W =>
      (⟨onSpecialLines W R.val, IsSpecialPlacement.of_rookPlacement R.property⟩ :
        SpecialPlacements W))).symm.trans
      (Equiv.sigmaCongrRight fun U =>
        (Equiv.subtypeEquivRight fun _ => Subtype.ext_iff).trans
          (completionEquiv U.property))

/-- Group a complete placement first by its special matching, then by the other rooks
on special lines, and finally by its unused-ordinary-line bijection. -/
noncomputable def placementEquiv (W : Finset (Cell n)) :
    Placements W ≃
      (Σ E : SpecialMatchings W, Σ U : SpecialChoices E,
        FreeRows W U.val.val ≃ FreeCols W U.val.val) :=
  calc
    _ ≃ (Σ U : SpecialPlacements W, FreeRows W U.val ≃ FreeCols W U.val) :=
      placementCompletionEquiv W
    _ ≃ (Σ EU : Σ E : SpecialMatchings W, SpecialChoices E,
        FreeRows W EU.2.val.val ≃ FreeCols W EU.2.val.val) :=
      (Equiv.sigmaCongrLeft
        (Equiv.sigmaFiberEquiv (fun U : SpecialPlacements W => matchingOf U))).symm
    _ ≃ _ := Equiv.sigmaAssoc (α := SpecialMatchings W) (β := SpecialChoices)
      (fun _ U => FreeRows W U.val.val ≃ FreeCols W U.val.val)

/-- A rectangular residual ordinary block with unequal side counts has no completion. -/
noncomputable def completionCount (W U : Finset (Cell n)) : ℕ :=
  if Fintype.card (FreeRows W U) = Fintype.card (FreeCols W U) then
    (Fintype.card (FreeRows W U))! else 0

private theorem card_completion (W U : Finset (Cell n)) :
    Fintype.card (FreeRows W U ≃ FreeCols W U) = completionCount W U := by
  unfold completionCount
  split_ifs with h
  · exact Fintype.card_equiv (Fintype.equivOfCardEq h)
  · exact Fintype.card_eq_zero_iff.mpr ⟨fun e => h (Fintype.card_congr e)⟩

/-- Exact finite count over special-intersection matchings and their choices on ordinary
lines, weighted by the factorial of the number of rows and columns still free. -/
private theorem rookCount_eq_sum_completionCount (W : Finset (Cell n)) :
    rookCount W = ∑ E : SpecialMatchings W, ∑ U : SpecialChoices E,
      completionCount W U.val.val := by
  classical
  rw [rookCount_eq_card_placements, Fintype.card_congr (placementEquiv W),
    Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro E _
  rw [Fintype.card_sigma]
  exact Finset.sum_congr rfl fun U _ => card_completion W U.val.val

/-- The all-white case has exactly one rook in each row and column. -/
private theorem rookCount_univ (n : ℕ) :
    rookCount (Finset.univ : Finset (Cell n)) = n ! := by
  classical
  let W : Finset (Cell n) := Finset.univ
  have hr (i : Fin n) : OrdinaryRow W i := fun _ => Finset.mem_univ _
  have hc (j : Fin n) : OrdinaryCol W j := fun _ => Finset.mem_univ _
  have empty : IsSpecialPlacement W ∅ := by
    constructor <;> simp [hr, hc]
  let e : Placements W ≃ PlacementFiber W ∅ :=
    { toFun := fun R => ⟨R, by ext c; simp [hr, hc]⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eRows : FreeRows W ∅ ≃ Fin n :=
    { toFun := Subtype.val
      invFun := fun i => ⟨i, hr i, by simp⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eCols : FreeCols W ∅ ≃ Fin n :=
    { toFun := Subtype.val
      invFun := fun j => ⟨j, hc j, by simp⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  change rookCount W = _
  rw [rookCount_eq_card_placements, Fintype.card_congr (e.trans (completionEquiv empty)),
    card_completion, completionCount, Fintype.card_congr eRows, Fintype.card_congr eCols,
    Fintype.card_fin]
  simp

end D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24
