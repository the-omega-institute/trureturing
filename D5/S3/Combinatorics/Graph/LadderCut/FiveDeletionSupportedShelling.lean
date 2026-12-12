/- GID: D5/S3/Combinatorics/Graph/LadderCut/FiveDeletionSupportedShelling
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/LadderCut/FiveDeletionSupportedShelling
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Good vertex splits shell supported four-sets in a five-deletion ladder block. -/

import D5.S3.Combinatorics.Graph.LadderCut.LadderCut3Shelling
import D5.S3.Combinatorics.Graph.LadderCut.FourDeletionTreeTriangles

/-! In a maximum-label block of the five-deletion ladder complex, shell the
supported four-sets by splitting on vertices and listing the avoiding branch
first. Both branches retain their full facets. See
<https://github.com/the-omega-institute/trureturing/issues/43678#issuecomment-7652016639>.
-/

set_option autoImplicit false

namespace BipartiteLadder

/-- A finite tree of good splits. A leaf has at most one facet. At a split,
every containing facet has an avoiding cofacet across the ridge at the splitter. -/
inductive GoodVertexSplits {V : Type*} [DecidableEq V] : Finset (Finset V) → Prop
  | terminal {F} (small : F.card ≤ 1) : GoodVertexSplits F
  | split {F} (v : V)
      (ridge : ∀ A ∈ F, v ∈ A → ∃ B ∈ F, v ∉ B ∧ A.erase v ⊆ B)
      (avoiding : GoodVertexSplits (F.filter fun A => v ∉ A))
      (containing : GoodVertexSplits (F.filter fun A => v ∈ A)) :
      GoodVertexSplits F

private def filterEquiv {V : Type*} (F : Finset (Finset V)) (p : Finset V → Prop)
    [DecidablePred p] : (F.filter p : Type _) ≃ {A : F // p A.val} :=
  (Equiv.subtypeEquivRight fun _ => Finset.mem_filter).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ F) p).symm

/-- Concatenating the two child orders preserves their exchanges, and the
specified avoiding cofacet witnesses every exchange across the split. -/
private theorem GoodVertexSplits.exists_order {V : Type*} [DecidableEq V]
    {F : Finset (Finset V)} (h : GoodVertexSplits F) :
    ∃ (k : ℕ) (e : Fin k ≃ F), ∀ ⦃i j : Fin k⦄, i < j →
      ∃ l < j, ∃ w ∈ (e j).val \ (e i).val, (e j).val \ (e l).val = {w} := by
  induction h with
  | @terminal F small =>
      refine ⟨F.card, F.equivFin.symm, ?_⟩
      intro i j hij
      have := j.isLt
      omega
  | @split F v ridge _ _ avoidOrder containOrder =>
      obtain ⟨a, ea, ha⟩ := avoidOrder
      obtain ⟨b, eb, hb⟩ := containOrder
      let e : Fin a ⊕ Fin b ≃ F :=
        (Equiv.sumCongr
          (ea.trans (filterEquiv F (fun A => v ∉ A)))
          (eb.trans ((filterEquiv F (fun A => v ∈ A)).trans
            (Equiv.subtypeEquivRight fun _ => not_not.symm)))).trans
          (Equiv.sumCompl fun A : F => v ∉ A.val)
      refine ⟨a + b, finSumFinEquiv.symm.trans e, ?_⟩
      intro i j hij
      obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
      obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
      rcases i with i | i <;> rcases j with j | j
      · have hlt : i < j := hij
        obtain ⟨l, hlj, w, hw, hdiff⟩ := ha hlt
        refine ⟨finSumFinEquiv (Sum.inl l), hlj, w, hw, ?_⟩
        rw [Equiv.symm_apply_apply]
        exact hdiff
      · have hv : v ∈ (eb j).val := (Finset.mem_filter.mp (eb j).property).2
        have he : v ∉ (ea i).val := (Finset.mem_filter.mp (ea i).property).2
        obtain ⟨B, hB, hBv, hsub⟩ := ridge _ (Finset.mem_filter.mp (eb j).property).1 hv
        let l : Fin a := ea.symm ⟨B, Finset.mem_filter.mpr ⟨hB, hBv⟩⟩
        have hl : (ea l).val = B := congrArg Subtype.val (ea.apply_symm_apply _)
        have hlj : finSumFinEquiv (Sum.inl l) < (finSumFinEquiv (Sum.inr j) : Fin (a + b)) := by
          change l.val < a + j.val
          have := l.isLt
          omega
        refine ⟨finSumFinEquiv (Sum.inl l), hlj, v, Finset.mem_sdiff.mpr ⟨hv, he⟩, ?_⟩
        simp only [Equiv.symm_apply_apply]
        change (eb j).val \ (ea l).val = {v}
        rw [hl]
        ext w
        simp only [Finset.mem_sdiff, Finset.mem_singleton]
        exact ⟨fun hw => by
          by_contra hne
          exact hw.2 (hsub (Finset.mem_erase.mpr ⟨hne, hw.1⟩)), by
          rintro rfl
          exact ⟨hv, hBv⟩⟩
      · change a + i.val < j.val at hij
        have := j.isLt
        omega
      · have hlt : i < j := (Fin.natAdd_lt_natAdd_iff a).mp hij
        obtain ⟨l, hlj, w, hw, hdiff⟩ := hb hlt
        refine ⟨finSumFinEquiv (Sum.inr l), (Fin.natAdd_lt_natAdd_iff a).mpr hlj, w, hw, ?_⟩
        rw [Equiv.symm_apply_apply]
        exact hdiff

variable {n : ℕ} [NeZero n]

/-- The supported four-sets in the block with maximum vertex `m`, using the
physical labels `2 * column + row` and the literal survivor graph. -/
noncomputable def supportedFourSets (twisted : Bool) (hn : 2 ≤ n) (m : Vertex n) :
    Finset (Finset (Vertex n)) := by
  classical
  let earlier := Finset.univ.filter fun y : Vertex n =>
    fourDeletionVertexRank y < fourDeletionVertexRank m
  exact (earlier.powersetCard 4).filter fun A =>
    ¬ (rowSurvivorGraph twisted hn (insert m A)).Connected ∧
      ∃ y ∈ earlier, y ∉ A ∧ ¬ (rowSurvivorGraph twisted hn (insert y A)).Connected

/-- The complex of nonempty subfaces of the supported four-sets. -/
def supportedFourSetComplex (twisted : Bool) (hn : 2 ≤ n) (m : Vertex n) :
    PreAbstractSimplicialComplex (Vertex n) where
  faces := {S | S.Nonempty ∧ ∃ A ∈ supportedFourSets twisted hn m, S ⊆ A}
  isRelLowerSet_faces := by
    rintro S ⟨hS, A, hA, hSA⟩
    exact ⟨hS, fun _ hTS hT => ⟨hT, A, hA, hTS.trans hSA⟩⟩

private theorem supportedFourSets_card {twisted : Bool} {hn : 2 ≤ n} {m : Vertex n}
    {A : Finset (Vertex n)} (hA : A ∈ supportedFourSets twisted hn m) : A.card = 4 := by
  classical
  unfold supportedFourSets at hA
  exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).2

/-- The maximal faces are exactly the supported four-sets. -/
theorem supportedFourSetComplex_maximal_iff {twisted : Bool} {hn : 2 ≤ n} {m : Vertex n}
    {A : Finset (Vertex n)} :
    Maximal (· ∈ (supportedFourSetComplex twisted hn m).faces) A ↔
      A ∈ supportedFourSets twisted hn m := by
  have face (B : Finset (Vertex n)) (hB : B ∈ supportedFourSets twisted hn m) :
      B ∈ (supportedFourSetComplex twisted hn m).faces :=
    ⟨Finset.card_pos.mp (supportedFourSets_card hB ▸ (by decide : 0 < 4)),
      B, hB, Finset.Subset.rfl⟩
  constructor
  · rintro ⟨⟨_, B, hB, hAB⟩, hmax⟩
    exact (Finset.Subset.antisymm hAB (hmax (face B hB) hAB)).symm ▸ hB
  · intro hA
    refine ⟨face A hA, ?_⟩
    rintro S ⟨_, B, hB, hSB⟩ hAS
    have hAB := hAS.trans hSB
    have hcard : B.card ≤ A.card := by
      rw [supportedFourSets_card hA, supportedFourSets_card hB]
    exact (Finset.eq_of_subset_of_card_le hAB hcard) ▸ hSB

/-- A nonempty supported family with a tree of good vertex splits admits a
rank-four shelling in the original pairwise exchange sense. -/
theorem supportedFourSetComplex_shellable (twisted : Bool) (hn : 2 ≤ n) (m : Vertex n)
    (hne : (supportedFourSets twisted hn m).Nonempty)
    (h : GoodVertexSplits (supportedFourSets twisted hn m)) :
    (supportedFourSetComplex twisted hn m).IsPureShellableOfRank 4 := by
  obtain ⟨k, order, exchange⟩ := h.exists_order
  let facets := order.trans (Equiv.subtypeEquivRight fun _ =>
    supportedFourSetComplex_maximal_iff.symm)
  obtain ⟨A, hA⟩ := hne
  exact ⟨k, facets, Nat.zero_lt_of_lt (order.symm ⟨A, hA⟩).isLt,
    fun i => supportedFourSets_card (order i).property, exchange⟩

end BipartiteLadder
