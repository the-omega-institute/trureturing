/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/Chain
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/Chain
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Reserve the terminal graph and the common link, then place the four matching links. -/

import Mathlib.Data.Fin.VecNotation
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.LinkCopies

/-! Reserve the terminal graph and the common link, then place the four matching links. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen

open SimpleGraph Set YoshidaTargetRamsey

private theorem residual_count : residualTarget.edgeSet.ncard = 5 := by
  rw [← Set.fintypeCard_eq_ncard, card_edgeSet]
  decide

private def matchingPrefix {k m : ℕ} (h : k ≤ m) : Copy (matchingGraph k) (matchingGraph m) :=
  copyOfPairs ((Fin.castLEEmb h).prodMap (Function.Embedding.refl Bool))
    (fun _ => ⟨rfl, Bool.false_ne_true⟩)

private theorem image_adj {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : Copy G H) (x y : W) :
    f.toSubgraph.spanningCoe.Adj x y ↔
      ∃ a b, G.Adj a b ∧ f a = x ∧ f b = y := by
  rfl

private theorem image_degree {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (f : Copy G H)
    (h : ∀ x, (G.neighborSet x).ncard ≤ 3) (v : W) :
    (f.toSubgraph.spanningCoe.neighborSet v).ncard ≤ 3 := by
  classical
  by_cases hv : v ∈ Set.range f
  · obtain ⟨x, rfl⟩ := hv
    have he : f.toSubgraph.spanningCoe.neighborSet (f x) = f '' G.neighborSet x := by
      ext y
      change f.toSubgraph.spanningCoe.Adj (f x) y ↔ y ∈ f '' G.neighborSet x
      rw [image_adj]
      constructor
      · rintro ⟨a, b, hab, ha, rfl⟩
        exact ⟨b, f.injective ha ▸ hab, rfl⟩
      · rintro ⟨b, hb, rfl⟩
        exact ⟨x, b, hb, rfl, rfl⟩
    rw [he, Set.ncard_image_of_injective (f := (f : V → W)) _ (fun _ _ ha => f.injective ha)]
    exact h _
  · have he : f.toSubgraph.spanningCoe.neighborSet v = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨a, _, _, ha, _⟩ := (image_adj f v y).mp hy
      exact hv ⟨a, ha⟩
    simp [he]

private structure Placed (R : SimpleGraph (Fin 13)) (G : SimpleGraph V) where
  copy : Copy G (⊤ : SimpleGraph (Fin 13))
  mono : ∃ b, copy.toSubgraph.spanningCoe ≤ colorGraph R b

private abbrev Placed.reserved {R : SimpleGraph (Fin 13)} {G : SimpleGraph V}
    (p : Placed R G) := p.copy.toSubgraph.spanningCoe

private theorem Placed.count {R : SimpleGraph (Fin 13)} {G : SimpleGraph V}
    (p : Placed R G) : p.reserved.edgeSet.ncard = G.edgeSet.ncard := by
  rw [Subgraph.edgeSet_spanningCoe, copy_edgeCount]

private theorem place_available {R D : SimpleGraph (Fin 13)} {G : SimpleGraph V}
    (h : ∃ b, G ⊑ availableColor R D b) :
    ∃ p : Placed R G, Disjoint p.reserved.edgeSet D.edgeSet := by
  obtain ⟨b, ⟨f⟩⟩ := h
  let g := (Copy.ofLE (availableColor R D b) (⊤ : SimpleGraph (Fin 13)) le_top).comp f
  have hg : g.toSubgraph.spanningCoe ≤ availableColor R D b := by
    intro x y hxy
    obtain ⟨a, c, hac, rfl, rfl⟩ := (image_adj g x y).mp hxy
    exact f.toHom.map_adj hac
  refine ⟨⟨g, b, fun _ _ hxy => (hg hxy).1⟩, Set.disjoint_left.mpr ?_⟩
  intro z hz hd
  obtain ⟨x, y⟩ := z
  exact (hg hz).2 hd

private theorem reserve_matching (R D : SimpleGraph (Fin 13)) {k : ℕ}
    (hk₁ : 1 ≤ k) (hk₄ : k ≤ 4)
    (hD : 2 * ((k - 1) * 13 - k.choose 2) + D.edgeSet.ncard < 78) :
    ∃ p : Placed R (matchingGraph k), Disjoint p.reserved.edgeSet D.edgeSet :=
  place_available (matching_after_deletions_thirteen R D hk₁ hk₄ hD)

private theorem edgeCount_sup_le {V : Type*} (A B : SimpleGraph V) :
    (A ⊔ B).edgeSet.ncard ≤ A.edgeSet.ncard + B.edgeSet.ncard := by
  rw [edgeSet_sup]
  exact Set.ncard_union_le _ _

private theorem nested_subgraphs {R : SimpleGraph (Fin 13)} {U W : Type*}
    {A : SimpleGraph U} {B : SimpleGraph W}
    (p : Placed R A) (q : Placed R B) (f : Copy A B) :
    p.copy.toSubgraph.coe ⊑ q.copy.toSubgraph.coe :=
  ⟨q.copy.isoToSubgraph.toCopy.comp (f.comp p.copy.isoToSubgraph.symm.toCopy)⟩

/-- A monochromatic terminal copy with the stated degree bound extends to a six-link
edge-disjoint chain if the terminal graph contains the common five-edge link. -/
theorem chain_from_ordinary {G : SimpleGraph (Fin 10)} (hcount : G.edgeSet.ncard = 6)
    (hmax : ∀ v, (G.neighborSet v).ncard ≤ 3) (hchain : Copy residualTarget G)
    (ordinary : OrdinaryForces G 13) : TargetForces G 13 := by
  intro R
  have ht : ∃ b, G ⊑ availableColor R ⊥ b := by
    obtain ⟨b, ⟨f⟩⟩ := ordinary R
    exact ⟨b, ⟨(Copy.ofLE (colorGraph R b) (availableColor R ⊥ b)
      (fun _ _ he => ⟨he, id⟩)).comp f⟩⟩
  obtain ⟨p6, _⟩ := place_available ht
  have h6 : p6.reserved.edgeSet.ncard = 6 := p6.count.trans hcount
  obtain ⟨p5, d56⟩ := place_available (residual_after_degree_three R p6.reserved
    (by omega) (image_degree p6.copy hmax))
  have h5 : p5.reserved.edgeSet.ncard = 5 := p5.count.trans residual_count
  let D5 := p6.reserved ⊔ p5.reserved
  have hd5 : D5.edgeSet.ncard ≤ 11 :=
    (edgeCount_sup_le _ _).trans (by rw [h6, h5])
  obtain ⟨p4, d4⟩ := place_available (fourMatching_after_eleven R D5 hd5)
  have h4 : p4.reserved.edgeSet.ncard = 4 := p4.count.trans (matching_edgeCount 4)
  let D4 := D5 ⊔ p4.reserved
  have hd4 : D4.edgeSet.ncard ≤ 15 :=
    (edgeCount_sup_le _ _).trans (by omega)
  obtain ⟨p3, d3⟩ := reserve_matching R D4 (k := 3) (by decide) (by decide) (by
    change 46 + D4.edgeSet.ncard < 78
    omega)
  have h3 : p3.reserved.edgeSet.ncard = 3 := p3.count.trans (matching_edgeCount 3)
  let D3 := D4 ⊔ p3.reserved
  have hd3 : D3.edgeSet.ncard ≤ 18 :=
    (edgeCount_sup_le _ _).trans (by omega)
  obtain ⟨p2, d2⟩ := reserve_matching R D3 (k := 2) (by decide) (by decide) (by
    change 24 + D3.edgeSet.ncard < 78
    omega)
  have h2 : p2.reserved.edgeSet.ncard = 2 := p2.count.trans (matching_edgeCount 2)
  let D2 := D3 ⊔ p2.reserved
  have hd2 : D2.edgeSet.ncard ≤ 20 :=
    (edgeCount_sup_le _ _).trans (by omega)
  obtain ⟨p1, d1⟩ := reserve_matching R D2 (k := 1) (by decide) (by decide) (by
    change 0 + D2.edgeSet.ncard < 78
    omega)
  have h1 : p1.reserved.edgeSet.ncard = 1 := p1.count.trans (matching_edgeCount 1)
  let links : Fin 6 → (⊤ : SimpleGraph (Fin 13)).Subgraph :=
    ![p1.copy.toSubgraph, p2.copy.toSubgraph, p3.copy.toSubgraph,
      p4.copy.toSubgraph, p5.copy.toSubgraph, p6.copy.toSubgraph]
  refine ⟨5, links, hcount.symm, ?_, ?_, ?_, ?_, ⟨p6.copy.isoToSubgraph.symm⟩⟩
  · intro i
    fin_cases i
    all_goals
      first
      | exact h1
      | exact h2
      | exact h3
      | exact h4
      | exact h5
      | exact h6
  · intro i
    fin_cases i
    all_goals
      first
      | exact p1.mono
      | exact p2.mono
      | exact p3.mono
      | exact p4.mono
      | exact p5.mono
      | exact p6.mono
  · have d (i j : Fin 6) (h : i < j) : Disjoint (links i).edgeSet (links j).edgeSet := by
      simp only [D2, D3, D4, D5, edgeSet_sup, Set.disjoint_union_right] at d1 d2 d3 d4
      obtain ⟨⟨⟨⟨d16, d15⟩,d14⟩,d13⟩,d12⟩ := d1
      obtain ⟨⟨⟨d26, d25⟩,d24⟩,d23⟩ := d2
      obtain ⟨⟨d36, d35⟩,d34⟩ := d3
      obtain ⟨d46, d45⟩ := d4
      fin_cases i <;> fin_cases j
      all_goals
        first
        | exact False.elim ((by decide : ¬ (_ < _)) h)
        | assumption
    intro i j h
    rcases lt_or_gt_of_ne h with hlt | hgt
    · exact d i j hlt
    · exact (d j i hgt).symm
  · intro i j h
    fin_cases i <;> fin_cases j
    all_goals
      first
      | exact False.elim ((by decide : ¬ (_ = _)) h)
      | exact nested_subgraphs p1 p2 (matchingPrefix (by decide))
      | exact nested_subgraphs p2 p3 (matchingPrefix (by decide))
      | exact nested_subgraphs p3 p4 (matchingPrefix (by decide))
      | exact nested_subgraphs p4 p5 matchingIntoResidual
      | exact nested_subgraphs p5 p6 hchain

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen
