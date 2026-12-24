/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Coloring/YoshidaThirteen
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen.star_census_exact; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen.star_census_checked
   digest: The two ten-vertex census graphs have ordinary and target Ramsey thresholds thirteen. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.Chain
import D5.S3.Combinatorics.Graph.Coloring.YoshidaRamseyBounds
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTargetCensus

/-! The two ten-vertex census graphs have ordinary and target Ramsey thresholds thirteen. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen

open SimpleGraph Set YoshidaTargetRamsey

private theorem star_count : starTarget.edgeSet.ncard = 6 := by
  rw [← Set.fintypeCard_eq_ncard, card_edgeSet]
  decide

private theorem paths_count : pathsTarget.edgeSet.ncard = 6 := by
  rw [← Set.fintypeCard_eq_ncard, card_edgeSet]
  decide

private theorem degree_of_checked {G : SimpleGraph (Fin 10)} [DecidableRel G.Adj]
    (h : ∀ v, (G.neighborFinset v).card ≤ 3) (v : Fin 10) :
    (G.neighborSet v).ncard ≤ 3 := by
  have hv := h v
  rwa [← Set.ncard_coe_finset, coe_neighborFinset] at hv

private def residualIntoTarget {G : SimpleGraph (Fin 10)}
    (h : ∀ a b : Fin 9, residualTarget.Adj a b →
      G.Adj (Fin.castLE (by decide : 9 ≤ 10) a) (Fin.castLE (by decide : 9 ≤ 10) b)) :
    Copy residualTarget G :=
  ⟨⟨Fin.castLEEmb (by decide), h _ _⟩, (Fin.castLEEmb (by decide)).injective⟩

private def residualIntoStar : Copy residualTarget starTarget :=
  residualIntoTarget (by decide)

private def residualIntoPaths : Copy residualTarget pathsTarget :=
  residualIntoTarget (by decide)

private def lowerColoring (n : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun x y => x.val < 9 ∧ y.val < 9)

private instance (n : ℕ) : DecidableRel (lowerColoring n).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ (_ ∨ _)))

private theorem lowerColoring_adj {n : ℕ} (x y : Fin n) :
    (lowerColoring n).Adj x y ↔ x ≠ y ∧ x.val < 9 ∧ y.val < 9 := by
  rw [lowerColoring, SimpleGraph.fromRel_adj]
  tauto

private theorem split_avoids {G : SimpleGraph (Fin 10)} (hV : ∀ v, ∃ w, G.Adj v w)
    (hM : Copy (matchingGraph 4) G) {n : ℕ} (hn : n ≤ 12) :
    ¬ ∃ b, G ⊑ colorGraph (lowerColoring n) b := by
  classical
  rintro ⟨b, ⟨f⟩⟩
  cases b with
  | true =>
    have small (v : Fin 10) : (f v).val < 9 := by
      obtain ⟨w, hw⟩ := hV v
      exact ((lowerColoring_adj _ _).mp (f.toHom.map_adj hw)).2.1
    let g (v : Fin 10) : Fin 9 := ⟨(f v).val, small v⟩
    have hg : Function.Injective g :=
      fun _ _ e => f.injective (Fin.ext (congrArg (Fin.val : Fin 9 → ℕ) e))
    have h := Fintype.card_le_of_injective g hg
    simp at h
  | false =>
    let c := f.comp hM
    have large (i : Fin 4) : 9 ≤ (c (i, false)).val ∨ 9 ≤ (c (i, true)).val := by
      have he : (colorGraph (lowerColoring n) false).Adj (c (i, false)) (c (i, true)) :=
        c.toHom.map_adj ⟨rfl, Bool.false_ne_true⟩
      change (lowerColoring n)ᶜ.Adj _ _ at he
      rw [compl_adj, lowerColoring_adj] at he
      by_contra hn
      push Not at hn
      exact he.2 ⟨he.1, hn.1, hn.2⟩
    let side (i : Fin 4) := if 9 ≤ (c (i, false)).val then false else true
    have hs (i : Fin 4) : 9 ≤ (c (i, side i)).val := by
      dsimp [side]
      split
      · assumption
      · exact (large i).resolve_left (by assumption)
    let g (i : Fin 4) : Fin 3 :=
      ⟨(c (i, side i)).val - 9, by have := (c (i, side i)).isLt; have := hs i; omega⟩
    have hg : Function.Injective g := by
      intro i j he
      have hval := congrArg Fin.val he
      change (c (i, side i)).val - 9 = (c (j, side j)).val - 9 at hval
      have hi := hs i
      have hj := hs j
      have heq : c (i, side i) = c (j, side j) := Fin.ext (by omega)
      exact congrArg Prod.fst (c.injective heq)
    have h := Fintype.card_le_of_injective g hg
    simp at h

open YoshidaTargetCensus (graph6Graph graph6Order)

@[instance_reducible] private def graph6Decidable (label : String) : DecidableRel (graph6Graph label).Adj := by
  intro a b
  unfold graph6Graph
  exact inferInstanceAs (Decidable (_ = true))

/-- Check that a proposed bijection to a graph6 graph preserves and reflects adjacency. -/
def graph6Relabels {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (label : String) (p : Fin n → Fin (graph6Order label)) : Bool :=
  letI := graph6Decidable label
  decide (Function.Bijective p ∧ ∀ a b, G.Adj a b ↔ (graph6Graph label).Adj (p a) (p b))

/-- A successful permutation check gives an isomorphism to the decoded graph. -/
noncomputable def graph6IsoOfRelabels {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {label : String} {p : Fin n → Fin (graph6Order label)}
    (h : graph6Relabels G label p = true) : G ≃g graph6Graph label := by
  letI := graph6Decidable label
  unfold graph6Relabels at h
  obtain ⟨hp, hadj⟩ := of_decide_eq_true h
  exact ⟨Equiv.ofBijective p hp, fun {a b} => (hadj a b).symm⟩

/-- The explicit permutation from the star template to its census labeling passes the check. -/
theorem star_census_checked :
    graph6Relabels starTarget "I?C?G?@w?" (![9, 0, 3, 4, 5, 6, 7, 8, 1, 2] : Fin 10 → Fin 10) = true := by
  decide +kernel

private theorem paths_census_checked :
    graph6Relabels pathsTarget "I`????H@_" (![8, 4, 9, 5, 0, 1, 2, 3, 7, 6] : Fin 10 → Fin 10) = true := by
  decide +kernel

private noncomputable def starCensusIso : starTarget ≃g graph6Graph "I?C?G?@w?" :=
  graph6IsoOfRelabels star_census_checked

private noncomputable def pathsCensusIso : pathsTarget ≃g graph6Graph "I`????H@_" :=
  graph6IsoOfRelabels paths_census_checked

private def lowerDecoded : SimpleGraph (Fin 12) := graph6Graph "K~~~~~~?????"
private instance : DecidableRel lowerDecoded.Adj := graph6Decidable "K~~~~~~?????"

/-- The shared red avoider is a clique on vertices zero through eight. -/
private theorem lower_graph6 : graph6Graph "K~~~~~~?????" = lowerColoring 12 := by
  change lowerDecoded = lowerColoring 12
  apply SimpleGraph.ext
  funext a b
  exact propext ((show ∀ a b : Fin 12,
    (lowerDecoded).Adj a b ↔
      (lowerColoring 12).Adj a b by decide +kernel) a b)

/-- The order-twelve experiment coloring avoids the star census graph. -/
theorem star_census_lower :
    ¬ ∃ b, graph6Graph "I?C?G?@w?" ⊑ colorGraph (graph6Graph "K~~~~~~?????") b := by
  rw [lower_graph6]
  rintro ⟨b, ⟨f⟩⟩
  exact split_avoids (by decide) (residualIntoStar.comp matchingIntoResidual) (n := 12)
    (by decide) ⟨b, ⟨f.comp starCensusIso.toCopy⟩⟩

/-- The order-twelve experiment coloring avoids the two-path census graph. -/
theorem paths_census_lower :
    ¬ ∃ b, graph6Graph "I`????H@_" ⊑ colorGraph (graph6Graph "K~~~~~~?????") b := by
  rw [lower_graph6]
  rintro ⟨b, ⟨f⟩⟩
  exact split_avoids (by decide) (residualIntoPaths.comp matchingIntoResidual) (n := 12)
    (by decide) ⟨b, ⟨f.comp pathsCensusIso.toCopy⟩⟩

private theorem ordinary_lower_of_avoider {U : Type*} {G : SimpleGraph U}
    {R : SimpleGraph (Fin 12)} (hR : ¬ ∃ b, G ⊑ colorGraph R b)
    {n : ℕ} (hn : n < 13) : ¬ OrdinaryForces G n := by
  let e : Fin n ↪ Fin 12 := Fin.castLEEmb (by omega)
  intro h
  obtain ⟨b, ⟨f⟩⟩ := h (R.comap e)
  have he : (colorGraph (R.comap e) b) ⊑ colorGraph R b := by
    refine ⟨⟨⟨e, ?_⟩, e.injective⟩⟩
    intro a c hadj
    cases b with
    | false => exact ⟨fun heq => hadj.1 (e.injective heq), hadj.2⟩
    | true => exact hadj
  obtain ⟨g⟩ := he
  exact hR ⟨b, ⟨g.comp f⟩⟩

/-- Exact ordinary and target Ramsey thresholds for the star census graph. -/
theorem star_census_exact :
    IsLeast {n | 0 < n ∧ OrdinaryForces (graph6Graph "I?C?G?@w?") n} 13 ∧
    IsLeast {n | 0 < n ∧ TargetForces (graph6Graph "I?C?G?@w?") n} 13 :=
  YoshidaRamseyBounds.exact_of_bounds (by decide)
    ((forces_congr starCensusIso 13).2.mp
      (chain_from_ordinary star_count (degree_of_checked (by decide)) residualIntoStar star_ordinary))
    (fun _ hn => ordinary_lower_of_avoider star_census_lower hn)

/-- Exact ordinary and target Ramsey thresholds for the two-path census graph. -/
theorem paths_census_exact :
    IsLeast {n | 0 < n ∧ OrdinaryForces (graph6Graph "I`????H@_") n} 13 ∧
    IsLeast {n | 0 < n ∧ TargetForces (graph6Graph "I`????H@_") n} 13 :=
  YoshidaRamseyBounds.exact_of_bounds (by decide)
    ((forces_congr pathsCensusIso 13).2.mp
      (chain_from_ordinary paths_count (degree_of_checked (by decide)) residualIntoPaths paths_ordinary))
    (fun _ hn => ordinary_lower_of_avoider paths_census_lower hn)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen
