/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTargetCensus/Classification
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Coloring/YoshidaTargetCensus/Classification
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The ordinary and target Ramsey orders agree for the isolate-free six-edge census. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEight
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target45
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target46
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target47
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target48
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target49
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target50
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target51
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target52
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target53
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.SevenVertices.Target35
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.SixVertices.Target08
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.SixVertices.Target09
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.SixVertices.Target10
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.SixVertices.Target11
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.SixVertices.Target12
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.SixVertices.Target13
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.SixVertices.Target14
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.SixVertices.Target15
import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine
import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target17
import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target18
import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target19
import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target20
import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target21
import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target22
import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target23
import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target24
import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target25
import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target26
import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target27
import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target28
import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target29
import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target30
import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target36
import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target37
import D5.S3.Combinatorics.Graph.Coloring.YoshidaSeven
import D5.S3.Combinatorics.Graph.Coloring.YoshidaSixCycle
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTargetRamsey
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.EightVertices.Target38
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.EightVertices.Target39
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.EightVertices.Target40
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.EightVertices.Target41
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.EightVertices.Target42
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.EightVertices.Target43
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SevenVertices.Target31
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SevenVertices.Target32
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SevenVertices.Target33
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SevenVertices.Target34
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target06
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56
import Mathlib.Data.List.Forall2

/-! The exact ordinary and target Ramsey orders of the 62 six-edge census classes. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTargetCensus

open SimpleGraph YoshidaTargetRamsey

-- Orders are listed in census order, grouped by the number of target vertices.
private def orders : List Nat := [
  7, 8, 8, 8, 8, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11,
  9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 11,
  9, 9, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11,
  11, 11, 11, 12, 12, 12, 13,
  13, 13, 14,
  15,
  17
]

/-- The census labels paired with their common least positive forcing orders. -/
def thresholdTable : List (String × Nat) := targetLabels.zip orders

private def Exact {V : Type*} (G : SimpleGraph V) (n : Nat) : Prop :=
  IsLeast {m | 0 < m ∧ OrdinaryForces G m} n ∧
  IsLeast {m | 0 < m ∧ TargetForces G m} n

private theorem exact_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {n : Nat} (e : G ≃g H) (h : Exact G n) : Exact H n := by
  have ordinary : {m | 0 < m ∧ OrdinaryForces G m} = {m | 0 < m ∧ OrdinaryForces H m} :=
    Set.ext fun m => and_congr_right fun _ => (forces_congr e m).1
  have target : {m | 0 < m ∧ TargetForces G m} = {m | 0 < m ∧ TargetForces H m} :=
    Set.ext fun m => and_congr_right fun _ => (forces_congr e m).2
  exact ⟨ordinary ▸ h.1, target ▸ h.2⟩

/- Relabel the two path unions and the matching on their native vertex types. -/
set_option maxRecDepth 4096 in
private noncomputable def pathFourIso : pathFourThreeEdges ≃g graph6Graph "I`?G??A?W" := by
  let p : Fin 4 ⊕ (Fin 3 × Bool) → Fin 10 :=
    Sum.elim ![6, 8, 9, 7] fun (i, b) => Fin.ofNat _ (2 * i.val + b.toNat)
  have injective : Function.Injective p := by
    change ∀ a b, p a = p b → a = b
    dsimp only [p]
    decide
  have bijective := (Fintype.bijective_iff_injective_and_card p).mpr ⟨injective, by decide⟩
  refine ⟨Equiv.ofBijective p bijective, ?_⟩
  have adjacency : ∀ a b, (graph6Graph "I`?G??A?W").Adj (p a) (p b) ↔
      (pathGraph 4 ⊕g matchingGraph 3).Adj a b := by
    intro a b
    cases a <;> cases b
    · change (_ = true) ↔ (pathGraph 4).Adj _ _
      dsimp only [p]
      decide +revert
    · change (_ = true) ↔ false = true
      dsimp only [p]
      decide +revert
    · change (_ = true) ↔ false = true
      dsimp only [p]
      decide +revert
    · rename_i a b
      change (_ = true) ↔ a.1 = b.1 ∧ a.2 ≠ b.2
      dsimp only [p]
      decide +revert
  exact fun {a b} => adjacency a b

set_option maxRecDepth 4096 in
private noncomputable def pathThreeIso : pathThreeFourEdges ≃g graph6Graph "J@?G?C??M??" := by
  let p : Fin 3 ⊕ (Fin 4 × Bool) → Fin 11 :=
    Sum.elim ![0, 10, 1] fun (i, b) => Fin.ofNat _ (2 + 2 * i.val + b.toNat)
  have injective : Function.Injective p := by
    change ∀ a b, p a = p b → a = b
    dsimp only [p]
    decide
  have bijective := (Fintype.bijective_iff_injective_and_card p).mpr ⟨injective, by decide⟩
  refine ⟨Equiv.ofBijective p bijective, ?_⟩
  have adjacency : ∀ a b, (graph6Graph "J@?G?C??M??").Adj (p a) (p b) ↔
      (pathGraph 3 ⊕g matchingGraph 4).Adj a b := by
    intro a b
    cases a <;> cases b
    · change (_ = true) ↔ (pathGraph 3).Adj _ _
      dsimp only [p]
      decide +revert
    · change (_ = true) ↔ false = true
      dsimp only [p]
      decide +revert
    · change (_ = true) ↔ false = true
      dsimp only [p]
      decide +revert
    · rename_i a b
      change (_ = true) ↔ a.1 = b.1 ∧ a.2 ≠ b.2
      dsimp only [p]
      decide +revert
  exact fun {a b} => adjacency a b

set_option maxRecDepth 4096 in
private noncomputable def matchingIso : matchingGraph 6 ≃g graph6Graph "K`?G?C??G??@" := by
  let p : Fin 6 × Bool → Fin 12 := fun (i, b) => Fin.ofNat _ (2 * i.val + b.toNat)
  have injective : Function.Injective p := by
    change ∀ a b, p a = p b → a = b
    dsimp only [p]
    decide
  have bijective := (Fintype.bijective_iff_injective_and_card p).mpr ⟨injective, by decide⟩
  refine ⟨Equiv.ofBijective p bijective, ?_⟩
  have adjacency : ∀ a b, (graph6Graph "K`?G?C??G??@").Adj (p a) (p b) ↔
      (matchingGraph 6).Adj a b := by
    change ∀ a b : Fin 6 × Bool, (_ = true) ↔ a.1 = b.1 ∧ a.2 ≠ b.2
    dsimp only [p]
    decide
  exact fun {a b} => adjacency a b

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
-- Elaborate all 62 case proofs in census order in a single declaration.
/-- Pair the census labels with actual least-order proofs in the same order. -/
private theorem rowProofs :
    List.Forall₂ (fun label n => Exact (graph6Graph label) n) targetLabels orders := by
  refine .cons ?_ ?_
  · refine exact_of_iso (G := YoshidaSeven.eno) ?_ YoshidaSeven.eno_exact
    refine YoshidaNine.Replay.censusIso _ id Function.injective_id rfl ?_
    intro a b
    change (_ = true) ↔ (_ = true)
    decide +revert
  refine .cons ?_ ?_
  · refine exact_of_iso (G := YoshidaEight.zCensus) ?_ YoshidaEight.elo_exact
    refine YoshidaNine.Replay.censusIso _ id Function.injective_id rfl ?_
    intro a b
    change (_ = true) ↔ (_ = true)
    decide +revert
  refine .cons ?_ ?_
  · refine exact_of_iso (G := YoshidaEight.rCensus) ?_ YoshidaEight.ehw_exact
    refine YoshidaNine.Replay.censusIso _ id Function.injective_id rfl ?_
    intro a b
    change (_ = true) ↔ (_ = true)
    decide +revert
  refine .cons ?_ ?_
  · refine exact_of_iso (G := YoshidaEight.cCensus) ?_ YoshidaEight.ecxo_exact
    refine YoshidaNine.Replay.censusIso _ id Function.injective_id rfl ?_
    intro a b
    change (_ = true) ↔ (_ = true)
    decide +revert
  refine .cons ?_ ?_
  · exact exact_of_iso (YoshidaThirteen.graph6IsoOfRelabels
          (p := (![0, 1, 4, 3, 5, 2] : Fin 6 → Fin 6)) (by decide)) YoshidaSixCycle.sixCycle_exact
  refine .cons ?_ ?_
  · exact YoshidaTen.Census.SixVertices.Target06.exact
  refine .cons ?_ ?_
  · exact YoshidaTen.Census.SixVertices.Target07.exact
  refine .cons ?_ ?_
  · exact YoshidaEleven.Census.SixVertices.Target08.exact
  refine .cons ?_ ?_
  · exact YoshidaEleven.Census.SixVertices.Target09.exact
  refine .cons ?_ ?_
  · exact YoshidaEleven.Census.SixVertices.Target10.exact
  refine .cons ?_ ?_
  · exact YoshidaEleven.Census.SixVertices.Target11.exact
  refine .cons ?_ ?_
  · exact YoshidaEleven.Census.SixVertices.Target12.exact
  refine .cons ?_ ?_
  · exact YoshidaEleven.Census.SixVertices.Target13.exact
  refine .cons ?_ ?_
  · exact YoshidaEleven.Census.SixVertices.Target14.exact
  refine .cons ?_ ?_
  · exact YoshidaEleven.Census.SixVertices.Target15.exact
  refine .cons ?_ ?_
  · refine exact_of_iso ?_ YoshidaNine.fbw_exact
    refine YoshidaNine.Replay.censusIso YoshidaNine.target_ne
      (![3, 4, 0, 1, 2, 5, 6] : Fin 7 → Fin 7) ?_ rfl ?_
    · change ∀ a b : Fin 7, _ = _ → a = b
      decide
    · intro a b
      change (_ = true) ↔ (_ = true)
      decide +revert
  refine .cons ?_ ?_
  · exact YoshidaNine.Census.Target17.exact
  refine .cons ?_ ?_
  · exact YoshidaNine.Census.Target18.exact
  refine .cons ?_ ?_
  · exact YoshidaNine.Census.Target19.exact
  refine .cons ?_ ?_
  · exact YoshidaNine.Census.Target20.exact
  refine .cons ?_ ?_
  · exact YoshidaNine.Census.Target21.exact
  refine .cons ?_ ?_
  · exact YoshidaNine.Census.Target22.exact
  refine .cons ?_ ?_
  · exact YoshidaNine.Census.Target23.exact
  refine .cons ?_ ?_
  · exact YoshidaNine.Census.Target24.exact
  refine .cons ?_ ?_
  · exact YoshidaNine.Census.Target25.exact
  refine .cons ?_ ?_
  · exact YoshidaNine.Census.Target26.exact
  refine .cons ?_ ?_
  · exact YoshidaNine.Census.Target27.exact
  refine .cons ?_ ?_
  · exact YoshidaNine.Census.Target28.exact
  refine .cons ?_ ?_
  · exact YoshidaNine.Census.Target29.exact
  refine .cons ?_ ?_
  · exact YoshidaNine.Census.Target30.exact
  refine .cons ?_ ?_
  · exact YoshidaTen.Census.SevenVertices.Target31.exact
  refine .cons ?_ ?_
  · exact YoshidaTen.Census.SevenVertices.Target32.exact
  refine .cons ?_ ?_
  · exact YoshidaTen.Census.SevenVertices.Target33.exact
  refine .cons ?_ ?_
  · exact YoshidaTen.Census.SevenVertices.Target34.exact
  refine .cons ?_ ?_
  · exact YoshidaEleven.Census.SevenVertices.Target35.exact
  refine .cons ?_ ?_
  · exact YoshidaNine.Census.Target36.exact
  refine .cons ?_ ?_
  · exact YoshidaNine.Census.Target37.exact
  refine .cons ?_ ?_
  · exact YoshidaTen.Census.EightVertices.Target38.exact
  refine .cons ?_ ?_
  · exact YoshidaTen.Census.EightVertices.Target39.exact
  refine .cons ?_ ?_
  · exact YoshidaTen.Census.EightVertices.Target40.exact
  refine .cons ?_ ?_
  · exact YoshidaTen.Census.EightVertices.Target41.exact
  refine .cons ?_ ?_
  · exact YoshidaTen.Census.EightVertices.Target42.exact
  refine .cons ?_ ?_
  · exact YoshidaTen.Census.EightVertices.Target43.exact
  refine .cons ?_ ?_
  · exact YoshidaEleven.Census.EightVertices.Target44.exact
  refine .cons ?_ ?_
  · exact YoshidaEleven.Census.EightVertices.Target45.exact
  refine .cons ?_ ?_
  · exact YoshidaEleven.Census.EightVertices.Target46.exact
  refine .cons ?_ ?_
  · exact YoshidaEleven.Census.EightVertices.Target47.exact
  refine .cons ?_ ?_
  · exact YoshidaEleven.Census.EightVertices.Target48.exact
  refine .cons ?_ ?_
  · exact YoshidaEleven.Census.EightVertices.Target49.exact
  refine .cons ?_ ?_
  · exact YoshidaEleven.Census.EightVertices.Target50.exact
  refine .cons ?_ ?_
  · exact YoshidaEleven.Census.NineVertices.Target51.exact
  refine .cons ?_ ?_
  · exact YoshidaEleven.Census.NineVertices.Target52.exact
  refine .cons ?_ ?_
  · exact YoshidaEleven.Census.NineVertices.Target53.exact
  refine .cons ?_ ?_
  · exact YoshidaTwelve.Census.NineVertices.Target54.exact
  refine .cons ?_ ?_
  · exact YoshidaTwelve.Census.NineVertices.Target55.exact
  refine .cons ?_ ?_
  · exact YoshidaTwelve.Census.NineVertices.Target56.exact
  refine .cons ?_ ?_
  · exact YoshidaThirteen.TriangleThreeEdges.census_exact
  refine .cons YoshidaThirteen.star_census_exact ?_
  refine .cons YoshidaThirteen.paths_census_exact ?_
  refine .cons (exact_of_iso pathFourIso pathFourThreeEdges_exact) ?_
  refine .cons (exact_of_iso pathThreeIso pathThreeFourEdges_exact) ?_
  refine .cons (exact_of_iso matchingIso sixMatching_exact) ?_
  exact .nil

private theorem table_labels : thresholdTable.map Prod.fst = targetLabels :=
  List.map_fst_zip rowProofs.length_eq.le

private theorem eq_row_of_iso {a b : String × Nat}
    (ha : a ∈ thresholdTable) (hb : b ∈ thresholdTable)
    (e : graph6Graph a.1 ≃g graph6Graph b.1) : a = b := by
  have distinct : thresholdTable.Pairwise
      (fun a b => ¬ Nonempty (graph6Graph a.1 ≃g graph6Graph b.1)) :=
    List.pairwise_map.mp (table_labels.symm ▸ targets_pairwise_nonisomorphic)
  let R (a b : String × Nat) := Nonempty (graph6Graph a.1 ≃g graph6Graph b.1) → a = b
  have forward : thresholdTable.Pairwise R := distinct.imp fun h e => (h e).elim
  have backward : thresholdTable.Pairwise (flip R) :=
    forward.imp fun h ⟨e⟩ => (h ⟨e.symm⟩).symm
  exact forward.forall_of_forall_of_flip (fun _ _ _ => rfl) backward ha hb ⟨e⟩

/-- Every target in the six-edge scope has a unique census row giving both least orders. -/
theorem classify {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hs : G.support = Set.univ) (he : Nat.card G.edgeSet = 6) (hv : 5 < Fintype.card V) :
    ∃! row : String × Nat, row ∈ thresholdTable ∧
      Nonempty (G ≃g graph6Graph row.1) ∧
      IsLeast {m | 0 < m ∧ OrdinaryForces G m} row.2 ∧
      IsLeast {m | 0 < m ∧ TargetForces G m} row.2 := by
  obtain ⟨label, hl, ⟨e⟩⟩ := (six_edge_target_census_iff G).mp ⟨hs, he, hv⟩
  rw [← table_labels] at hl
  obtain ⟨row, hr, rfl⟩ := List.mem_map.mp hl
  have exactRow : Exact (graph6Graph row.1) row.2 := List.forall₂_zip rowProofs hr
  refine ⟨row, ⟨hr, ⟨e⟩, exact_of_iso e.symm exactRow⟩, ?_⟩
  rintro other ⟨ho, ⟨eOther⟩, _⟩
  exact eq_row_of_iso ho hr (eOther.symm.trans e)

/-- Ordinary and target Ramsey numbers coincide throughout Yoshida's six-edge scope. -/
theorem ramsey_orders_agree {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hs : G.support = Set.univ) (he : Nat.card G.edgeSet = 6) (hv : 5 < Fintype.card V) :
    ∃ n, IsLeast {m | 0 < m ∧ OrdinaryForces G m} n ∧
      IsLeast {m | 0 < m ∧ TargetForces G m} n := by
  obtain ⟨row, ⟨_, _, exactOrder⟩, _⟩ := classify G hs he hv
  exact ⟨row.2, exactOrder⟩

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTargetCensus
