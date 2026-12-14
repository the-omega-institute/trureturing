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

private def orders : List Nat := [
  7, 8, 8, 8, 8, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11,
  9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 11,
  9, 9, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11,
  11, 11, 11, 12, 12, 12, 13,
  13, 13, 14, 15, 17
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

open YoshidaSeven.ChainWitness in
local instance {n : Nat} (E : Edges n) (hne : ∀ i, (E i).1 ≠ (E i).2) :
    DecidableRel (graph E hne).Adj :=
  fun _ _ => inferInstanceAs (Decidable (∃ i ∈ Finset.univ, edge E i = _))

local instance (label : String) : DecidableRel (graph6Graph label).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ = true))

local instance (n : Nat) : DecidableRel (matchingGraph n).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ = _ ∧ _ ≠ _))

local instance {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] : DecidableRel (G ⊕g H).Adj
  | .inl a, .inl b => inferInstanceAs (Decidable (G.Adj a b))
  | .inr a, .inr b => inferInstanceAs (Decidable (H.Adj a b))
  | .inl _, .inr _ => isFalse id
  | .inr _, .inl _ => isFalse id

private noncomputable def pathFourIso : pathFourThreeEdges ≃g graph6Graph "I`?G??A?W" := by
  let p : Fin 4 ⊕ (Fin 3 × Bool) → Fin 10 :=
    Sum.elim ![6, 8, 9, 7] fun (i, b) => Fin.ofNat _ (2 * i.val + b.toNat)
  refine ⟨Equiv.ofBijective p (by decide +zeta), ?_⟩
  change ∀ {a b}, (graph6Graph "I`?G??A?W").Adj (p a) (p b) ↔
    (pathGraph 4 ⊕g matchingGraph 3).Adj a b
  intro a b
  decide +revert +zeta

private noncomputable def pathThreeIso : pathThreeFourEdges ≃g graph6Graph "J@?G?C??M??" := by
  let p : Fin 3 ⊕ (Fin 4 × Bool) → Fin 11 :=
    Sum.elim ![0, 10, 1] fun (i, b) => Fin.ofNat _ (2 + 2 * i.val + b.toNat)
  refine ⟨Equiv.ofBijective p (by decide +zeta), ?_⟩
  change ∀ {a b}, (graph6Graph "J@?G?C??M??").Adj (p a) (p b) ↔
    (pathGraph 3 ⊕g matchingGraph 4).Adj a b
  intro a b
  decide +revert +zeta

private noncomputable def matchingIso : matchingGraph 6 ≃g graph6Graph "K`?G?C??G??@" := by
  let p : Fin 6 × Bool → Fin 12 := fun (i, b) => Fin.ofNat _ (2 * i.val + b.toNat)
  refine ⟨Equiv.ofBijective p (by decide +zeta), ?_⟩
  change ∀ {a b}, (graph6Graph "K`?G?C??G??@").Adj (p a) (p b) ↔
    (matchingGraph 6).Adj a b
  intro a b
  decide +revert +zeta

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowProofs :
    List.Forall₂ (fun label n => Exact (graph6Graph label) n) targetLabels orders := by
  refine .cons ?_ ?_
  · exact (show Exact (graph6Graph "E?No") 7 from
      exact_of_iso (YoshidaThirteen.graph6IsoOfRelabels (p := id) (by decide))
        YoshidaSeven.eno_exact)
  refine .cons ?_ ?_
  · exact (show Exact (graph6Graph "E?lo") 8 from
      exact_of_iso (YoshidaThirteen.graph6IsoOfRelabels (p := id) (by decide))
        YoshidaEight.elo_exact)
  refine .cons ?_ ?_
  · exact (show Exact (graph6Graph "E@hW") 8 from
      exact_of_iso (YoshidaThirteen.graph6IsoOfRelabels (p := id) (by decide))
        YoshidaEight.ehw_exact)
  refine .cons ?_ ?_
  · exact (show Exact (graph6Graph "ECXo") 8 from
      exact_of_iso (YoshidaThirteen.graph6IsoOfRelabels (p := id) (by decide))
        YoshidaEight.ecxo_exact)
  refine .cons ?_ ?_
  · exact (show Exact (graph6Graph "EoSo") 8 from
      exact_of_iso (YoshidaThirteen.graph6IsoOfRelabels
          (p := ![0, 1, 4, 3, 5, 2]) (by decide)) YoshidaSixCycle.sixCycle_exact)
  refine .cons ?_ ?_
  · exact (show Exact (graph6Graph "E_Kw") 10 from
      YoshidaTen.Census.SixVertices.Target06.exact)
  refine .cons ?_ ?_
  · exact (show Exact (graph6Graph "EwCW") 10 from
      YoshidaTen.Census.SixVertices.Target07.exact)
  refine .cons ?_ ?_
  · exact (show Exact (graph6Graph "E?Fw") 11 from
      YoshidaEleven.Census.SixVertices.Target08.exact)
  refine .cons ?_ ?_
  · exact (show Exact (graph6Graph "E?NW") 11 from
      YoshidaEleven.Census.SixVertices.Target09.exact)
  refine .cons ?_ ?_
  · exact (show Exact (graph6Graph "E@ow") 11 from
      YoshidaEleven.Census.SixVertices.Target10.exact)
  refine .cons ?_ ?_
  · exact (show Exact (graph6Graph "E@po") 11 from
      YoshidaEleven.Census.SixVertices.Target11.exact)
  refine .cons ?_ ?_
  · exact (show Exact (graph6Graph "EAN_") 11 from
      YoshidaEleven.Census.SixVertices.Target12.exact)
  refine .cons ?_ ?_
  · exact (show Exact (graph6Graph "ECSw") 11 from
      YoshidaEleven.Census.SixVertices.Target13.exact)
  refine .cons ?_ ?_
  · exact (show Exact (graph6Graph "EGEw") 11 from
      YoshidaEleven.Census.SixVertices.Target14.exact)
  refine .cons ?_ ?_
  · exact (show Exact (graph6Graph "EGcw") 11 from
      YoshidaEleven.Census.SixVertices.Target15.exact)
  refine .cons ?_ ?_
  · exact (show Exact (graph6Graph "F??^G") 9 from
      exact_of_iso (YoshidaThirteen.graph6IsoOfRelabels
          (p := ![3, 4, 0, 1, 2, 5, 6]) (by decide)) YoshidaNine.fbw_exact)
  refine .cons ?_ ?_
  · exact (show Exact (graph6Graph "F??^O") 9 from
      YoshidaNine.Census.Target17.exact)
  refine .cons ?_ ?_
  · exact (show Exact (graph6Graph "F?AZO") 9 from
      YoshidaNine.Census.Target18.exact)
  refine .cons ?_ ?_
  · exact (show Exact (graph6Graph "F?C^?") 9 from
      YoshidaNine.Census.Target19.exact)
  refine .cons ?_ ?_
  · exact (show Exact (graph6Graph "F?Dco") 9 from
      YoshidaNine.Census.Target20.exact)
  refine .cons ?_ ?_
  · exact (show Exact (graph6Graph "F?GUW") 9 from
      YoshidaNine.Census.Target21.exact)
  refine .cons ?_ ?_
  · exact (show Exact (graph6Graph "F?G]_") 9 from
      YoshidaNine.Census.Target22.exact)
  refine .cons ?_ ?_
  · exact (show Exact (graph6Graph "F?HSo") 9 from
      YoshidaNine.Census.Target23.exact)
  refine .cons ?_ ?_
  · exact (show Exact (graph6Graph "F?_ZG") 9 from
      YoshidaNine.Census.Target24.exact)
  refine .cons ?_ ?_
  · exact (show Exact (graph6Graph "F@?MW") 9 from
      YoshidaNine.Census.Target25.exact)
  refine .cons ?_ ?_
  · exact (show Exact (graph6Graph "F@G]?") 9 from
      YoshidaNine.Census.Target26.exact)
  refine .cons ?_ ?_
  · exact (show Exact (graph6Graph "F@IQO") 9 from
      YoshidaNine.Census.Target27.exact)
  refine .cons ?_ ?_
  · exact (show Exact (graph6Graph "FCO_w") 9 from
      YoshidaNine.Census.Target28.exact)
  refine .cons ?_ ?_
  · exact (show Exact (graph6Graph "FG?[o") 9 from
      YoshidaNine.Census.Target29.exact)
  refine .cons ?_ ?_
  · exact (show Exact (graph6Graph "F_?gw") 9 from
      YoshidaNine.Census.Target30.exact)
  refine .cons ?_ ?_
  · exact (show Exact (graph6Graph "F??Ng") 10 from
      YoshidaTen.Census.SevenVertices.Target31.exact)
  refine .cons ?_ ?_
  · exact (show Exact (graph6Graph "F@MAG") 10 from
      YoshidaTen.Census.SevenVertices.Target32.exact)
  refine .cons ?_ ?_
  · exact (show Exact (graph6Graph "F`?Gw") 10 from
      YoshidaTen.Census.SevenVertices.Target33.exact)
  refine .cons ?_ ?_
  · exact (show Exact (graph6Graph "F`GOW") 10 from
      YoshidaTen.Census.SevenVertices.Target34.exact)
  refine .cons ?_ ?_
  · exact (show Exact (graph6Graph "F??Fw") 11 from
      YoshidaEleven.Census.SevenVertices.Target35.exact)
  refine .cons ?_ ?_
  · exact (show Exact (graph6Graph "G???^_") 9 from
      YoshidaNine.Census.Target36.exact)
  refine .cons ?_ ?_
  · exact (show Exact (graph6Graph "G??CZ_") 9 from
      YoshidaNine.Census.Target37.exact)
  refine .cons ?_ ?_
  · exact (show Exact (graph6Graph "G??GfC") 10 from
      YoshidaTen.Census.EightVertices.Target38.exact)
  refine .cons ?_ ?_
  · exact (show Exact (graph6Graph "G??HeG") 10 from
      YoshidaTen.Census.EightVertices.Target39.exact)
  refine .cons ?_ ?_
  · exact (show Exact (graph6Graph "G??O^?") 10 from
      YoshidaTen.Census.EightVertices.Target40.exact)
  refine .cons ?_ ?_
  · exact (show Exact (graph6Graph "G?C@MG") 10 from
      YoshidaTen.Census.EightVertices.Target41.exact)
  refine .cons ?_ ?_
  · exact (show Exact (graph6Graph "G?o__K") 10 from
      YoshidaTen.Census.EightVertices.Target42.exact)
  refine .cons ?_ ?_
  · exact (show Exact (graph6Graph "G_?@Gs") 10 from
      YoshidaTen.Census.EightVertices.Target43.exact)
  refine .cons ?_ ?_
  · exact (show Exact (graph6Graph "G???No") 11 from
      YoshidaEleven.Census.EightVertices.Target44.exact)
  refine .cons ?_ ?_
  · exact (show Exact (graph6Graph "G?`H?c") 11 from
      YoshidaEleven.Census.EightVertices.Target45.exact)
  refine .cons ?_ ?_
  · exact (show Exact (graph6Graph "GG?OSK") 11 from
      YoshidaEleven.Census.EightVertices.Target46.exact)
  refine .cons ?_ ?_
  · exact (show Exact (graph6Graph "GGC?KK") 11 from
      YoshidaEleven.Census.EightVertices.Target47.exact)
  refine .cons ?_ ?_
  · exact (show Exact (graph6Graph "G_GOOK") 11 from
      YoshidaEleven.Census.EightVertices.Target48.exact)
  refine .cons ?_ ?_
  · exact (show Exact (graph6Graph "G_K?GK") 11 from
      YoshidaEleven.Census.EightVertices.Target49.exact)
  refine .cons ?_ ?_
  · exact (show Exact (graph6Graph "G`?GOK") 11 from
      YoshidaEleven.Census.EightVertices.Target50.exact)
  refine .cons ?_ ?_
  · exact (show Exact (graph6Graph "H???Gr_") 11 from
      YoshidaEleven.Census.NineVertices.Target51.exact)
  refine .cons ?_ ?_
  · exact (show Exact (graph6Graph "H??E@GW") 11 from
      YoshidaEleven.Census.NineVertices.Target52.exact)
  refine .cons ?_ ?_
  · exact (show Exact (graph6Graph "H??G?Fo") 11 from
      YoshidaEleven.Census.NineVertices.Target53.exact)
  refine .cons ?_ ?_
  · exact (show Exact (graph6Graph "H?C?HB@") 12 from
      YoshidaTwelve.Census.NineVertices.Target54.exact)
  refine .cons ?_ ?_
  · exact (show Exact (graph6Graph "H_?@_OD") 12 from
      YoshidaTwelve.Census.NineVertices.Target55.exact)
  refine .cons ?_ ?_
  · exact (show Exact (graph6Graph "H`??OGB") 12 from
      YoshidaTwelve.Census.NineVertices.Target56.exact)
  refine .cons ?_ ?_
  · exact (show Exact (graph6Graph "H`?G?CB") 13 from
      YoshidaThirteen.TriangleThreeEdges.census_exact)
  refine .cons ?_ ?_
  · exact (show Exact (graph6Graph "I?C?G?@w?") 13 from
      YoshidaThirteen.star_census_exact)
  refine .cons ?_ ?_
  · exact (show Exact (graph6Graph "I`????H@_") 13 from
      YoshidaThirteen.paths_census_exact)
  refine .cons ?_ ?_
  · exact (show Exact (graph6Graph "I`?G??A?W") 14 from
      exact_of_iso pathFourIso pathFourThreeEdges_exact)
  refine .cons ?_ ?_
  · exact (show Exact (graph6Graph "J@?G?C??M??") 15 from
      exact_of_iso pathThreeIso pathThreeFourEdges_exact)
  refine .cons ?_ ?_
  · exact (show Exact (graph6Graph "K`?G?C??G??@") 17 from
      exact_of_iso matchingIso sixMatching_exact)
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

/-- Yoshida's six-edge question has an affirmative answer in the stated scope. -/
theorem ramsey_orders_agree {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hs : G.support = Set.univ) (he : Nat.card G.edgeSet = 6) (hv : 5 < Fintype.card V) :
    ∃ n, IsLeast {m | 0 < m ∧ OrdinaryForces G m} n ∧
      IsLeast {m | 0 < m ∧ TargetForces G m} n := by
  obtain ⟨row, ⟨_, _, exactOrder⟩, _⟩ := classify G hs he hv
  exact ⟨row.2, exactOrder⟩

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTargetCensus
