/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/EightCatalogueCoverage
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/EightCatalogueCoverage
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/EightCatalogueCoverage.entry_covered
   digest: Checked connected representatives and their weights form the catalogue for edge deficit eight. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.Catalogue.EightCatalogueRows
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.EightOrder2
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.EightOrder3
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.EightOrder4
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.EightOrder5
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.EightOrder6
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.EightOrder7
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderEight.EightOrder8
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderNine.EightOrder9Coverage
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderNine.EightOrder9Terminal

namespace AndresRezan.ConnectedCensus
open SimpleGraph

def groups : List (List Entry) :=
  [EightOrder2.selected1.map (Sigma.mk 2),
   EightOrder3.selected2.map (Sigma.mk 3),
   EightOrder3.selected3.map (Sigma.mk 3),
   EightOrder4.selected3.map (Sigma.mk 4),
   EightOrder4.selected4.map (Sigma.mk 4),
   EightOrder4.selected6.map (Sigma.mk 4),
   EightOrder5.selected4.map (Sigma.mk 5),
   EightOrder5.selected6.map (Sigma.mk 5),
   EightOrder5.selected8.map (Sigma.mk 5),
   EightOrder6.selected6.map (Sigma.mk 6),
   EightOrder6.selected8.map (Sigma.mk 6),
   EightOrder7.selected6.map (Sigma.mk 7),
   EightOrder7.selected8.map (Sigma.mk 7),
   EightOrder8.selected8.map (Sigma.mk 8),
   EightOrder9.selected8.map (Sigma.mk 9)]

private theorem from_terminal_filter {n : ℕ} {l selected : List (Labels n)}
    (h : l.filter (usableFast 8) = selected) {a : Entry}
    (ha : a ∈ selected.map (Sigma.mk n)) : usableFast 8 a.2 = true := by
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ha
  exact (List.mem_filter.mp (h ▸ hg : g ∈ l.filter (usableFast 8))).2

private theorem from_terminal_coverage {n : ℕ} {ls selected : List (Labels n)}
    (h : TerminalCovers 8 ls selected) {a : Entry}
    (ha : a ∈ selected.map (Sigma.mk n)) : usableFast 8 a.2 = true := by
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ha
  exact (usableFast_iff_eligible 8 g).mpr
    ((h (graphOf g)).mp ⟨g, hg, ⟨SimpleGraph.Iso.refl⟩⟩).1

private theorem all_entries_valid (a : Entry) (ha : a ∈ entries) :
    usableFast 8 a.2 = true := by
  have groups_eq_entries : groups.flatten = entries := rfl
  rw [← groups_eq_entries] at ha
  obtain ⟨g, hg, ha⟩ := List.mem_flatten.mp ha
  simp only [groups, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact from_terminal_filter (show (EightOrder2.levels 1).filter (usableFast 8) = EightOrder2.selected1 from by decide +kernel) ha
  · exact from_terminal_filter (show (EightOrder3.levels 2).filter (usableFast 8) = EightOrder3.selected2 from by decide +kernel) ha
  · exact from_terminal_filter (show (EightOrder3.levels 3).filter (usableFast 8) = EightOrder3.selected3 from by decide +kernel) ha
  · exact from_terminal_filter (show (EightOrder4.levels 3).filter (usableFast 8) = EightOrder4.selected3 from by decide +kernel) ha
  · exact from_terminal_filter (show (EightOrder4.levels 4).filter (usableFast 8) = EightOrder4.selected4 from by decide +kernel) ha
  · exact from_terminal_filter (show (EightOrder4.levels 6).filter (usableFast 8) = EightOrder4.selected6 from by decide +kernel) ha
  · exact from_terminal_filter (show (EightOrder5.levels 4).filter (usableFast 8) = EightOrder5.selected4 from by decide +kernel) ha
  · exact from_terminal_filter (show (EightOrder5.levels 6).filter (usableFast 8) = EightOrder5.selected6 from by decide +kernel) ha
  · exact from_terminal_filter (show (EightOrder5.levels 8).filter (usableFast 8) = EightOrder5.selected8 from by decide +kernel) ha
  · exact from_terminal_filter (show (EightOrder6.levels 6).filter (usableFast 8) = EightOrder6.selected6 from by decide +kernel) ha
  · exact from_terminal_filter (show (EightOrder6.levels 8).filter (usableFast 8) = EightOrder6.selected8 from by decide +kernel) ha
  · exact from_terminal_coverage EightOrder7.selected6_covers ha
  · exact from_terminal_coverage EightOrder7.selected8_covers ha
  · exact from_terminal_coverage EightOrder8.selected8_covers ha
  · exact from_terminal_coverage EightOrder9.selected8_covers ha

theorem entry_valid (i : Fin entries.length) : usableFast 8 (entries.get i).2 = true :=
  all_entries_valid _ (List.get_mem entries i)

private theorem terminal {n e : ℕ} {G : SimpleGraph (Fin n)}
    (levels : ℕ → List (Labels n)) (selected : List (Labels n))
    (h0 : [] ∈ levels 0) (hsteps : ∀ j < e, LevelCovers (levels j) (levels (j + 1)))
    (hsel : (levels e).filter (usableFast 8) = selected)
    (hc : G.Connected) (hs : G.support = Set.univ)
    (he : Nat.card G.edgeSet = e) (ed : e ≤ 8) (hu : 2*e ≤ 8 ∨ HasEdgeFree G) :
    ∃ a ∈ selected, Nonempty (G ≃g graphOf a) := by
  obtain ⟨a, ha, ⟨i⟩⟩ := graph_covered levels e h0 hsteps G he
  have he' : edgeCount a = e := (edgeCount_eq a).trans ((Nat.card_congr i.mapEdgeSet).symm.trans he)
  have hsup (u : Fin n) : ∃ v, (graphOf a).Adj u v := by
    have hm : i.symm u ∈ G.support := by rw [hs]; exact Set.mem_univ _
    obtain ⟨v, hv⟩ := hm
    exact ⟨i v, by simpa only [i.apply_symm_apply] using i.map_adj_iff.mpr hv⟩
  have huse := (usableFast_iff 8 a).mpr ⟨hc.map i.toHom i.toEquiv.surjective, hsup,
    by simpa only [he'] using ed, by rw [he']; exact hu.imp_right (hasEdgeFree_of_iso i)⟩
  exact ⟨a, hsel ▸ List.mem_filter.mpr ⟨ha, huse⟩, ⟨i⟩⟩

private theorem terminal_from_coverage {n e : ℕ} {G : SimpleGraph (Fin n)}
    (levels : ℕ → List (Labels n)) (selected : List (Labels n))
    (h0 : [] ∈ levels 0) (hsteps : ∀ j < e, LevelCovers (levels j) (levels (j + 1)))
    (hcov : TerminalCovers 8 (levels e) selected)
    (hc : G.Connected) (hs : G.support = Set.univ)
    (he : Nat.card G.edgeSet = e) (ed : e ≤ 8) (hu : 2*e ≤ 8 ∨ HasEdgeFree G) :
    ∃ a ∈ selected, Nonempty (G ≃g graphOf a) := by
  apply (hcov G).mpr
  refine ⟨⟨hc, ?_, he.symm ▸ ed, ?_⟩, graph_covered levels e h0 hsteps G he⟩
  · intro u
    have hm : u ∈ G.support := hs.symm ▸ Set.mem_univ u
    exact hm
  · exact he.symm ▸ hu

set_option maxHeartbeats 1400000 in
theorem entry_covered {n e : ℕ} (G : SimpleGraph (Fin n))
    (hc : G.Connected) (hs : G.support = Set.univ)
    (he : Nat.card G.edgeSet = e) (epos : 0 < e) (ed : e ≤ 8)
    (hu : 2*e ≤ 8 ∨ HasEdgeFree G) :
    ∃ a ∈ entries, Nonempty (G ≃g graphOf a.2) := by
  have hn : n ≤ e + 1 := by
    simpa only [Nat.card_fin, he] using hc.card_vert_le_card_edgeSet_add_one
  have hcap : e ≤ n.choose 2 := by
    have h := card_edgeSet_add_compl G
    rw [he, Fintype.card_fin] at h
    omega
  have hpar : e ≤ 4 ∨ e % 2 = 0 := by
    rcases hu with h | h
    · exact Or.inl (by omega)
    · have hev := even_card_edgeSet_of_hasEdgeFree h
      rw [he, Nat.even_iff] at hev
      exact Or.inr hev
  have groups_eq_entries : groups.flatten = entries := rfl
  have hsmall (m : ℕ) (l : List (Labels m)) (hh : l.map (Sigma.mk m) ∈ groups)
      (G' : SimpleGraph (Fin m)) (hw : ∃ a ∈ l, Nonempty (G' ≃g graphOf a)) :
      ∃ a ∈ entries, Nonempty (G' ≃g graphOf a.2) := by
    obtain ⟨a, ha, hi⟩ := hw
    exact ⟨⟨m, a⟩, groups_eq_entries ▸ List.mem_flatten.mpr ⟨_, hh, List.mem_map.mpr ⟨a, ha, rfl⟩⟩, hi⟩
  have filter2_1 : (EightOrder2.levels 1).filter (usableFast 8) = EightOrder2.selected1 := by decide +kernel
  have filter3_2 : (EightOrder3.levels 2).filter (usableFast 8) = EightOrder3.selected2 := by decide +kernel
  have filter3_3 : (EightOrder3.levels 3).filter (usableFast 8) = EightOrder3.selected3 := by decide +kernel
  have filter4_3 : (EightOrder4.levels 3).filter (usableFast 8) = EightOrder4.selected3 := by decide +kernel
  have filter4_4 : (EightOrder4.levels 4).filter (usableFast 8) = EightOrder4.selected4 := by decide +kernel
  have filter4_6 : (EightOrder4.levels 6).filter (usableFast 8) = EightOrder4.selected6 := by decide +kernel
  have filter5_4 : (EightOrder5.levels 4).filter (usableFast 8) = EightOrder5.selected4 := by decide +kernel
  have filter5_6 : (EightOrder5.levels 6).filter (usableFast 8) = EightOrder5.selected6 := by decide +kernel
  have filter5_8 : (EightOrder5.levels 8).filter (usableFast 8) = EightOrder5.selected8 := by decide +kernel
  have filter6_6 : (EightOrder6.levels 6).filter (usableFast 8) = EightOrder6.selected6 := by decide +kernel
  have filter6_8 : (EightOrder6.levels 8).filter (usableFast 8) = EightOrder6.selected8 := by decide +kernel
  have hn9 : n ≤ 9 := by omega
  interval_cases n <;> interval_cases e <;>
    (try norm_num [Nat.choose] at hcap) <;>
    (try omega)
  all_goals first
  | exact hsmall 2 EightOrder2.selected1 (List.get_mem groups ⟨0, by decide⟩) G
      (terminal EightOrder2.levels EightOrder2.selected1 (by decide)
        (fun j hj ↦ EightOrder2.steps j (by omega)) filter2_1 hc hs he ed hu)
  | exact hsmall 3 EightOrder3.selected2 (List.get_mem groups ⟨1, by decide⟩) G
      (terminal EightOrder3.levels EightOrder3.selected2 (by decide)
        (fun j hj ↦ EightOrder3.steps j (by omega)) filter3_2 hc hs he ed hu)
  | exact hsmall 3 EightOrder3.selected3 (List.get_mem groups ⟨2, by decide⟩) G
      (terminal EightOrder3.levels EightOrder3.selected3 (by decide)
        (fun j hj ↦ EightOrder3.steps j (by omega)) filter3_3 hc hs he ed hu)
  | exact hsmall 4 EightOrder4.selected3 (List.get_mem groups ⟨3, by decide⟩) G
      (terminal EightOrder4.levels EightOrder4.selected3 (by decide)
        (fun j hj ↦ EightOrder4.steps j (by omega)) filter4_3 hc hs he ed hu)
  | exact hsmall 4 EightOrder4.selected4 (List.get_mem groups ⟨4, by decide⟩) G
      (terminal EightOrder4.levels EightOrder4.selected4 (by decide)
        (fun j hj ↦ EightOrder4.steps j (by omega)) filter4_4 hc hs he ed hu)
  | exact hsmall 4 EightOrder4.selected6 (List.get_mem groups ⟨5, by decide⟩) G
      (terminal EightOrder4.levels EightOrder4.selected6 (by decide)
        (fun j hj ↦ EightOrder4.steps j (by omega)) filter4_6 hc hs he ed hu)
  | exact hsmall 5 EightOrder5.selected4 (List.get_mem groups ⟨6, by decide⟩) G
      (terminal EightOrder5.levels EightOrder5.selected4 (by decide)
        (fun j hj ↦ EightOrder5.steps j (by omega)) filter5_4 hc hs he ed hu)
  | exact hsmall 5 EightOrder5.selected6 (List.get_mem groups ⟨7, by decide⟩) G
      (terminal EightOrder5.levels EightOrder5.selected6 (by decide)
        (fun j hj ↦ EightOrder5.steps j (by omega)) filter5_6 hc hs he ed hu)
  | exact hsmall 5 EightOrder5.selected8 (List.get_mem groups ⟨8, by decide⟩) G
      (terminal EightOrder5.levels EightOrder5.selected8 (by decide)
        (fun j hj ↦ EightOrder5.steps j (by omega)) filter5_8 hc hs he ed hu)
  | exact hsmall 6 EightOrder6.selected6 (List.get_mem groups ⟨9, by decide⟩) G
      (terminal EightOrder6.levels EightOrder6.selected6 (by decide)
        (fun j hj ↦ EightOrder6.steps j (by omega)) filter6_6 hc hs he ed hu)
  | exact hsmall 6 EightOrder6.selected8 (List.get_mem groups ⟨10, by decide⟩) G
      (terminal EightOrder6.levels EightOrder6.selected8 (by decide)
        (fun j hj ↦ EightOrder6.steps j (by omega)) filter6_8 hc hs he ed hu)
  | exact hsmall 7 EightOrder7.selected6 (List.get_mem groups ⟨11, by decide⟩) G
      (terminal_from_coverage EightOrder7.levels EightOrder7.selected6 (by decide)
        (fun j hj ↦ EightOrder7.steps j (by omega)) EightOrder7.selected6_covers hc hs he ed hu)
  | exact hsmall 7 EightOrder7.selected8 (List.get_mem groups ⟨12, by decide⟩) G
      (terminal_from_coverage EightOrder7.levels EightOrder7.selected8 (by decide)
        (fun j hj ↦ EightOrder7.steps j (by omega)) EightOrder7.selected8_covers hc hs he ed hu)
  | exact hsmall 8 EightOrder8.selected8 (List.get_mem groups ⟨13, by decide⟩) G
      (terminal_from_coverage EightOrder8.levels EightOrder8.selected8 (by decide)
        (fun j hj ↦ EightOrder8.steps j (by omega)) EightOrder8.selected8_covers hc hs he ed hu)
  | exact hsmall 9 EightOrder9.selected8 (List.get_mem groups ⟨14, by decide⟩) G
      (terminal_from_coverage EightOrder9.levels EightOrder9.selected8 (by decide)
        (fun j hj ↦ EightOrder9.coverageSteps j (by omega)) EightOrder9.selected8_covers hc hs he ed hu)


end AndresRezan.ConnectedCensus
