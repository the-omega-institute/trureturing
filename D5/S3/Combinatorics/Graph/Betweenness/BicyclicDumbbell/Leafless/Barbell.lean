/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leafless/Barbell
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leafless/LeaflessIsomorphism
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Derive concordant and discordant pair counts for two cycles joined by a path. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Leafless.AttachedScores
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Leafless.Connector
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Leafless.BarbellCounts

open SimpleGraph Finset MostafaGeometry MostafaWedge MostafaPerfectReversal
open scoped BigOperators Sym2

namespace MostafaBarbell

noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
variable {V : Type*} {G : SimpleGraph V} [Fintype V] [LinearOrder V] [DecidableRel G.Adj]
variable {u v : V} {c : G.Walk u u} {d : G.Walk v v}

private theorem hub_threshold {s n : ℕ} (hs : 3 ≤ s) (hsn : s + 3 ≤ n) :
    (2 : ℚ) * ((n : ℚ) - 3) ≤ ((s - 1 : ℕ) : ℚ) * ((n - s : ℕ) : ℚ) := by
  have hsQ : (3 : ℚ) ≤ s := by exact_mod_cast hs
  have hsnQ : (s : ℚ) + 3 ≤ n := by exact_mod_cast hsn
  rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_sub (by omega : s ≤ n)]
  push_cast
  have hp : 0 ≤ ((s : ℚ) - 3) * ((n : ℚ) - s - 2) :=
    mul_nonneg (by linarith) (by linarith)
  calc
    _ ≤ 2 * ((n : ℚ) - 3) + ((s : ℚ) - 3) * ((n : ℚ) - s - 2) :=
      le_add_of_nonneg_right hp
    _ = _ := by ring

private theorem small_threshold {s n : ℕ} (hs : 3 ≤ s) (hs' : s ≤ 7) (hn : 10 ≤ n) :
    cycleScoreTable s + (if s = 3 then (0 : ℚ) else 2) * ((n - s : ℕ) : ℚ) <
      (2 : ℚ) * ((n : ℚ) - 3) := by
  have hnQ : (10 : ℚ) ≤ n := by exact_mod_cast hn
  rw [Nat.cast_sub (by omega : s ≤ n)]
  interval_cases s <;> norm_num [cycleScoreTable] <;> linarith

/-- The native Goodman–Kruskal counts for an attached-cycle branch of the classifier. -/
theorem barbell_counts (hG : G.Connected) (hn : 10 ≤ Fintype.card V)
    (hu : G.degree u = 3) (hv : G.degree v = 3)
    (htwo : ∀ x, x ≠ u → x ≠ v → G.degree x = 2)
    (p : G.Path u v) (hc : c.IsCycle) (hd : d.IsCycle)
    (hcd : ∀ x, x ∈ c.support → x ∉ d.support)
    (hcp : ∀ x, x ∈ c.support → x ∈ p.val.support → x = u)
    (hdp : ∀ x, x ∈ d.support → x ∈ p.val.support → x = v)
    (hcover : c.edgeSet ∪ d.edgeSet ∪ p.val.edgeSet = G.edgeSet) :
    let C := concordant (fun x => G.degree x) (MostafaSpearmanGraph.betweenness G)
    let D := discordant (fun x => G.degree x) (MostafaSpearmanGraph.betweenness G)
    0 < C + D ∧ 4 * D ≤ (Fintype.card V - 6) * C ∧
      (4 * D = (Fintype.card V - 6) * C ↔ c.length = 3 ∧ d.length = 3) ∧
      (c.length = 3 ∧ d.length = 3 → C = 8 ∧ D = 2 * (Fintype.card V - 6)) := by
  classical
  let b := MostafaSpearmanGraph.betweenness G
  let n := Fintype.card V
  let C := concordant (fun x => G.degree x) b
  let D := discordant (fun x => G.degree x) b
  change 0 < C + D ∧ 4 * D ≤ (n - 6) * C ∧
    (4 * D = (n - 6) * C ↔ c.length = 3 ∧ d.length = 3) ∧
    (c.length = 3 ∧ d.length = 3 → C = 8 ∧ D = 2 * (n - 6))
  have hcu := c.start_mem_support
  have hdv := d.start_mem_support
  have huv : u ≠ v := fun he => hcd u hcu (he ▸ hdv)
  obtain ⟨hleft,hright⟩ := MostafaTwoBranches.attached_separations c d p hcd hcp hdp hcover
  have htL : u ∈ (p.val.toSubgraph ⊔ d.toSubgraph).verts :=
    Or.inl p.val.start_mem_verts_toSubgraph
  have htR : v ∈ (p.val.toSubgraph ⊔ c.toSubgraph).verts :=
    Or.inl p.val.end_mem_verts_toSubgraph
  have hlL : ∀ {x y : V}, (p.val.toSubgraph ⊔ d.toSubgraph).Adj u x →
      (p.val.toSubgraph ⊔ d.toSubgraph).Adj u y → x = y :=
    fun {_ _} hx hy => attachment_neighbor_unique (d := d) p (hcd u hcu) hx hy
  let prev : G.Path v u := ⟨p.val.reverse,p.property.reverse⟩
  have hlR : ∀ {x y : V}, (p.val.toSubgraph ⊔ c.toSubgraph).Adj v x →
      (p.val.toSubgraph ⊔ c.toSubgraph).Adj v y → x = y := by
    intro x y hx hy
    apply attachment_neighbor_unique (d := c) prev (fun h => hcd v h hdv)
    · simpa [prev] using hx
    · simpa [prev] using hy
  let A := onSide c.toSubgraph.verts
  let B := onSide d.toSubgraph.verts
  let A₀ := A.erase u
  let B₀ := B.erase v
  let ends := A₀ ∪ B₀
  have hA : A.card = c.length := cycle_side_card hc
  have hB : B.card = d.length := cycle_side_card hd
  have hAdB : Disjoint A B := by
    rw [Finset.disjoint_left]
    exact fun x hx hy => hcd x (c.mem_verts_toSubgraph.mp (mem_onSide.mp hx))
      (d.mem_verts_toSubgraph.mp (mem_onSide.mp hy))
  have hsize : c.length + d.length ≤ n := by
    rw [← hA, ← hB, ← card_union_of_disjoint hAdB]
    exact card_le_univ (s := A ∪ B)
  have hc3 := hc.three_le_length
  have hd3 := hd.three_le_length
  have hA₀ : A₀.card = c.length - 1 := by
    rw [card_erase_of_mem (show u ∈ A from mem_onSide.mpr c.start_mem_verts_toSubgraph), hA]
  have hB₀ : B₀.card = d.length - 1 := by
    rw [card_erase_of_mem (show v ∈ B from mem_onSide.mpr d.start_mem_verts_toSubgraph), hB]
  have hdisj : Disjoint A₀ B₀ := hAdB.mono (erase_subset _ _) (erase_subset _ _)
  have hends : ends.card = c.length + d.length - 2 := by
    rw [card_union_of_disjoint hdisj,hA₀,hB₀]
    omega
  have hAmem {x : V} (hx : x ∈ A₀) : x ≠ u ∧ x ≠ v ∧ x ∈ c.toSubgraph.verts := by
    obtain ⟨hxu, hxA⟩ := mem_erase.mp hx
    have hc' := mem_onSide.mp hxA
    exact ⟨hxu, fun he => hcd v (c.mem_verts_toSubgraph.mp (he ▸ hc')) hdv, hc'⟩
  have hBmem {x : V} (hx : x ∈ B₀) : x ≠ u ∧ x ≠ v ∧ x ∈ d.toSubgraph.verts := by
    obtain ⟨hxv, hxB⟩ := mem_erase.mp hx
    have hd' := mem_onSide.mp hxB
    exact ⟨fun he => hcd u hcu (d.mem_verts_toSubgraph.mp (he ▸ hd')), hxv, hd'⟩
  have hendsmem {x : V} (hx : x ∈ ends) : x ≠ u ∧ x ≠ v := by
    rcases mem_union.mp hx with hx | hx
    · exact ⟨(hAmem hx).1,(hAmem hx).2.1⟩
    · exact ⟨(hBmem hx).1,(hBmem hx).2.1⟩
  have htotal : C + D ≤ 2 * (n - 2) := count_total_le (d := fun x : V => G.degree x) (b := b) huv hu hv htwo
  have hStrict (hC : 8 < C) : 4 * D < (n - 6) * C :=
    strict_count_of_eight_lt hn htotal hC
  by_cases hlarge : 11 ≤ c.length + d.length
  · let own := (({u} : Finset V) ×ˢ A₀) ∪ (({v} : Finset V) ×ˢ B₀)
    have hown : own.card = c.length + d.length - 2 := by
      have hdis : Disjoint (({u} : Finset V) ×ˢ A₀) (({v} : Finset V) ×ˢ B₀) := by
        rw [Finset.disjoint_left]
        intro q hq hq'
        exact huv ((mem_singleton.mp (mem_product.mp hq).1).symm.trans
          (mem_singleton.mp (mem_product.mp hq').1))
      rw [card_union_of_disjoint hdis, card_product, card_product, card_singleton, card_singleton,
        one_mul, one_mul, hA₀, hB₀]
      omega
    have hle : own.card ≤ C := concordant_ge_of_subset (d := fun x : V => G.degree x) (b := b) hu hv htwo own (by
      intro q hq
      apply mem_crossDegree.mpr
      rcases mem_union.mp hq with hq | hq
      · obtain ⟨h₁,h₂⟩ := mem_product.mp hq
        exact ⟨Or.inl (mem_singleton.mp h₁),(hAmem h₂).1,(hAmem h₂).2.1⟩
      · obtain ⟨h₁,h₂⟩ := mem_product.mp hq
        exact ⟨Or.inr (mem_singleton.mp h₁),(hBmem h₂).1,(hBmem h₂).2.1⟩) (by
      intro q hq
      rcases mem_union.mp hq with hq | hq
      · obtain ⟨h₁,h₂⟩ := mem_product.mp hq
        rw [mem_singleton.mp h₁]
        exact attachment_beats_own_cycle hG hleft htL hlL hc (by omega) (hAmem h₂).2.2 (hAmem h₂).1
      · obtain ⟨h₁,h₂⟩ := mem_product.mp hq
        rw [mem_singleton.mp h₁]
        exact attachment_beats_own_cycle hG hright htR hlR hd (by omega) (hBmem h₂).2.2 (hBmem h₂).2.1)
    rw [hown] at hle
    have hlt := hStrict (by omega)
    exact ⟨by omega, hlt.le, ⟨fun he => (hlt.ne he).elim, by omega⟩, by omega⟩
  have hc7 : c.length ≤ 7 := by omega
  have hd7 : d.length ≤ 7 := by omega
  have huLower : 2 * ((n : ℚ) - 3) ≤ b u :=
    (hub_threshold hc3 (by omega)).trans (attachment_score_lower hG hleft hlL hc)
  have hvLower : 2 * ((n : ℚ) - 3) ≤ b v :=
    (hub_threshold hd3 (by omega)).trans (attachment_score_lower hG hright hlR hd)
  have hlow {x : V} (hx : x ∈ ends) : b x < 2 * ((n : ℚ) - 3) := by
    rcases mem_union.mp hx with hx | hx
    · exact (small_attachment_nonhub_le hG hleft htL hc hc7 (hAmem hx).2.2 (hAmem hx).1).trans_lt
        (small_threshold hc3 hc7 hn)
    · exact (small_attachment_nonhub_le hG hright htR hd hd7 (hBmem hx).2.2 (hBmem hx).2.1).trans_lt
        (small_threshold hd3 hd7 hn)
  have hgood (q : V × V) (hq : q ∈ crossDegree u v) (hx : q.2 ∈ ends) :
      b q.2 < b q.1 := by
    rcases (mem_crossDegree.mp hq).1 with he | he
    · exact (hlow hx).trans_le (he.symm ▸ huLower)
    · exact (hlow hx).trans_le (he.symm ▸ hvLower)
  by_cases htri : c.length = 3 ∧ d.length = 3
  · obtain ⟨e⟩ := cycle_subgraph_iso hc
    obtain ⟨f⟩ := cycle_subgraph_iso hd
    have huEq : b u = 2 * ((n : ℚ) - 3) := by
      change MostafaSpearmanGraph.betweenness G u = _
      rw [attachment_score_eq hG hleft hlL hc e, small_cycle_score hc3 hc7, htri.1]
      rw [Nat.cast_sub (by omega : 3 ≤ Fintype.card V)]
      norm_num [cycleScoreTable, n]
    have hvEq : b v = 2 * ((n : ℚ) - 3) := by
      change MostafaSpearmanGraph.betweenness G v = _
      rw [attachment_score_eq hG hright hlR hd f, small_cycle_score hd3 hd7, htri.2]
      rw [Nat.cast_sub (by omega : 3 ≤ Fintype.card V)]
      norm_num [cycleScoreTable, n]
    have hbad (q : V × V) (hq : q ∈ crossDegree u v) (hx : q.2 ∉ ends) :
        b q.1 < b q.2 := by
      obtain ⟨hq₁,hqu,hqv⟩ := mem_crossDegree.mp hq
      have hzc : q.2 ∉ c.support := fun hm =>
        hx (mem_union.mpr (Or.inl (mem_erase.mpr ⟨hqu,mem_onSide.mpr (c.mem_verts_toSubgraph.mpr hm)⟩)))
      have hzd : q.2 ∉ d.support := fun hm =>
        hx (mem_union.mpr (Or.inr (mem_erase.mpr ⟨hqv,mem_onSide.mpr (d.mem_verts_toSubgraph.mpr hm)⟩)))
      have hp := mem_connector_of_outside hG p hcd hcp hdp hcover hzc hzd
      have hgt := connector_score_gt hG p hp hqu hqv hn hc hd hcd hcp hdp hcover
      rcases hq₁ with he | he
      · simpa only [he,huEq] using hgt
      · simpa only [he,hvEq] using hgt
    obtain ⟨hC,hD⟩ := counts_of_uniform_scores (d := fun x : V => G.degree x) (b := b) huv hu hv htwo ends (by
      intro x hx
      have h := hendsmem hx
      simp [h.1,h.2]) hgood hbad
    have he : ends.card = 4 := by omega
    change C = _ at hC
    change D = _ at hD
    rw [he] at hC hD
    have hD' : D = 2 * (n - 6) := by omega
    have heq : 4 * D = (n - 6) * C := by
      rw [hD',hC]
      omega
    exact ⟨by omega,heq.le,⟨fun _ => htri,fun _ => heq⟩,fun _ => ⟨hC,hD'⟩⟩
  · let all := ({u,v} : Finset V) ×ˢ ends
    have hsubset : all ⊆ crossDegree u v := by
      intro q hq
      obtain ⟨h₁,h₂⟩ := mem_product.mp hq
      exact mem_crossDegree.mpr ⟨by simpa using h₁,hendsmem h₂⟩
    have hle : all.card ≤ C := concordant_ge_of_subset (d := fun x : V => G.degree x) (b := b) hu hv htwo all hsubset
      (fun q hq => hgood q (hsubset hq) (mem_product.mp hq).2)
    have hall : all.card = 2 * ends.card := by simp [all,huv]
    rw [hall,hends] at hle
    have hsum : 7 ≤ c.length + d.length := by
      by_contra! he
      exact htri ⟨by omega,by omega⟩
    have hlt := hStrict (by omega)
    exact ⟨by omega,hlt.le,⟨fun he => (hlt.ne he).elim,fun h => (htri h).elim⟩,
      fun h => (htri h).elim⟩

end
end MostafaBarbell
