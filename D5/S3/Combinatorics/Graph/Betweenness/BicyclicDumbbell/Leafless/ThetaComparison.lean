/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leafless/ThetaComparison
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leafless/LeaflessIsomorphism
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Compare theta graph scores along its three branches. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Leafless.ThetaGeometry
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Leafless.ThetaTransport
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Leafless.ThetaCount

open SimpleGraph Finset MostafaTwoBranches MostafaPerfectReversal
open scoped Sym2

namespace MostafaTheta

noncomputable section

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}

local notation "B" => MostafaSpearmanGraph.betweenness G

/-- A reflected bypassed path whose first internal vertex is strictly below its
branch vertex has every interior vertex strictly below both branch vertices. -/
theorem betweenness_interior_lt_of_first_of_reflection (hG : G.Connected)
    {p : G.Walk u v} (hp : p.IsPath) (hlen : 2 ≤ p.length)
    (hdeg : ∀ j, 0 < j → j < p.length → G.degree (p.getVert j) = 2)
    (q : G.Walk u v) (havoid : ∀ j, 0 < j → j < p.length → p.getVert j ∉ q.support)
    (e : G ≃g G) (he : ∀ j, j ≤ p.length → e (p.getVert j) = p.getVert (p.length - j))
    (hfirst : B p.snd < B u) {i : ℕ} (hi : 0 < i) (hil : i < p.length) :
    B (p.getVert i) < B u ∧ B (p.getVert i) < B v := by
  have heq : B u = B v := by
    have h := MostafaWedge.native_iso e u
    have hu : e u = v := by simpa using he 0 (Nat.zero_le _)
    simpa only [hu] using h
  suffices hlt : B (p.getVert i) < B u by exact ⟨hlt, heq ▸ hlt⟩
  have hfront (j : ℕ) (hj : 0 < j) (hj2 : 2 * j ≤ p.length) :
      B (p.getVert j) < B u := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases h0 : j = 0
      · subst j
        exact hfirst
      · have hle := betweenness_next_le_of_reflection hG hp hlen hdeg q havoid e he
          (i := j) (by omega) (by omega)
        exact hle.trans_lt (ih (by omega) (by omega))
  by_cases h : 2 * i ≤ p.length
  · exact hfront i hi h
  · have hsymm : B (p.getVert i) = B (p.getVert (p.length - i)) := by
      simpa only [he i hil.le] using MostafaWedge.native_iso e (p.getVert i)
    rw [hsymm]
    exact hfront _ (by omega) (by omega)

/-- Endpoint strictness on an actual theta path when its two other paths do
not have lengths one and two. -/
theorem theta_path_first_strict
    (P : Fin 3 → G.Path u v)
    (hmeet : ∀ k l, k ≠ l → ∀ x, x ∈ (P k).val.support → x ∈ (P l).val.support →
      x = u ∨ x = v)
    (hdisj : ∀ k l, k ≠ l → Disjoint (P k).val.edgeSet (P l).val.edgeSet)
    (hcover : ∀ e ∈ G.edgeSet, ∃ k, e ∈ (P k).val.edgeSet)
    (hG : G.Connected) (huv : u ≠ v)
    (htwo : ∀ x, x ≠ u → x ≠ v → G.degree x = 2)
    (e : G ≃g G)
    (he : ∀ k i, i ≤ (P k).val.length →
      e ((P k).val.getVert i) = (P k).val.getVert ((P k).val.length - i))
    {k l m : Fin 3} (hkl : k ≠ l) (hkm : k ≠ m) (hlm : l ≠ m)
    (hlen : 2 ≤ (P k).val.length)
    (h12 : ¬ ((P l).val.length = 1 ∧ (P m).val.length = 2))
    (h21 : ¬ ((P m).val.length = 1 ∧ (P l).val.length = 2)) :
    B (P k).val.snd < B u := by
  let p := (P k).val
  change 2 ≤ p.length at hlen
  have hp := (P k).property
  have hdeg (i : ℕ) (hi : 0 < i) (hil : i < p.length) :
      G.degree (p.getVert i) = 2 :=
    htwo _ (getVert_ne_start_of_index hp hi hil.le) (getVert_ne_end_of_index hp hil)
  have hT := traffic_le_reverse_of_reflection hG hp hlen hdeg (P l).val
    (interior_avoids_other (hmeet k l hkl)) e
    (by simpa using he k 0 (Nat.zero_le _))
    (he k 1 (show 1 ≤ p.length by omega))
  have hne {a b : Fin 3} (hab : a ≠ b) : (P a).val.snd ≠ (P b).val.snd := by
    intro heq
    apply Set.disjoint_left.mp (hdisj a b hab) (first_edge_mem huv (P a).val)
    rw [heq]
    exact first_edge_mem huv (P b).val
  exact betweenness_lt_of_traffic_le_of_nonadjacent_neighbors G
    (p.adj_snd (Walk.not_nil_of_ne huv)) (hdeg 1 (by omega) (by omega)) hT
    ((P l).val.adj_snd (Walk.not_nil_of_ne huv)) ((P m).val.adj_snd (Walk.not_nil_of_ne huv))
    (hne hkl.symm) (hne hkm.symm) (hne hlm)
    (not_adj_first_of_not_one_two P hmeet hdisj hcover huv hlm h12 h21)

/-- No triangle arises in this theta length pattern. Every vertex of degree
two is then strictly below both branch vertices. -/
theorem theta_all_interior_strict_of_no_one_two
    (hG : G.Connected) (huv : u ≠ v)
    (htwo : ∀ x, x ≠ u → x ≠ v → G.degree x = 2)
    (P : Fin 3 → G.Path u v)
    (hmeet : ∀ k l, k ≠ l → ∀ x, x ∈ (P k).val.support → x ∈ (P l).val.support →
      x = u ∨ x = v)
    (hdisj : ∀ k l, k ≠ l → Disjoint (P k).val.edgeSet (P l).val.edgeSet)
    (hcover : ∀ e ∈ G.edgeSet, ∃ k, e ∈ (P k).val.edgeSet)
    (h12 : ∀ k l : Fin 3, k ≠ l → ¬ ((P k).val.length = 1 ∧ (P l).val.length = 2))
    {x : V} (hxu : x ≠ u) (hxv : x ≠ v) :
    B x < B u ∧ B x < B v := by
  obtain ⟨k, i, hil, hix⟩ := vertex_on_path_family P hcover hG huv x
  let p := (P k).val
  have hi : 0 < i := by
    by_contra! h
    have h0 : i = 0 := by omega
    exact hxu (by simpa [h0] using hix.symm)
  have hi' : i < p.length := by
    apply lt_of_le_of_ne hil
    intro h
    exact hxv (by simpa [h] using hix.symm)
  have hlen : 2 ≤ p.length := by omega
  have hk : ∃ l m : Fin 3, k ≠ l ∧ k ≠ m ∧ l ≠ m := by
    fin_cases k
    · exact ⟨1, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 1, by decide, by decide, by decide⟩
  obtain ⟨l, m, hkl, hkm, hlm⟩ := hk
  obtain ⟨e, he⟩ := exists_path_family_reflection P hmeet hcover hG huv
  have hfirst := theta_path_first_strict P hmeet hdisj hcover hG huv htwo e he
    hkl hkm hlm hlen (h12 l m hlm) (h12 m l hlm.symm)
  have hdeg (j : ℕ) (hj : 0 < j) (hjl : j < p.length) :
      G.degree (p.getVert j) = 2 :=
    htwo _ (getVert_ne_start_of_index (P k).property hj hjl.le)
      (getVert_ne_end_of_index (P k).property hjl)
  rw [← hix]
  exact betweenness_interior_lt_of_first_of_reflection hG (P k).property hlen hdeg
    (P l).val (interior_avoids_other (hmeet k l hkl)) e (he k) hfirst hi hi'

/-- If no length-one path is paired with a length-two path, every unequal-degree
pair of a theta graph is concordant. -/
theorem theta_concordant_ge_ten_of_no_one_two [LinearOrder V]
    (hG : G.Connected) (huv : u ≠ v) (hu : G.degree u = 3) (hv : G.degree v = 3)
    (htwo : ∀ x, x ≠ u → x ≠ v → G.degree x = 2) (hn : 10 ≤ Fintype.card V)
    (P : Fin 3 → G.Path u v)
    (hmeet : ∀ k l, k ≠ l → ∀ x, x ∈ (P k).val.support → x ∈ (P l).val.support →
      x = u ∨ x = v)
    (hdisj : ∀ k l, k ≠ l → Disjoint (P k).val.edgeSet (P l).val.edgeSet)
    (hcover : ∀ e ∈ G.edgeSet, ∃ k, e ∈ (P k).val.edgeSet)
    (h12 : ∀ k l : Fin 3, k ≠ l → ¬ ((P k).val.length = 1 ∧ (P l).val.length = 2)) :
    10 ≤ concordant (fun x => G.degree x) B := by
  let L := (univ : Finset V) \ {u, v}
  have hL : L.card = Fintype.card V - 2 := by
    rw [show L = _ from rfl, card_sdiff_of_subset (subset_univ _), card_univ]
    simp [huv]
  refine ten_le_concordant_of_five_lower G huv hu hv htwo L (by omega) ?_
  intro x hx
  have hne : x ≠ u ∧ x ≠ v := by simpa [L] using hx
  exact ⟨hne.1, hne.2, theta_all_interior_strict_of_no_one_two hG huv htwo P
    hmeet hdisj hcover h12 hne.1 hne.2⟩

end
end MostafaTheta
