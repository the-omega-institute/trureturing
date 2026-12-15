/- GID: D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLDegreeNine
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/VertexConnectivity/ShapeLDegreeNine
   mirror-E: none(waiver:no-computational-evidence)
   anchors: [mathlib/module/Mathlib.Combinatorics.Enumerative.DoubleCounting]
   utility: none
   digest: The minimum vertex connectivity at degree nine in shape L is at least five. -/

import D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLDegreeEight

/-!
# Vertex connectivity at degree nine in shape (L)

A hypothetical four-cut yields an atom with four labels and one missing neighbor
of a different label at each vertex. Counting edges with an endpoint that selects
the other endpoint's label contradicts internal edge transitivity.

[Bašić and Potočnik, §6](https://arxiv.org/html/2612.18646v1#S6.p2.1).
[Issue #44560](https://github.com/the-omega-institute/trureturing/issues/44560).
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.VertexConnectivity

open Finset SimpleGraph
open D5.S3.Combinatorics.Graph.MutualVisibility (vertexConnectivity)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable {U A : Finset V} [DecidableRel G.Adj]

private theorem atom_label_obstruction (hL : ShapeL G U) (hA : IsAtom G A)
    (hsub : A ⊆ U) (hsize : A.card = 12)
    (hboundary : ∀ z ∈ boundary G A, z ∉ U)
    (ht : ∀ z ∈ boundary G A, (A.bipartiteBelow G.Adj z).card = 3)
    (hr : ∀ v ∈ A, ((univ \ U).bipartiteAbove G.Adj v).card = 1)
    (hdegree : ∀ v ∈ A, (A.bipartiteAbove G.Adj v).card = 8) : False := by
  classical
  let label (v : V) := if hv : v ∈ A then (card_eq_one.mp (hr v hv)).choose else v
  have hlabel {v : V} (hv : v ∈ A) (z : V) :
      z = label v ↔ z ∉ U ∧ G.Adj v z := by
    have he : (univ \ U).bipartiteAbove G.Adj v = {label v} := by
      simpa only [label, dite_eq_left hv] using (card_eq_one.mp (hr v hv)).choose_spec
    have h := (mem_bipartiteAbove G.Adj (b := z) (t := univ \ U) (a := v))
    simpa only [he, mem_singleton, mem_sdiff, mem_univ, true_and] using h
  have hlabel_boundary {v : V} (hv : v ∈ A) : label v ∈ boundary G A := by
    obtain ⟨hU, hadj⟩ := (hlabel hv _).mp rfl
    exact mem_boundary.mpr ⟨fun h => hU (hsub h), v, hv, hadj⟩
  have hlabel_map (f : G ≃g G) {v : V} (hv : v ∈ A) (hfv : f v ∈ A) :
      label (f v) = f (label v) := by
    obtain ⟨hU, hadj⟩ := (hlabel hv _).mp rfl
    exact ((hlabel hfv _).mpr
      ⟨fun h => hU ((hL.preserves f _).mp h), f.map_adj_iff.mpr hadj⟩).symm
  let fiber (z : V) := A.filter (fun v => label v = z)
  have hfiber {z : V} (hz : z ∈ boundary G A) : (fiber z).card = 3 := by
    have hzU := hboundary z hz
    have he : fiber z = A.bipartiteBelow G.Adj z := by
      ext v
      simp only [fiber, mem_filter, mem_bipartiteBelow]
      exact and_congr_right fun hv => by
        rw [eq_comm, hlabel hv, and_iff_right hzU]
    rw [he, ht z hz]
  obtain ⟨x, hx⟩ := hA.1.1
  have hcross {v : V} (hv : v ∈ A) :
      ∃ w ∈ A, G.Adj v w ∧ label w ≠ label v := by
    by_contra! h
    have hle := card_le_card (show A.bipartiteAbove G.Adj v ⊆ fiber (label v) by
      intro w hw
      obtain ⟨hwA, hvw⟩ := (mem_bipartiteAbove G.Adj).mp hw
      exact mem_filter.mpr ⟨hwA, h w hwA hvw⟩)
    rw [hdegree v hv, hfiber (hlabel_boundary hv)] at hle
    omega
  obtain ⟨y, hy, hxy, hxyLabel⟩ := hcross hx
  have hne {v w : V} (hv : v ∈ A) (hw : w ∈ A) (hvw : G.Adj v w) :
      label w ≠ label v := by
    obtain ⟨f, h | h⟩ := hL.internal_trans (hsub hx) (hsub hy) (hsub hv) (hsub hw) hxy hvw
    · have h₁ := hlabel_map f hx (h.1.symm ▸ hv)
      have h₂ := hlabel_map f hy (h.2.symm ▸ hw)
      rw [h.1] at h₁
      rw [h.2] at h₂
      rw [h₁, h₂]
      exact fun he => hxyLabel (f.injective he)
    · have h₁ := hlabel_map f hx (h.1.symm ▸ hw)
      have h₂ := hlabel_map f hy (h.2.symm ▸ hv)
      rw [h.1] at h₁
      rw [h.2] at h₂
      rw [h₁, h₂]
      exact fun he => hxyLabel (f.injective he.symm)
  let missing (v : V) := (A \ fiber (label v)) \ (A.bipartiteAbove G.Adj v)
  have hmissing (v w : V) : w ∈ missing v ↔
      w ∈ A ∧ label w ≠ label v ∧ ¬ G.Adj v w := by
    simp only [missing, fiber, mem_sdiff, mem_filter, mem_bipartiteAbove]
    tauto
  have hmissing_one {v : V} (hv : v ∈ A) : (missing v).card = 1 := by
    have hNsub : A.bipartiteAbove G.Adj v ⊆ A \ fiber (label v) := by
      intro w hw
      obtain ⟨hwA, hvw⟩ := (mem_bipartiteAbove G.Adj).mp hw
      exact mem_sdiff.mpr ⟨hwA, fun h => hne hv hwA hvw (mem_filter.mp h).2⟩
    change ((A \ fiber (label v)) \ (A.bipartiteAbove G.Adj v)).card = 1
    rw [card_sdiff_of_subset hNsub, hdegree v hv,
      card_sdiff_of_subset (filter_subset _ _), hsize, hfiber (hlabel_boundary hv)]
  let R (v w : V) := G.Adj v w ∧ ∃ z ∈ missing v, label z = label w
  have hRcard {v : V} (hv : v ∈ A) : (A.bipartiteAbove R v).card = 2 := by
    obtain ⟨z, hz⟩ := card_eq_one.mp (hmissing_one hv)
    have hzM : z ∈ missing v := hz.symm ▸ mem_singleton_self z
    obtain ⟨hzA, hzLabel, hzAdj⟩ := (hmissing v z).mp hzM
    have he : A.bipartiteAbove R v = (fiber (label z)).erase z := by
      ext w
      simp only [R, mem_bipartiteAbove, hz, mem_singleton, exists_eq_left, fiber,
        mem_erase, mem_filter]
      constructor
      · rintro ⟨hw, hadj, hl⟩
        exact ⟨fun hwz => hzAdj (hwz ▸ hadj), hw, hl.symm⟩
      · rintro ⟨hwz, hw, hl⟩
        refine ⟨hw, ?_, hl.symm⟩
        by_contra hadj
        have hwM := (hmissing v w).mpr ⟨hw, hl.trans_ne hzLabel, hadj⟩
        rw [hz, mem_singleton] at hwM
        exact hwz hwM
    have hzf : z ∈ fiber (label z) := mem_filter.mpr ⟨hzA, rfl⟩
    rw [he, card_erase_of_mem hzf, hfiber (hlabel_boundary hzA)]
  have hRmap (f : G ≃g G) {v w : V} (hv : v ∈ A) (hw : w ∈ A)
      (hfv : f v ∈ A) (hfw : f w ∈ A) (h : R v w) : R (f v) (f w) := by
    obtain ⟨hadj, z, hz, he⟩ := h
    obtain ⟨hzA, hne, hn⟩ := (hmissing v z).mp hz
    have hfz := (atom_mem_iff_of_maps_vertex hA f hv hfv z).mpr hzA
    refine ⟨f.map_adj_iff.mpr hadj, f z, (hmissing _ _).mpr ⟨hfz, ?_, ?_⟩, ?_⟩
    · rw [hlabel_map f hzA hfz, hlabel_map f hv hfv]
      exact fun h => hne (f.injective h)
    · exact fun h => hn (f.map_adj_iff.mp h)
    · rw [hlabel_map f hzA hfz, hlabel_map f hw hfw, he]
  obtain ⟨w, hw⟩ : (A.bipartiteAbove R x).Nonempty := card_pos.mp (by rw [hRcard hx]; decide)
  obtain ⟨hwA, hxw⟩ := (mem_bipartiteAbove R).mp hw
  have hcover {v w : V} (hv : v ∈ A) (hw : w ∈ A) (hvw : G.Adj v w) :
      R v w ∨ R w v := by
    obtain ⟨f, ⟨hf₁, hf₂⟩ | ⟨hf₁, hf₂⟩⟩ :=
      hL.internal_trans (hsub hx) (hsub hwA) (hsub hv) (hsub hw) hxw.1 hvw
    · have himage := hRmap f hx hwA (hf₁.symm ▸ hv) (hf₂.symm ▸ hw) hxw
      exact Or.inl (by simpa only [hf₁, hf₂] using himage)
    · have himage := hRmap f hx hwA (hf₁.symm ▸ hw) (hf₂.symm ▸ hv) hxw
      exact Or.inr (by simpa only [hf₁, hf₂] using himage)
  have hIncoming {v : V} (hv : v ∈ A) : 6 ≤ (A.bipartiteBelow R v).card := by
    have hle := (card_le_card (show A.bipartiteAbove G.Adj v ⊆
        A.bipartiteAbove R v ∪ A.bipartiteBelow R v by
      intro w hw
      obtain ⟨hwA, hvw⟩ := (mem_bipartiteAbove G.Adj).mp hw
      rcases hcover hv hwA hvw with h | h
      · exact mem_union_left _ (mem_bipartiteAbove R |>.mpr ⟨hwA, h⟩)
      · exact mem_union_right _ (mem_bipartiteBelow R |>.mpr ⟨hwA, h⟩))).trans
        (card_union_le _ _)
    rw [hdegree v hv, hRcard hv] at hle
    omega
  have hsum := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := A) (t := A) R
  rw [sum_const_nat (fun _ hv => hRcard hv), hsize] at hsum
  have hle : (∑ _v ∈ A, (6 : ℕ)) ≤ ∑ v ∈ A, (A.bipartiteBelow R v).card :=
    sum_le_sum fun _ hv => hIncoming hv
  rw [sum_const_nat (fun _ _ => rfl), hsize, ← hsum] at hle
  omega

/-- Every finite connected nine-regular graph of shape (L) has vertex connectivity at least five. -/
theorem five_le_vertexConnectivity_of_degree_nine
    (hconn : G.Connected) (hreg : ∀ v, G.degree v = 9) (hL : ShapeL G U) :
    5 ≤ vertexConnectivity G := by
  have hmin : 3 ≤ Nat.minFac 9 := by
    have hprime : Nat.Prime (Nat.minFac 9) := Nat.minFac_prime (by decide)
    have hne : Nat.minFac 9 ≠ 2 := fun h => (by decide : ¬ 2 ∣ 9)
      ((Nat.minFac_eq_two_iff 9).mp h)
    have := hprime.two_le
    omega
  have hfour := (Nat.succ_le_succ hmin).trans
    (minFac_add_one_le_vertexConnectivity (d := 9) (by decide) (by decide) hconn hreg hL)
  by_contra! hfail
  have hκ : vertexConnectivity G = 4 := by omega
  have hlt : vertexConnectivity G < 9 := by omega
  obtain ⟨A, hA⟩ := exists_atom_of_vertexConnectivity_lt_degree hreg hconn.nonempty hlt
  obtain ⟨a, ha⟩ := hA.1.1
  have hsize := degree_le_card_erase_add_boundary (G := G) ha
  rw [hreg, hA.1.2.2, hκ] at hsize
  obtain ⟨r, t, k, hr, hk, hd, hcount, hsub, hboundary, ht, hr_const⟩ :=
    atom_crossing_counts hL hconn hreg (by omega) hlt hA (by omega)
  rw [hκ] at hcount
  have ht_le : t ≤ 4 := by have := Nat.mul_le_mul_right t hk; omega
  have hk_le : k ≤ 9 := by
    have ht_pos : 1 ≤ t := by by_contra! h; interval_cases t; simp at hd
    have := Nat.mul_le_mul_left k ht_pos
    omega
  have ht_eq : t = 3 := by
    have hmul := Nat.le_mul_of_pos_right A.card hr
    interval_cases t <;> simp_all only [Nat.mul_zero, Nat.mul_one] <;> omega
  have hr_eq : r = 1 := by
    by_contra! h
    have := Nat.mul_le_mul_left A.card (show 2 ≤ r by omega)
    rw [Nat.mul_comm A.card 2] at this
    have hdegree_size :=
      (card_le_card (neighborFinset_subset_erase_union_crossing hboundary ha)).trans
        (card_union_le _ _)
    rw [card_neighborFinset_eq_degree, hreg, card_erase_of_mem ha, hr_const a ha] at hdegree_size
    have hr_le : r ≤ 2 := by
      by_contra! hn
      have := Nat.mul_le_mul_left A.card hn
      rw [Nat.mul_comm A.card 3] at this
      omega
    omega
  have ha_eq : A.card = 12 := by simpa [hr_eq, ht_eq] using hcount
  exact atom_label_obstruction hL hA hsub ha_eq hboundary (fun z hz => (ht z hz).trans ht_eq)
    (fun v hv => (hr_const v hv).trans hr_eq)
    (fun v hv => by simpa [hr_eq] using
      atom_internal_degree_of_crossing hreg hsub hboundary hr_const v hv)

end D5.S3.Combinatorics.Graph.VertexConnectivity
