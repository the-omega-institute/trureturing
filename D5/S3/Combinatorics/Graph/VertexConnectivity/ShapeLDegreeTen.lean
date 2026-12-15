/- GID: D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLDegreeTen
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/VertexConnectivity/ShapeLDegreeTen
   mirror-E: none(waiver:no-computational-evidence)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.DegreeSum]
   utility: none
   digest: The minimum vertex connectivity at degree ten in shape L equals six. -/

import D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLDegreeEight
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Vertex connectivity at degree ten in shape (L)

This settles degree ten in
[Bašić and Potočnik, §6](https://arxiv.org/html/2612.18646v1#S6.p2.1)
([issue #44503](https://github.com/the-omega-institute/trureturing/issues/44503)).
-/

set_option autoImplicit false

universe u

namespace D5.S3.Combinatorics.Graph.VertexConnectivity

open Finset SimpleGraph
open D5.S3.Combinatorics.Graph.MutualVisibility (Separates connectivity_le_cut vertexConnectivity)
open D5.S3.Combinatorics.Graph.RemovableMatching.CompleteJoin (completeJoin)

section Atom

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable {U A : Finset V} [DecidableRel G.Adj]

private theorem degreeTen_atom_cases {κ a r t k : ℕ}
    (hκ₁ : 3 ≤ κ) (hκ₂ : κ ≤ 5) (ha : 6 ≤ a) (hr : 0 < r)
    (hk : 2 ≤ k) (hd : 10 = k * t) (hcount : a * r = κ * t)
    (hdegree : 10 ≤ a - 1 + r) :
    (κ = 3 ∧ a = 15 ∧ r = 1 ∧ t = 5) ∨
    (κ = 4 ∧ a = 20 ∧ r = 1 ∧ t = 5) ∨
    (κ = 4 ∧ a = 10 ∧ r = 2 ∧ t = 5) ∨
    (κ = 5 ∧ a = 10 ∧ r = 1 ∧ t = 2) ∨
    (κ = 5 ∧ a = 25 ∧ r = 1 ∧ t = 5) := by
  have ht₁ : 0 < t := by
    by_contra! ht
    have : t = 0 := by omega
    simp [this] at hd
  have ht₂ : t ≤ 5 := by
    have h := Nat.mul_le_mul_right t hk
    omega
  have hcross : a * r ≤ 25 := by
    rw [hcount]
    exact (Nat.mul_le_mul_right t hκ₂).trans (Nat.mul_le_mul_left 5 ht₂)
  have hr₂ : r ≤ 4 := by
    by_contra! h
    have := Nat.mul_le_mul_left a h
    rw [Nat.mul_comm a 5] at this
    omega
  interval_cases r <;> interval_cases t <;> interval_cases κ <;>
    simp only [Nat.mul_comm a, Nat.mul_comm k] at hcount hd <;> omega

omit [Fintype V] [DecidableEq V] in
private theorem even_card_of_internal_degree_nine
    (hdegree : ∀ v ∈ A, (A.bipartiteAbove G.Adj v).card = 9) : Even A.card := by
  classical
  have hinduced (v : (A : Set V)) : (G.induce (A : Set V)).degree v = 9 := by
    have heq : ((G.induce (A : Set V)).neighborFinset v).map (.subtype (· ∈ (A : Set V))) =
        A.bipartiteAbove G.Adj v.val := by
      ext x
      simp only [mem_map, mem_neighborFinset, mem_bipartiteAbove]
      constructor
      · rintro ⟨⟨y, hy⟩, hadj, rfl⟩
        exact ⟨hy, hadj⟩
      · rintro ⟨hx, hadj⟩
        exact ⟨⟨x, hx⟩, hadj, rfl⟩
    have hcard := congrArg Finset.card heq
    rwa [card_map, card_neighborFinset_eq_degree, hdegree _ v.property] at hcard
  have h := (G.induce (A : Set V)).even_card_odd_degree_vertices
  simpa [hinduced, show Odd (9 : ℕ) by decide] using h

omit [Fintype V] in
/-- In a pair of five-element parts, a cubic relation cannot have each left stabilizer
transitive on its three right neighbors. The stabilizer is required to preserve both parts. -/
private theorem cubic_parts_obstruction {L R : Finset V} (hL : L.card = 5) (hR : R.card = 5)
    (hleft : ∀ x ∈ L, (R.bipartiteAbove G.Adj x).card = 3)
    (hright : ∀ y ∈ R, (L.bipartiteBelow G.Adj y).card = 3)
    (htrans : ∀ x ∈ L, ∀ y ∈ R.bipartiteAbove G.Adj x, ∀ z ∈ R.bipartiteAbove G.Adj x,
      ∃ f : G ≃g G, f x = x ∧ f y = z ∧
        (∀ a, f a ∈ L ↔ a ∈ L) ∧ (∀ b, f b ∈ R ↔ b ∈ R)) : False := by
  classical
  let P (a b : V) := ¬ G.Adj a b
  let C (a : V) := R.bipartiteAbove P a
  let B (b : V) := L.bipartiteBelow P b
  have hC {x : V} (hx : x ∈ L) : (C x).card = 2 := by
    have h := card_filter_add_card_filter_not (s := R) (G.Adj x)
    change (R.bipartiteAbove G.Adj x).card + (C x).card = R.card at h
    rw [hleft x hx, hR] at h
    omega
  have hB {b : V} (hb : b ∈ R) : (B b).card = 2 := by
    have h := card_filter_add_card_filter_not (s := L) (G.Adj · b)
    change (L.bipartiteBelow G.Adj b).card + (B b).card = L.card at h
    rw [hright b hb, hL] at h
    omega
  have hCsub (x : V) : C x ⊆ R := filter_subset _ _
  have htwin {x : V} (hx : x ∈ L) : ∃ a ∈ L.erase x, C a = C x := by
    by_contra! hno
    let S := R.bipartiteAbove G.Adj x
    let D := (L.erase x).filter fun a => ∃ b ∈ C x, P a b
    have hDx {a : V} (ha : a ∈ D) : ((C x).bipartiteAbove P a).card = 1 := by
      obtain ⟨haL, b, hb, hab⟩ := mem_filter.mp ha
      have hsub : (C x).bipartiteAbove P a ⊆ C a := fun c hc =>
        let ⟨hc', hac⟩ := (mem_bipartiteAbove P).mp hc
        (mem_bipartiteAbove P).mpr ⟨hCsub x hc', hac⟩
      have hpos : 0 < ((C x).bipartiteAbove P a).card :=
        card_pos.mpr ⟨b, (mem_bipartiteAbove P).mpr ⟨hb, hab⟩⟩
      have hlt : ((C x).bipartiteAbove P a).card < 2 := by
        by_contra! hge
        have he₁ := eq_of_subset_of_card_le hsub ((hC (mem_erase.mp haL).2).trans_le hge)
        have he₂ := eq_of_subset_of_card_le (filter_subset (P a) (C x)) ((hC hx).trans_le hge)
        exact hno a haL (he₁.symm.trans he₂)
      omega
    have hcol {b : V} (hb : b ∈ C x) : (D.bipartiteBelow P b).card = 1 := by
      have he : D.bipartiteBelow P b = (B b).erase x := by
        ext a
        simp only [D, B, mem_bipartiteBelow, mem_filter, mem_erase]
        exact ⟨fun ⟨⟨⟨hne, ha⟩, _⟩, hab⟩ => ⟨hne, ha, hab⟩,
          fun ⟨hne, ha, hab⟩ => ⟨⟨⟨hne, ha⟩, b, hb, hab⟩, hab⟩⟩
      have hxB : x ∈ B b := (mem_bipartiteBelow P).mpr ⟨hx, ((mem_bipartiteAbove P).mp hb).2⟩
      rw [he, card_erase_of_mem hxB, hB (hCsub x hb)]
    have hD := card_mul_eq_card_mul P (fun _ ha => hDx ha) (fun _ hb => hcol hb)
    rw [mul_one, mul_one, hC hx] at hD
    have hDS {a : V} (ha : a ∈ D) : (S.bipartiteAbove P a).card = 1 := by
      have split := card_filter_add_card_filter_not (s := C a) (fun b => G.Adj x b)
      have heS : (C a).filter (G.Adj x) = S.bipartiteAbove P a := by
        ext b
        simp only [C, S, mem_bipartiteAbove, mem_filter]
        tauto
      have heC : (C a).filter (fun b => ¬ G.Adj x b) = (C x).bipartiteAbove P a := by
        ext b
        simp only [C, P, mem_bipartiteAbove, mem_filter]
        tauto
      have haL := (mem_erase.mp (mem_filter.mp ha).1).2
      rw [heS, heC, hDx ha, hC haL] at split
      omega
    have hS : S.card = 3 := hleft x hx
    obtain ⟨y, hy⟩ : S.Nonempty := card_pos.mp (by rw [hS]; decide)
    have huniform {z : V} (hz : z ∈ S) :
        (D.bipartiteBelow P z).card = (D.bipartiteBelow P y).card := by
      obtain ⟨f, hfx, hfz, hfL, hfR⟩ := htrans x hx z hz y hy
      have hmapC (b : V) : f b ∈ C x ↔ b ∈ C x := by
        simp only [C, P, mem_bipartiteAbove, hfR]
        rw [← hfx, f.map_adj_iff, hfx]
      have hmapD (a : V) : f a ∈ D ↔ a ∈ D := by
        simp only [D, mem_filter, mem_erase, hfL]
        rw [← hfx, f.injective.ne_iff, hfx]
        refine and_congr_right fun _ => ⟨?_, ?_⟩
        · rintro ⟨c, hc, hac⟩
          refine ⟨f.symm c, (hmapC _).mp (by simpa using hc), ?_⟩
          exact fun h => hac (by simpa using (f.map_adj_iff.mpr h))
        · rintro ⟨c, hc, hac⟩
          exact ⟨f c, (hmapC _).mpr hc, fun h => hac (f.map_adj_iff.mp h)⟩
      apply card_equiv f.toEquiv
      intro a
      simp only [mem_bipartiteBelow]
      change (a ∈ D ∧ P a z) ↔ f a ∈ D ∧ P (f a) y
      rw [hmapD, ← hfz]
      simp only [P, f.map_adj_iff]
    have hcount := card_mul_eq_card_mul P (fun _ ha => hDS ha) (fun _ hz => huniform hz)
    rw [hD, mul_one, hS] at hcount
    omega
  have hfiber {Cx : Finset V} (hCx : Cx ∈ L.image C) :
      (L.filter fun a => C a = Cx).card = 2 := by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hCx
    obtain ⟨a, ha, he⟩ := htwin hx
    obtain ⟨b, hb⟩ : (C x).Nonempty := card_pos.mp (by rw [hC hx]; decide)
    have hf : ({x, a} : Finset V) ⊆ L.filter (fun v => C v = C x) := by
      intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact mem_filter.mpr ⟨hx, rfl⟩
      · exact mem_filter.mpr ⟨(mem_erase.mp ha).2, he⟩
    have hfB : L.filter (fun v => C v = C x) ⊆ B b := by
      intro v hv
      obtain ⟨hvL, hvEq⟩ := mem_filter.mp hv
      exact (mem_bipartiteBelow P).mpr ⟨hvL, ((mem_bipartiteAbove P).mp (hvEq.symm ▸ hb)).2⟩
    have h₂ : ({x, a} : Finset V).card = 2 := card_eq_two.mpr ⟨x, a, (mem_erase.mp ha).1.symm, rfl⟩
    exact le_antisymm ((card_le_card hfB).trans_eq (hB (hCsub x hb)))
      (h₂.symm.trans_le (card_le_card hf))
  have hcount := card_eq_sum_card_image C L
  rw [sum_const_nat (fun _ hb => hfiber hb), hL] at hcount
  omega

private theorem four_label_obstruction (hL : ShapeL G U) (hA : IsAtom G A) (hsub : A ⊆ U)
    (hboundary : (boundary G A).card = 4)
    (houtside : ∀ z ∈ boundary G A, z ∉ U)
    (ht : ∀ z ∈ boundary G A, (A.bipartiteBelow G.Adj z).card = 5)
    (hr : ∀ v ∈ A, ((univ \ U).bipartiteAbove G.Adj v).card = 1)
    (hdegree : ∀ v ∈ A, (A.bipartiteAbove G.Adj v).card = 9) : False := by
  classical
  let label (v : V) := if hv : v ∈ A then (card_eq_one.mp (hr v hv)).choose else v
  let part (z : V) := A.bipartiteBelow G.Adj z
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
  have hpart {z v : V} (hz : z ∈ boundary G A) : v ∈ part z ↔ v ∈ A ∧ label v = z := by
    simp only [part, mem_bipartiteBelow]
    refine and_congr_right fun hv => ?_
    exact ⟨fun hadj => ((hlabel hv z).mpr ⟨houtside z hz, hadj⟩).symm,
      fun he => ((hlabel hv z).mp he.symm).2⟩
  have hmem (f : G ≃g G) {x : V} (hx : x ∈ A) (hfx : f x ∈ A) (v : V) :
      f v ∈ A ↔ v ∈ A := by
    have he := (hA.map f).eq_of_inter_nonempty hA
      ⟨f x, mem_inter.mpr ⟨mem_map.mpr ⟨x, hx, rfl⟩, hfx⟩⟩
    conv_lhs => rw [← he]
    rw [mem_map]
    exact ⟨fun ⟨w, hw, hwv⟩ => f.injective hwv ▸ hw, fun hv => ⟨v, hv, rfl⟩⟩
  have hpart_map (f : G ≃g G) {x : V} (hx : x ∈ A) (hfx : f x ∈ A) (v z : V) :
      f v ∈ part (f z) ↔ v ∈ part z := by
    simp only [part, mem_bipartiteBelow]
    rw [hmem f hx hfx, f.map_adj_iff]
  have harc {x y v w : V} (hx : x ∈ A) (hy : y ∈ A) (hv : v ∈ A) (hw : w ∈ A)
      (hxy : G.Adj x y) (hvw : G.Adj v w) : ∃ f : G ≃g G, f x = v ∧ f y = w :=
    atom_internal_arc_trans_of_odd (by decide) hL hA hsub hdegree hx hy hv hw hxy hvw
  have hfiber {x z : V} (hx : x ∈ A) (hz : z ∈ boundary G A) (hne : z ≠ label x) :
      ((part z).bipartiteAbove G.Adj x).card = 3 := by
    let N := A.bipartiteAbove G.Adj x
    have hN : N.card = 9 := hdegree x hx
    obtain ⟨y, hy, hne_y⟩ : ∃ y ∈ N, label y ≠ label x := by
      by_contra! hall
      have hsubN : N ⊆ part (label x) := fun y hy =>
        (hpart (hlabel_boundary hx)).mpr ⟨((mem_bipartiteAbove G.Adj).mp hy).1, hall y hy⟩
      have hcard := card_le_card hsubN
      rw [hN, ht _ (hlabel_boundary hx)] at hcard
      omega
    obtain ⟨hyA, hxy⟩ := (mem_bipartiteAbove G.Adj).mp hy
    let labels := N.image label
    have hlabSub : labels ⊆ (boundary G A).erase (label x) := by
      intro w hw
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hw
      obtain ⟨hvA, hxv⟩ := (mem_bipartiteAbove G.Adj).mp hv
      obtain ⟨f, hfx, hfy⟩ := harc hx hyA hx hvA hxy hxv
      have hfix := hlabel_map f hx (hfx.symm ▸ hx)
      have hmap := hlabel_map f hyA (hfy.symm ▸ hvA)
      rw [hfx] at hfix
      rw [hfy] at hmap
      exact mem_erase.mpr ⟨fun he => hne_y (f.injective (hmap.symm.trans (he.trans hfix))),
        hlabel_boundary hvA⟩
    have hfilter {w : V} (hw : w ∈ boundary G A) :
        N.filter (fun v => label v = w) = (part w).bipartiteAbove G.Adj x := by
      ext v
      simp only [N, mem_filter, mem_bipartiteAbove, hpart hw]
      tauto
    let size := ((part (label y)).bipartiteAbove G.Adj x).card
    have hsize_le : size ≤ 5 := (card_le_card (filter_subset _ _)).trans_eq (ht _ (hlabel_boundary hyA))
    have huniform {w : V} (hw : w ∈ labels) :
        (N.filter (fun v => label v = w)).card = size := by
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hw
      obtain ⟨hvA, hxv⟩ := (mem_bipartiteAbove G.Adj).mp hv
      obtain ⟨f, hfx, hfy⟩ := harc hx hyA hx hvA hxy hxv
      have he := hlabel_map f hyA (hfy.symm ▸ hvA)
      rw [hfy] at he
      rw [hfilter (hlabel_boundary hvA)]
      symm
      apply card_equiv f.toEquiv
      intro a
      simp only [mem_bipartiteAbove]
      change (a ∈ part (label y) ∧ G.Adj x a) ↔ f a ∈ part (label v) ∧ G.Adj x (f a)
      rw [he, hpart_map f hx (hfx.symm ▸ hx), ← hfx, f.map_adj_iff, hfx]
    have hsum := card_eq_sum_card_image label N
    change N.card = ∑ w ∈ labels, (N.filter (fun v => label v = w)).card at hsum
    rw [sum_const_nat (fun _ hw => huniform hw), hN] at hsum
    have hpos : 0 < labels.card := card_pos.mpr ⟨label y, mem_image_of_mem label hy⟩
    have hle := card_le_card hlabSub
    have htarget : ((boundary G A).erase (label x)).card = 3 := by
      rw [card_erase_of_mem (hlabel_boundary hx), hboundary]
    rw [htarget] at hle
    have hcounts : labels.card = 3 ∧ size = 3 := by
      generalize labels.card = m at hpos hle hsum ⊢
      interval_cases m <;> omega
    have he := eq_of_subset_of_card_le hlabSub (htarget.trans_le hcounts.1.ge)
    have hzL : z ∈ labels := he ▸ mem_erase.mpr ⟨hne, hz⟩
    rw [← hfilter hz, huniform hzL, hcounts.2]
  obtain ⟨s, hs, t, ht', hst⟩ := one_lt_card.mp (show 1 < (boundary G A).card by omega)
  apply cubic_parts_obstruction (G := G) (L := part s) (R := part t) (ht s hs) (ht t ht')
  · intro x hx
    obtain ⟨hxA, hlx⟩ := (hpart hs).mp hx
    exact hfiber hxA ht' (by simpa [hlx] using hst.symm)
  · intro y hy
    obtain ⟨hyA, hly⟩ := (hpart ht').mp hy
    have he : (part s).bipartiteBelow G.Adj y = (part s).bipartiteAbove G.Adj y := by
      ext a
      simp only [mem_bipartiteAbove, mem_bipartiteBelow]
      exact and_congr_right fun _ => G.adj_comm a y
    rw [he]
    exact hfiber hyA hs (by simpa [hly] using hst)
  · intro x hx y hy z hz
    obtain ⟨hxA, hlx⟩ := (hpart hs).mp hx
    obtain ⟨hyP, hxy⟩ := (mem_bipartiteAbove G.Adj).mp hy
    obtain ⟨hzP, hxz⟩ := (mem_bipartiteAbove G.Adj).mp hz
    obtain ⟨hyA, hly⟩ := (hpart ht').mp hyP
    obtain ⟨hzA, hlz⟩ := (hpart ht').mp hzP
    obtain ⟨f, hfx, hfy⟩ := harc hxA hyA hxA hzA hxy hxz
    have hfs := hlabel_map f hxA (hfx.symm ▸ hxA)
    have hft := hlabel_map f hyA (hfy.symm ▸ hzA)
    rw [hfx, hlx] at hfs
    rw [hfy, hlz, hly] at hft
    refine ⟨f, hfx, hfy,
      ?_, ?_⟩
    · intro a
      simpa only [← hfs] using hpart_map f hxA (hfx.symm ▸ hxA) a s
    · intro b
      simpa only [← hft] using hpart_map f hxA (hfx.symm ▸ hxA) b t

/-- Every finite connected 10-regular graph of shape (L) has vertex connectivity at least six. -/
theorem six_le_vertexConnectivity_of_degree_ten
    (hconn : G.Connected) (hreg : ∀ v, G.degree v = 10) (hL : ShapeL G U) :
    6 ≤ vertexConnectivity G := by
  have hthree : 3 ≤ vertexConnectivity G :=
    minFac_add_one_le_vertexConnectivity (d := 10) (by decide) (by decide) hconn hreg hL
  by_contra! hfail
  have hκ : vertexConnectivity G ≤ 5 := by omega
  have hlt : vertexConnectivity G < 10 := by omega
  obtain ⟨A, hA⟩ := exists_atom_of_vertexConnectivity_lt_degree hreg hconn.nonempty hlt
  obtain ⟨a, ha⟩ := hA.1.1
  have hsize := degree_le_card_erase_add_boundary (G := G) ha
  rw [hreg, hA.1.2.2] at hsize
  obtain ⟨r, t, k, hr, hk, hd, hcount, hsub, hboundary, ht, hr_const⟩ :=
    atom_crossing_counts hL hconn hreg (by omega) hlt hA (by omega)
  have hdegree_size : 10 ≤ A.card - 1 + r := by
    have h := (card_le_card (neighborFinset_subset_erase_union_crossing hboundary ha)).trans
      (card_union_le _ _)
    rwa [card_neighborFinset_eq_degree, hreg, card_erase_of_mem ha, hr_const a ha] at h
  have hcases := degreeTen_atom_cases hthree hκ (by omega) hr hk hd hcount hdegree_size
  have hinternal := atom_internal_degree_of_crossing hreg hsub hboundary hr_const
  have hodd (hr₁ : r = 1) (hodd : ¬ Even A.card) : False :=
    hodd (even_card_of_internal_degree_nine (by simpa only [hr₁] using hinternal))
  rcases hcases with ⟨_, ha₁₅, hr₁, _⟩ | ⟨hκ₄, _, hr₁, ht₅⟩ | ⟨hκ₄, ha₁₀, hr₂, ht₅⟩ |
      ⟨_, ha₁₀, hr₁, ht₂⟩ | ⟨_, ha₂₅, hr₁, _⟩
  · exact hodd hr₁ (by rw [ha₁₅]; decide)
  · exact four_label_obstruction hL hA hsub (hA.1.2.2.trans hκ₄) hboundary
      (fun z hz => (ht z hz).trans ht₅) (fun v hv => (hr_const v hv).trans hr₁)
      (by simpa only [hr₁] using hinternal)
  · exact atom_two_label_obstruction_of_counts hL hsub (n := 8) (t := 5) ha₁₀ (by decide)
      (by rw [hA.1.2.2, hκ₄, ha₁₀]; decide) rfl
      (fun z hz => (ht z hz).trans ht₅) (fun v hv => (hr_const v hv).trans hr₂)
      (by simpa only [hr₂] using hinternal)
  · exact atom_clique_obstruction hL hreg hA ha₁₀ (by omega) (by omega)
      hsub hboundary ht (fun v hv => (hr_const v hv).trans hr₁)
  · exact hodd hr₁ (by rw [ha₂₅]; decide)

end Atom

end D5.S3.Combinatorics.Graph.VertexConnectivity
