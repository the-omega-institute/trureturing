/- GID: D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLDegreeEight
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/VertexConnectivity/ShapeLDegreeEight
   mirror-E: none(waiver:no-computational-evidence)
   anchors: [mathlib/module/Mathlib.Combinatorics.Enumerative.DoubleCounting]
   utility: none
   digest: The minimum vertex connectivity at degree eight in shape L equals five. -/

import D5.S3.Combinatorics.Graph.RemovableMatching.CompleteJoin
import D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeL

/-!
# Vertex connectivity at degree eight in shape (L)

Atom counts and internal-edge transitivity exclude cuts of size three and four.
The complete join of two disjoint copies of `K₄` with five independent vertices
attains connectivity five. This settles degree eight in
[Bašić and Potočnik, §6](https://arxiv.org/html/2612.18646v1#S6.p2.1)
([issue #44468](https://github.com/the-omega-institute/trureturing/issues/44468)).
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

private theorem degreeEight_atom_cases {κ a r t k : ℕ}
    (hκ₁ : 3 ≤ κ) (hκ₂ : κ ≤ 4) (ha : 5 ≤ a) (hr : 0 < r)
    (hk : 2 ≤ k) (hd : 8 = k * t) (hcount : a * r = κ * t)
    (hdegree : 8 ≤ a - 1 + r) :
    (κ = 3 ∧ a = 12 ∧ r = 1 ∧ t = 4) ∨
    (κ = 4 ∧ a = 8 ∧ r = 1 ∧ t = 2) ∨
    (κ = 4 ∧ a = 16 ∧ r = 1 ∧ t = 4) ∨
    (κ = 4 ∧ a = 8 ∧ r = 2 ∧ t = 4) := by
  have ht₁ : 0 < t := by
    by_contra! ht
    have : t = 0 := by omega
    simp [this] at hd
  have ht₂ : t ≤ 4 := by
    have h := Nat.mul_le_mul_right t hk
    omega
  have hcross : a * r ≤ 16 := by
    rw [hcount]
    exact (Nat.mul_le_mul_right t hκ₂).trans (Nat.mul_le_mul_left 4 ht₂)
  have hr₂ : r ≤ 3 := by
    by_contra! h
    have := Nat.mul_le_mul_left a h
    rw [Nat.mul_comm a 4] at this
    omega
  interval_cases r <;> interval_cases t <;> interval_cases κ <;>
    simp only [Nat.mul_comm a, Nat.mul_comm k] at hcount hd <;> omega

/-- The internal degree is the regular degree minus the crossing degree. -/
theorem atom_internal_degree_of_crossing {d : ℕ} (hreg : ∀ v, G.degree v = d) (hsub : A ⊆ U)
    (hboundary : ∀ z ∈ boundary G A, z ∉ U) {r : ℕ}
    (hr : ∀ v ∈ A, ((univ \ U).bipartiteAbove G.Adj v).card = r) :
    ∀ v ∈ A, (A.bipartiteAbove G.Adj v).card = d - r := by
  intro v hv
  let inside := A.bipartiteAbove G.Adj v
  let outside := (univ \ U).bipartiteAbove G.Adj v
  have hunion : G.neighborFinset v = inside ∪ outside := by
    ext w
    simp only [inside, outside, mem_union, mem_bipartiteAbove, mem_neighborFinset,
      mem_sdiff, mem_univ, true_and]
    constructor
    · intro hadj
      by_cases hw : w ∈ A
      · exact Or.inl ⟨hw, hadj⟩
      · exact Or.inr ⟨hboundary w (mem_boundary.mpr ⟨hw, v, hv, hadj⟩), hadj⟩
    · rintro (⟨_, hadj⟩ | ⟨_, hadj⟩) <;> exact hadj
  have hdisj : Disjoint inside outside := by
    refine disjoint_left.mpr fun w hi ho => ?_
    exact (mem_sdiff.mp ((mem_bipartiteAbove G.Adj).mp ho).1).2
      (hsub ((mem_bipartiteAbove G.Adj).mp hi).1)
  have hcard := congrArg Finset.card hunion
  rw [card_neighborFinset_eq_degree, hreg, card_union_of_disjoint hdisj] at hcard
  have hout : outside.card = r := hr v hv
  change inside.card = d - r
  omega

private theorem atom_internal_degree (hreg : ∀ v, G.degree v = 8) (hsub : A ⊆ U)
    (hboundary : ∀ z ∈ boundary G A, z ∉ U) {r : ℕ}
    (hr : ∀ v ∈ A, ((univ \ U).bipartiteAbove G.Adj v).card = r) :
    ∀ v ∈ A, (A.bipartiteAbove G.Adj v).card = 8 - r :=
  atom_internal_degree_of_crossing hreg hsub hboundary hr

/-- An automorphism that maps a vertex of an atom into that atom preserves membership. -/
theorem atom_mem_iff_of_maps_vertex (hA : IsAtom G A) (f : G ≃g G)
    {x : V} (hx : x ∈ A) (hfx : f x ∈ A) (v : V) : f v ∈ A ↔ v ∈ A := by
  have hmap := (hA.map f).eq_of_inter_nonempty hA
    ⟨f x, mem_inter.mpr ⟨mem_map.mpr ⟨x, hx, rfl⟩, hfx⟩⟩
  conv_lhs => rw [← hmap]
  exact ⟨fun h => by
    obtain ⟨w, hw, he⟩ := mem_map.mp h
    exact f.injective he ▸ hw, fun h => mem_map.mpr ⟨v, h, rfl⟩⟩

/-- If the arc of an edge cannot be reversed, its orbit orients the internal edges.
Vertex transitivity makes both directed degrees constant, and double counting makes them equal. -/
theorem atom_internal_arc_trans_of_odd {n : ℕ} (hn : Odd n) (hL : ShapeL G U) (hA : IsAtom G A) (hsub : A ⊆ U)
    (hdegree : ∀ v ∈ A, (A.bipartiteAbove G.Adj v).card = n)
    {x y v w : V} (hx : x ∈ A) (hy : y ∈ A) (hv : v ∈ A) (hw : w ∈ A)
    (hxy : G.Adj x y) (hvw : G.Adj v w) : ∃ f : G ≃g G, f x = v ∧ f y = w := by
  let R (a b : V) := ∃ f : G ≃g G, f x = a ∧ f y = b
  change R v w
  have hmap (g : G ≃g G) (a b : V) : R (g a) (g b) ↔ R a b := by
    constructor
    · rintro ⟨f, hfa, hfb⟩
      exact ⟨f.trans g.symm, by change g.symm (f x) = a; simp [hfa],
        by change g.symm (f y) = b; simp [hfb]⟩
    · rintro ⟨f, hfa, hfb⟩
      exact ⟨f.trans g, congrArg g hfa, congrArg g hfb⟩
  have hedge {a b : V} (h : R a b) : G.Adj a b := by
    obtain ⟨f, rfl, rfl⟩ := h
    exact f.map_adj_iff.mpr hxy
  have horient {a b : V} (ha : a ∈ A) (hb : b ∈ A) (hab : G.Adj a b) : R a b ∨ R b a := by
    obtain ⟨f, h | h⟩ := hL.internal_trans (hsub hx) (hsub hy) (hsub ha) (hsub hb) hxy hab
    · exact Or.inl ⟨f, h⟩
    · exact Or.inr ⟨f, h⟩
  have hrev : R y x := by
    classical
    by_contra hrev
    have hexcl {a b : V} (hab : R a b) (hba : R b a) : False := by
      obtain ⟨f, hfa, hfb⟩ := hab
      exact hrev ((hmap f y x).mp (by simpa only [hfa, hfb] using hba))
    have hsplit (a : V) (ha : a ∈ A) :
        (A.bipartiteAbove R a).card + (A.bipartiteBelow R a).card = n := by
      let N := A.bipartiteAbove G.Adj a
      have hout : N.filter (R a) = A.bipartiteAbove R a := by
        ext b
        simp only [N, mem_filter, mem_bipartiteAbove]
        exact ⟨fun ⟨hb, hr⟩ => ⟨hb.1, hr⟩, fun ⟨hb, hr⟩ => ⟨⟨hb, hedge hr⟩, hr⟩⟩
      have hin : N.filter (fun b => ¬ R a b) = A.bipartiteBelow R a := by
        ext b
        simp only [N, mem_filter, mem_bipartiteAbove, mem_bipartiteBelow]
        exact ⟨fun ⟨⟨hb, hab⟩, hn⟩ => ⟨hb, (horient ha hb hab).resolve_left hn⟩,
          fun ⟨hb, hr⟩ => ⟨⟨hb, (hedge hr).symm⟩, fun hab => hexcl hab hr⟩⟩
      simpa only [hout, hin, N, hdegree a ha] using card_filter_add_card_filter_not (s := N) (R a)
    have hconst (a : V) (ha : a ∈ A) :
        (A.bipartiteAbove R a).card = (A.bipartiteAbove R x).card ∧
        (A.bipartiteBelow R a).card = (A.bipartiteBelow R x).card := by
      obtain ⟨g, hg⟩ := hL.vertex_trans (u := a) (v := x) (by simp [hsub ha, hsub hx])
      have hmem := atom_mem_iff_of_maps_vertex hA g ha (hg.symm ▸ hx)
      constructor <;> apply card_equiv g.toEquiv <;> intro b
      · simp only [mem_bipartiteAbove]
        change (_ ∧ _) ↔ g b ∈ A ∧ R x (g b)
        rw [hmem, ← hg, hmap]
      · simp only [mem_bipartiteBelow]
        change (_ ∧ _) ↔ g b ∈ A ∧ R (g b) x
        rw [hmem, ← hg, hmap]
    have heq := card_mul_eq_card_mul R (fun a ha => (hconst a ha).1)
      (fun a ha => (hconst a ha).2)
    have hcancel := mul_right_injective₀ (card_pos.mpr hA.1.1).ne' heq
    obtain ⟨m, hm⟩ := hn
    have hsplit_x := hsplit x hx
    omega
  rcases horient hv hw hvw with h | ⟨f, hfw, hfv⟩
  · exact h
  · simpa only [hfv, hfw] using (hmap f y x).mpr hrev

private theorem atom_internal_arc_trans (hL : ShapeL G U) (hA : IsAtom G A) (hsub : A ⊆ U)
    (hdegree : ∀ v ∈ A, (A.bipartiteAbove G.Adj v).card = 7)
    {x y v w : V} (hx : x ∈ A) (hy : y ∈ A) (hv : v ∈ A) (hw : w ∈ A)
    (hxy : G.Adj x y) (hvw : G.Adj v w) : ∃ f : G ≃g G, f x = v ∧ f y = w := by
  let R (a b : V) := ∃ f : G ≃g G, f x = a ∧ f y = b
  change R v w
  have hmap (g : G ≃g G) (a b : V) : R (g a) (g b) ↔ R a b := by
    constructor
    · rintro ⟨f, hfa, hfb⟩
      exact ⟨f.trans g.symm, by change g.symm (f x) = a; simp [hfa],
        by change g.symm (f y) = b; simp [hfb]⟩
    · rintro ⟨f, hfa, hfb⟩
      exact ⟨f.trans g, congrArg g hfa, congrArg g hfb⟩
  have hedge {a b : V} (h : R a b) : G.Adj a b := by
    obtain ⟨f, rfl, rfl⟩ := h
    exact f.map_adj_iff.mpr hxy
  have horient {a b : V} (ha : a ∈ A) (hb : b ∈ A) (hab : G.Adj a b) : R a b ∨ R b a := by
    obtain ⟨f, h | h⟩ := hL.internal_trans (hsub hx) (hsub hy) (hsub ha) (hsub hb) hxy hab
    · exact Or.inl ⟨f, h⟩
    · exact Or.inr ⟨f, h⟩
  have hrev : R y x := by
    classical
    by_contra hrev
    have hexcl {a b : V} (hab : R a b) (hba : R b a) : False := by
      obtain ⟨f, hfa, hfb⟩ := hab
      exact hrev ((hmap f y x).mp (by simpa only [hfa, hfb] using hba))
    have hsplit (a : V) (ha : a ∈ A) :
        (A.bipartiteAbove R a).card + (A.bipartiteBelow R a).card = 7 := by
      let N := A.bipartiteAbove G.Adj a
      have hout : N.filter (R a) = A.bipartiteAbove R a := by
        ext b
        simp only [N, mem_filter, mem_bipartiteAbove]
        exact ⟨fun ⟨hb, hr⟩ => ⟨hb.1, hr⟩, fun ⟨hb, hr⟩ => ⟨⟨hb, hedge hr⟩, hr⟩⟩
      have hin : N.filter (fun b => ¬ R a b) = A.bipartiteBelow R a := by
        ext b
        simp only [N, mem_filter, mem_bipartiteAbove, mem_bipartiteBelow]
        exact ⟨fun ⟨⟨hb, hab⟩, hn⟩ => ⟨hb, (horient ha hb hab).resolve_left hn⟩,
          fun ⟨hb, hr⟩ => ⟨⟨hb, (hedge hr).symm⟩, fun hab => hexcl hab hr⟩⟩
      simpa only [hout, hin, N, hdegree a ha] using card_filter_add_card_filter_not (s := N) (R a)
    have hconst (a : V) (ha : a ∈ A) :
        (A.bipartiteAbove R a).card = (A.bipartiteAbove R x).card ∧
        (A.bipartiteBelow R a).card = (A.bipartiteBelow R x).card := by
      obtain ⟨g, hg⟩ := hL.vertex_trans (u := a) (v := x) (by simp [hsub ha, hsub hx])
      have hmem := atom_mem_iff_of_maps_vertex hA g ha (hg.symm ▸ hx)
      constructor <;> apply card_equiv g.toEquiv <;> intro b
      · simp only [mem_bipartiteAbove]
        change (_ ∧ _) ↔ g b ∈ A ∧ R x (g b)
        rw [hmem, ← hg, hmap]
      · simp only [mem_bipartiteBelow]
        change (_ ∧ _) ↔ g b ∈ A ∧ R (g b) x
        rw [hmem, ← hg, hmap]
    have heq := card_mul_eq_card_mul R (fun a ha => (hconst a ha).1)
      (fun a ha => (hconst a ha).2)
    have hcancel := mul_right_injective₀ (card_pos.mpr hA.1.1).ne' heq
    have hseven := hsplit x hx
    omega
  rcases horient hv hw hvw with h | ⟨f, hfw, hfv⟩
  · exact h
  · simpa only [hfv, hfw] using (hmap f y x).mpr hrev

private theorem atom_single_label_obstruction (hL : ShapeL G U) (hA : IsAtom G A)
    (hsub : A ⊆ U) (hsmall : (boundary G A).card ≤ 4)
    (ht : ∀ z ∈ boundary G A, (A.bipartiteBelow G.Adj z).card = 4)
    (hr : ∀ v ∈ A, ((univ \ U).bipartiteAbove G.Adj v).card = 1)
    (hdegree : ∀ v ∈ A, (A.bipartiteAbove G.Adj v).card = 7) : False := by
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
  obtain ⟨x, hx⟩ := hA.1.1
  let N := A.bipartiteAbove G.Adj x
  have hN : N.card = 7 := hdegree x hx
  have hfiber (z : V) (hz : z ∈ boundary G A) :
      (N.filter (fun v => label v = z)).card ≤ 4 := by
    rw [← ht z hz]
    apply card_le_card
    intro v hv
    obtain ⟨hvN, he⟩ := mem_filter.mp hv
    have hvA := ((mem_bipartiteAbove G.Adj).mp hvN).1
    exact (mem_bipartiteBelow G.Adj).mpr ⟨hvA, ((hlabel hvA z).mp he.symm).2⟩
  obtain ⟨y, hy, hne⟩ : ∃ y ∈ N, label y ≠ label x := by
    by_contra! h
    have he : N.filter (fun v => label v = label x) = N :=
      filter_eq_self.mpr h
    have hle := hfiber (label x) (hlabel_boundary hx)
    rw [he, hN] at hle
    omega
  obtain ⟨hyA, hxy⟩ := (mem_bipartiteAbove G.Adj).mp hy
  have hmap_neighbor {z : V} (hz : z ∈ N) :
      ∃ f : G ≃g G, f x = x ∧ f y = z := by
    obtain ⟨hzA, hxz⟩ := (mem_bipartiteAbove G.Adj).mp hz
    exact atom_internal_arc_trans hL hA hsub hdegree hx hyA hx hzA hxy hxz
  let L := N.image label
  have hLsub : L ⊆ (boundary G A).erase (label x) := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
    have hwA := ((mem_bipartiteAbove G.Adj).mp hw).1
    obtain ⟨f, hfx, hfy⟩ := hmap_neighbor hw
    have hxLabel := hlabel_map f hx (hfx.symm ▸ hx)
    have hyLabel := hlabel_map f hyA (hfy.symm ▸ hwA)
    rw [hfx] at hxLabel
    rw [hfy] at hyLabel
    refine mem_erase.mpr ⟨?_, hlabel_boundary hwA⟩
    intro he
    exact hne (f.injective (hyLabel.symm.trans (he.trans hxLabel)))
  have hfiber_const (z : V) (hz : z ∈ L) :
      (N.filter (fun v => label v = label y)).card =
        (N.filter (fun v => label v = z)).card := by
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
    have hwA := ((mem_bipartiteAbove G.Adj).mp hw).1
    obtain ⟨f, hfx, hfy⟩ := hmap_neighbor hw
    have hmem := atom_mem_iff_of_maps_vertex hA f hx (hfx.symm ▸ hx)
    have hNmem (v : V) : f v ∈ N ↔ v ∈ N := by
      simp only [N, mem_bipartiteAbove]
      rw [hmem, ← hfx, f.map_adj_iff, hfx]
    apply card_equiv f.toEquiv
    intro v
    simp only [mem_filter]
    change (_ ∧ _) ↔ f v ∈ N ∧ label (f v) = label w
    rw [hNmem]
    refine and_congr_right fun hv => ?_
    have hvA := ((mem_bipartiteAbove G.Adj).mp hv).1
    rw [hlabel_map f hvA ((hmem v).mpr hvA), ← hfy,
      hlabel_map f hyA (hfy.symm ▸ hwA), f.injective.eq_iff]
  let n := (N.filter (fun v => label v = label y)).card
  have hsum := card_eq_sum_card_image label N
  change N.card = ∑ z ∈ L, (N.filter (fun v => label v = z)).card at hsum
  rw [sum_const_nat (fun z hz => (hfiber_const z hz).symm), hN] at hsum
  have hLpos : 0 < L.card := card_pos.mpr ⟨label y, mem_image_of_mem label hy⟩
  have hLcard := card_le_card hLsub
  rw [card_erase_of_mem (hlabel_boundary hx)] at hLcard
  have hLle : L.card ≤ 3 := by omega
  have hn : n ≤ 4 := hfiber (label y) (hlabel_boundary hyA)
  generalize L.card = m at hLpos hLle hsum
  interval_cases m <;> change 7 = _ * n at hsum <;> omega

/-- Two-element crossing labels are impossible when their intersections sum to the internal
degree, each atom vertex has one distinct internal nonneighbor, and there are too few labels. -/
theorem atom_two_label_obstruction_of_counts {n t : ℕ}
    (hL : ShapeL G U) (hsub : A ⊆ U)
    (hsize : A.card = n + 2) (hn : 2 < n)
    (hlabels : Nat.choose (boundary G A).card 2 < A.card) (hsum_degree : 2 * (t - 1) = n)
    (ht : ∀ z ∈ boundary G A, (A.bipartiteBelow G.Adj z).card = t)
    (hr : ∀ v ∈ A, ((univ \ U).bipartiteAbove G.Adj v).card = 2)
    (hdegree : ∀ v ∈ A, (A.bipartiteAbove G.Adj v).card = n) : False := by
  classical
  let label (v : V) := (univ \ U).bipartiteAbove G.Adj v
  have hlabel (v z : V) : z ∈ label v ↔ z ∉ U ∧ G.Adj v z := by
    simp [label]
  have hlabel_sub {v : V} (hv : v ∈ A) : label v ⊆ boundary G A := by
    intro z hz
    obtain ⟨hU, hadj⟩ := (hlabel v z).mp hz
    exact mem_boundary.mpr ⟨fun h => hU (hsub h), v, hv, hadj⟩
  obtain ⟨a, ha⟩ : A.Nonempty := card_pos.mp (by omega)
  obtain ⟨b, hb⟩ : (A.bipartiteAbove G.Adj a).Nonempty :=
    card_pos.mp (by rw [hdegree a ha]; omega)
  obtain ⟨hbA, hab⟩ := (mem_bipartiteAbove G.Adj).mp hb
  let c := (label a ∩ label b).card
  have hmap (f : G ≃g G) (v w : V) :
      (label v ∩ label w).card = (label (f v) ∩ label (f w)).card := by
    apply card_equiv f.toEquiv
    intro z
    change z ∈ label v ∩ label w ↔ f z ∈ label (f v) ∩ label (f w)
    simp only [mem_inter, hlabel, hL.preserves, f.map_adj_iff]
  have hedge {v w : V} (hv : v ∈ A) (hw : w ∈ A) (hvw : G.Adj v w) :
      (label v ∩ label w).card = c := by
    obtain ⟨f, ⟨hf₁, hf₂⟩ | ⟨hf₁, hf₂⟩⟩ :=
      hL.internal_trans (hsub ha) (hsub hbA) (hsub hv) (hsub hw) hab hvw
    · simpa only [hf₁, hf₂] using (hmap f a b).symm
    · simpa only [hf₁, hf₂, inter_comm (label w) (label v)] using (hmap f a b).symm
  have hsum {v : V} (hv : v ∈ A) :
      ∑ w ∈ A.erase v, (label v ∩ label w).card = n := by
    calc
      _ = ∑ w ∈ A.erase v, ((label v).bipartiteAbove G.Adj w).card := by
        refine sum_congr rfl fun w _ => congrArg Finset.card ?_
        ext z
        simp only [mem_inter, mem_bipartiteAbove, hlabel]
        tauto
      _ = ∑ z ∈ label v, ((A.erase v).bipartiteBelow G.Adj z).card :=
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj
      _ = (label v).card * (t - 1) := by
        apply sum_const_nat
        intro z hz
        have hmem : v ∈ A.bipartiteBelow G.Adj z :=
          (mem_bipartiteBelow G.Adj).mpr ⟨hv, ((hlabel v z).mp hz).2⟩
        change ((A.erase v).filter (fun w => G.Adj w z)).card = t - 1
        rw [filter_erase]
        change ((A.bipartiteBelow G.Adj z).erase v).card = t - 1
        rw [card_erase_of_mem hmem, ht z (hlabel_sub hv hz)]
      _ = n := by
        change ((univ \ U).bipartiteAbove G.Adj v).card * (t - 1) = n
        exact (congrArg (fun a => a * (t - 1)) (hr v hv)).trans hsum_degree
  have hmissing {v : V} (hv : v ∈ A) :
      c = 1 ∧ ∃ w, (A.erase v).filter (fun w => ¬ G.Adj v w) = {w} ∧
        (label v ∩ label w).card = 0 := by
    let N := A.bipartiteAbove G.Adj v
    have hN : N.card = n := hdegree v hv
    have hNsub : N ⊆ A.erase v := by
      intro w hw
      obtain ⟨hwA, hvw⟩ := (mem_bipartiteAbove G.Adj).mp hw
      exact mem_erase.mpr ⟨hvw.ne.symm, hwA⟩
    have hmissing_card : ((A.erase v) \ N).card = 1 := by
      rw [card_sdiff_of_subset hNsub, card_erase_of_mem hv, hsize, hN]
      omega
    obtain ⟨w, hw⟩ := card_eq_one.mp hmissing_card
    have hwN : w ∉ N := (mem_sdiff.mp (hw.symm ▸ mem_singleton_self w)).2
    have hmerge : insert w N = A.erase v := by
      rw [← singleton_union, ← hw, sdiff_union_of_subset hNsub]
    have hsum' := hsum hv
    rw [← hmerge, sum_insert hwN, sum_const_nat (fun z hz => by
      obtain ⟨hzA, hvz⟩ := (mem_bipartiteAbove G.Adj).mp hz
      exact hedge hv hzA hvz), hN] at hsum'
    have hle : (label v ∩ label w).card ≤ 2 :=
      (card_le_card inter_subset_left).trans_eq (hr v hv)
    have hc : c = 1 := by
      by_cases hz : c = 0
      · simp [hz] at hsum'
        omega
      · by_contra hne
        have hmul := Nat.mul_le_mul_left n (show 2 ≤ c by omega)
        rw [Nat.mul_comm n 2] at hmul
        omega
    refine ⟨hc, w, ?_, by simpa [hc] using hsum'⟩
    rw [← hw]
    ext z
    simp only [N, mem_filter, mem_sdiff, mem_bipartiteAbove]
    exact ⟨fun ⟨hz, hn⟩ => ⟨hz, fun h => hn h.2⟩,
      fun ⟨hz, hn⟩ => ⟨hz, fun h => hn ⟨(mem_erase.mp hz).2, h⟩⟩⟩
  have hc := (hmissing ha).1
  have hinj : (A : Set V).InjOn label := by
    intro v hv w hw he
    by_contra hne
    have hcard : (label v ∩ label w).card = 2 := by
      rw [← he, inter_self]
      exact hr v hv
    by_cases hadj : G.Adj v w
    · have h := hedge hv hw hadj
      omega
    · obtain ⟨_, z, hz, hdisj⟩ := hmissing hv
      have hwz : w = z := by
        apply mem_singleton.mp
        rw [← hz]
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun h => hne h.symm, hw⟩, hadj⟩
      rw [hwz] at hcard
      omega
  have hle := card_le_card_of_injOn (t := (boundary G A).powersetCard 2) label
    (fun v hv => mem_powersetCard.mpr ⟨hlabel_sub hv, hr v hv⟩) hinj
  rw [card_powersetCard] at hle
  exact (not_le_of_gt hlabels) hle

private theorem atom_two_label_obstruction (hL : ShapeL G U) (hsub : A ⊆ U)
    (hsize : A.card = 8) (hboundary : (boundary G A).card = 4)
    (ht : ∀ z ∈ boundary G A, (A.bipartiteBelow G.Adj z).card = 4)
    (hr : ∀ v ∈ A, ((univ \ U).bipartiteAbove G.Adj v).card = 2)
    (hdegree : ∀ v ∈ A, (A.bipartiteAbove G.Adj v).card = 6) : False := by
  classical
  let label (v : V) := (univ \ U).bipartiteAbove G.Adj v
  have hlabel (v z : V) : z ∈ label v ↔ z ∉ U ∧ G.Adj v z := by
    simp [label]
  have hlabel_sub {v : V} (hv : v ∈ A) : label v ⊆ boundary G A := by
    intro z hz
    obtain ⟨hU, hadj⟩ := (hlabel v z).mp hz
    exact mem_boundary.mpr ⟨fun h => hU (hsub h), v, hv, hadj⟩
  obtain ⟨a, ha⟩ : A.Nonempty := card_pos.mp (by omega)
  obtain ⟨b, hb⟩ : (A.bipartiteAbove G.Adj a).Nonempty :=
    card_pos.mp (by rw [hdegree a ha]; decide)
  obtain ⟨hbA, hab⟩ := (mem_bipartiteAbove G.Adj).mp hb
  let c := (label a ∩ label b).card
  have hmap (f : G ≃g G) (v w : V) :
      (label v ∩ label w).card = (label (f v) ∩ label (f w)).card := by
    apply card_equiv f.toEquiv
    intro z
    change z ∈ label v ∩ label w ↔ f z ∈ label (f v) ∩ label (f w)
    simp only [mem_inter, hlabel, hL.preserves, f.map_adj_iff]
  have hedge {v w : V} (hv : v ∈ A) (hw : w ∈ A) (hvw : G.Adj v w) :
      (label v ∩ label w).card = c := by
    obtain ⟨f, ⟨hf₁, hf₂⟩ | ⟨hf₁, hf₂⟩⟩ :=
      hL.internal_trans (hsub ha) (hsub hbA) (hsub hv) (hsub hw) hab hvw
    · simpa only [hf₁, hf₂] using (hmap f a b).symm
    · simpa only [hf₁, hf₂, inter_comm (label w) (label v)] using (hmap f a b).symm
  have hsum {v : V} (hv : v ∈ A) :
      ∑ w ∈ A.erase v, (label v ∩ label w).card = 6 := by
    calc
      _ = ∑ w ∈ A.erase v, ((label v).bipartiteAbove G.Adj w).card := by
        refine sum_congr rfl fun w _ => congrArg Finset.card ?_
        ext z
        simp only [mem_inter, mem_bipartiteAbove, hlabel]
        tauto
      _ = ∑ z ∈ label v, ((A.erase v).bipartiteBelow G.Adj z).card :=
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj
      _ = (label v).card * 3 := by
        apply sum_const_nat
        intro z hz
        have hmem : v ∈ A.bipartiteBelow G.Adj z :=
          (mem_bipartiteBelow G.Adj).mpr ⟨hv, ((hlabel v z).mp hz).2⟩
        change ((A.erase v).filter (fun w => G.Adj w z)).card = 3
        rw [filter_erase]
        change ((A.bipartiteBelow G.Adj z).erase v).card = 3
        rw [card_erase_of_mem hmem, ht z (hlabel_sub hv hz)]
      _ = 6 := by
        change ((univ \ U).bipartiteAbove G.Adj v).card * 3 = 6
        rw [hr v hv]
  have hmissing {v : V} (hv : v ∈ A) :
      c = 1 ∧ ∃ w, (A.erase v).filter (fun w => ¬ G.Adj v w) = {w} ∧
        (label v ∩ label w).card = 0 := by
    let N := A.bipartiteAbove G.Adj v
    have hN : N.card = 6 := hdegree v hv
    have hNsub : N ⊆ A.erase v := by
      intro w hw
      obtain ⟨hwA, hvw⟩ := (mem_bipartiteAbove G.Adj).mp hw
      exact mem_erase.mpr ⟨hvw.ne.symm, hwA⟩
    have hmissing_card : ((A.erase v) \ N).card = 1 := by
      rw [card_sdiff_of_subset hNsub, card_erase_of_mem hv, hsize, hN]
    obtain ⟨w, hw⟩ := card_eq_one.mp hmissing_card
    have hwN : w ∉ N := (mem_sdiff.mp (hw.symm ▸ mem_singleton_self w)).2
    have hmerge : insert w N = A.erase v := by
      rw [← singleton_union, ← hw, sdiff_union_of_subset hNsub]
    have hsum' := hsum hv
    rw [← hmerge, sum_insert hwN, sum_const_nat (fun z hz => by
      obtain ⟨hzA, hvz⟩ := (mem_bipartiteAbove G.Adj).mp hz
      exact hedge hv hzA hvz), hN] at hsum'
    have hle : (label v ∩ label w).card ≤ 2 :=
      (card_le_card inter_subset_left).trans_eq (hr v hv)
    refine ⟨by omega, w, ?_, by omega⟩
    rw [← hw]
    ext z
    simp only [N, mem_filter, mem_sdiff, mem_bipartiteAbove]
    exact ⟨fun ⟨hz, hn⟩ => ⟨hz, fun h => hn h.2⟩,
      fun ⟨hz, hn⟩ => ⟨hz, fun h => hn ⟨(mem_erase.mp hz).2, h⟩⟩⟩
  have hc := (hmissing ha).1
  have hinj : (A : Set V).InjOn label := by
    intro v hv w hw he
    by_contra hne
    have hcard : (label v ∩ label w).card = 2 := by
      rw [← he, inter_self]
      exact hr v hv
    by_cases hadj : G.Adj v w
    · have h := hedge hv hw hadj
      omega
    · obtain ⟨_, z, hz, hdisj⟩ := hmissing hv
      have hwz : w = z := by
        apply mem_singleton.mp
        rw [← hz]
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun h => hne h.symm, hw⟩, hadj⟩
      rw [hwz] at hcard
      omega
  have hle := card_le_card_of_injOn (t := (boundary G A).powersetCard 2) label
    (fun v hv => mem_powersetCard.mpr ⟨hlabel_sub hv, hr v hv⟩) hinj
  rw [hsize, card_powersetCard, hboundary] at hle
  exact (by decide : ¬ (8 ≤ Nat.choose 4 2)) hle

/-- Every finite connected 8-regular graph of shape (L) has vertex connectivity at least five. -/
theorem five_le_vertexConnectivity_of_degree_eight
    (hconn : G.Connected) (hreg : ∀ v, G.degree v = 8) (hL : ShapeL G U) :
    5 ≤ vertexConnectivity G := by
  have hthree : 3 ≤ vertexConnectivity G :=
    minFac_add_one_le_vertexConnectivity (d := 8) (by decide) (by decide) hconn hreg hL
  by_contra! hfail
  have hκ : vertexConnectivity G ≤ 4 := by omega
  have hlt : vertexConnectivity G < 8 := by omega
  obtain ⟨A, hA⟩ := exists_atom_of_vertexConnectivity_lt_degree hreg hconn.nonempty hlt
  obtain ⟨a, ha⟩ := hA.1.1
  have hsize := degree_le_card_erase_add_boundary (G := G) ha
  rw [hreg, hA.1.2.2] at hsize
  obtain ⟨r, t, k, hr, hk, hd, hcount, hsub, hboundary, ht, hr_const⟩ :=
    atom_crossing_counts hL hconn hreg (by omega) hlt hA (by omega)
  have hdegree_size : 8 ≤ A.card - 1 + r := by
    have h := (card_le_card (neighborFinset_subset_erase_union_crossing hboundary ha)).trans
      (card_union_le _ _)
    rwa [card_neighborFinset_eq_degree, hreg, card_erase_of_mem ha, hr_const a ha] at h
  have hcases := degreeEight_atom_cases hthree hκ (by omega) hr hk hd hcount hdegree_size
  have hsingle (hr₁ : r = 1) (ht₄ : t = 4) : False :=
    atom_single_label_obstruction hL hA hsub (hA.1.2.2.trans_le hκ)
      (fun z hz => (ht z hz).trans ht₄) (fun v hv => (hr_const v hv).trans hr₁)
      (fun v hv => by simpa only [hr₁] using atom_internal_degree hreg hsub hboundary hr_const v hv)
  rcases hcases with ⟨_, _, hr₁, ht₄⟩ | ⟨_, ha₈, hr₁, ht₂⟩ |
      ⟨_, _, hr₁, ht₄⟩ | ⟨hκ₄, ha₈, hr₂, ht₄⟩
  · exact hsingle hr₁ ht₄
  · exact atom_clique_obstruction hL hreg hA ha₈ (by omega) (by omega)
      hsub hboundary ht (fun v hv => (hr_const v hv).trans hr₁)
  · exact hsingle hr₁ ht₄
  · exact atom_two_label_obstruction hL hsub ha₈ (hA.1.2.2.trans hκ₄)
      (fun z hz => (ht z hz).trans ht₄) (fun v hv => (hr_const v hv).trans hr₂)
      (fun v hv => by simpa only [hr₂] using atom_internal_degree hreg hsub hboundary hr_const v hv)

end Atom

private abbrev CliqueSide := ULift.{u} (Fin 2) × Fin 4
private abbrev DegreeEightVertex := CliqueSide.{u} ⊕ Fin 5

private def degreeEightGraph : SimpleGraph DegreeEightVertex :=
  completeJoin (SimpleGraph.fromRel fun x y : CliqueSide => x.1 = y.1) ⊥

@[simp] private theorem degreeEight_adj_clique (x y : CliqueSide) :
    degreeEightGraph.Adj (.inl x) (.inl y) ↔ x.1 = y.1 ∧ x.2 ≠ y.2 := by
  have hadj : degreeEightGraph.Adj (.inl x) (.inl y) ↔ x ≠ y ∧ x.1 = y.1 := by
    simp [degreeEightGraph, completeJoin, completeBipartiteGraph, eq_comm (a := y.1) (b := x.1)]
  rw [hadj]
  exact ⟨fun ⟨hne, hfst⟩ => ⟨hfst, fun hsnd => hne (Prod.ext hfst hsnd)⟩,
    fun ⟨hfst, hsnd⟩ => ⟨fun he => hsnd (congrArg Prod.snd he), hfst⟩⟩

@[simp] private theorem degreeEight_adj_cross (x : CliqueSide) (w : Fin 5) :
    degreeEightGraph.Adj (.inl x) (.inr w) := by
  simp [degreeEightGraph, completeJoin, completeBipartiteGraph]

@[simp] private theorem degreeEight_adj_cross_rev (w : Fin 5) (x : CliqueSide) :
    degreeEightGraph.Adj (.inr w) (.inl x) :=
  (degreeEight_adj_cross x w).symm

@[simp] private theorem degreeEight_not_adj_independent (w z : Fin 5) :
    ¬ degreeEightGraph.{u}.Adj (.inr w) (.inr z) := by
  simp [degreeEightGraph, completeJoin, completeBipartiteGraph]

private instance degreeEightDecidableAdj : DecidableRel degreeEightGraph.Adj
  | .inl x, .inl y => decidable_of_iff _ (degreeEight_adj_clique x y).symm
  | .inl x, .inr w => isTrue (degreeEight_adj_cross x w)
  | .inr w, .inl x => isTrue (degreeEight_adj_cross_rev w x)
  | .inr w, .inr z => isFalse (degreeEight_not_adj_independent w z)

private def cliqueVertices : Finset DegreeEightVertex := univ.disjSum ∅
private def independentVertices : Finset DegreeEightVertex := (∅ : Finset CliqueSide).disjSum univ

@[simp] private theorem mem_cliqueVertices (x : CliqueSide) : .inl x ∈ cliqueVertices := by
  simp [cliqueVertices]

@[simp] private theorem notMem_cliqueVertices (w : Fin 5) :
    .inr w ∉ cliqueVertices.{u} := by
  simp [cliqueVertices]

private theorem exists_cliqueVertex {v : DegreeEightVertex} (hv : v ∈ cliqueVertices) :
    ∃ x : CliqueSide, v = .inl x := by
  cases v <;> simp_all

private theorem exists_independentVertex {v : DegreeEightVertex} (hv : v ∉ cliqueVertices) :
    ∃ w : Fin 5, v = .inr w := by
  cases v <;> simp_all

private def degreeEightIso (p : Equiv.Perm (ULift.{u} (Fin 2))) (q : Equiv.Perm (Fin 4))
    (r : Equiv.Perm (Fin 5)) : degreeEightGraph.{u} ≃g degreeEightGraph.{u} where
  toEquiv := Equiv.sumCongr (Equiv.prodCongr p q) r
  map_rel_iff' := by
    rintro (x | w) (y | z)
    · change degreeEightGraph.Adj (.inl (p x.1, q x.2)) (.inl (p y.1, q y.2)) ↔ _
      simp
    · change degreeEightGraph.Adj (.inl (p x.1, q x.2)) (.inr (r z)) ↔ _
      simp
    · change degreeEightGraph.Adj (.inr (r w)) (.inl (p y.1, q y.2)) ↔ _
      simp
    · change degreeEightGraph.Adj (.inr (r w)) (.inr (r z)) ↔ _
      simp

private theorem degreeEight_internal_common_neighbors :
    ∀ x y : CliqueSide, degreeEightGraph.Adj (.inl x) (.inl y) →
      Fintype.card (degreeEightGraph.commonNeighbors (.inl x) (.inl y)) = 7 := by
  decide

private theorem degreeEight_cross_common_neighbors :
    ∀ (x : CliqueSide) (w : Fin 5),
      Fintype.card (degreeEightGraph.commonNeighbors (.inl x) (.inr w)) = 3 := by
  decide

private theorem mem_cliqueVertices_iff_common_neighbors (v : DegreeEightVertex) :
    v ∈ cliqueVertices ↔ ∃ w, degreeEightGraph.Adj v w ∧
      Fintype.card (degreeEightGraph.commonNeighbors v w) = 7 := by
  cases v with
  | inl x =>
    obtain ⟨i, hi⟩ := exists_ne x.2
    have hadj : degreeEightGraph.Adj (.inl x) (.inl (x.1, i)) := by simp [hi.symm]
    exact iff_of_true (mem_cliqueVertices x)
      ⟨.inl (x.1, i), hadj, degreeEight_internal_common_neighbors _ _ hadj⟩
  | inr w =>
    refine iff_of_false (notMem_cliqueVertices w) ?_
    rintro ⟨x | z, hadj, hcard⟩
    · have e : degreeEightGraph.commonNeighbors (.inr w) (.inl x) ≃
          degreeEightGraph.commonNeighbors (.inl x) (.inr w) :=
        (Equiv.refl _).subtypeEquiv (fun z => by simp [mem_commonNeighbors, and_comm])
      have h := (Fintype.card_congr e).trans (degreeEight_cross_common_neighbors x w)
      rw [h] at hcard
      contradiction
    · exact degreeEight_not_adj_independent w z hadj

private theorem degreeEight_preserves (f : degreeEightGraph.{u} ≃g degreeEightGraph.{u})
    (v : DegreeEightVertex) : f v ∈ cliqueVertices ↔ v ∈ cliqueVertices := by
  have forward (g : degreeEightGraph.{u} ≃g degreeEightGraph.{u}) (x : DegreeEightVertex)
      (hx : x ∈ cliqueVertices) : g x ∈ cliqueVertices := by
    obtain ⟨y, hxy, hcard⟩ := (mem_cliqueVertices_iff_common_neighbors x).mp hx
    have e : degreeEightGraph.commonNeighbors x y ≃
        degreeEightGraph.commonNeighbors (g x) (g y) :=
      g.toEquiv.subtypeEquiv (fun z => by
        change (degreeEightGraph.Adj x z ∧ degreeEightGraph.Adj y z) ↔
          degreeEightGraph.Adj (g x) (g z) ∧ degreeEightGraph.Adj (g y) (g z)
        rw [g.map_adj_iff, g.map_adj_iff])
    exact (mem_cliqueVertices_iff_common_neighbors (g x)).mpr
      ⟨g y, g.map_adj_iff.mpr hxy, (Fintype.card_congr e).symm.trans hcard⟩
  exact ⟨fun hv => by simpa using forward f.symm (f v) hv, forward f v⟩

private theorem degreeEight_shape : ShapeL degreeEightGraph.{u} cliqueVertices where
  preserves := degreeEight_preserves
  vertex_trans := by
    intro u v h
    by_cases hu : u ∈ cliqueVertices
    · obtain ⟨x, rfl⟩ := exists_cliqueVertex hu
      obtain ⟨y, rfl⟩ := exists_cliqueVertex (h.mp hu)
      refine ⟨degreeEightIso (Equiv.swap x.1 y.1) (Equiv.swap x.2 y.2) (Equiv.refl _), ?_⟩
      change Sum.inl (_, _) = Sum.inl y
      simp
    · obtain ⟨w, rfl⟩ := exists_independentVertex hu
      obtain ⟨z, rfl⟩ := exists_independentVertex (fun hv => hu (h.mpr hv))
      refine ⟨degreeEightIso (Equiv.refl _) (Equiv.refl _) (Equiv.swap w z), ?_⟩
      change Sum.inr _ = Sum.inr z
      simp
  no_adj_outside := by
    intro u v hu hv
    obtain ⟨w, rfl⟩ := exists_independentVertex hu
    obtain ⟨z, rfl⟩ := exists_independentVertex hv
    exact degreeEight_not_adj_independent w z
  internal_nonempty :=
    ⟨.inl (⟨0⟩, 0), mem_cliqueVertices _, .inl (⟨0⟩, 1), mem_cliqueVertices _, by decide⟩
  cross_nonempty :=
    ⟨.inl (⟨0⟩, 0), mem_cliqueVertices _, .inr 0, notMem_cliqueVertices _,
      degreeEight_adj_cross _ _⟩
  internal_trans := by
    intro u v x y hu hv hx hy huv hxy
    obtain ⟨a, rfl⟩ := exists_cliqueVertex hu
    obtain ⟨b, rfl⟩ := exists_cliqueVertex hv
    obtain ⟨c, rfl⟩ := exists_cliqueVertex hx
    obtain ⟨d, rfl⟩ := exists_cliqueVertex hy
    obtain ⟨hab, hab'⟩ := (degreeEight_adj_clique a b).mp huv
    obtain ⟨hcd, hcd'⟩ := (degreeEight_adj_clique c d).mp hxy
    let p := Equiv.swap a.2 c.2
    have hp : p a.2 = c.2 := Equiv.swap_apply_left _ _
    have hpb : c.2 ≠ p b.2 := fun he => hab' (p.injective (hp.trans he))
    let q := Equiv.swap (p b.2) d.2
    refine ⟨degreeEightIso (Equiv.swap a.1 c.1) (p.trans q) (Equiv.refl _),
      Or.inl ⟨?_, ?_⟩⟩
    · change Sum.inl (Equiv.swap a.1 c.1 a.1, q (p a.2)) = Sum.inl c
      simp [hp, q, Equiv.swap_apply_of_ne_of_ne hpb hcd']
    · change Sum.inl (Equiv.swap a.1 c.1 b.1, q (p b.2)) = Sum.inl d
      rw [← hab, Equiv.swap_apply_left, hcd, Equiv.swap_apply_left]
  cross_trans := by
    intro u w x z hu hw hx hz _ _
    obtain ⟨a, rfl⟩ := exists_cliqueVertex hu
    obtain ⟨b, rfl⟩ := exists_cliqueVertex hx
    obtain ⟨i, rfl⟩ := exists_independentVertex hw
    obtain ⟨j, rfl⟩ := exists_independentVertex hz
    refine ⟨degreeEightIso (Equiv.swap a.1 b.1) (Equiv.swap a.2 b.2) (Equiv.swap i j), ?_, ?_⟩
    · change Sum.inl (_, _) = Sum.inl b
      simp
    · change Sum.inr _ = Sum.inr j
      simp

private theorem degreeEight_connected : degreeEightGraph.{u}.Connected := by
  refine (connected_iff_exists_forall_reachable (G := degreeEightGraph)).mpr ⟨.inr 0, ?_⟩
  rintro (x | w)
  · exact (degreeEight_adj_cross_rev 0 x).reachable
  · exact (degreeEight_adj_cross_rev 0 (⟨0⟩, 0)).reachable.trans
      (degreeEight_adj_cross (⟨0⟩, 0) w).reachable

private theorem degreeEight_regular : ∀ v, degreeEightGraph.{u}.degree v = 8 := by
  decide

private def firstClique : Finset DegreeEightVertex :=
  (univ.filter fun x : CliqueSide => x.1 = ⟨0⟩).disjSum ∅

private theorem degreeEight_cut :
    boundary degreeEightGraph.{u} firstClique = independentVertices ∧
      independentVertices.card = 5 ∧ Separates degreeEightGraph.{u} independentVertices := by
  have hA : firstClique.{u}.Nonempty := ⟨.inl (⟨0⟩, 0), by decide⟩
  have hB : (opposite degreeEightGraph firstClique.{u}).Nonempty := ⟨.inl (⟨1⟩, 0), by decide⟩
  have hb : boundary degreeEightGraph.{u} firstClique = independentVertices := by decide
  have hcard : independentVertices.{u}.card = 5 := by
    simp [independentVertices]
  exact ⟨hb, hcard, hb ▸ boundary_separates hA hB⟩

/-- Two disjoint copies of `K₄` joined to five independent vertices attain connectivity five. -/
theorem exists_degree_eight_shapeL :
    ∃ (G : SimpleGraph ((ULift.{u} (Fin 2) × Fin 4) ⊕ Fin 5))
      (U : Finset ((ULift.{u} (Fin 2) × Fin 4) ⊕ Fin 5))
      (adj : DecidableRel G.Adj),
      letI := adj
      ShapeL G U ∧ G.Connected ∧ (∀ v, G.degree v = 8) ∧ vertexConnectivity G = 5 := by
  obtain ⟨_, hcard, hsep⟩ := degreeEight_cut
  refine ⟨degreeEightGraph, cliqueVertices, degreeEightDecidableAdj,
    degreeEight_shape, degreeEight_connected, degreeEight_regular, le_antisymm ?_ ?_⟩
  · exact (connectivity_le_cut degreeEightGraph hsep).trans_eq hcard
  · exact five_le_vertexConnectivity_of_degree_eight
      degreeEight_connected degreeEight_regular degreeEight_shape

end D5.S3.Combinatorics.Graph.VertexConnectivity
