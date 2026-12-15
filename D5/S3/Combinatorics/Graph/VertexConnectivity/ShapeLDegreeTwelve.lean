/- GID: D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLDegreeTwelve
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/VertexConnectivity/ShapeLDegreeTwelve
   mirror-E: none(waiver:no-computational-evidence)
   anchors: [mathlib/module/Mathlib.Combinatorics.Enumerative.DoubleCounting]
   utility: none
   digest: The minimum vertex connectivity at degree twelve in shape L equals six. -/

import D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeL

/-!
# Vertex connectivity at degree twelve in shape (L)

Boundary labels of minimum-cut atoms give the lower bound of six. Two copies of
the categorical product of a triangle and a six-vertex clique, attached to six
independent vertices, attain it. This settles degree twelve in
[Bašić and Potočnik, §6](https://arxiv.org/html/2612.18646v1#S6.p2.1)
([issue #44511](https://github.com/the-omega-institute/trureturing/issues/44511)).
-/

set_option autoImplicit false

universe u

namespace D5.S3.Combinatorics.Graph.VertexConnectivity

open Finset SimpleGraph
open D5.S3.Combinatorics.Graph.MutualVisibility (connectivity_le_cut vertexConnectivity)

section Atom

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable {U A : Finset V} [DecidableRel G.Adj]

private theorem degreeTwelve_atom_cases {κ a r t k : ℕ}
    (hκ₁ : 3 ≤ κ) (hκ₂ : κ ≤ 5) (ha : 8 ≤ a) (hr : 0 < r)
    (hk : 2 ≤ k) (hd : 12 = k * t) (hcount : a * r = κ * t)
    (hdegree : 12 ≤ a - 1 + r) :
    r = 1 ∨ (κ = 4 ∧ a = 12 ∧ r = 2 ∧ t = 6) ∨
      (κ = 5 ∧ a = 15 ∧ r = 2 ∧ t = 6) ∨ (κ = 5 ∧ a = 10 ∧ r = 3 ∧ t = 6) := by
  have ht₁ : 0 < t := Nat.pos_of_ne_zero (by
    rintro rfl
    simp at hd)
  have ht₂ : t ≤ 6 := by
    have := Nat.mul_le_mul_right t hk
    omega
  have hcross : a * r ≤ 30 := by
    rw [hcount]
    exact (Nat.mul_le_mul_right t hκ₂).trans (Nat.mul_le_mul_left 5 ht₂)
  have hr₂ : r ≤ 3 := by
    by_contra! h
    have := Nat.mul_le_mul_left a h
    rw [Nat.mul_comm a 4] at this
    omega
  interval_cases r
  · exact Or.inl rfl
  all_goals
    interval_cases t <;> interval_cases κ <;>
      simp only [Nat.mul_comm a, Nat.mul_comm k] at hcount hd <;> omega

private theorem atom_internal_degree {d : ℕ} (hreg : ∀ v, G.degree v = d) (hsub : A ⊆ U)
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

private theorem atom_mem_iff_of_maps_vertex (hA : IsAtom G A) (f : G ≃g G)
    {x : V} (hx : x ∈ A) (hfx : f x ∈ A) (v : V) : f v ∈ A ↔ v ∈ A := by
  have hmap := (hA.map f).eq_of_inter_nonempty hA
    ⟨f x, mem_inter.mpr ⟨mem_map.mpr ⟨x, hx, rfl⟩, hfx⟩⟩
  conv_lhs => rw [← hmap]
  exact ⟨fun h => by
    obtain ⟨w, hw, he⟩ := mem_map.mp h
    exact f.injective he ▸ hw, fun h => mem_map.mpr ⟨v, h, rfl⟩⟩

/-- If the arc of an edge cannot be reversed, its orbit orients the internal edges.
Vertex transitivity makes both directed degrees constant, and double counting makes them equal. -/
private theorem atom_degree_eleven_arc_trans (hL : ShapeL G U) (hA : IsAtom G A) (hsub : A ⊆ U)
    (hdegree : ∀ v ∈ A, (A.bipartiteAbove G.Adj v).card = 11)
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
        (A.bipartiteAbove R a).card + (A.bipartiteBelow R a).card = 11 := by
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
    have heleven := hsplit x hx
    omega
  rcases horient hv hw hvw with h | ⟨f, hfw, hfv⟩
  · exact h
  · simpa only [hfv, hfw] using (hmap f y x).mpr hrev

private theorem atom_single_label_obstruction (hL : ShapeL G U) (hA : IsAtom G A)
    (hsub : A ⊆ U) (hsmall : (boundary G A).card ≤ 5)
    {t : ℕ} (ht₆ : t ≤ 6)
    (ht : ∀ z ∈ boundary G A, (A.bipartiteBelow G.Adj z).card = t)
    (hr : ∀ v ∈ A, ((univ \ U).bipartiteAbove G.Adj v).card = 1)
    (hdegree : ∀ v ∈ A, (A.bipartiteAbove G.Adj v).card = 11) : False := by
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
  have hN : N.card = 11 := hdegree x hx
  have hfiber (z : V) (hz : z ∈ boundary G A) :
      (N.filter (fun v => label v = z)).card ≤ t := by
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
    exact atom_degree_eleven_arc_trans hL hA hsub hdegree hx hyA hx hzA hxy hxz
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
  have hLle : L.card ≤ 4 := by omega
  have hn : n ≤ 6 := (hfiber (label y) (hlabel_boundary hyA)).trans ht₆
  generalize L.card = m at hLpos hLle hsum
  interval_cases m <;> change 11 = _ * n at hsum <;> omega

private abbrev crossingLabel (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (v : V) : Finset V :=
  (univ \ U).bipartiteAbove G.Adj v

private theorem crossingLabel_subset_boundary (hsub : A ⊆ U) {v : V} (hv : v ∈ A) :
    crossingLabel G U v ⊆ boundary G A := by
  intro z hz
  simp only [crossingLabel, mem_bipartiteAbove, mem_sdiff, mem_univ, true_and] at hz
  exact mem_boundary.mpr ⟨fun h => hz.1 (hsub h), v, hv, hz.2⟩

/-- The sum of intersections with a fixed label splits into a constant contribution
from each internal edge and a residual sum over the other atom vertices. -/
private theorem atom_label_intersection_split {r t n : ℕ} (hL : ShapeL G U)
    (hsub : A ⊆ U) (hA : A.Nonempty) (hn : 0 < n)
    (ht : ∀ z ∈ boundary G A, (A.bipartiteBelow G.Adj z).card = t)
    (hr : ∀ v ∈ A, (crossingLabel G U v).card = r)
    (hdegree : ∀ v ∈ A, (A.bipartiteAbove G.Adj v).card = n) :
    ∃ c : ℕ, (∀ v ∈ A, ∀ w ∈ A, G.Adj v w →
        (crossingLabel G U v ∩ crossingLabel G U w).card = c) ∧
      ∀ v ∈ A, n * c +
        ∑ w ∈ (A.erase v \ A.bipartiteAbove G.Adj v),
          (crossingLabel G U v ∩ crossingLabel G U w).card = r * (t - 1) := by
  classical
  let label := crossingLabel G U
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ : (A.bipartiteAbove G.Adj a).Nonempty :=
    card_pos.mp ((hdegree a ha).symm ▸ hn)
  obtain ⟨hbA, hab⟩ := (mem_bipartiteAbove G.Adj).mp hb
  let c := (label a ∩ label b).card
  have hmap (f : G ≃g G) (v w : V) :
      (label v ∩ label w).card = (label (f v) ∩ label (f w)).card := by
    apply card_equiv f.toEquiv
    intro z
    change z ∈ label v ∩ label w ↔ f z ∈ label (f v) ∩ label (f w)
    simp only [label, crossingLabel, mem_inter, mem_bipartiteAbove, mem_sdiff, mem_univ,
      true_and, hL.preserves, f.map_adj_iff]
  have hedge (v : V) (hv : v ∈ A) (w : V) (hw : w ∈ A) (hvw : G.Adj v w) :
      (label v ∩ label w).card = c := by
    obtain ⟨f, ⟨hf₁, hf₂⟩ | ⟨hf₁, hf₂⟩⟩ :=
      hL.internal_trans (hsub ha) (hsub hbA) (hsub hv) (hsub hw) hab hvw
    · simpa only [hf₁, hf₂] using (hmap f a b).symm
    · simpa only [hf₁, hf₂, inter_comm (label w) (label v)] using (hmap f a b).symm
  refine ⟨c, hedge, fun v hv => ?_⟩
  let N := A.bipartiteAbove G.Adj v
  have hNsub : N ⊆ A.erase v := by
    intro w hw
    obtain ⟨hwA, hvw⟩ := (mem_bipartiteAbove G.Adj).mp hw
    exact mem_erase.mpr ⟨hvw.ne.symm, hwA⟩
  have hNsum : ∑ w ∈ N, (label v ∩ label w).card = n * c := by
    rw [sum_const_nat (fun w hw => by
      obtain ⟨hwA, hvw⟩ := (mem_bipartiteAbove G.Adj).mp hw
      exact hedge v hv w hwA hvw), hdegree v hv]
  rw [← hNsum, add_comm, sum_sdiff hNsub]
  calc
    _ = ∑ w ∈ A.erase v, ((label v).bipartiteAbove G.Adj w).card := by
      refine sum_congr rfl fun w _ => congrArg Finset.card ?_
      ext z
      simp only [label, crossingLabel, mem_inter, mem_bipartiteAbove, mem_sdiff, mem_univ, true_and]
      tauto
    _ = ∑ z ∈ label v, ((A.erase v).bipartiteBelow G.Adj z).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj
    _ = (label v).card * (t - 1) := by
      apply sum_const_nat
      intro z hz
      have hvz : G.Adj v z := ((mem_bipartiteAbove G.Adj).mp hz).2
      have hmem : v ∈ A.bipartiteBelow G.Adj z := (mem_bipartiteBelow G.Adj).mpr ⟨hv, hvz⟩
      change ((A.erase v).filter (fun w => G.Adj w z)).card = t - 1
      rw [filter_erase]
      change ((A.bipartiteBelow G.Adj z).erase v).card = t - 1
      rw [card_erase_of_mem hmem, ht z (crossingLabel_subset_boundary hsub hv hz)]
    _ = r * (t - 1) := congrArg (fun a => a * (t - 1)) (hr v hv)

private theorem atom_pair_label_obstruction (hL : ShapeL G U) (hsub : A ⊆ U)
    (hA : A.Nonempty) (hsize : A.card ≤ 15)
    (hlabels : Nat.choose (boundary G A).card 2 < A.card)
    (ht : ∀ z ∈ boundary G A, (A.bipartiteBelow G.Adj z).card = 6)
    (hr : ∀ v ∈ A, (crossingLabel G U v).card = 2)
    (hdegree : ∀ v ∈ A, (A.bipartiteAbove G.Adj v).card = 10) : False := by
  obtain ⟨c, hedge, hsplit⟩ := atom_label_intersection_split hL hsub hA (by decide) ht hr hdegree
  let label := crossingLabel G U
  let missing (v : V) := A.erase v \ A.bipartiteAbove G.Adj v
  have hsum (v : V) (hv : v ∈ A) : ∑ w ∈ missing v, (label v ∩ label w).card ≤ 8 := by
    calc
      _ ≤ ∑ _w ∈ missing v, 2 := sum_le_sum fun _ _ =>
        (card_le_card inter_subset_left).trans_eq (hr v hv)
      _ = (missing v).card * 2 := sum_const_nat fun _ _ => rfl
      _ ≤ 8 := by
        have hNsub : A.bipartiteAbove G.Adj v ⊆ A.erase v := by
          intro w hw
          obtain ⟨hwA, hvw⟩ := (mem_bipartiteAbove G.Adj).mp hw
          exact mem_erase.mpr ⟨hvw.ne.symm, hwA⟩
        rw [show (missing v).card = A.card - 1 - 10 by
          change (A.erase v \ A.bipartiteAbove G.Adj v).card = _
          rw [card_sdiff_of_subset hNsub, card_erase_of_mem hv, hdegree v hv]]
        omega
  obtain ⟨a, ha⟩ := hA
  have hca := hsplit a ha
  have hres := hsum a ha
  have hc : c = 1 := by
    change 10 * c + (∑ w ∈ missing a, (label a ∩ label w).card) = 10 at hca
    omega
  have hinj : (A : Set V).InjOn label := by
    intro v hv w hw he
    by_contra hne
    have hcard : (label v ∩ label w).card = 2 := by
      rw [← he, inter_self]
      exact hr v hv
    by_cases hadj : G.Adj v w
    · have h : (label v ∩ label w).card = c := hedge v hv w hw hadj
      omega
    · have hmem : w ∈ missing v := by
        exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨Ne.symm hne, hw⟩,
          fun hwN => hadj ((mem_bipartiteAbove G.Adj).mp hwN).2⟩
      have hle := single_le_sum (f := fun z => (label v ∩ label z).card)
        (fun _ _ => Nat.zero_le _) hmem
      have hzero := hsplit v hv
      change 10 * c + (∑ z ∈ missing v, (label v ∩ label z).card) = 10 at hzero
      omega
  have hle := card_le_card_of_injOn (t := (boundary G A).powersetCard 2) label
    (fun v hv => mem_powersetCard.mpr ⟨crossingLabel_subset_boundary hsub hv, hr v hv⟩) hinj
  rw [card_powersetCard] at hle
  omega

private theorem atom_triple_label_obstruction (hL : ShapeL G U) (hsub : A ⊆ U)
    (hA : A.Nonempty) (hsize : A.card = 10)
    (ht : ∀ z ∈ boundary G A, (A.bipartiteBelow G.Adj z).card = 6)
    (hr : ∀ v ∈ A, (crossingLabel G U v).card = 3)
    (hdegree : ∀ v ∈ A, (A.bipartiteAbove G.Adj v).card = 9) : False := by
  obtain ⟨c, _, hsplit⟩ := atom_label_intersection_split hL hsub hA (by decide) ht hr hdegree
  obtain ⟨v, hv⟩ := hA
  have hclique : A.bipartiteAbove G.Adj v = A.erase v := by
    apply eq_of_subset_of_card_le
    · intro w hw
      obtain ⟨hwA, hvw⟩ := (mem_bipartiteAbove G.Adj).mp hw
      exact mem_erase.mpr ⟨hvw.ne.symm, hwA⟩
    · rw [card_erase_of_mem hv, hsize, hdegree v hv]
  have h := hsplit v hv
  simp only [hclique, sdiff_self, bot_eq_empty, sum_empty, add_zero] at h
  omega

/-- Every finite connected 12-regular graph of shape (L) has vertex connectivity at least six. -/
theorem six_le_vertexConnectivity_of_degree_twelve
    (hconn : G.Connected) (hreg : ∀ v, G.degree v = 12) (hL : ShapeL G U) :
    6 ≤ vertexConnectivity G := by
  have hthree : 3 ≤ vertexConnectivity G :=
    minFac_add_one_le_vertexConnectivity (d := 12) (by decide) (by decide) hconn hreg hL
  by_contra! hfail
  have hlt : vertexConnectivity G < 12 := by omega
  obtain ⟨A, hA⟩ := exists_atom_of_vertexConnectivity_lt_degree hreg hconn.nonempty hlt
  obtain ⟨a, ha⟩ := hA.1.1
  have hsize := degree_le_card_erase_add_boundary (G := G) ha
  rw [hreg, hA.1.2.2] at hsize
  obtain ⟨r, t, k, hr, hk, hd, hcount, hsub, hboundary, ht, hr_const⟩ :=
    atom_crossing_counts hL hconn hreg (by omega) hlt hA (by omega)
  have hdegree_size : 12 ≤ A.card - 1 + r := by
    have h := (card_le_card (neighborFinset_subset_erase_union_crossing hboundary ha)).trans
      (card_union_le _ _)
    rwa [card_neighborFinset_eq_degree, hreg, card_erase_of_mem ha, hr_const a ha] at h
  have hcases := degreeTwelve_atom_cases hthree (by omega) (by omega) hr hk hd hcount hdegree_size
  have hdegree := atom_internal_degree hreg hsub hboundary hr_const
  have hpair (hr₂ : r = 2) (ht₆ : t = 6) (hle : A.card ≤ 15)
      (hlabels : Nat.choose (boundary G A).card 2 < A.card) : False :=
    atom_pair_label_obstruction hL hsub hA.1.1 hle hlabels
      (fun z hz => (ht z hz).trans ht₆) (fun v hv => (hr_const v hv).trans hr₂)
      (fun v hv => by simpa only [hr₂] using hdegree v hv)
  rcases hcases with hr₁ | ⟨hκ₄, ha₁₂, hr₂, ht₆⟩ | ⟨hκ₅, ha₁₅, hr₂, ht₆⟩ |
    ⟨_, ha₁₀, hr₃, ht₆⟩
  · have ht_le : t ≤ 6 := by
      have := Nat.mul_le_mul_right t hk
      omega
    exact atom_single_label_obstruction hL hA hsub (by rw [hA.1.2.2]; omega) ht_le ht
      (fun v hv => (hr_const v hv).trans hr₁) (fun v hv => by simpa only [hr₁] using hdegree v hv)
  · exact hpair hr₂ ht₆ (by omega) (by rw [hA.1.2.2, hκ₄, ha₁₂]; decide)
  · exact hpair hr₂ ht₆ (by omega) (by rw [hA.1.2.2, hκ₅, ha₁₅]; decide)
  · exact atom_triple_label_obstruction hL hsub hA.1.1 ha₁₀
      (fun z hz => (ht z hz).trans ht₆) (fun v hv => (hr_const v hv).trans hr₃)
      (fun v hv => by simpa only [hr₃] using hdegree v hv)

end Atom

private abbrev ProductVertex := ULift.{u} (Fin 2) × Fin 3 × Fin 6
private abbrev BoundaryVertex := Fin 3 × Fin 2
private abbrev DegreeTwelveVertex := ProductVertex.{u} ⊕ BoundaryVertex

private def degreeTwelveAdj : DegreeTwelveVertex.{u} → DegreeTwelveVertex.{u} → Prop
  | .inl x, .inl y => x.1 = y.1 ∧ x.2.1 ≠ y.2.1 ∧ x.2.2 ≠ y.2.2
  | .inl x, .inr z => x.2.1 = z.1
  | .inr z, .inl x => x.2.1 = z.1
  | .inr _, .inr _ => False

private def degreeTwelveGraph : SimpleGraph DegreeTwelveVertex.{u} where
  Adj := degreeTwelveAdj
  symm.symm := by
    intro x y h
    cases x <;> cases y
    · exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
    · exact h
    · exact h
    · exact h
  loopless.irrefl := by
    intro x
    cases x with
    | inl x => exact fun h => h.2.1 rfl
    | inr _ => exact id

private instance degreeTwelveDecidableRel : DecidableRel degreeTwelveAdj.{u} :=
  fun x y => match x, y with
  | .inl x, .inl y =>
    inferInstanceAs (Decidable (x.1 = y.1 ∧ x.2.1 ≠ y.2.1 ∧ x.2.2 ≠ y.2.2))
  | .inl x, .inr z => inferInstanceAs (Decidable (x.2.1 = z.1))
  | .inr z, .inl x => inferInstanceAs (Decidable (x.2.1 = z.1))
  | .inr _, .inr _ => inferInstanceAs (Decidable False)

private instance degreeTwelveDecidableAdj : DecidableRel degreeTwelveGraph.{u}.Adj :=
  degreeTwelveDecidableRel

private def degreeTwelveU : Finset DegreeTwelveVertex.{u} :=
  univ.filter fun v => v.isLeft = true

@[simp] private theorem product_mem_U (x : ProductVertex.{u}) : .inl x ∈ degreeTwelveU := by
  simp [degreeTwelveU]

@[simp] private theorem boundary_not_mem_U (z : BoundaryVertex) : .inr z ∉ degreeTwelveU.{u} := by
  simp [degreeTwelveU]

private theorem mem_U_iff (v : DegreeTwelveVertex.{u}) :
    v ∈ degreeTwelveU ↔ ∃ x : ProductVertex.{u}, v = .inl x := by
  cases v <;> simp

private theorem not_mem_U_iff (v : DegreeTwelveVertex.{u}) :
    v ∉ degreeTwelveU ↔ ∃ z : BoundaryVertex, v = .inr z := by
  cases v <;> simp

private def degreeTwelveIso (s : Equiv.Perm (ULift.{u} (Fin 2))) (p : Equiv.Perm (Fin 3))
    (q : Equiv.Perm (Fin 6)) (b : Equiv.Perm (Fin 2)) :
    degreeTwelveGraph.{u} ≃g degreeTwelveGraph.{u} where
  toEquiv := Equiv.sumCongr (Equiv.prodCongr s (Equiv.prodCongr p q)) (Equiv.prodCongr p b)
  map_rel_iff' := by
    intro x y
    cases x <;> cases y <;> simp [degreeTwelveGraph, degreeTwelveAdj]

private theorem perm_maps_pair {X : Type*} {x y a b : X} (hxy : x ≠ y)
    (hab : a ≠ b) : ∃ f : Equiv.Perm X, f x = a ∧ f y = b := by
  classical
  let g := Equiv.swap x a
  have hg : g x = a := Equiv.swap_apply_left _ _
  have hgy : g y ≠ a := fun h => hxy (g.injective (hg.trans h.symm))
  refine ⟨g.trans (Equiv.swap (g y) b), ?_, ?_⟩
  · change Equiv.swap (g y) b (g x) = a
    rw [hg, Equiv.swap_apply_of_ne_of_ne hgy.symm hab]
  · exact Equiv.swap_apply_left _ _

private theorem degreeTwelve_internal_trans (u v x y : ProductVertex.{u})
    (huv : degreeTwelveAdj (.inl u) (.inl v)) (hxy : degreeTwelveAdj (.inl x) (.inl y)) :
    ∃ f : degreeTwelveGraph.{u} ≃g degreeTwelveGraph.{u},
      f (.inl u) = .inl x ∧ f (.inl v) = .inl y := by
  obtain ⟨huv₀, huv₁, huv₂⟩ := huv
  obtain ⟨hxy₀, hxy₁, hxy₂⟩ := hxy
  obtain ⟨p, hp₁, hp₂⟩ := perm_maps_pair huv₁ hxy₁
  obtain ⟨q, hq₁, hq₂⟩ := perm_maps_pair huv₂ hxy₂
  refine ⟨degreeTwelveIso (Equiv.swap u.1 x.1) p q (Equiv.refl _), ?_, ?_⟩
  · change Sum.inl (Equiv.swap u.1 x.1 u.1, p u.2.1, q u.2.2) = Sum.inl x
    simp [hp₁, hq₁]
  · change Sum.inl (Equiv.swap u.1 x.1 v.1, p v.2.1, q v.2.2) = Sum.inl y
    simp [← huv₀, hxy₀, hp₂, hq₂]

private theorem degreeTwelve_cross_trans (u x : ProductVertex.{u}) (w z : BoundaryVertex)
    (huw : degreeTwelveAdj (.inl u) (.inr w)) (hxz : degreeTwelveAdj (.inl x) (.inr z)) :
    ∃ f : degreeTwelveGraph.{u} ≃g degreeTwelveGraph.{u},
      f (.inl u) = .inl x ∧ f (.inr w) = .inr z := by
  change u.2.1 = w.1 at huw
  change x.2.1 = z.1 at hxz
  let p := Equiv.swap u.2.1 x.2.1
  refine ⟨degreeTwelveIso (Equiv.swap u.1 x.1) p (Equiv.swap u.2.2 x.2.2)
    (Equiv.swap w.2 z.2), ?_, ?_⟩
  · change Sum.inl (Equiv.swap u.1 x.1 u.1, p u.2.1, Equiv.swap u.2.2 x.2.2 u.2.2) = Sum.inl x
    simp [p]
  · change Sum.inr (p w.1, Equiv.swap w.2 z.2 w.2) = Sum.inr z
    simp [p, ← huw, hxz]

private abbrev commonNeighborCount (x y : DegreeTwelveVertex.{u}) : ℕ :=
  (degreeTwelveGraph.neighborFinset x ∩ degreeTwelveGraph.neighborFinset y).card

private theorem commonNeighborCount_map (f : degreeTwelveGraph.{u} ≃g degreeTwelveGraph.{u})
    (x y : DegreeTwelveVertex.{u}) : commonNeighborCount x y = commonNeighborCount (f x) (f y) := by
  apply card_equiv f.toEquiv
  intro z
  change z ∈ _ ↔ f z ∈ _
  simp only [mem_inter, mem_neighborFinset, f.map_adj_iff]

private abbrev productZero : ProductVertex.{u} := (⟨0⟩, 0, 0)
private abbrev productNext : ProductVertex.{u} := (⟨0⟩, 1, 1)
private abbrev boundaryZero : BoundaryVertex := (0, 0)

private theorem degreeTwelve_internal_commonNeighbors (x y : ProductVertex.{u})
    (hxy : degreeTwelveAdj (.inl x) (.inl y)) : commonNeighborCount (.inl x) (.inl y) = 4 := by
  obtain ⟨f, hfx, hfy⟩ := degreeTwelve_internal_trans x y productZero productNext hxy (by decide)
  rw [commonNeighborCount_map f, hfx, hfy]
  decide

private theorem degreeTwelve_cross_commonNeighbors (x : ProductVertex.{u}) (z : BoundaryVertex)
    (hxz : degreeTwelveAdj (.inl x) (.inr z)) : commonNeighborCount (.inl x) (.inr z) = 0 := by
  obtain ⟨f, hfx, hfz⟩ := degreeTwelve_cross_trans x productZero z boundaryZero hxz (by decide)
  rw [commonNeighborCount_map f, hfx, hfz]
  decide

private theorem product_has_internal_neighbor :
    ∀ x : ProductVertex.{u}, ∃ y : ProductVertex.{u}, degreeTwelveAdj (.inl x) (.inl y) := by
  decide

private theorem degreeTwelve_mem_U_iff (x : DegreeTwelveVertex.{u}) :
    x ∈ degreeTwelveU ↔ ∃ y, degreeTwelveGraph.Adj x y ∧ commonNeighborCount x y = 4 := by
  cases x with
  | inl x =>
    obtain ⟨y, hxy⟩ := product_has_internal_neighbor x
    exact ⟨fun _ => ⟨.inl y, hxy, degreeTwelve_internal_commonNeighbors x y hxy⟩,
      fun _ => product_mem_U x⟩
  | inr z =>
    refine ⟨fun h => (boundary_not_mem_U z h).elim, ?_⟩
    rintro ⟨y, hzy, hcount⟩
    cases y with
    | inl y =>
      have hzero := degreeTwelve_cross_commonNeighbors y z hzy
      have heq : commonNeighborCount (.inr z) (.inl y) = commonNeighborCount (.inl y) (.inr z) :=
        congrArg Finset.card (inter_comm _ _)
      omega
    | inr _ => exact hzy.elim

private theorem degreeTwelve_shape : ShapeL degreeTwelveGraph.{u} degreeTwelveU := by
  constructor
  · intro f x
    simp only [degreeTwelve_mem_U_iff]
    constructor
    · rintro ⟨y, hxy, hcount⟩
      refine ⟨f.symm y, f.map_adj_iff.mp (by simpa using hxy), ?_⟩
      have hmap := commonNeighborCount_map f x (f.symm y)
      simpa only [RelIso.apply_symm_apply] using hmap.trans
        (show commonNeighborCount (f x) (f (f.symm y)) = 4 by simpa using hcount)
    · rintro ⟨y, hxy, hcount⟩
      exact ⟨f y, f.map_adj_iff.mpr hxy, (commonNeighborCount_map f x y).symm.trans hcount⟩
  · intro x y h
    by_cases hx : x ∈ degreeTwelveU
    · obtain ⟨x, rfl⟩ := (mem_U_iff x).mp hx
      obtain ⟨y, rfl⟩ := (mem_U_iff y).mp (h.mp hx)
      refine ⟨degreeTwelveIso (Equiv.swap x.1 y.1) (Equiv.swap x.2.1 y.2.1)
        (Equiv.swap x.2.2 y.2.2) (Equiv.refl _), ?_⟩
      change Sum.inl (Equiv.swap x.1 y.1 x.1, Equiv.swap x.2.1 y.2.1 x.2.1,
        Equiv.swap x.2.2 y.2.2 x.2.2) = Sum.inl y
      simp
    · obtain ⟨x, rfl⟩ := (not_mem_U_iff x).mp hx
      obtain ⟨y, rfl⟩ := (not_mem_U_iff y).mp (fun hy => hx (h.mpr hy))
      refine ⟨degreeTwelveIso (Equiv.refl _) (Equiv.swap x.1 y.1) (Equiv.refl _)
        (Equiv.swap x.2 y.2), ?_⟩
      change Sum.inr (Equiv.swap x.1 y.1 x.1, Equiv.swap x.2 y.2 x.2) = Sum.inr y
      simp
  · intro x y hx hy
    obtain ⟨_, rfl⟩ := (not_mem_U_iff x).mp hx
    obtain ⟨_, rfl⟩ := (not_mem_U_iff y).mp hy
    exact id
  · exact ⟨.inl productZero, product_mem_U _, .inl productNext, product_mem_U _, by decide⟩
  · exact ⟨.inl productZero, product_mem_U _, .inr boundaryZero, boundary_not_mem_U _, by decide⟩
  · intro u v x y hu hv hx hy huv hxy
    obtain ⟨u, rfl⟩ := (mem_U_iff u).mp hu
    obtain ⟨v, rfl⟩ := (mem_U_iff v).mp hv
    obtain ⟨x, rfl⟩ := (mem_U_iff x).mp hx
    obtain ⟨y, rfl⟩ := (mem_U_iff y).mp hy
    obtain ⟨f, hf⟩ := degreeTwelve_internal_trans u v x y huv hxy
    exact ⟨f, Or.inl hf⟩
  · intro u w x z hu hw hx hz huw hxz
    obtain ⟨u, rfl⟩ := (mem_U_iff u).mp hu
    obtain ⟨w, rfl⟩ := (not_mem_U_iff w).mp hw
    obtain ⟨x, rfl⟩ := (mem_U_iff x).mp hx
    obtain ⟨z, rfl⟩ := (not_mem_U_iff z).mp hz
    exact degreeTwelve_cross_trans u x w z huw hxz

private theorem degreeTwelve_connected : degreeTwelveGraph.{u}.Connected := by
  refine (connected_iff_exists_forall_reachable (G := degreeTwelveGraph)).mpr ⟨.inr boundaryZero, ?_⟩
  have hproduct (x : ProductVertex.{u}) : degreeTwelveGraph.Reachable (.inr boundaryZero) (.inl x) := by
    by_cases hlabel : x.2.1 = 0
    · have hadj : degreeTwelveGraph.Adj (.inr boundaryZero) (.inl x) := hlabel
      exact hadj.reachable
    · obtain ⟨j, hj⟩ : ∃ j : Fin 6, j ≠ x.2.2 := (by decide : ∀ k : Fin 6, ∃ j : Fin 6, j ≠ k) _
      let y : ProductVertex.{u} := (x.1, 0, j)
      exact (show degreeTwelveGraph.Adj (.inr boundaryZero) (.inl y) from rfl).reachable.trans
        (show degreeTwelveGraph.Adj (.inl y) (.inl x) from ⟨rfl, Ne.symm hlabel, hj⟩).reachable
  rintro (x | z)
  · exact hproduct x
  · let x : ProductVertex.{u} := (⟨0⟩, z.1, 0)
    exact (hproduct x).trans
      (show degreeTwelveGraph.Adj (.inl x) (.inr z) from rfl).reachable

private theorem degreeTwelve_regular : ∀ v, degreeTwelveGraph.{u}.degree v = 12 := by
  decide

private def inFirstCopy : DegreeTwelveVertex.{u} → Bool
  | .inl x => decide (x.1 = ⟨0⟩)
  | .inr _ => false

private theorem degree_twelve_sharp :
    ShapeL degreeTwelveGraph.{u} degreeTwelveU ∧ degreeTwelveGraph.{u}.Connected ∧
      (∀ v, degreeTwelveGraph.{u}.degree v = 12) ∧ vertexConnectivity degreeTwelveGraph.{u} = 6 := by
  refine ⟨degreeTwelve_shape, degreeTwelve_connected, degreeTwelve_regular, le_antisymm ?_ ?_⟩
  · let A : Finset DegreeTwelveVertex.{u} := univ.filter fun v => inFirstCopy v = true
    let W : Finset DegreeTwelveVertex.{u} := univ \ degreeTwelveU
    have hA : A.Nonempty := ⟨.inl productZero, by decide⟩
    have hfar : (opposite degreeTwelveGraph A).Nonempty := ⟨.inl (⟨1⟩, 0, 0), by decide⟩
    have hb : boundary degreeTwelveGraph A = W := by decide
    have hcard : W.card = 6 := by decide
    have hle : vertexConnectivity degreeTwelveGraph ≤ W.card :=
      connectivity_le_cut degreeTwelveGraph (hb ▸ boundary_separates hA hfar)
    simpa only [hcard] using hle
  · exact six_le_vertexConnectivity_of_degree_twelve degreeTwelve_connected degreeTwelve_regular
      degreeTwelve_shape

/-- A finite, connected, 12-regular graph of shape (L) with vertex connectivity six. -/
theorem exists_degree_twelve_shapeL :
    ∃ (G : SimpleGraph ((ULift.{u} (Fin 2) × Fin 3 × Fin 6) ⊕ (Fin 3 × Fin 2)))
      (U : Finset ((ULift.{u} (Fin 2) × Fin 3 × Fin 6) ⊕ (Fin 3 × Fin 2)))
      (adj : DecidableRel G.Adj),
      letI := adj
      ShapeL G U ∧ G.Connected ∧ (∀ v, G.degree v = 12) ∧ vertexConnectivity G = 6 :=
  ⟨degreeTwelveGraph, degreeTwelveU, degreeTwelveDecidableAdj, degree_twelve_sharp⟩

end D5.S3.Combinatorics.Graph.VertexConnectivity
