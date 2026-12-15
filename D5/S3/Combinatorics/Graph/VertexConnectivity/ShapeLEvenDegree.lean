/- GID: D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLEvenDegree
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/VertexConnectivity/ShapeLEvenDegree
   mirror-E: none(waiver:no-computational-evidence)
   anchors: [mathlib/module/Mathlib.Combinatorics.Enumerative.DoubleCounting]
   utility: none
   digest: Shape L has connectivity at least six at even degrees of residue zero or two modulo six. -/

import D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLDegreeTwelve

/-!
# Even-degree vertex connectivity in shape (L)

The bound of six holds for even degrees at least twelve congruent to zero or
two modulo six. The atom argument for higher degrees uses uniform counting
of crossing labels and the odd internal degree of a singly labeled atom.
See [Bašić and Potočnik, §6](https://arxiv.org/html/2612.18646v1#S6.p2.1)
and [issue #44549](https://github.com/the-omega-institute/trureturing/issues/44549).
-/

set_option autoImplicit false

universe u

namespace D5.S3.Combinatorics.Graph.VertexConnectivity

open Finset SimpleGraph
open D5.S3.Combinatorics.Graph.MutualVisibility (vertexConnectivity)

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable {U A : Finset V} [DecidableRel G.Adj]

private theorem atom_single_label_divisor {n t : ℕ} (hn : Odd n) (htn : t < n)
    (hL : ShapeL G U) (hA : IsAtom G A)
    (hsub : A ⊆ U)
    (ht : ∀ z ∈ boundary G A, (A.bipartiteBelow G.Adj z).card = t)
    (hr : ∀ v ∈ A, ((univ \ U).bipartiteAbove G.Adj v).card = 1)
    (hdegree : ∀ v ∈ A, (A.bipartiteAbove G.Adj v).card = n) :
    ∃ m : ℕ, 2 ≤ m ∧ m < (boundary G A).card ∧ m ∣ n := by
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
  have hN : N.card = n := hdegree x hx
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
    exact atom_internal_arc_trans_of_odd hn hL hA hsub hdegree hx hyA hx hzA hxy hxz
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
  let fiberSize := (N.filter (fun v => label v = label y)).card
  have hsum := card_eq_sum_card_image label N
  change N.card = ∑ z ∈ L, (N.filter (fun v => label v = z)).card at hsum
  rw [sum_const_nat (fun z hz => (hfiber_const z hz).symm), hN] at hsum
  have hLpos : 0 < L.card := card_pos.mpr ⟨label y, mem_image_of_mem label hy⟩
  have hLcard := card_le_card hLsub
  rw [card_erase_of_mem (hlabel_boundary hx)] at hLcard
  have hfiber_le : fiberSize ≤ t := hfiber (label y) (hlabel_boundary hyA)
  refine ⟨L.card, ?_, ?_, fiberSize, hsum⟩
  · by_contra! h
    have hone : L.card = 1 := by omega
    rw [hone, one_mul] at hsum
    omega
  · have hpos : 0 < (boundary G A).card := card_pos.mpr ⟨label x, hlabel_boundary hx⟩
    omega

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

private theorem atom_pair_label_obstruction {n t : ℕ} (hL : ShapeL G U) (hsub : A ⊆ U)
    (hA : A.Nonempty) (hn : 0 < n) (hsize : A.card < n + t)
    (hlabels : Nat.choose (boundary G A).card 2 < A.card) (hsum_degree : 2 * (t - 1) = n)
    (ht : ∀ z ∈ boundary G A, (A.bipartiteBelow G.Adj z).card = t)
    (hr : ∀ v ∈ A, (crossingLabel G U v).card = 2)
    (hdegree : ∀ v ∈ A, (A.bipartiteAbove G.Adj v).card = n) : False := by
  obtain ⟨c, hedge, hsplit⟩ := atom_label_intersection_split hL hsub hA hn ht hr hdegree
  let label := crossingLabel G U
  obtain ⟨v, hv⟩ := hA
  have hc_pos : 0 < c := by
    by_contra! hc
    have hcz : c = 0 := by omega
    obtain ⟨z, hz⟩ : (label v).Nonempty := card_pos.mp (by rw [hr v hv]; decide)
    have hdisj : Disjoint (A.bipartiteAbove G.Adj v) (A.bipartiteBelow G.Adj z) := by
      refine disjoint_left.mpr fun w hwN hwB => ?_
      obtain ⟨hw, hvw⟩ := (mem_bipartiteAbove G.Adj).mp hwN
      have hzw : z ∈ label w := (mem_bipartiteAbove G.Adj).mpr
        ⟨((mem_bipartiteAbove G.Adj).mp hz).1, ((mem_bipartiteBelow G.Adj).mp hwB).2⟩
      have hpos := card_pos.mpr ⟨z, mem_inter.mpr ⟨hz, hzw⟩⟩
      rw [hedge v hv w hw hvw, hcz] at hpos
      exact (Nat.lt_irrefl 0) hpos
    have hle : ((A.bipartiteAbove G.Adj v) ∪ (A.bipartiteBelow G.Adj z)).card ≤ A.card :=
      card_le_card (union_subset
        (fun _ hw => ((mem_bipartiteAbove G.Adj).mp hw).1)
        (fun _ hw => ((mem_bipartiteBelow G.Adj).mp hw).1))
    rw [card_union_of_disjoint hdisj, hdegree v hv, ht z (crossingLabel_subset_boundary hsub hv hz)]
      at hle
    omega
  have hc : c = 1 := by
    have h := hsplit v hv
    rw [hsum_degree] at h
    by_contra hne
    have hmul := Nat.mul_le_mul_left n (show 2 ≤ c by omega)
    rw [Nat.mul_comm n 2] at hmul
    omega
  have hinj : (A : Set V).InjOn label := by
    intro x hx y hy he
    by_contra hne
    have hcard : (label x ∩ label y).card = 2 := by
      rw [← he, inter_self]
      exact hr x hx
    by_cases hadj : G.Adj x y
    · exact (by decide : (2 : ℕ) ≠ 1) (hcard.symm.trans ((hedge x hx y hy hadj).trans hc))
    · have hmem : y ∈ A.erase x \ A.bipartiteAbove G.Adj x :=
        mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => hne h.symm, hy⟩,
          fun hyN => hadj ((mem_bipartiteAbove G.Adj).mp hyN).2⟩
      have hle := single_le_sum (f := fun z => (label x ∩ label z).card)
        (fun _ _ => Nat.zero_le _) hmem
      have hzero := hsplit x hx
      rw [hsum_degree, hc, mul_one] at hzero
      change n + (∑ z ∈ A.erase x \ A.bipartiteAbove G.Adj x, (label x ∩ label z).card) = n
        at hzero
      omega
  have hle := card_le_card_of_injOn (t := (boundary G A).powersetCard 2) label
    (fun w hw => mem_powersetCard.mpr ⟨crossingLabel_subset_boundary hsub hw, hr w hw⟩) hinj
  rw [card_powersetCard] at hle
  omega

/-- For even degree at least twelve congruent to zero or two modulo six,
every finite connected graph of shape (L) has vertex connectivity at least six. -/
theorem six_le_vertexConnectivity_of_even_degree {d : ℕ}
    (hd : 12 ≤ d) (heven : Even d) (hmod : d % 6 = 0 ∨ d % 6 = 2)
    (hconn : G.Connected) (hreg : ∀ v, G.degree v = d) (hL : ShapeL G U) :
    6 ≤ vertexConnectivity G := by
  obtain ⟨s, rfl⟩ := heven
  rw [← two_mul] at hd hmod hreg
  by_cases hsix : s = 6
  · subst s
    exact six_le_vertexConnectivity_of_degree_twelve hconn hreg hL
  have hs : 7 ≤ s := by omega
  by_contra! hfail
  have hlt : vertexConnectivity G < 2 * s := by omega
  obtain ⟨A, hA⟩ := exists_atom_of_vertexConnectivity_lt_degree hreg hconn.nonempty hlt
  obtain ⟨v, hv⟩ := hA.1.1
  have hasize := degree_le_card_erase_add_boundary (G := G) hv
  rw [hreg, hA.1.2.2] at hasize
  obtain ⟨r, t, k, hr, hk, hdt, hcount, hsub, hboundary, ht, hr_const⟩ :=
    atom_crossing_counts hL hconn hreg (by omega) hlt hA (by omega)
  have ht_le : t ≤ s := by
    have := Nat.mul_le_mul_right t hk
    omega
  have hcross : A.card * r ≤ 5 * t := by
    rw [hcount]
    exact Nat.mul_le_mul_right t (by omega)
  have hint := atom_internal_degree_of_crossing hreg hsub hboundary hr_const
  have hsize : 2 * s ≤ A.card - 1 + r := by
    have h := (card_le_card (neighborFinset_subset_erase_union_crossing hboundary hv)).trans
      (card_union_le _ _)
    rwa [card_neighborFinset_eq_degree, hreg, card_erase_of_mem hv, hr_const v hv] at h
  have hr_le : r ≤ 3 := by
    by_contra! h
    have hb := Nat.mul_le_mul_left A.card (show 4 ≤ r by omega)
    rw [Nat.mul_comm A.card 4] at hb
    omega
  interval_cases r
  · obtain ⟨m, hm₂, hm, q, hq⟩ :=
      atom_single_label_divisor (n := 2 * s - 1) (show Odd (2 * s - 1) from ⟨s - 1, by omega⟩)
        (t := t) (by omega) hL hA hsub ht hr_const hint
    rw [hA.1.2.2] at hm
    have hm₄ : m ≤ 4 := by omega
    interval_cases m <;> omega
  · have hk₂ : k = 2 := by
      by_contra hkne
      have hkt := Nat.mul_le_mul_right t (show 3 ≤ k by omega)
      rw [Nat.mul_comm A.card 2] at hcross
      omega
    have hts : t = s := by rw [hk₂] at hdt; omega
    have hlabels : Nat.choose (boundary G A).card 2 < A.card := by
      have hchoose : Nat.choose (boundary G A).card 2 ≤ Nat.choose 5 2 :=
        Nat.choose_le_choose 2 (by rw [hA.1.2.2]; omega)
      have : Nat.choose 5 2 = 10 := by decide
      omega
    rw [Nat.mul_comm A.card 2] at hcross
    exact atom_pair_label_obstruction (n := 2 * s - 2) (t := t) hL hsub hA.1.1 (by omega) (by omega)
      hlabels (by omega) ht hr_const hint
  · rw [Nat.mul_comm A.card 3] at hcross
    omega

end D5.S3.Combinatorics.Graph.VertexConnectivity
