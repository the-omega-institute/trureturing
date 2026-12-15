/- GID: D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLEvenDegree
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/VertexConnectivity/ShapeLEvenDegree
   mirror-E: none(waiver:no-computational-evidence)
   anchors: [mathlib/module/Mathlib.Combinatorics.Enumerative.DoubleCounting]
   utility: none
   digest: Sharp connectivity six for two even residue classes and for degrees three times an odd prime plus one. -/

import D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLDegreeTwelve
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Even-degree vertex connectivity in shape (L)

The bound of six holds for even degrees at least twelve congruent to zero or
two modulo six, and for degrees `3 * p + 1` with `p` an odd prime at least five.
The atom arguments use uniform counting of crossing labels and the odd
internal degree of a singly labeled atom.
See [Bašić and Potočnik, §6](https://arxiv.org/html/2612.18646v1#S6.p2.1)
and issues [#44549](https://github.com/the-omega-institute/trureturing/issues/44549)
and [#44557](https://github.com/the-omega-institute/trureturing/issues/44557).
-/

set_option autoImplicit false

universe u

namespace D5.S3.Combinatorics.Graph.VertexConnectivity

open Finset SimpleGraph
open D5.S3.Combinatorics.Graph.MutualVisibility (connectivity_le_cut vertexConnectivity)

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

section Construction

private abbrev ProductVertex (s : ℕ) := ULift.{u} (Fin 2) × Fin 3 × Fin s
private abbrev BoundaryVertex := Fin 3 × Fin 2
private abbrev EvenDegreeVertex (s : ℕ) := ProductVertex.{u} s ⊕ BoundaryVertex

variable {s : ℕ}

private def productAdj : (EvenDegreeVertex.{u} s) → (EvenDegreeVertex.{u} s) → Prop
  | .inl x, .inl y => x.1 = y.1 ∧ x.2.1 ≠ y.2.1 ∧ x.2.2 ≠ y.2.2
  | .inl x, .inr z => x.2.1 = z.1
  | .inr z, .inl x => x.2.1 = z.1
  | .inr _, .inr _ => False

private def productGraph : SimpleGraph (EvenDegreeVertex.{u} s) where
  Adj := productAdj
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

private instance productDecidableRel : DecidableRel (productAdj.{u} (s := s)) :=
  fun x y => match x, y with
  | .inl x, .inl y =>
    inferInstanceAs (Decidable (x.1 = y.1 ∧ x.2.1 ≠ y.2.1 ∧ x.2.2 ≠ y.2.2))
  | .inl x, .inr z => inferInstanceAs (Decidable (x.2.1 = z.1))
  | .inr z, .inl x => inferInstanceAs (Decidable (x.2.1 = z.1))
  | .inr _, .inr _ => inferInstanceAs (Decidable False)

private instance productDecidableAdj : DecidableRel (productGraph.{u} (s := s)).Adj :=
  productDecidableRel

private def productSide : Finset (EvenDegreeVertex.{u} s) :=
  univ.filter fun v => v.isLeft = true

@[simp] private theorem product_mem_U (x : ProductVertex.{u} s) : .inl x ∈ productSide := by
  simp [productSide]

@[simp] private theorem boundary_not_mem_U (z : BoundaryVertex) :
    .inr z ∉ productSide.{u} (s := s) := by
  simp [productSide]

private theorem mem_U_iff (v : EvenDegreeVertex.{u} s) :
    v ∈ productSide ↔ ∃ x : ProductVertex.{u} s, v = .inl x := by
  cases v <;> simp

private theorem not_mem_U_iff (v : EvenDegreeVertex.{u} s) :
    v ∉ productSide ↔ ∃ z : BoundaryVertex, v = .inr z := by
  cases v <;> simp

private def productIso (copies : Equiv.Perm (ULift.{u} (Fin 2))) (p : Equiv.Perm (Fin 3))
    (q : Equiv.Perm (Fin s)) (b : Equiv.Perm (Fin 2)) :
    productGraph.{u} (s := s) ≃g productGraph.{u} (s := s) where
  toEquiv := Equiv.sumCongr (Equiv.prodCongr copies (Equiv.prodCongr p q)) (Equiv.prodCongr p b)
  map_rel_iff' := by
    intro x y
    cases x <;> cases y <;> simp [productGraph, productAdj]

private theorem product_internal_trans (u v x y : ProductVertex.{u} s)
    (huv : productAdj (.inl u) (.inl v)) (hxy : productAdj (.inl x) (.inl y)) :
    ∃ f : productGraph.{u} (s := s) ≃g productGraph.{u} (s := s),
      f (.inl u) = .inl x ∧ f (.inl v) = .inl y := by
  obtain ⟨huv₀, huv₁, huv₂⟩ := huv
  obtain ⟨hxy₀, hxy₁, hxy₂⟩ := hxy
  obtain ⟨p, hp⟩ := Equiv.Perm.exists_extending_pair ![u.2.1, v.2.1] ![x.2.1, y.2.1]
    (Matrix.injective_pair_iff_ne.mpr huv₁) (Matrix.injective_pair_iff_ne.mpr hxy₁)
  obtain ⟨q, hq⟩ := Equiv.Perm.exists_extending_pair ![u.2.2, v.2.2] ![x.2.2, y.2.2]
    (Matrix.injective_pair_iff_ne.mpr huv₂) (Matrix.injective_pair_iff_ne.mpr hxy₂)
  have hp₁ : p u.2.1 = x.2.1 := hp 0
  have hp₂ : p v.2.1 = y.2.1 := hp 1
  have hq₁ : q u.2.2 = x.2.2 := hq 0
  have hq₂ : q v.2.2 = y.2.2 := hq 1
  refine ⟨productIso (Equiv.swap u.1 x.1) p q (Equiv.refl _), ?_, ?_⟩
  · change Sum.inl (Equiv.swap u.1 x.1 u.1, p u.2.1, q u.2.2) = Sum.inl x
    simp [hp₁, hq₁]
  · change Sum.inl (Equiv.swap u.1 x.1 v.1, p v.2.1, q v.2.2) = Sum.inl y
    simp [← huv₀, hxy₀, hp₂, hq₂]

private theorem product_cross_trans (u x : ProductVertex.{u} s) (w z : BoundaryVertex)
    (huw : productAdj (.inl u) (.inr w)) (hxz : productAdj (.inl x) (.inr z)) :
    ∃ f : productGraph.{u} (s := s) ≃g productGraph.{u} (s := s),
      f (.inl u) = .inl x ∧ f (.inr w) = .inr z := by
  change u.2.1 = w.1 at huw
  change x.2.1 = z.1 at hxz
  let p := Equiv.swap u.2.1 x.2.1
  refine ⟨productIso (Equiv.swap u.1 x.1) p (Equiv.swap u.2.2 x.2.2)
    (Equiv.swap w.2 z.2), ?_, ?_⟩
  · change Sum.inl (Equiv.swap u.1 x.1 u.1, p u.2.1, Equiv.swap u.2.2 x.2.2 u.2.2) = Sum.inl x
    simp [p]
  · change Sum.inr (p w.1, Equiv.swap w.2 z.2 w.2) = Sum.inr z
    simp [p, ← huw, hxz]

private abbrev commonNeighborCount (x y : EvenDegreeVertex.{u} s) : ℕ :=
  (productGraph.neighborFinset x ∩ productGraph.neighborFinset y).card

private theorem commonNeighborCount_map (f : productGraph.{u} (s := s) ≃g productGraph.{u} (s := s))
    (x y : EvenDegreeVertex.{u} s) : commonNeighborCount x y = commonNeighborCount (f x) (f y) := by
  apply card_equiv f.toEquiv
  intro z
  change z ∈ _ ↔ f z ∈ _
  simp only [mem_inter, mem_neighborFinset, f.map_adj_iff]

private theorem product_internal_commonNeighbors (x y : ProductVertex.{u} s)
    (hxy : productAdj (.inl x) (.inl y)) : commonNeighborCount (.inl x) (.inl y) = s - 2 := by
  obtain ⟨hcopy, hcolor, hcoord⟩ := hxy
  let colors := ((univ : Finset (Fin 3)).erase x.2.1).erase y.2.1
  let coords := ((univ : Finset (Fin s)).erase x.2.2).erase y.2.2
  have hcommon : productGraph.neighborFinset (.inl x) ∩ productGraph.neighborFinset (.inl y) =
      (({x.1} ×ˢ (colors ×ˢ coords)).disjSum ∅) := by
    ext z
    cases z with
    | inl z =>
      simp only [mem_inter, mem_neighborFinset, inl_mem_disjSum, mem_product, mem_singleton,
        colors, coords, mem_erase, mem_univ, and_true]
      change (x.1 = z.1 ∧ x.2.1 ≠ z.2.1 ∧ x.2.2 ≠ z.2.2) ∧
        (y.1 = z.1 ∧ y.2.1 ≠ z.2.1 ∧ y.2.2 ≠ z.2.2) ↔ _
      rw [← hcopy]
      simp only [eq_comm (a := x.1), ne_comm (a := x.2.1), ne_comm (a := y.2.1),
        ne_comm (a := x.2.2), ne_comm (a := y.2.2)]
      tauto
    | inr z =>
      simp only [mem_inter, mem_neighborFinset, inr_mem_disjSum, notMem_empty, iff_false]
      change ¬ (x.2.1 = z.1 ∧ y.2.1 = z.1)
      exact fun ⟨hx, hy⟩ => hcolor (hx.trans hy.symm)
  change (productGraph.neighborFinset (.inl x) ∩ productGraph.neighborFinset (.inl y)).card = _
  rw [hcommon, card_disjSum, card_empty, add_zero, card_product, card_singleton, one_mul,
    card_product]
  have hcolors : colors.card = 1 := by
    simp [colors, card_erase_of_mem (show y.2.1 ∈ (univ : Finset (Fin 3)).erase x.2.1 by
      simp [hcolor.symm]), card_erase_of_mem (mem_univ _)]
  have hcoords : coords.card = s - 2 := by
    simp [coords, card_erase_of_mem (show y.2.2 ∈ (univ : Finset (Fin s)).erase x.2.2 by
      simp [hcoord.symm]), card_erase_of_mem (mem_univ _), Nat.sub_sub]
  rw [hcolors, hcoords, one_mul]

private theorem product_cross_commonNeighbors (x : ProductVertex.{u} s) (z : BoundaryVertex)
    (hxz : productAdj (.inl x) (.inr z)) : commonNeighborCount (.inl x) (.inr z) = 0 := by
  change x.2.1 = z.1 at hxz
  apply card_eq_zero.mpr
  ext w
  simp only [mem_inter, mem_neighborFinset, notMem_empty, iff_false]
  cases w with
  | inl w =>
    change ¬ ((x.1 = w.1 ∧ x.2.1 ≠ w.2.1 ∧ x.2.2 ≠ w.2.2) ∧ w.2.1 = z.1)
    exact fun ⟨hw, hcolor⟩ => hw.2.1 (hxz.trans hcolor.symm)
  | inr _ => exact fun h => h.2

private theorem product_has_internal_neighbor (hs : 2 ≤ s) (x : ProductVertex.{u} s) :
    ∃ y : ProductVertex.{u} s, productAdj (.inl x) (.inl y) := by
  have : Nontrivial (Fin s) := Fin.nontrivial_iff_two_le.mpr hs
  obtain ⟨i, hi⟩ := exists_ne x.2.1
  obtain ⟨j, hj⟩ := exists_ne x.2.2
  exact ⟨(x.1, i, j), rfl, hi.symm, hj.symm⟩

private theorem productSide_iff (hs : 3 ≤ s) (x : EvenDegreeVertex.{u} s) :
    x ∈ productSide ↔ ∃ y, productGraph.Adj x y ∧ commonNeighborCount x y = s - 2 := by
  cases x with
  | inl x =>
    obtain ⟨y, hxy⟩ := product_has_internal_neighbor (by omega) x
    exact ⟨fun _ => ⟨.inl y, hxy, product_internal_commonNeighbors x y hxy⟩,
      fun _ => product_mem_U x⟩
  | inr z =>
    refine ⟨fun h => (boundary_not_mem_U z h).elim, ?_⟩
    rintro ⟨y, hzy, hcount⟩
    cases y with
    | inl y =>
      have hzero := product_cross_commonNeighbors y z hzy
      have heq : commonNeighborCount (.inr z) (.inl y) = commonNeighborCount (.inl y) (.inr z) :=
        congrArg Finset.card (inter_comm _ _)
      omega
    | inr _ => exact hzy.elim

private abbrev productZero (hs : 0 < s) : ProductVertex.{u} s := (⟨0⟩, 0, ⟨0, hs⟩)
private abbrev boundaryZero : BoundaryVertex := (0, 0)

private theorem product_shape (hs : 3 ≤ s) : ShapeL (productGraph.{u} (s := s)) productSide := by
  constructor
  · intro f x
    simp only [productSide_iff hs]
    constructor
    · rintro ⟨y, hxy, hcount⟩
      refine ⟨f.symm y, f.map_adj_iff.mp (by simpa using hxy), ?_⟩
      have hmap := commonNeighborCount_map f x (f.symm y)
      simpa only [RelIso.apply_symm_apply] using hmap.trans
        (show commonNeighborCount (f x) (f (f.symm y)) = s - 2 by simpa using hcount)
    · rintro ⟨y, hxy, hcount⟩
      exact ⟨f y, f.map_adj_iff.mpr hxy, (commonNeighborCount_map f x y).symm.trans hcount⟩
  · intro x y h
    by_cases hx : x ∈ productSide
    · obtain ⟨x, rfl⟩ := (mem_U_iff x).mp hx
      obtain ⟨y, rfl⟩ := (mem_U_iff y).mp (h.mp hx)
      refine ⟨productIso (Equiv.swap x.1 y.1) (Equiv.swap x.2.1 y.2.1)
        (Equiv.swap x.2.2 y.2.2) (Equiv.refl _), ?_⟩
      change Sum.inl (Equiv.swap x.1 y.1 x.1, Equiv.swap x.2.1 y.2.1 x.2.1,
        Equiv.swap x.2.2 y.2.2 x.2.2) = Sum.inl y
      simp
    · obtain ⟨x, rfl⟩ := (not_mem_U_iff x).mp hx
      obtain ⟨y, rfl⟩ := (not_mem_U_iff y).mp (fun hy => hx (h.mpr hy))
      refine ⟨productIso (Equiv.refl _) (Equiv.swap x.1 y.1) (Equiv.refl _)
        (Equiv.swap x.2 y.2), ?_⟩
      change Sum.inr (Equiv.swap x.1 y.1 x.1, Equiv.swap x.2 y.2 x.2) = Sum.inr y
      simp
  · intro x y hx hy
    obtain ⟨_, rfl⟩ := (not_mem_U_iff x).mp hx
    obtain ⟨_, rfl⟩ := (not_mem_U_iff y).mp hy
    exact id
  · let x := productZero (s := s) (by omega)
    obtain ⟨y, hxy⟩ := product_has_internal_neighbor (by omega) x
    exact ⟨.inl x, product_mem_U _, .inl y, product_mem_U _, hxy⟩
  · exact ⟨.inl (productZero (by omega)), product_mem_U _, .inr boundaryZero,
      boundary_not_mem_U _, rfl⟩
  · intro u v x y hu hv hx hy huv hxy
    obtain ⟨u, rfl⟩ := (mem_U_iff u).mp hu
    obtain ⟨v, rfl⟩ := (mem_U_iff v).mp hv
    obtain ⟨x, rfl⟩ := (mem_U_iff x).mp hx
    obtain ⟨y, rfl⟩ := (mem_U_iff y).mp hy
    obtain ⟨f, hf⟩ := product_internal_trans u v x y huv hxy
    exact ⟨f, Or.inl hf⟩
  · intro u w x z hu hw hx hz huw hxz
    obtain ⟨u, rfl⟩ := (mem_U_iff u).mp hu
    obtain ⟨w, rfl⟩ := (not_mem_U_iff w).mp hw
    obtain ⟨x, rfl⟩ := (mem_U_iff x).mp hx
    obtain ⟨z, rfl⟩ := (not_mem_U_iff z).mp hz
    exact product_cross_trans u x w z huw hxz

private theorem product_connected (hs : 2 ≤ s) : (productGraph.{u} (s := s)).Connected := by
  have : Nontrivial (Fin s) := Fin.nontrivial_iff_two_le.mpr hs
  refine (connected_iff_exists_forall_reachable (G := productGraph)).mpr ⟨.inr boundaryZero, ?_⟩
  have hproduct (x : ProductVertex.{u} s) :
      productGraph.Reachable (.inr boundaryZero) (.inl x) := by
    by_cases hlabel : x.2.1 = 0
    · have hadj : productGraph.Adj (.inr boundaryZero) (.inl x) := hlabel
      exact hadj.reachable
    · obtain ⟨j, hj⟩ := exists_ne x.2.2
      let y : ProductVertex.{u} s := (x.1, 0, j)
      exact (show productGraph.Adj (.inr boundaryZero) (.inl y) from rfl).reachable.trans
        (show productGraph.Adj (.inl y) (.inl x) from ⟨rfl, Ne.symm hlabel, hj⟩).reachable
  rintro (x | z)
  · exact hproduct x
  · let x : ProductVertex.{u} s := (⟨0⟩, z.1, ⟨0, by omega⟩)
    exact (hproduct x).trans
      (show productGraph.Adj (.inl x) (.inr z) from rfl).reachable

private theorem product_regular (hs : 0 < s) :
    ∀ v, (productGraph.{u} (s := s)).degree v = 2 * s := by
  rintro (x | z)
  · let colors := (univ : Finset (Fin 3)).erase x.2.1
    let coords := (univ : Finset (Fin s)).erase x.2.2
    have hN : productGraph.neighborFinset (.inl x) =
        ({x.1} ×ˢ (colors ×ˢ coords)).disjSum ({x.2.1} ×ˢ univ) := by
      ext v
      cases v with
      | inl v =>
        simp only [mem_neighborFinset, inl_mem_disjSum, mem_product, mem_singleton, colors,
          coords, mem_erase, mem_univ, and_true]
        change (x.1 = v.1 ∧ x.2.1 ≠ v.2.1 ∧ x.2.2 ≠ v.2.2) ↔ _
        rw [eq_comm (a := x.1), ne_comm (a := x.2.1), ne_comm (a := x.2.2)]
      | inr v =>
        simp only [mem_neighborFinset, inr_mem_disjSum, mem_product, mem_singleton, mem_univ,
          and_true]
        exact eq_comm
    rw [← card_neighborFinset_eq_degree, hN, card_disjSum]
    have hcolors : colors.card = 2 := by simp [colors, card_erase_of_mem (mem_univ _)]
    have hcoords : coords.card = s - 1 := by simp [coords, card_erase_of_mem (mem_univ _)]
    simp only [card_product, card_singleton, one_mul, hcolors, hcoords, card_univ, Fintype.card_fin]
    omega
  · have hN : (productGraph.{u} (s := s)).neighborFinset (.inr z) =
        (univ ×ˢ ({z.1} ×ˢ univ)).disjSum ∅ := by
      ext v
      cases v with
      | inl v =>
        simp only [mem_neighborFinset, inl_mem_disjSum, mem_product, mem_univ, mem_singleton,
          true_and, and_true]
        rfl
      | inr v =>
        simp only [mem_neighborFinset, inr_mem_disjSum, notMem_empty, iff_false]
        exact id
    rw [← card_neighborFinset_eq_degree, hN, card_disjSum]
    simp

private theorem product_cut (hs : 0 < s) : vertexConnectivity (productGraph.{u} (s := s)) ≤ 6 := by
  let A : Finset (EvenDegreeVertex.{u} s) :=
    ({(⟨0⟩ : ULift (Fin 2))} ×ˢ (univ ×ˢ univ)).disjSum ∅
  let W : Finset (EvenDegreeVertex.{u} s) := (∅ : Finset (ProductVertex s)).disjSum univ
  have hA : A.Nonempty := ⟨.inl (productZero hs), by simp [A, productZero]⟩
  have hfar : (opposite productGraph A).Nonempty := by
    refine ⟨.inl (⟨1⟩, 0, ⟨0, hs⟩), mem_opposite.mpr ?_⟩
    rw [mem_closure]
    rintro (h | ⟨a, ha, h⟩)
    · simp [A] at h
    · cases a with
      | inl a =>
        have ha₀ : a.1 = ⟨0⟩ := by
          simpa only [A, inl_mem_disjSum, mem_product, mem_singleton, mem_univ, and_true] using ha
        have hadj : a.1 = ⟨1⟩ := h.1
        exact (by decide : (⟨0⟩ : ULift (Fin 2)) ≠ ⟨1⟩) (ha₀.symm.trans hadj)
      | inr a => simp [A] at ha
  have hb : boundary productGraph A = W := by
    ext v
    rw [mem_boundary]
    cases v with
    | inl v =>
      simp only [W, inl_mem_disjSum, notMem_empty, iff_false]
      rintro ⟨hv, a, ha, hadj⟩
      cases a with
      | inl a =>
        have ha₀ : a.1 = ⟨0⟩ := by
          simpa only [A, inl_mem_disjSum, mem_product, mem_singleton, mem_univ, and_true] using ha
        have hv₀ : v.1 = ⟨0⟩ := (show a.1 = v.1 from hadj.1).symm.trans ha₀
        exact hv (by
          simpa only [A, inl_mem_disjSum, mem_product, mem_singleton, mem_univ, and_true]
            using hv₀)
      | inr a => simp [A] at ha
    | inr z =>
      simp only [W, inr_mem_disjSum, mem_univ, iff_true]
      exact ⟨by simp [A], .inl (⟨0⟩, z.1, ⟨0, hs⟩), by simp [A], rfl⟩
  have hcard : W.card = 6 := by simp [W]
  have hle := connectivity_le_cut productGraph (hb ▸ boundary_separates hA hfar)
  simpa only [hcard] using hle

/-- Each even degree at least twelve congruent to zero or two modulo six has a
finite connected graph of shape (L) attaining vertex connectivity six. -/
theorem exists_even_degree_shapeL {d : ℕ}
    (hd : 12 ≤ d) (heven : Even d) (hmod : d % 6 = 0 ∨ d % 6 = 2) :
    ∃ (G : SimpleGraph ((ULift.{u} (Fin 2) × Fin 3 × Fin (d / 2)) ⊕ (Fin 3 × Fin 2)))
      (U : Finset ((ULift.{u} (Fin 2) × Fin 3 × Fin (d / 2)) ⊕ (Fin 3 × Fin 2)))
      (adj : DecidableRel G.Adj),
      letI := adj
      ShapeL G U ∧ G.Connected ∧ (∀ v, G.degree v = d) ∧ vertexConnectivity G = 6 := by
  have hs : 6 ≤ d / 2 := by omega
  have hshape := product_shape.{u} (show 3 ≤ d / 2 by omega)
  have hconn := product_connected.{u} (show 2 ≤ d / 2 by omega)
  have hreg : ∀ v, (productGraph.{u} (s := d / 2)).degree v = d := by
    intro v
    rw [product_regular (show 0 < d / 2 by omega) v]
    obtain ⟨s, rfl⟩ := heven
    omega
  exact ⟨productGraph, productSide, productDecidableAdj, hshape, hconn, hreg,
    le_antisymm (product_cut (by omega))
      (six_le_vertexConnectivity_of_even_degree hd heven hmod hconn hreg hshape)⟩

end Construction

section PrimeDegree

open Equiv MulAction

/-- The identical-neighborhood classes of a left-transitive relation have equal size.
That size divides the left part size and every positive right degree. -/
private theorem left_neighborhood_injective {A B : Type*} [Fintype A] [Fintype B]
    (R : A → B → Prop) [DecidableRel R] {p : ℕ} (hp : Nat.Prime p)
    (hndvd : ¬p ∣ Fintype.card A)
    (hleft : ∀ a, (univ.filter (R a)).card = p)
    (hright : ∀ b, (univ.filter fun a => R a b).card = p)
    (H : Subgroup (Perm A × Perm B))
    (hpres : ∀ (g : H) a b, R (g.val.1 a) (g.val.2 b) ↔ R a b)
    (htrans : ∀ a a', ∃ g : H, g.val.1 a = a') :
    Function.Injective (fun a => univ.filter (R a)) := by
  classical
  let N (a : A) : Finset B := univ.filter (R a)
  change Function.Injective N
  intro a a' haa'
  let C (x : A) : Finset A := univ.filter fun y => N y = N x
  let m := (C a).card
  have hmem (x : A) (b : B) : b ∈ N x ↔ R x b := by simp [N]
  have hclass (x : A) : (C x).card = m := by
    obtain ⟨g, hg⟩ := htrans x a
    unfold m
    apply Finset.card_equiv g.val.1
    intro y
    simp only [C, mem_filter, mem_univ, true_and, ← hg]
    constructor
    · intro h
      ext b
      obtain ⟨z, rfl⟩ := g.val.2.surjective b
      simpa only [hmem, hpres] using (Finset.ext_iff.mp h z)
    · intro h
      ext b
      simpa only [hmem, hpres] using (Finset.ext_iff.mp h (g.val.2 b))
  have hdvd (S : Finset A) (hS : ∀ x ∈ S, ∀ y, N y = N x → y ∈ S) : m ∣ S.card := by
    have hterm (F : Finset B) (hF : F ∈ S.image N) :
        (S.filter fun y => N y = F).card = m := by
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hF
      suffices (S.filter fun y => N y = N x) = C x by rw [this, hclass]
      ext y
      simp only [C, mem_filter, mem_univ, true_and]
      exact ⟨And.right, fun hy => ⟨hS x hx y hy, hy⟩⟩
    rw [card_eq_sum_card_image N S, sum_const_nat hterm, Nat.mul_comm]
    exact dvd_mul_right m (S.image N).card
  have ht : m ∣ Fintype.card A := hdvd univ (by simp)
  have hNpos : 0 < (N a).card := by
    rw [show (N a).card = p from hleft a]
    exact hp.pos
  obtain ⟨b, hb⟩ := card_pos.mp hNpos
  have hdeg : m ∣ p := by
    rw [← hright b]
    apply hdvd
    intro x hx y hy
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    apply (hmem y b).mp
    rw [hy]
    exact (hmem x b).mpr hx
  have hm : (C a).card = 1 :=
    ((Nat.dvd_prime hp).mp hdeg).resolve_right (fun h => hndvd (h ▸ ht))
  have ha : a ∈ C a := by simp [C]
  have ha' : a' ∈ C a := by simp [C, haa']
  obtain ⟨x, hx⟩ := card_eq_one.mp hm
  rw [hx, mem_singleton] at ha ha'
  exact ha.trans ha'.symm

private theorem prime_order_cycle {X : Type*} [Fintype X] [DecidableEq X]
    {p : ℕ} (hp : Nat.Prime p) {σ : Perm X} (hpow : σ ^ p = 1) (hne : σ ≠ 1)
    (hcard : Fintype.card X < 2 * p) : σ.IsCycle ∧ σ.support.card = p := by
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  have horder : orderOf σ = p := orderOf_eq_prime hpow hne
  have hcycle := Perm.isCycle_of_prime_order' (σ := σ) (by rwa [horder]) (by rwa [horder])
  exact ⟨hcycle, hcycle.orderOf.symm.trans horder⟩

/-- Equal fibers of size `t` with `2 * t = 3 * p + 1` cannot carry a `p`-regular relation
with a joint automorphism group transitive on the left and locally transitive there. -/
private theorem prime_two_fiber_obstruction {A B : Type*} [Fintype A] [Fintype B]
    {p t : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) (ht : 2 * t = 3 * p + 1)
    (hA : Fintype.card A = t) (hB : Fintype.card B = t)
    (R : A → B → Prop) [DecidableRel R]
    (hleft : ∀ a, (univ.filter (R a)).card = p)
    (hright : ∀ b, (univ.filter fun a => R a b).card = p)
    (H : Subgroup (Perm A × Perm B))
    (hpres : ∀ (g : H) a b, R (g.val.1 a) (g.val.2 b) ↔ R a b)
    (htrans : ∀ a a', ∃ g : H, g.val.1 a = a')
    (hlocal : ∀ a b b', R a b → R a b' →
      ∃ g : H, g.val.1 a = a ∧ g.val.2 b = b') : False := by
  classical
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  have hpt : p < t := by omega
  have ht2 : t < 2 * p := by omega
  have hndvd : ¬p ∣ Fintype.card A := by
    rw [hA]
    exact Nat.not_dvd_of_lt_of_lt_mul_succ (k := 1) (by simpa using hpt)
      (by simpa [Nat.mul_comm] using ht2)
  have hinj := left_neighborhood_injective R hp hndvd hleft hright H hpres htrans
  have hApos : 0 < Fintype.card A := by omega
  let a : A := Classical.choice (Fintype.card_pos_iff.mp hApos)
  let N : Finset B := univ.filter (R a)
  have hN : N.card = p := hleft a
  have hmem (b : B) : b ∈ N ↔ R a b := by simp [N]
  have hNpos : 0 < N.card := hN.symm ▸ hp.pos
  obtain ⟨b, hb⟩ := card_pos.mp hNpos
  -- Restrict the right action of the left stabilizer to the neighbors of a.
  let leftHom : H →* Perm A := (MonoidHom.fst _ _).comp H.subtype
  let _ : MulAction H A := MulAction.compHom A leftHom
  let K := stabilizer H a
  have hfix (g : K) : g.val.val.1 a = a := g.property
  let _ : MulAction K N := {
    smul g z := ⟨g.val.val.2 z.val, (hmem _).mpr
      ((hfix g ▸ hpres g.val a z.val).mpr ((hmem _).mp z.property))⟩
    one_smul _ := Subtype.ext rfl
    mul_smul _ _ _ := Subtype.ext rfl
  }
  let z : N := ⟨b, hb⟩
  have horbit : ∀ y : N, y ∈ orbit K z := by
    intro y
    obtain ⟨g, hga, hgy⟩ := hlocal a b y.val ((hmem _).mp hb) ((hmem _).mp y.property)
    exact mem_orbit_iff.mpr ⟨⟨g, hga⟩, Subtype.ext hgy⟩
  let orbitEquiv : orbit K z ≃ N :=
    ⟨Subtype.val, fun y => ⟨y, horbit y⟩, fun _ => rfl, fun _ => rfl⟩
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Fintype (orbit K z) := Fintype.ofFinite _
  let _ : Fintype (stabilizer K z) := Fintype.ofFinite _
  have hcardOrbit : Fintype.card (orbit K z) = p := by
    rw [Fintype.card_congr orbitEquiv, Fintype.card_coe, hN]
  have hdvd : p ∣ Fintype.card K :=
    ⟨_, (card_orbit_mul_card_stabilizer_eq_card_group K z).symm.trans
      (congrArg (· * Fintype.card (stabilizer K z)) hcardOrbit)⟩
  obtain ⟨g, horder⟩ := exists_prime_orderOf_dvd_card p hdvd
  have hgpow : g ^ p = 1 := horder ▸ pow_orderOf_eq_one g
  let σ : Perm A := g.val.val.1
  let τ : Perm B := g.val.val.2
  let pairHom := H.subtype.comp K.subtype
  let σHom := (MonoidHom.fst (Perm A) (Perm B)).comp pairHom
  let τHom := (MonoidHom.snd (Perm A) (Perm B)).comp pairHom
  have hσpow : σ ^ p = 1 := by
    change σHom g ^ p = 1
    rw [← map_pow, hgpow, map_one]
  have hτpow : τ ^ p = 1 := by
    change τHom g ^ p = 1
    rw [← map_pow, hgpow, map_one]
  have hstep (x : A) (y : B) : R (σ x) (τ y) ↔ R x y := hpres g.val x y
  -- A trivial right projection would make every left vertex a twin of its image.
  have hτne : τ ≠ 1 := by
    intro he
    have hσone : σ = 1 := by
      apply Equiv.ext
      intro x
      change σ x = x
      apply hinj
      ext y
      simpa only [he, Perm.one_apply, mem_filter, mem_univ, true_and] using hstep x y
    have hgone : g = 1 := Subtype.ext (Subtype.ext (Prod.ext hσone he))
    exact hp.ne_one (horder.symm.trans (hgone ▸ orderOf_one))
  obtain ⟨hcycle, hsupp⟩ := prime_order_cycle hp hτpow hτne (by rwa [hB])
  have hleftSupport : σ.support.card ≤ p := by
    by_cases he : σ = 1
    · simp [he]
    · exact (prime_order_cycle hp hσpow he (by rwa [hA])).2.le
  -- A fixed left vertex has too many neighbors to avoid the right cycle.
  have hfixed (x : A) (hx : σ x = x) : univ.filter (R x) = τ.support := by
    have hmeet : ∃ y ∈ τ.support, R x y := by
      by_contra! hc
      have hsub : univ.filter (R x) ⊆ univ \ τ.support := by
        intro y hy
        simp only [mem_filter, mem_univ, true_and] at hy
        exact mem_sdiff.mpr ⟨mem_univ y, fun hs => hc y hs hy⟩
      have hle := card_le_card hsub
      rw [hleft x, card_univ_sdiff, hB, hsupp] at hle
      omega
    obtain ⟨y, hy, hxy⟩ := hmeet
    have hpow (n : ℕ) : R x ((τ ^ n) y) := by
      induction n with
      | zero => simpa using hxy
      | succ n ih =>
        rw [pow_succ', Perm.mul_apply]
        exact (hx ▸ hstep x ((τ ^ n) y)).mpr ih
    have hsub : τ.support ⊆ univ.filter (R x) := by
      intro w hw
      obtain ⟨n, rfl⟩ := hcycle.exists_pow_eq (Perm.mem_support.mp hy) (Perm.mem_support.mp hw)
      exact mem_filter.mpr ⟨mem_univ _, hpow n⟩
    exact (eq_of_subset_of_card_le hsub (by rw [hleft x, hsupp])).symm
  have hfixedCount : 1 < (univ \ σ.support).card := by
    rw [card_univ_sdiff, hA]
    omega
  have hNsupport : N = τ.support := hfixed a (hfix g)
  obtain ⟨x, hx, hne⟩ := exists_mem_ne hfixedCount a
  have hxf : σ x = x := by
    by_contra h
    exact (mem_sdiff.mp hx).2 (Perm.mem_support.mpr h)
  exact hne (hinj ((hfixed x hxf).trans hNsupport.symm))

private theorem card_eq_card_image_mul_of_trans {V : Type*} [DecidableEq V]
    (S : Finset V) (label : V → V) {x : V} (hx : x ∈ S)
    (htrans : ∀ y ∈ S, ∃ f : Perm V, f x = y ∧
      (∀ v, f v ∈ S ↔ v ∈ S) ∧ ∀ v ∈ S, label (f v) = f (label v)) :
    S.card = (S.image label).card * (S.filter (fun v => label v = label x)).card := by
  rw [card_eq_sum_card_image label S]
  apply sum_const_nat
  intro z hz
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
  obtain ⟨f, hfx, hS, hlabel⟩ := htrans y hy
  symm
  apply card_equiv f
  intro v
  simp only [mem_filter, hS]
  exact and_congr_right fun hv => by rw [← hfx, hlabel v hv, hlabel x hx, f.injective.eq_iff]

omit [Fintype V] [DecidableEq V] in
/-- Restrict atom automorphisms preserving two label fibers to permutation pairs. -/
private theorem prime_fibers_of_arc_trans {p t : ℕ}
    (hp : Nat.Prime p) (hp5 : 5 ≤ p) (ht : 2 * t = 3 * p + 1)
    (S T : Finset V) (hS : S.card = t) (hT : T.card = t)
    (hleft : ∀ x ∈ S, (T.bipartiteAbove G.Adj x).card = p)
    (hright : ∀ y ∈ T, (S.bipartiteBelow G.Adj y).card = p)
    (harc : ∀ x ∈ S, ∀ y ∈ T, ∀ x' ∈ S, ∀ y' ∈ T, G.Adj x y → G.Adj x' y' →
      ∃ f : G ≃g G, f x = x' ∧ f y = y' ∧
        (∀ v, f v ∈ S ↔ v ∈ S) ∧ (∀ v, f v ∈ T ↔ v ∈ T)) : False := by
  classical
  let R (x : S) (y : T) := G.Adj x.val y.val
  let H : Subgroup (Perm S × Perm T) := {
    carrier := {g | ∀ x y, R (g.1 x) (g.2 y) ↔ R x y}
    one_mem' := fun _ _ => Iff.rfl
    mul_mem' := fun hg hh x y => (hg _ _).trans (hh x y)
    inv_mem' := by
      intro g hg x y
      change R (g.1.symm x) (g.2.symm y) ↔ R x y
      simpa only [Equiv.apply_symm_apply] using (hg (g.1.symm x) (g.2.symm y)).symm
  }
  have hleft' (x : S) : (univ.filter (R x)).card = p := by
    rw [← hleft x x.property, ← card_map (Function.Embedding.subtype (· ∈ T))]
    congr 1
    ext y
    simp only [mem_map, mem_filter, mem_univ, true_and, mem_bipartiteAbove]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.property, hz⟩
    · rintro ⟨hy, hadj⟩
      exact ⟨⟨y, hy⟩, hadj, rfl⟩
  have hright' (y : T) : (univ.filter fun x => R x y).card = p := by
    rw [← hright y y.property, ← card_map (Function.Embedding.subtype (· ∈ S))]
    congr 1
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, mem_bipartiteBelow]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.property, hz⟩
    · rintro ⟨hx, hadj⟩
      exact ⟨⟨x, hx⟩, hadj, rfl⟩
  have htrans (x x' : S) (y y' : T) (hxy : R x y) (hxy' : R x' y') :
      ∃ g : H, g.val.1 x = x' ∧ g.val.2 y = y' := by
    obtain ⟨f, hfx, hfy, hfS, hfT⟩ :=
      harc x x.property y y.property x' x'.property y' y'.property hxy hxy'
    let σ := Perm.subtypePerm f.toEquiv hfS
    let τ := Perm.subtypePerm f.toEquiv hfT
    exact ⟨⟨(σ, τ), fun _ _ => f.map_adj_iff⟩, Subtype.ext hfx, Subtype.ext hfy⟩
  have hneighbor (x : S) : ∃ y : T, R x y := by
    obtain ⟨y, hy⟩ := card_pos.mp ((hleft' x).symm ▸ hp.pos)
    exact ⟨y, (mem_filter.mp hy).2⟩
  exact prime_two_fiber_obstruction hp hp5 ht (by simpa using hS) (by simpa using hT)
    R hleft' hright' H (fun g => g.property) (fun x x' => by
      obtain ⟨y, hy⟩ := hneighbor x
      obtain ⟨y', hy'⟩ := hneighbor x'
      obtain ⟨g, hg, _⟩ := htrans x x' y y' hy hy'
      exact ⟨g, hg⟩)
    (fun x y y' => htrans x x y y')

/-- A singly labeled atom of internal degree `3 * p` cannot have boundary size at most five. -/
private theorem prime_atom_small_boundary_obstruction (hL : ShapeL G U) (hA : IsAtom G A)
    (hsub : A ⊆ U) (hboundary : ∀ z ∈ boundary G A, z ∉ U)
    {p t k : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p)
    (hk : 2 ≤ k) (hkt : 3 * p + 1 = k * t) (hsmall : (boundary G A).card ≤ 5)
    (ht : ∀ z ∈ boundary G A, (A.bipartiteBelow G.Adj z).card = t)
    (hr : ∀ x ∈ A, ((univ \ U).bipartiteAbove G.Adj x).card = 1)
    (hdegree : ∀ x ∈ A, (A.bipartiteAbove G.Adj x).card = 3 * p) : False := by
  classical
  have hpOdd := hp.odd_of_ne_two (by omega)
  let B := boundary G A
  let label (x : V) := if hx : x ∈ A then (card_eq_one.mp (hr x hx)).choose else x
  have hlabel {x : V} (hx : x ∈ A) (z : V) : z = label x ↔ z ∉ U ∧ G.Adj x z := by
    have he : (univ \ U).bipartiteAbove G.Adj x = {label x} := by
      simpa only [label, dite_eq_left hx] using (card_eq_one.mp (hr x hx)).choose_spec
    simpa only [he, mem_singleton, mem_sdiff, mem_univ, true_and] using
      (mem_bipartiteAbove G.Adj (b := z) (t := univ \ U) (a := x))
  have hlabelB {x : V} (hx : x ∈ A) : label x ∈ B := by
    obtain ⟨hU, hadj⟩ := (hlabel hx _).mp rfl
    exact mem_boundary.mpr ⟨fun h => hU (hsub h), x, hx, hadj⟩
  have hlabelMap (f : G ≃g G) {x : V} (hx : x ∈ A) (hfx : f x ∈ A) :
      label (f x) = f (label x) := by
    obtain ⟨hU, hadj⟩ := (hlabel hx _).mp rfl
    exact ((hlabel hfx _).mpr
      ⟨fun h => hU ((hL.preserves f _).mp h), f.map_adj_iff.mpr hadj⟩).symm
  let F := fun z => A.filter (fun x => label x = z)
  let N := A.bipartiteAbove G.Adj
  let L := fun x => (N x).image label
  have hF (z : V) (hz : z ∈ B) : (F z).card = t := by
    rw [← ht z hz]
    congr 1
    ext x
    simp only [F, mem_filter, mem_bipartiteBelow]
    exact and_congr_right fun hx => by rw [eq_comm, hlabel hx, and_iff_right (hboundary z hz)]
  have hNmap (f : G ≃g G) (hf : ∀ v, f v ∈ A ↔ v ∈ A) (x y : V) :
      f y ∈ N (f x) ↔ y ∈ N x := by
    simp only [N, mem_bipartiteAbove, hf, f.map_adj_iff]
  have hFmap (f : G ≃g G) (hf : ∀ v, f v ∈ A ↔ v ∈ A) (z x : V) :
      f x ∈ F (f z) ↔ x ∈ F z := by
    simp only [F, mem_filter, hf]
    exact and_congr_right fun hx => by
      rw [hlabelMap f hx ((hf x).mpr hx), f.injective.eq_iff]
  have hArc {x y x' y' : V} (hx : x ∈ A) (hy : y ∈ A) (hx' : x' ∈ A) (hy' : y' ∈ A)
      (hxy : G.Adj x y) (hxy' : G.Adj x' y') :
      ∃ f : G ≃g G, f x = x' ∧ f y = y' ∧ ∀ v, f v ∈ A ↔ v ∈ A := by
    obtain ⟨f, hfx, hfy⟩ := atom_internal_arc_trans_of_odd ((by decide : Odd (3 : ℕ)).mul hpOdd)
      hL hA hsub hdegree hx hy hx' hy' hxy hxy'
    exact ⟨f, hfx, hfy, atom_mem_iff_of_maps_vertex hA f hx (hfx.symm ▸ hx')⟩
  have htLe : 2 * t ≤ 3 * p + 1 := hkt ▸ Nat.mul_le_mul_right t hk
  have hLsubset (x : V) (hx : x ∈ A) : L x ⊆ B.erase (label x) := by
    have hlarge : (F (label x)).card < (N x).card := by
      rw [hF _ (hlabelB hx), hdegree x hx]
      omega
    obtain ⟨y, hy, hyF⟩ := not_subset.mp (fun h => (not_le_of_gt hlarge) (card_le_card h))
    obtain ⟨hyA, hxy⟩ := (mem_bipartiteAbove G.Adj).mp hy
    have hne : label y ≠ label x := fun he => hyF (mem_filter.mpr ⟨hyA, he⟩)
    intro c hc
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hc
    obtain ⟨hzA, hxz⟩ := (mem_bipartiteAbove G.Adj).mp hz
    obtain ⟨f, hfx, hfz, hf⟩ := hArc hx hyA hx hzA hxy hxz
    have hfx' := hlabelMap f hx ((hf x).mpr hx)
    have hfz' := hlabelMap f hyA ((hf y).mpr hyA)
    rw [hfx] at hfx'
    rw [hfz] at hfz'
    exact mem_erase.mpr ⟨fun he => hne (f.injective (hfz'.symm.trans (he.trans hfx'))),
      hlabelB hzA⟩
  have hParts (x : V) (hx : x ∈ A) (z : V) (hz : z ∈ L x) :
      (L x).card = 3 ∧ ((N x).filter fun v => label v = z).card = p := by
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    have hsum := card_eq_card_image_mul_of_trans (N x) label hy (by
      intro y' hy'
      obtain ⟨hyA, hxy⟩ := (mem_bipartiteAbove G.Adj).mp hy
      obtain ⟨hy'A, hxy'⟩ := (mem_bipartiteAbove G.Adj).mp hy'
      obtain ⟨f, hfx, hfy, hf⟩ := hArc hx hyA hx hy'A hxy hxy'
      refine ⟨f.toEquiv, hfy, fun v => ?_, fun v hv => ?_⟩
      · change f v ∈ N x ↔ v ∈ N x
        simpa only [hfx] using hNmap f hf x v
      · have hvA := ((mem_bipartiteAbove G.Adj).mp hv).1
        exact hlabelMap f hvA ((hf v).mpr hvA))
    change (N x).card = (L x).card * _ at hsum
    rw [hdegree x hx] at hsum
    have hpos := card_pos.mpr ⟨label y, mem_image_of_mem label hy⟩
    change 0 < (L x).card at hpos
    have hle := card_le_card (hLsubset x hx)
    rw [card_erase_of_mem (hlabelB hx)] at hle
    have hbound : ((N x).filter fun v => label v = label y).card ≤ t := by
      rw [← hF _ (hlabelB ((mem_bipartiteAbove G.Adj).mp hy).1)]
      exact card_le_card fun v hv => mem_filter.mpr
        ⟨((mem_bipartiteAbove G.Adj).mp (mem_filter.mp hv).1).1, (mem_filter.mp hv).2⟩
    generalize (L x).card = m at hpos hle hsum ⊢
    have hm : m ≤ 4 := by
      change B.card ≤ 5 at hsmall
      omega
    obtain ⟨q, hq⟩ := hpOdd
    interval_cases m <;> omega
  have hLcard (x : V) (hx : x ∈ A) : (L x).card = 3 := by
    obtain ⟨y, hy⟩ := card_pos.mp ((hdegree x hx).symm ▸ (show 0 < 3 * p by omega))
    exact (hParts x hx (label y) (mem_image_of_mem label hy)).1
  obtain ⟨x, hx⟩ := hA.1.1
  have htLow : p ≤ t := by
    obtain ⟨z, hz⟩ := card_pos.mp ((hLcard x hx).symm ▸ (by decide : 0 < 3))
    have hle : ((N x).filter fun v => label v = z).card ≤ (F z).card :=
      card_le_card fun v hv => mem_filter.mpr
        ⟨((mem_bipartiteAbove G.Adj).mp (mem_filter.mp hv).1).1, (mem_filter.mp hv).2⟩
    rwa [(hParts x hx z hz).2, hF z (mem_erase.mp (hLsubset x hx hz)).2] at hle
  have hkTwo : k = 2 := by
    by_contra hne
    have hkle := Nat.mul_le_mul_left k htLow
    have hkFour : k < 4 := by
      by_contra! h
      have := Nat.mul_le_mul_right t h
      omega
    have hkThree : k = 3 := by omega
    rw [hkThree] at hkt
    omega
  have htEq : 2 * t = 3 * p + 1 := by rw [hkTwo] at hkt; exact hkt.symm
  have hFive : B.card = 5 → False := by
    intro hBcard
    have hLmap (f : G ≃g G) (hf : ∀ v, f v ∈ A ↔ v ∈ A) (v c : V) :
        f c ∈ L (f v) ↔ c ∈ L v := by
      simp only [L, mem_image]
      constructor
      · rintro ⟨w, hw, he⟩
        obtain ⟨z, rfl⟩ := f.surjective w
        have hz := (hNmap f hf v z).mp hw
        have hzA := ((mem_bipartiteAbove G.Adj).mp hz).1
        exact ⟨z, hz, f.injective ((hlabelMap f hzA ((hf z).mpr hzA)).symm.trans he)⟩
      · rintro ⟨w, hw, rfl⟩
        have hwA := ((mem_bipartiteAbove G.Adj).mp hw).1
        exact ⟨f w, (hNmap f hf v w).mpr hw, hlabelMap f hwA ((hf w).mpr hwA)⟩
    have hSurj (b : V) (hb : b ∈ B) : (F b).Nonempty :=
      card_pos.mp ((hF b hb).symm ▸ (show 0 < t by omega))
    have hBmap (f : G ≃g G) (hf : ∀ v, f v ∈ A ↔ v ∈ A) {b : V} (hb : b ∈ B) :
        f b ∈ B := by
      obtain ⟨v, hv⟩ := hSurj b hb
      have ⟨hvA, hvb⟩ := mem_filter.mp hv
      rw [← hvb, ← hlabelMap f hvA ((hf v).mpr hvA)]
      exact hlabelB ((hf v).mpr hvA)
    let M := fun v => B.erase (label v) \ L v
    have hMcard (v : V) (hv : v ∈ A) : (M v).card = 1 := by
      change ((B.erase (label v)) \ L v).card = 1
      rw [card_sdiff_of_subset (hLsubset v hv), hLcard v hv,
        card_erase_of_mem (hlabelB hv), hBcard]
    let missing (v : V) := if hv : v ∈ A then (card_eq_one.mp (hMcard v hv)).choose else v
    have hM (v : V) (hv : v ∈ A) : M v = {missing v} := by
      simpa only [missing, dite_eq_left hv] using (card_eq_one.mp (hMcard v hv)).choose_spec
    have hmissing (v : V) (hv : v ∈ A) :
        missing v ∈ B.erase (label v) ∧ missing v ∉ L v := by
      exact mem_sdiff.mp (show missing v ∈ M v by rw [hM v hv]; exact mem_singleton_self _)
    have hMissingMap (f : G ≃g G) (hf : ∀ v, f v ∈ A ↔ v ∈ A) {v : V} (hv : v ∈ A) :
        missing (f v) = f (missing v) := by
      obtain ⟨hvB, hvL⟩ := hmissing v hv
      obtain ⟨hne, hb⟩ := mem_erase.mp hvB
      have hfv := (hf v).mpr hv
      have hmem : f (missing v) ∈ M (f v) := mem_sdiff.mpr ⟨
        mem_erase.mpr ⟨by rw [hlabelMap f hv hfv]; exact fun he => hne (f.injective he),
          hBmap f hf hb⟩,
        fun h => hvL ((hLmap f hf v _).mp h)⟩
      rw [hM (f v) hfv] at hmem
      exact (mem_singleton.mp hmem).symm
    -- Each omission realized in a label fiber contains an entire p-neighbor set.
    have hClass (b : V) (y : V) (hy : y ∈ F b) :
        p ≤ ((F b).filter fun w => missing w = missing y).card := by
      obtain ⟨hyA, hyb⟩ := mem_filter.mp hy
      obtain ⟨v, hv⟩ := card_pos.mp ((hdegree y hyA).symm ▸ (show 0 < 3 * p by omega))
      obtain ⟨hvA, hyv⟩ := (mem_bipartiteAbove G.Adj).mp hv
      have hyN : y ∈ N v := (mem_bipartiteAbove G.Adj).mpr ⟨hyA, hyv.symm⟩
      have hbL : b ∈ L v := mem_image.mpr ⟨y, hyN, hyb⟩
      let S := (N v).filter (fun w => label w = b)
      have hS : S.card = p := (hParts v hvA b hbL).2
      have hyS : y ∈ S := mem_filter.mpr ⟨hyN, hyb⟩
      have hsum := card_eq_card_image_mul_of_trans S missing hyS (by
        intro w hw
        obtain ⟨hwN, hwb⟩ := mem_filter.mp hw
        obtain ⟨hwA, hvw⟩ := (mem_bipartiteAbove G.Adj).mp hwN
        obtain ⟨f, hfv, hfy, hf⟩ := hArc hvA hyA hvA hwA hyv.symm hvw
        have hfb := hlabelMap f hyA ((hf y).mpr hyA)
        rw [hfy, hyb, hwb] at hfb
        refine ⟨f.toEquiv, hfy, ?_, fun z hz => hMissingMap f hf
          ((mem_bipartiteAbove G.Adj).mp (mem_filter.mp hz).1).1⟩
        intro z
        change f z ∈ S ↔ z ∈ S
        have hn := hNmap f hf v z
        rw [hfv] at hn
        simp only [S, mem_filter, hn]
        exact and_congr_right fun hz => by
          have hzA := ((mem_bipartiteAbove G.Adj).mp hz).1
          rw [hlabelMap f hzA ((hf z).mpr hzA)]
          exact (show f (label z) = b ↔ f (label z) = f b by rw [← hfb]).trans
            f.injective.eq_iff)
      have hne := mem_erase.mp (hLsubset v hvA hbL)
      have hImgSub : S.image missing ⊆ (B.erase b).erase (label v) := by
        intro c hc
        obtain ⟨w, hw, rfl⟩ := mem_image.mp hc
        obtain ⟨hwN, hwb⟩ := mem_filter.mp hw
        obtain ⟨hwA, hvw⟩ := (mem_bipartiteAbove G.Adj).mp hwN
        obtain ⟨hwMissing, hwL⟩ := hmissing w hwA
        refine mem_erase.mpr ⟨fun he => hwL (mem_image.mpr
          ⟨v, (mem_bipartiteAbove G.Adj).mpr ⟨hvA, hvw.symm⟩, he.symm⟩), ?_⟩
        rwa [hwb] at hwMissing
      have hImgLe := card_le_card hImgSub
      rw [card_erase_of_mem (mem_erase.mpr ⟨hne.1.symm, hlabelB hvA⟩),
        card_erase_of_mem hne.2, hBcard] at hImgLe
      have hdiv : (S.image missing).card ∣ p := ⟨_, hS.symm.trans hsum⟩
      have hImgOne : (S.image missing).card = 1 :=
        ((Nat.dvd_prime hp).mp hdiv).resolve_right (by omega)
      rw [hS, hImgOne, one_mul] at hsum
      rw [hsum]
      exact card_le_card fun w hw => by
        obtain ⟨hwS, hwMissing⟩ := mem_filter.mp hw
        obtain ⟨hwN, hwb⟩ := mem_filter.mp hwS
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨((mem_bipartiteAbove G.Adj).mp hwN).1, hwb⟩,
          hwMissing⟩
    have hConstant (b : V) (hb : b ∈ B) (v w : V) (hv : v ∈ F b) (hw : w ∈ F b) :
        L v = L w := by
      have hEqual : missing v = missing w := by
        by_contra hne
        let C := (F b).filter (fun z => missing z = missing v)
        let D := (F b).filter (fun z => missing z = missing w)
        have hdisj : Disjoint C D := disjoint_left.mpr fun _ hz hz' =>
          hne ((mem_filter.mp hz).2.symm.trans (mem_filter.mp hz').2)
        have hle := card_le_card (union_subset
          (filter_subset (fun z => missing z = missing v) (F b))
          (filter_subset (fun z => missing z = missing w) (F b)))
        rw [card_union_of_disjoint hdisj, hF b hb] at hle
        have hvCard := hClass b v hv
        have hwCard := hClass b w hw
        change p ≤ C.card at hvCard
        change p ≤ D.card at hwCard
        omega
      obtain ⟨hvA, hvb⟩ := mem_filter.mp hv
      obtain ⟨hwA, hwb⟩ := mem_filter.mp hw
      have hrecover (z : V) (hz : z ∈ A) :
          L z = B.erase (label z) \ {missing z} := by
        rw [← hM z hz]
        change L z = B.erase (label z) \ (B.erase (label z) \ L z)
        rw [Finset.sdiff_sdiff_eq_self (hLsubset z hz)]
      rw [hrecover v hvA, hrecover w hwA, hvb, hwb, hEqual]
    -- The label quotient is now a simple graph of degree three.
    let Q : SimpleGraph B := {
      Adj b c := ∃ v ∈ F b.val, ∃ w ∈ F c.val, G.Adj v w
      symm := ⟨by
        rintro b c ⟨v, hv, w, hw, hadj⟩
        exact ⟨w, hw, v, hv, hadj.symm⟩⟩
      loopless := ⟨by
        rintro b ⟨v, hv, w, hw, hadj⟩
        obtain ⟨hvA, hvb⟩ := mem_filter.mp hv
        obtain ⟨hwA, hwb⟩ := mem_filter.mp hw
        have hcL : label w ∈ L v :=
          mem_image_of_mem label ((mem_bipartiteAbove G.Adj).mpr ⟨hwA, hadj⟩)
        exact (mem_erase.mp (hLsubset v hvA hcL)).1 (hwb.trans hvb.symm)⟩
    }
    have hQ (b c : B) (v : V) (hv : v ∈ F b.val) : Q.Adj b c ↔ c.val ∈ L v := by
      constructor
      · rintro ⟨z, hz, w, hw, hzw⟩
        obtain ⟨hwA, hwc⟩ := mem_filter.mp hw
        rw [← hConstant b.val b.property z v hz hv]
        exact mem_image.mpr ⟨w, (mem_bipartiteAbove G.Adj).mpr ⟨hwA, hzw⟩, hwc⟩
      · rintro hc
        obtain ⟨w, hw, hwc⟩ := mem_image.mp hc
        obtain ⟨hwA, hvw⟩ := (mem_bipartiteAbove G.Adj).mp hw
        exact ⟨v, hv, w, mem_filter.mpr ⟨hwA, hwc⟩, hvw⟩
    have hQdegree (b : B) : Q.degree b = 3 := by
      obtain ⟨v, hv⟩ := hSurj b.val b.property
      have hvA := (mem_filter.mp hv).1
      rw [← hLcard v hvA, ← card_neighborFinset_eq_degree,
        ← card_map (Function.Embedding.subtype (· ∈ B))]
      congr 1
      ext c
      simp only [mem_map, mem_neighborFinset]
      constructor
      · rintro ⟨d, hd, rfl⟩
        exact (hQ b d v hv).mp hd
      · intro hc
        have hcB := (mem_erase.mp (hLsubset v hvA hc)).2
        exact ⟨⟨c, hcB⟩, (hQ b ⟨c, hcB⟩ v hv).mpr hc, rfl⟩
    have hsum := Q.sum_degrees_eq_twice_card_edges
    rw [sum_const_nat (fun b _ => hQdegree b), card_univ, Fintype.card_coe, hBcard] at hsum
    omega
  have hBcard : B.card = 4 := by
    have := card_le_card (hLsubset x hx)
    rw [hLcard x hx, card_erase_of_mem (hlabelB hx)] at this
    change B.card ≤ 5 at hsmall
    by_contra hne
    exact hFive (by omega)
  have hcomplete (v : V) (hv : v ∈ A) : L v = B.erase (label v) :=
    eq_of_subset_of_card_le (hLsubset v hv) (by
      rw [hLcard v hv, card_erase_of_mem (hlabelB hv), hBcard])
  have hdeg (b c : V) (hc : c ∈ B) (hcb : c ≠ b) (v : V) (hv : v ∈ F b) :
      ((F c).bipartiteAbove G.Adj v).card = p := by
    obtain ⟨hvA, hvb⟩ := mem_filter.mp hv
    have hcL : c ∈ L v := hcomplete v hvA ▸ mem_erase.mpr ⟨hvb ▸ hcb, hc⟩
    have he : (F c).bipartiteAbove G.Adj v = (N v).filter (fun z => label z = c) := by
      ext z
      simp only [F, N, mem_bipartiteAbove, mem_filter]
      exact ⟨fun ⟨⟨ha, hl⟩, hz⟩ => ⟨⟨ha, hz⟩, hl⟩, fun ⟨⟨ha, hz⟩, hl⟩ => ⟨⟨ha, hl⟩, hz⟩⟩
    rw [he, (hParts v hvA c hcL).2]
  obtain ⟨c, hc⟩ := card_pos.mp ((hLcard x hx).symm ▸ (by decide : 0 < 3))
  let b := label x
  have hbB := hlabelB hx
  obtain ⟨hcb, hcB⟩ := mem_erase.mp (hLsubset x hx hc)
  apply prime_fibers_of_arc_trans (G := G) hp hp5 htEq (F b) (F c)
    (hF b hbB) (hF c hcB) (hdeg b c hcB hcb)
  · intro y hy
    rw [show (F b).bipartiteBelow G.Adj y = (F b).bipartiteAbove G.Adj y by
      ext v
      simp only [mem_bipartiteBelow, mem_bipartiteAbove, adj_comm]]
    exact hdeg c b hbB hcb.symm y hy
  · intro v hv w hw v' hv' w' hw' hadj hadj'
    obtain ⟨hvA, hvb⟩ := mem_filter.mp hv
    obtain ⟨hwA, hwc⟩ := mem_filter.mp hw
    obtain ⟨hv'A, hv'b⟩ := mem_filter.mp hv'
    obtain ⟨hw'A, hw'c⟩ := mem_filter.mp hw'
    obtain ⟨f, hfv, hfw, hf⟩ := hArc hvA hwA hv'A hw'A hadj hadj'
    have hfb := hlabelMap f hvA ((hf v).mpr hvA)
    have hfc := hlabelMap f hwA ((hf w).mpr hwA)
    rw [hfv, hv'b, hvb] at hfb
    rw [hfw, hw'c, hwc] at hfc
    exact ⟨f, hfv, hfw, fun z => by simpa only [← hfb] using hFmap f hf b z,
      fun z => by simpa only [← hfc] using hFmap f hf c z⟩

/-- A cut of size at most five at degree `3 * p + 1` forces an atom with two
crossing neighbors per vertex and `(3 * p + 1) / 2` neighbors at each boundary vertex. -/
private theorem prime_small_cut_has_pair_labeled_atom {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p)
    (hL : ShapeL G U) (hconn : G.Connected) (hreg : ∀ v, G.degree v = 3 * p + 1)
    (hκ : vertexConnectivity G ≤ 5) :
    ∃ A : Finset V, IsAtom G A ∧ A ⊆ U ∧ (∀ z ∈ boundary G A, z ∉ U) ∧
      (∀ v ∈ A, ((univ \ U).bipartiteAbove G.Adj v).card = 2) ∧
      (∀ v ∈ A, (A.bipartiteAbove G.Adj v).card = 3 * p - 1) ∧
      ∃ t : ℕ, 2 * t = 3 * p + 1 ∧ A.card * 2 = (boundary G A).card * t ∧
        ∀ z ∈ boundary G A, (A.bipartiteBelow G.Adj z).card = t := by
  have hlt : vertexConnectivity G < 3 * p + 1 := by omega
  obtain ⟨A, hA⟩ := exists_atom_of_vertexConnectivity_lt_degree hreg hconn.nonempty hlt
  obtain ⟨x, hx⟩ := hA.1.1
  have hsize := degree_le_card_erase_add_boundary (G := G) hx
  rw [hreg, hA.1.2.2] at hsize
  obtain ⟨r, t, k, hr, hk, hkt, hcount, hsub, hb, ht, hcross⟩ :=
    atom_crossing_counts hL hconn hreg (by omega) hlt hA (by omega)
  have hsmall : (boundary G A).card ≤ 5 := hA.1.2.2.trans_le hκ
  have htLe : 2 * t ≤ 3 * p + 1 := hkt ▸ Nat.mul_le_mul_right t hk
  have htotal : A.card * r ≤ 5 * t :=
    hcount ▸ Nat.mul_le_mul_right t hκ
  have hsize' : 3 * p + 1 ≤ A.card - 1 + r := by
    have h := (card_le_card (neighborFinset_subset_erase_union_crossing hb hx)).trans
      (card_union_le _ _)
    rwa [card_neighborFinset_eq_degree, hreg, card_erase_of_mem hx, hcross x hx] at h
  have hrTwo : r ≤ 2 := by
    by_contra! h
    have hrThree : r = 3 := by
      by_contra hne
      have hmul := Nat.mul_le_mul_left A.card (show 4 ≤ r by omega)
      rw [Nat.mul_comm A.card 4] at hmul
      omega
    rw [hrThree, Nat.mul_comm A.card 3] at htotal
    omega
  have hrEq : r = 2 := by
    by_contra hne
    have hrOne : r = 1 := by omega
    have hs : ∀ v ∈ A, ((univ \ U).bipartiteAbove G.Adj v).card = 1 :=
      fun v hv => (hcross v hv).trans hrOne
    have hint := atom_internal_degree_of_crossing hreg hsub hb hs
    exact prime_atom_small_boundary_obstruction hL hA hsub hb hp hp5 hk hkt hsmall ht hs (by
      intro v hv
      rw [hint v hv]
      omega)
  have hkTwo : k = 2 := by
    by_contra hne
    have hmul := Nat.mul_le_mul_right t (show 3 ≤ k by omega)
    rw [hrEq, Nat.mul_comm A.card 2] at htotal
    omega
  have hcrossTwo (v : V) (hv : v ∈ A) :
      ((univ \ U).bipartiteAbove G.Adj v).card = 2 := (hcross v hv).trans hrEq
  have hinner (v : V) (hv : v ∈ A) : (A.bipartiteAbove G.Adj v).card = 3 * p - 1 := by
    rw [atom_internal_degree_of_crossing hreg hsub hb hcrossTwo v hv]
    omega
  refine ⟨A, hA, hsub, hb, hcrossTwo, hinner, t, ?_, ?_, ht⟩
  · rwa [hkTwo, eq_comm] at hkt
  · rwa [← hrEq, hA.1.2.2]

/-- At degree `3 * p + 1` for an odd prime `p` at least five, every finite
connected graph of shape (L) has vertex connectivity at least six. -/
theorem six_le_vertexConnectivity_of_three_mul_prime_add_one {p : ℕ}
    (hp : Nat.Prime p) (hodd : Odd p) (hp5 : 5 ≤ p)
    (hconn : G.Connected) (hreg : ∀ v, G.degree v = 3 * p + 1) (hL : ShapeL G U) :
    6 ≤ vertexConnectivity G := by
  by_contra! hfail
  obtain ⟨A, hA, hsub, _, hr, hint, t, ht, hcount, hboundary⟩ :=
    prime_small_cut_has_pair_labeled_atom hp hp5 hL hconn hreg (by omega)
  have hκ : (boundary G A).card ≤ 5 := hA.1.2.2.trans_le (by omega)
  obtain ⟨v, hv⟩ := hA.1.1
  have hsizeLower := degree_le_card_erase_add_boundary (G := G) hv
  rw [hreg] at hsizeLower
  have hsizeUpper : A.card * 2 ≤ 5 * t :=
    hcount.trans_le (Nat.mul_le_mul_right t hκ)
  have hlabels : Nat.choose (boundary G A).card 2 < A.card := by
    have hchoose := Nat.choose_le_choose 2 hκ
    have : Nat.choose 5 2 = 10 := by decide
    omega
  exact atom_pair_label_obstruction (n := 3 * p - 1) (t := t) hL hsub hA.1.1
    (by omega) (by omega) hlabels (by omega) hboundary hr hint

/-- For each odd prime `p` at least five, a finite connected graph of shape (L)
of degree `3 * p + 1` attains vertex connectivity six. -/
theorem exists_three_mul_prime_add_one_shapeL {p : ℕ}
    (hp : Nat.Prime p) (hodd : Odd p) (hp5 : 5 ≤ p) :
    ∃ (G : SimpleGraph ((ULift.{u} (Fin 2) × Fin 3 × Fin ((3 * p + 1) / 2)) ⊕ (Fin 3 × Fin 2)))
      (U : Finset ((ULift.{u} (Fin 2) × Fin 3 × Fin ((3 * p + 1) / 2)) ⊕ (Fin 3 × Fin 2)))
      (adj : DecidableRel G.Adj),
      letI := adj
      ShapeL G U ∧ G.Connected ∧ (∀ v, G.degree v = 3 * p + 1) ∧ vertexConnectivity G = 6 := by
  have hs : 3 ≤ (3 * p + 1) / 2 := by omega
  have hshape := product_shape.{u} hs
  have hconn := product_connected.{u} (by omega : 2 ≤ (3 * p + 1) / 2)
  have hreg : ∀ v, (productGraph.{u} (s := (3 * p + 1) / 2)).degree v = 3 * p + 1 := by
    intro v
    rw [product_regular (by omega) v]
    obtain ⟨q, hq⟩ := hodd
    omega
  exact ⟨productGraph, productSide, productDecidableAdj, hshape, hconn, hreg,
    le_antisymm (product_cut (by omega))
      (six_le_vertexConnectivity_of_three_mul_prime_add_one hp hodd hp5 hconn hreg hshape)⟩

end PrimeDegree

end D5.S3.Combinatorics.Graph.VertexConnectivity
