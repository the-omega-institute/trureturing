/- GID: D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLEvenDegree
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/VertexConnectivity/ShapeLEvenDegree
   mirror-E: none(waiver:no-computational-evidence)
   anchors: [mathlib/module/Mathlib.Combinatorics.Enumerative.DoubleCounting]
   utility: none
   digest: Sharp connectivity six for even degrees of residue zero or two modulo six. -/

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

private theorem perm_maps_pair {X : Type*} {x y a b : X} (hxy : x ≠ y)
    (hab : a ≠ b) : ∃ f : Equiv.Perm X, f x = a ∧ f y = b := by
  obtain ⟨f, hf⟩ := Equiv.Perm.exists_extending_pair ![x, y] ![a, b]
    (Matrix.injective_pair_iff_ne.mpr hxy) (Matrix.injective_pair_iff_ne.mpr hab)
  exact ⟨f, hf 0, hf 1⟩

private theorem product_internal_trans (u v x y : ProductVertex.{u} s)
    (huv : productAdj (.inl u) (.inl v)) (hxy : productAdj (.inl x) (.inl y)) :
    ∃ f : productGraph.{u} (s := s) ≃g productGraph.{u} (s := s),
      f (.inl u) = .inl x ∧ f (.inl v) = .inl y := by
  obtain ⟨huv₀, huv₁, huv₂⟩ := huv
  obtain ⟨hxy₀, hxy₁, hxy₂⟩ := hxy
  obtain ⟨p, hp₁, hp₂⟩ := perm_maps_pair huv₁ hxy₁
  obtain ⟨q, hq₁, hq₂⟩ := perm_maps_pair huv₂ hxy₂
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

end D5.S3.Combinatorics.Graph.VertexConnectivity
