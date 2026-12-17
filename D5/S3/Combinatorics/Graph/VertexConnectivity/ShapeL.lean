/- GID: D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeL
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/VertexConnectivity/ShapeL
   mirror-E: none(waiver:no-computational-evidence)
   anchors: [mathlib/module/Mathlib.Combinatorics.Enumerative.DoubleCounting, mathlib/module/Mathlib.Data.Nat.Prime.Defs]
   utility: none
   digest: The least prime divisor of the degree is not attained in shape L at composite degrees. -/

import D5.S3.Combinatorics.Graph.VertexConnectivity.Fragments
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Nat.Prime.Defs

/-!
# Shape (L) and vertex connectivity

Shape (L) is from Lemma 7 of Nino Bašić and Primož Potočnik, *Connectivity of
graphs with two edge orbits*, [arXiv:2612.18646v1](https://arxiv.org/abs/2612.18646v1).
Their Theorem 2, Case I, counts neighbors across an atom boundary.
The equality obstruction distinguishes edges by a shared neighbor in the other vertex orbit,
answering the nonattainment question in Section 6 for composite degrees. The seven-vertex
graph certifies sharpness at degree four. Both arguments are repository results for
[issue #44420](https://github.com/the-omega-institute/trureturing/issues/44420).
-/

set_option autoImplicit false
universe u

namespace D5.S3.Combinatorics.Graph.VertexConnectivity

open Finset SimpleGraph
open D5.S3.Combinatorics.Graph.MutualVisibility (connectivity_le_cut vertexConnectivity)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable {U : Finset V}

/-- Shape (L), with vertex orbits `U` and its complement. The full group is represented
by graph isomorphisms from `G` to itself, acting faithfully by their vertex permutations.
Edges inside `U` are unoriented, while crossing edges have a distinguished endpoint in `U`. -/
structure ShapeL (G : SimpleGraph V) (U : Finset V) : Prop where
  preserves (f : G ≃g G) (v : V) : f v ∈ U ↔ v ∈ U
  vertex_trans {u v : V} : (u ∈ U ↔ v ∈ U) → ∃ f : G ≃g G, f u = v
  no_adj_outside {u v : V} : u ∉ U → v ∉ U → ¬ G.Adj u v
  internal_nonempty : ∃ u ∈ U, ∃ v ∈ U, G.Adj u v
  cross_nonempty : ∃ u ∈ U, ∃ w ∉ U, G.Adj u w
  internal_trans {u v x y : V} : u ∈ U → v ∈ U → x ∈ U → y ∈ U →
    G.Adj u v → G.Adj x y → ∃ f : G ≃g G,
      (f u = x ∧ f v = y) ∨ (f u = y ∧ f v = x)
  cross_trans {u w x z : V} : u ∈ U → w ∉ U → x ∈ U → z ∉ U →
    G.Adj u w → G.Adj x z → ∃ f : G ≃g G, f u = x ∧ f w = z

omit [Fintype V] in
theorem ShapeL.cross_neighbor (hL : ShapeL G U) (v : V) :
    ∃ w, G.Adj v w ∧ (w ∈ U ↔ v ∉ U) := by
  obtain ⟨u, hu, w, hw, huw⟩ := hL.cross_nonempty
  by_cases hv : v ∈ U
  · obtain ⟨f, hf⟩ := hL.vertex_trans (u := u) (v := v) (by simp [hu, hv])
    refine ⟨f w, ?_, by simp [hL.preserves, hw, hv]⟩
    rw [← hf]
    exact f.map_adj_iff.mpr huw
  · obtain ⟨f, hf⟩ := hL.vertex_trans (u := w) (v := v) (by simp [hw, hv])
    refine ⟨f u, ?_, by simp [hL.preserves, hu, hv]⟩
    rw [← hf]
    exact f.map_adj_iff.mpr huw.symm

variable [DecidableRel G.Adj]

theorem degree_le_card_erase_add_boundary {A : Finset V} {v : V} (hv : v ∈ A) :
    G.degree v ≤ A.card - 1 + (boundary G A).card := by
  have h := card_le_card (show G.neighborFinset v ⊆ A.erase v ∪ boundary G A by
    intro u hu
    have hadj := (G.mem_neighborFinset v u).mp hu
    by_cases huA : u ∈ A
    · exact mem_union_left _ (mem_erase.mpr ⟨G.ne_of_adj hadj.symm, huA⟩)
    · exact mem_union_right _ (mem_boundary.mpr ⟨huA, v, hv, hadj⟩))
  rw [card_neighborFinset_eq_degree] at h
  exact h.trans (by simpa [card_erase_of_mem hv] using card_union_le (A.erase v) (boundary G A))

theorem atom_cover {d : ℕ} (hL : ShapeL G U) (hconn : G.Connected)
    (hreg : ∀ v, G.degree v = d) (hsmall : 2 * vertexConnectivity G ≤ d)
    (hlt : vertexConnectivity G < d) {A : Finset V} (hA : IsAtom G A) :
    (∀ B, IsAtom G B → B ⊆ U) ∧ ∀ u ∈ U, ∃ B, IsAtom G B ∧ u ∈ B := by
  have hbound (B : Finset V) (hB : IsAtom G B) (v : V) (hv : v ∈ boundary G B) :
      ∀ C, IsAtom G C → v ∉ C := by
    intro C hC hvC
    obtain ⟨x, hx⟩ := hC.1.1
    have hdeg := degree_le_card_erase_add_boundary (G := G) hx
    rw [hreg, hC.1.2.2] at hdeg
    have hcard := card_le_card (hC.subset_boundary_of_mem hB.1 hvC hv)
    rw [hB.1.2.2] at hcard
    have hpos := card_pos.mpr hC.1.1
    omega
  obtain ⟨a, ha⟩ := hA.1.1
  obtain ⟨b, hb⟩ := hA.1.2.1
  have hsep : (boundary G A).Nonempty := by
    by_contra hn
    obtain ⟨p⟩ := hconn.preconnected a b
    have hbA := BrooksSubcubic.mem_of_walk_closed G (A : Set V) (by
      intro u hu v huv
      by_contra hv
      exact hn ⟨v, mem_boundary.mpr ⟨hv, u, hu, huv⟩⟩) p ha
    exact mem_opposite.mp hb (mem_closure.mpr (Or.inl hbA))
  obtain ⟨z, hz⟩ := hsep
  obtain ⟨w, hzw, hw⟩ := hL.cross_neighbor z
  have hnocross (B : Finset V) (hB : IsAtom G B) {u v : V}
      (huB : u ∈ B) (hvB : v ∈ B) (huU : u ∈ U) (hvU : v ∉ U) (huv : G.Adj u v) :
      False := by
    by_cases hzU : z ∈ U
    · obtain ⟨f, hfu, _⟩ := hL.cross_trans huU hvU hzU (by simp [hw, hzU]) huv hzw
      exact hbound A hA z hz _ (hB.map f) (mem_map.mpr ⟨u, huB, hfu⟩)
    · obtain ⟨f, _, hfv⟩ := hL.cross_trans huU hvU (hw.mpr hzU) hzU huv hzw.symm
      exact hbound A hA z hz _ (hB.map f) (mem_map.mpr ⟨v, hvB, hfv⟩)
  have hsubset (B : Finset V) (hB : IsAtom G B) : B ⊆ U := by
    intro v hv
    by_contra hvU
    have h := card_le_card (show G.neighborFinset v ⊆ boundary G B by
      intro x hx
      have hvx := (G.mem_neighborFinset v x).mp hx
      have hxU : x ∈ U := by
        by_contra h
        exact hL.no_adj_outside hvU h hvx
      exact mem_boundary.mpr ⟨fun hxB => hnocross B hB hxB hv hxU hvU hvx.symm, v, hv, hvx⟩)
    rw [card_neighborFinset_eq_degree, hreg, hB.1.2.2] at h
    exact (not_le_of_gt hlt) h
  refine ⟨hsubset, fun u hu => ?_⟩
  obtain ⟨f, hf⟩ := hL.vertex_trans (u := a) (v := u) (by simp [hsubset A hA ha, hu])
  exact ⟨_, hA.map f, mem_map.mpr ⟨a, ha, hf⟩⟩

theorem equal_boundary_degrees (hL : ShapeL G U)
    (hsubset : ∀ B, IsAtom G B → B ⊆ U)
    {A B : Finset V} (hA : IsAtom G A) (hB : IsAtom G B)
    {w z : V} (hw : w ∈ boundary G A) (hz : z ∈ boundary G B)
    (hwU : w ∉ U) (hzU : z ∉ U) :
    (A.bipartiteBelow G.Adj w).card = (B.bipartiteBelow G.Adj z).card := by
  obtain ⟨_, a, ha, haw⟩ := mem_boundary.mp hw
  obtain ⟨_, b, hb, hbz⟩ := mem_boundary.mp hz
  obtain ⟨f, hfa, hfw⟩ := hL.cross_trans (hsubset A hA ha) hwU (hsubset B hB hb) hzU haw hbz
  have eq := (hA.map f).eq_of_inter_nonempty hB
    ⟨b, mem_inter.mpr ⟨mem_map.mpr ⟨a, ha, hfa⟩, hb⟩⟩
  apply Finset.card_equiv f.toEquiv
  intro v
  simp only [mem_bipartiteBelow]
  have hmem : f v ∈ B ↔ v ∈ A := by
    rw [← eq]
    constructor
    · rintro h
      obtain ⟨x, hx, h⟩ := mem_map.mp h
      exact f.injective h ▸ hx
    · intro hv
      exact mem_map.mpr ⟨v, hv, rfl⟩
  change (_ ∧ _) ↔ f v ∈ B ∧ G.Adj (f v) z
  rw [hmem, ← hfw, f.map_adj_iff]

theorem atom_crossing_counts {d : ℕ} (hL : ShapeL G U) (hconn : G.Connected)
    (hreg : ∀ v, G.degree v = d) (hsmall : 2 * vertexConnectivity G ≤ d)
    (hlt : vertexConnectivity G < d) {A : Finset V} (hA : IsAtom G A)
    (hlarge : vertexConnectivity G < A.card) :
    ∃ r t k : ℕ, 0 < r ∧ 2 ≤ k ∧ d = k * t ∧ A.card * r = vertexConnectivity G * t ∧
      A ⊆ U ∧ (∀ z ∈ boundary G A, z ∉ U) ∧
      (∀ z ∈ boundary G A, (A.bipartiteBelow G.Adj z).card = t) ∧
      ∀ v ∈ A, ((univ \ U).bipartiteAbove G.Adj v).card = r := by
  classical
  obtain ⟨a, ha⟩ := hA.1.1
  obtain ⟨hsub, hcover⟩ := atom_cover hL hconn hreg hsmall hlt hA
  have hboundary (B : Finset V) (hB : IsAtom G B) {w : V} (hw : w ∈ boundary G B) :
      w ∉ U := by
    intro hwU
    obtain ⟨C, hC, hwC⟩ := hcover w hwU
    have hcard := card_le_card (hC.subset_boundary_of_mem hB.1 hwC hw)
    exact (not_le_of_gt hlarge) ((hA.2 C hC.1).trans
      (hcard.trans_eq hB.1.2.2))
  have haU := hsub A hA ha
  let W : Finset V := univ \ U
  obtain ⟨w, haw, hw⟩ := hL.cross_neighbor a
  have hwU : w ∉ U := by simpa [haU] using hw
  have hwA := mem_boundary.mpr ⟨fun H => hwU (hsub A hA H), a, ha, haw⟩
  let t := (A.bipartiteBelow G.Adj w).card
  have ht (B : Finset V) (hB : IsAtom G B) (z : V) (hz : z ∈ boundary G B) :
      (B.bipartiteBelow G.Adj z).card = t :=
    equal_boundary_degrees hL hsub hB hA hz hwA (hboundary B hB hz) hwU
  let owner (v : V) : Finset V := if h : v ∈ U then (hcover v h).choose else ∅
  have howner (v : V) (hv : v ∈ U) : IsAtom G (owner v) ∧ v ∈ owner v := by
    simpa only [owner, dite_eq_left hv] using (hcover v hv).choose_spec
  have howner_eq (B : Finset V) (hB : IsAtom G B) (v : V) (hv : v ∈ B) :
      owner v = B := by
    obtain ⟨hAtom, hmem⟩ := howner v (hsub B hB hv)
    exact hAtom.eq_of_inter_nonempty hB ⟨v, mem_inter.mpr ⟨hmem, hv⟩⟩
  let N := G.neighborFinset w
  let blocks := N.image owner
  have hfiber (B : Finset V) (hB : B ∈ blocks) :
      (N.filter (fun v => owner v = B)).card = t := by
    obtain ⟨v, hv, he⟩ := mem_image.mp hB
    have hvw := (G.mem_neighborFinset w v).mp hv
    have hvU : v ∈ U := by
      by_contra hn
      exact hL.no_adj_outside hwU hn hvw
    have hb : IsAtom G B := he ▸ (howner v hvU).1
    have hvB : v ∈ B := he ▸ (howner v hvU).2
    have hzB := mem_boundary.mpr ⟨fun h => hwU (hsub B hb h), v, hvB, hvw.symm⟩
    have heq : N.filter (fun v => owner v = B) = B.bipartiteBelow G.Adj w := by
      ext x
      simp only [N, mem_filter, mem_bipartiteBelow, G.mem_neighborFinset]
      constructor
      · rintro ⟨hxw, heq⟩
        have hxU : x ∈ U := by
          by_contra hn
          exact hL.no_adj_outside hwU hn hxw
        exact ⟨heq ▸ (howner x hxU).2, hxw.symm⟩
      · rintro ⟨hxB, hxw⟩
        exact ⟨hxw.symm, howner_eq B hb x hxB⟩
    rw [heq, ht B hb w hzB]
  have hd_eq : d = blocks.card * t := by
    calc
      d = N.card := (hreg w).symm
      _ = ∑ B ∈ blocks, (N.filter (fun v => owner v = B)).card :=
        card_eq_sum_card_image owner N
      _ = blocks.card * t := sum_const_nat hfiber
  have hk : 2 ≤ blocks.card := by
    have hwO : w ∈ boundary G (opposite G A) := by
      rwa [hA.1.opposite_fragment.2]
    obtain ⟨_, v, hvO, hvw⟩ := mem_boundary.mp hwO
    have hvU : v ∈ U := by
      by_contra hn
      exact hL.no_adj_outside hn hwU hvw
    have hvN : v ∈ N := (G.mem_neighborFinset w v).mpr hvw.symm
    have haN : a ∈ N := (G.mem_neighborFinset w a).mpr haw.symm
    have hneq : A ≠ owner v := by
      intro he
      exact mem_opposite.mp hvO (mem_closure.mpr (Or.inl (he.symm ▸ (howner v hvU).2)))
    have haBlocks : A ∈ blocks := mem_image.mpr ⟨a, haN, howner_eq A hA a ha⟩
    exact one_lt_card.mpr ⟨A, haBlocks, owner v, mem_image_of_mem owner hvN, hneq⟩
  let r := (W.bipartiteAbove G.Adj a).card
  have hr : 0 < r := card_pos.mpr ⟨w, by simp [W, hwU, haw]⟩
  have hr_const (v : V) (hv : v ∈ A) : (W.bipartiteAbove G.Adj v).card = r := by
    have hvU := hsub A hA hv
    obtain ⟨f, hf⟩ := hL.vertex_trans (u := v) (v := a) (by simp [hvU, haU])
    apply Finset.card_equiv f.toEquiv
    intro x
    simp only [mem_bipartiteAbove, W, mem_sdiff, mem_univ, true_and]
    change (x ∉ U ∧ G.Adj v x) ↔ (f x ∉ U ∧ G.Adj a (f x))
    rw [hL.preserves, ← hf, f.map_adj_iff]
  have hcross (v : V) (hv : v ∈ A) :
      (boundary G A).bipartiteAbove G.Adj v = W.bipartiteAbove G.Adj v := by
    ext z
    simp only [mem_bipartiteAbove, W, mem_sdiff, mem_univ, true_and]
    constructor
    · exact fun ⟨hb, hz⟩ => ⟨hboundary A hA hb, hz⟩
    · exact fun ⟨hz, hvz⟩ => ⟨mem_boundary.mpr ⟨fun H => hz (hsub A hA H), v, hv, hvz⟩, hvz⟩
  have hcount : A.card * r = vertexConnectivity G * t := by
    rw [← hA.1.2.2]
    exact card_mul_eq_card_mul G.Adj (fun v hv => hcross v hv ▸ hr_const v hv) (ht A hA)
  exact ⟨r, t, blocks.card, hr, hk, hd_eq, hcount, hsub A hA, fun _ hz => hboundary A hA hz,
    ht A hA, hr_const⟩

theorem neighborFinset_subset_erase_union_crossing {A : Finset V}
    (hboundary : ∀ z ∈ boundary G A, z ∉ U) {v : V} (hv : v ∈ A) :
    G.neighborFinset v ⊆ A.erase v ∪ (univ \ U).bipartiteAbove G.Adj v := by
  intro z hz
  have hvz := (G.mem_neighborFinset v z).mp hz
  by_cases hzA : z ∈ A
  · exact mem_union_left _ (mem_erase.mpr ⟨G.ne_of_adj hvz.symm, hzA⟩)
  · have hzB := mem_boundary.mpr ⟨hzA, v, hv, hvz⟩
    exact mem_union_right _ (by simp [hboundary z hzB, hvz])

theorem atom_clique_obstruction {d t : ℕ} (hL : ShapeL G U)
    (hreg : ∀ v, G.degree v = d) {A : Finset V} (hA : IsAtom G A)
    (haCard : A.card = d) (hκ : 1 < vertexConnectivity G) (htTwo : 1 < t)
    (hsub : A ⊆ U) (hboundary : ∀ z ∈ boundary G A, z ∉ U)
    (ht : ∀ z ∈ boundary G A, (A.bipartiteBelow G.Adj z).card = t)
    (hr_const : ∀ v ∈ A, ((univ \ U).bipartiteAbove G.Adj v).card = 1) : False := by
  obtain ⟨a, ha⟩ := hA.1.1
  have haU := hsub ha
  obtain ⟨w, haw, hw⟩ := hL.cross_neighbor a
  have hwU : w ∉ U := by simpa [haU] using hw
  have hwA := mem_boundary.mpr ⟨fun H => hwU (hsub H), a, ha, haw⟩
  have hwFiber : 1 < (A.bipartiteBelow G.Adj w).card := by
    rw [ht w hwA]
    exact htTwo
  have hclique (u v : V) (hu : u ∈ A) (hv : v ∈ A) (hne : u ≠ v) : G.Adj u v := by
    have heq := eq_of_subset_of_card_le (neighborFinset_subset_erase_union_crossing hboundary hu) (by
      refine (card_union_le _ _).trans ?_
      have hpos : 0 < A.card := card_pos.mpr ⟨u, hu⟩
      rw [card_erase_of_mem hu, hr_const u hu, card_neighborFinset_eq_degree, hreg, ← haCard]
      omega)
    exact (G.mem_neighborFinset u v).mp
      (heq ▸ mem_union_left _ (mem_erase.mpr ⟨hne.symm, hv⟩))
  have hwOther : ∃ z ∈ boundary G A, z ≠ w := by
    have hcard : 1 < (boundary G A).card := by simpa only [hA.1.2.2] using hκ
    by_contra hn
    apply (not_le_of_gt hcard)
    refine card_le_one.mpr (fun x hx y hy => ?_)
    have he (z : V) (hz : z ∈ boundary G A) : z = w := by
      by_contra h
      exact hn ⟨z, hz, h⟩
    exact (he x hx).trans (he y hy).symm
  obtain ⟨z, hz, hzw⟩ := hwOther
  obtain ⟨_, b, hb, hbz⟩ := mem_boundary.mp hz
  have huniq (v x y : V) (hv : v ∈ A) (hxU : x ∉ U) (hyU : y ∉ U)
      (hvx : G.Adj v x) (hvy : G.Adj v y) : x = y := by
    have he := hr_const v hv
    exact card_le_one.mp he.le x (by simp [hxU, hvx]) y (by simp [hyU, hvy])
  have hab : a ≠ b := fun h => hzw (huniq a z w ha (hboundary z hz) hwU (h ▸ hbz) haw)
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp hwFiber
  obtain ⟨hxA, hxw⟩ := mem_filter.mp hx
  obtain ⟨hyA, hyw⟩ := mem_filter.mp hy
  obtain ⟨f, hf⟩ := hL.internal_trans (hsub hxA) (hsub hyA) haU (hsub hb)
    (hclique x y hxA hyA hxy) (hclique a b ha hb hab)
  have hfw : f w ∉ U := fun H => hwU ((hL.preserves f w).mp H)
  have hfx : G.Adj (f x) (f w) := f.map_adj_iff.mpr hxw
  have hfy : G.Adj (f y) (f w) := f.map_adj_iff.mpr hyw
  rcases hf with ⟨hf₁, hf₂⟩ | ⟨hf₁, hf₂⟩
  · rw [hf₁] at hfx
    rw [hf₂] at hfy
    exact hzw ((huniq b _ _ hb (hboundary z hz) hfw hbz hfy).trans
      (huniq a _ _ ha hfw hwU hfx haw))
  · rw [hf₁] at hfx
    rw [hf₂] at hfy
    exact hzw ((huniq b _ _ hb (hboundary z hz) hfw hbz hfx).trans
      (huniq a _ _ ha hfw hwU hfy haw))

/-- A finite connected regular graph of shape (L) and composite degree has vertex
connectivity strictly larger than its degree's least prime factor. -/
theorem minFac_add_one_le_vertexConnectivity {d : ℕ}
    (hd : 2 ≤ d) (hcomp : ¬ Nat.Prime d) (hconn : G.Connected)
    (hreg : ∀ v, G.degree v = d) (hL : ShapeL G U) :
    Nat.minFac d + 1 ≤ vertexConnectivity G := by
  classical
  let p := d.minFac
  have hp : 2 ≤ p := (Nat.minFac_prime (by omega)).two_le
  have hpd : 2 * p ≤ d := by
    have hs := Nat.minFac_sq_le_self (by omega : 0 < d) hcomp
    exact (Nat.mul_le_mul_right p hp).trans (by simpa [p, pow_two] using hs)
  by_contra hfail
  have hκ : vertexConnectivity G ≤ p := by omega
  have hlt : vertexConnectivity G < d := by omega
  obtain ⟨A, hA⟩ := exists_atom_of_vertexConnectivity_lt_degree hreg hconn.nonempty hlt
  obtain ⟨a, ha⟩ := hA.1.1
  have haLarge := degree_le_card_erase_add_boundary (G := G) ha
  rw [hreg, hA.1.2.2] at haLarge
  have h2a : d < 2 * A.card := by omega
  obtain ⟨r, t, k, hr, hk, hd_eq, hcount, hsub, hboundary, ht, hr_const⟩ :=
    atom_crossing_counts hL hconn hreg (by omega) hlt hA (by omega)
  have hpk : p ≤ k := Nat.minFac_le_of_dvd hk ⟨t, hd_eq⟩
  have hupper : A.card * r ≤ d := by
    rw [hcount, hd_eq]
    exact Nat.mul_le_mul_right t (hκ.trans hpk)
  have hrOne : r = 1 := by
    by_contra hn
    have h := Nat.mul_le_mul_left A.card (show 2 ≤ r by omega)
    rw [Nat.mul_comm A.card 2] at h
    omega
  have haCard : A.card = d := by
    have h := (card_le_card (neighborFinset_subset_erase_union_crossing hboundary ha)).trans
      (card_union_le _ _)
    rw [card_neighborFinset_eq_degree, hreg, card_erase_of_mem ha, hr_const a ha, hrOne] at h
    rw [hrOne, mul_one] at hupper
    omega
  rw [hrOne, mul_one, haCard] at hcount
  have htPos : 0 < t := by
    by_contra hn
    have hz : t = 0 := by omega
    rw [hz, mul_zero] at hcount
    omega
  have hk_eq : k = vertexConnectivity G := by
    have h := hd_eq.symm.trans hcount
    exact Nat.eq_of_mul_eq_mul_right htPos h
  have hκp : vertexConnectivity G = p := by omega
  have htTwo : 1 < t := by
    by_contra hn
    have he : t = 1 := by omega
    rw [he, mul_one, hκp] at hcount
    omega
  exact atom_clique_obstruction hL hreg hA haCard (by omega) htTwo hsub hboundary ht
    (fun v hv => (hr_const v hv).trans hrOne)

private abbrev WitnessVertex := (ULift.{u} (Fin 2) × Fin 2) ⊕ Fin 3

private def degreeFourAdj : WitnessVertex → WitnessVertex → Prop
  | .inl x, .inl y => x.1 = y.1 ∧ x.2 ≠ y.2
  | .inl _, .inr _ => True
  | .inr _, .inl _ => True
  | .inr _, .inr _ => False

private def degreeFourGraph : SimpleGraph WitnessVertex where
  Adj := degreeFourAdj
  symm.symm := by
    intro u v h
    cases u <;> cases v
    · exact ⟨h.1.symm, h.2.symm⟩
    · trivial
    · trivial
    · exact h
  loopless.irrefl := by
    intro v
    cases v <;> simp [degreeFourAdj]

private instance degreeFourDecidableAdj : DecidableRel degreeFourGraph.Adj
  | .inl x, .inl y => inferInstanceAs (Decidable (x.1 = y.1 ∧ x.2 ≠ y.2))
  | .inl _, .inr _ => inferInstanceAs (Decidable True)
  | .inr _, .inl _ => inferInstanceAs (Decidable True)
  | .inr _, .inr _ => inferInstanceAs (Decidable False)

private def degreeFourU : Finset WitnessVertex := univ.filter (fun v => v.isLeft = true)

@[simp] private theorem inl_mem_U (u : ULift.{u} (Fin 2) × Fin 2) :
    Sum.inl u ∈ degreeFourU := by simp [degreeFourU]

@[simp] private theorem inr_not_mem_U (w : Fin 3) :
    Sum.inr w ∉ degreeFourU := by simp [degreeFourU]

private def degreeFourIso (p : Equiv.Perm (ULift.{u} (Fin 2))) (q : Equiv.Perm (Fin 2))
    (r : Equiv.Perm (Fin 3)) :
    degreeFourGraph.{u} ≃g degreeFourGraph.{u} where
  toEquiv := Equiv.sumCongr (Equiv.prodCongr p q) r
  map_rel_iff' := by
    intro u v
    cases u <;> cases v <;>
      simp [degreeFourGraph, degreeFourAdj]

private theorem two_common_neighbors_detect_U :
    ∀ v : WitnessVertex, v ∈ degreeFourU ↔
      ∃ u : WitnessVertex, degreeFourGraph.Adj v u ∧
        ∃ x y : WitnessVertex, x ≠ y ∧ degreeFourGraph.Adj v x ∧
          degreeFourGraph.Adj u x ∧ degreeFourGraph.Adj v y ∧ degreeFourGraph.Adj u y := by
  decide

private theorem degreeFour_preserves (f : degreeFourGraph.{u} ≃g degreeFourGraph.{u})
    (v : WitnessVertex) : f v ∈ degreeFourU ↔ v ∈ degreeFourU := by
  have h (g : degreeFourGraph.{u} ≃g degreeFourGraph.{u}) (a : WitnessVertex)
      (ha : a ∈ degreeFourU) : g a ∈ degreeFourU := by
    obtain ⟨u, hau, x, y, hxy, hax, hux, hay, huy⟩ := (two_common_neighbors_detect_U a).mp ha
    exact (two_common_neighbors_detect_U (g a)).mpr
      ⟨g u, g.map_adj_iff.mpr hau, g x, g y, fun he => hxy (g.injective he),
        g.map_adj_iff.mpr hax, g.map_adj_iff.mpr hux,
        g.map_adj_iff.mpr hay, g.map_adj_iff.mpr huy⟩
  exact ⟨fun hv => by simpa using h f.symm (f v) hv, h f v⟩

private theorem finTwo_other : ∀ a b c : Fin 2, a ≠ b → a ≠ c → b = c := by decide

private theorem degreeFour_shape : ShapeL degreeFourGraph degreeFourU where
  preserves := degreeFour_preserves
  vertex_trans := by
    intro u v h
    cases u with
    | inl u =>
      cases v with
      | inl v =>
        exact ⟨degreeFourIso (Equiv.swap u.1 v.1) (Equiv.swap u.2 v.2) (Equiv.refl _),
          by change Sum.inl (_, _) = Sum.inl v; simp⟩
      | inr v => simp at h
    | inr u =>
      cases v with
      | inl v => simp at h
      | inr v =>
        exact ⟨degreeFourIso (Equiv.refl _) (Equiv.refl _) (Equiv.swap u v),
          by change Sum.inr _ = Sum.inr v; simp⟩
  no_adj_outside := by
    intro u v hu hv
    cases u with
    | inl u => exact (hu (inl_mem_U u)).elim
    | inr u =>
      cases v with
      | inl v => exact (hv (inl_mem_U v)).elim
      | inr v => exact id
  internal_nonempty := ⟨.inl (⟨0⟩, 0), inl_mem_U _, .inl (⟨0⟩, 1), inl_mem_U _, by decide⟩
  cross_nonempty := ⟨.inl (⟨0⟩, 0), inl_mem_U _, .inr 0, inr_not_mem_U _, trivial⟩
  internal_trans := by
    intro u v x y hu hv hx hy huv hxy
    cases u with
    | inr u => exact (inr_not_mem_U u hu).elim
    | inl u =>
      cases v with
      | inr v => exact (inr_not_mem_U v hv).elim
      | inl v =>
        cases x with
        | inr x => exact (inr_not_mem_U x hx).elim
        | inl x =>
          cases y with
          | inr y => exact (inr_not_mem_U y hy).elim
          | inl y =>
            change u.1 = v.1 ∧ u.2 ≠ v.2 at huv
            change x.1 = y.1 ∧ x.2 ≠ y.2 at hxy
            let p := Equiv.swap u.1 x.1
            let q := Equiv.swap u.2 x.2
            refine ⟨degreeFourIso p q (Equiv.refl _), Or.inl ⟨?_, ?_⟩⟩
            · change Sum.inl (p u.1, q u.2) = Sum.inl x
              simp [p, q]
            · change Sum.inl (p v.1, q v.2) = Sum.inl y
              have hq : q u.2 = x.2 := Equiv.swap_apply_left _ _
              have hne : x.2 ≠ q v.2 := hq ▸ fun h => huv.2 (q.injective h)
              have heq := finTwo_other x.2 (q v.2) y.2 hne hxy.2
              rw [← huv.1, heq]
              exact congrArg Sum.inl (Prod.ext ((Equiv.swap_apply_left _ _).trans hxy.1) rfl)
  cross_trans := by
    intro u w x z hu hw hx hz _ _
    cases u with
    | inr u => exact (inr_not_mem_U u hu).elim
    | inl u =>
      cases w with
      | inl w => exact (hw (inl_mem_U w)).elim
      | inr w =>
        cases x with
        | inr x => exact (inr_not_mem_U x hx).elim
        | inl x =>
          cases z with
          | inl z => exact (hz (inl_mem_U z)).elim
          | inr z =>
            refine ⟨degreeFourIso (Equiv.swap u.1 x.1) (Equiv.swap u.2 x.2)
              (Equiv.swap w z), ?_, ?_⟩
            · change Sum.inl (_, _) = Sum.inl x
              simp
            · change Sum.inr _ = Sum.inr z
              simp

private theorem degreeFour_connected : degreeFourGraph.Connected := by
  refine (connected_iff_exists_forall_reachable (G := degreeFourGraph)).mpr ⟨.inr 0, ?_⟩
  intro v
  cases v with
  | inl u => exact (show degreeFourGraph.Adj (.inr 0) (.inl u) from trivial).reachable
  | inr w =>
    exact (show degreeFourGraph.Adj (.inr 0) (.inl (⟨0⟩, 0)) from trivial).reachable.trans
      (show degreeFourGraph.Adj (.inl (⟨0⟩, 0)) (.inr w) from trivial).reachable

private theorem degreeFour_regular : ∀ v, degreeFourGraph.degree v = 4 := by decide

/-- The matching joined to three independent vertices has connectivity three. -/
private theorem degree_four_sharp :
    ShapeL degreeFourGraph.{u} degreeFourU ∧ degreeFourGraph.{u}.Connected ∧
      (∀ v, degreeFourGraph.{u}.degree v = 4) ∧ vertexConnectivity degreeFourGraph.{u} = 3 := by
  refine ⟨degreeFour_shape, degreeFour_connected, degreeFour_regular, le_antisymm ?_ ?_⟩
  · let A : Finset (WitnessVertex.{u}) := {.inl (⟨0⟩, 0), .inl (⟨0⟩, 1)}
    let W : Finset (WitnessVertex.{u}) := univ \ degreeFourU
    have hA : A.Nonempty := ⟨.inl (⟨0⟩, 0), by decide⟩
    have hfar : (opposite degreeFourGraph A).Nonempty := ⟨.inl (⟨1⟩, 0), by decide⟩
    have hb : boundary degreeFourGraph A = W := by decide
    have hcard : W.card = 3 := by decide
    have hle : vertexConnectivity degreeFourGraph ≤ W.card :=
      connectivity_le_cut degreeFourGraph (hb ▸ boundary_separates hA hfar)
    simpa only [hcard] using hle
  · exact minFac_add_one_le_vertexConnectivity (d := 4)
      (by decide) (by decide) degreeFour_connected degreeFour_regular degreeFour_shape

/-- A finite, connected, 4-regular graph of shape (L) with vertex connectivity three. -/
theorem exists_degree_four_shapeL :
    ∃ (G : SimpleGraph ((ULift.{u} (Fin 2) × Fin 2) ⊕ Fin 3))
      (U : Finset ((ULift.{u} (Fin 2) × Fin 2) ⊕ Fin 3))
      (adj : DecidableRel G.Adj),
      letI := adj
      ShapeL G U ∧ G.Connected ∧ (∀ v, G.degree v = 4) ∧ vertexConnectivity G = 3 :=
  ⟨degreeFourGraph, degreeFourU, degreeFourDecidableAdj, degree_four_sharp⟩

end D5.S3.Combinatorics.Graph.VertexConnectivity
