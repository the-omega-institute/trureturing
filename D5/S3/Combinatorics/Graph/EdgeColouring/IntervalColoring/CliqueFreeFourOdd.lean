/- GID: D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/CliqueFreeFourOdd
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/CliqueFreeFourOdd
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Extremal.Turan, mathlib/module/Mathlib.Data.Nat.Find]
   utility: none
   digest: The greatest K₅-free interval edge-coloring span at odd order n ≥ 3 is (3n - 5)/2. -/

/-
 admission_basis: open-problem-resolution
 Direct frozen dependencies:
 - D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Coloring
 - D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/EventCuts
 - D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Potential
   statement_id: sha256:509e3f5f23912b4d9c8daaa8358e34d4e77fd3472e648ce0070ded63ec38f3f8
 - D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/WitnessCertificate
   statement_id: sha256:17ef158ba4c8c6ef692b31a78c3c763257d585498820f0e893c7735f4e0c2487
 - D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Witness21
   statement_id: sha256:3d85fc3cd097ccded80b1b40a1cc4e21c2344346b3b83da4021161bf15318d0f
 proof_shape and live content
 The internal edge injection lets Turán's theorem bound the actual cut weights.
 The potential estimate uses a least-minimizer argument and the integral endpoint bound.
 The lower witness iterates four-clique attachment from a two-edge path.
 isGreatest_cliqueFree_of_odd settles the odd-order r = 4 case of Lin, arXiv:2612.05310v1, §11.
-/

import D5.S3.Combinatorics.Graph.EdgeColouring.IntervalColoring.EventCuts
import D5.S3.Combinatorics.Graph.EdgeColouring.IntervalColoring.Potential
import D5.S3.Combinatorics.Graph.EdgeColouring.IntervalOrder21.Witness21
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Data.Nat.Find

/-! The greatest span of a K₅-free interval edge coloring at odd order. -/

set_option autoImplicit false

namespace IntervalColoring
open Finset
open scoped BigOperators

variable {n span : ℕ}

/-- The simple graph of the stored ordered endpoint pairs. -/
def Coloring.toSimpleGraph (G : Coloring n span) : SimpleGraph (Vertex n) :=
  SimpleGraph.fromRel fun u v => (u, v) ∈ G.edges

/-- Internal ordered pairs inject into the induced graph's unordered edges. -/
private theorem twice_inside_card_le (G : Coloring n span) (hG : G.toSimpleGraph.CliqueFree 5)
    (S : Finset (Vertex n)) (b : ℕ) (hS : S.card = 2 * b) :
    2 * (inside S G.edges).card ≤ 3 * b ^ 2 := by
  classical
  let H : SimpleGraph (S : Set (Vertex n)) := G.toSimpleGraph.induce (S : Set (Vertex n))
  have mem_inside (e : inside S G.edges) :
      e.val ∈ G.edges ∧ e.val.1 ∈ S ∧ e.val.2 ∈ S := by
    have he : e.val ∈ inside S G.edges := e.property
    simpa only [inside, mem_filter] using he
  let left (e : inside S G.edges) : (S : Set (Vertex n)) :=
    ⟨e.val.1, (mem_inside e).2.1⟩
  let right (e : inside S G.edges) : (S : Set (Vertex n)) :=
    ⟨e.val.2, (mem_inside e).2.2⟩
  have ordered (e : inside S G.edges) : e.val.1 < e.val.2 :=
    G.ordered _ (mem_inside e).1
  let edge (e : inside S G.edges) : H.edgeFinset := by
    refine ⟨s(left e, right e), SimpleGraph.mem_edgeFinset.mpr ?_⟩
    apply (SimpleGraph.mem_edgeSet (G := H)).mpr
    change e.val.1 ≠ e.val.2 ∧ (e.val ∈ G.edges ∨ (e.val.2, e.val.1) ∈ G.edges)
    exact ⟨(ordered e).ne, Or.inl (mem_inside e).1⟩
  have hinj : Function.Injective edge := by
    intro e f h
    have he : s(left e, right e) = s(left f, right f) := congrArg Subtype.val h
    rcases Sym2.eq_iff.mp he with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · apply Subtype.ext
      exact Prod.ext (congrArg Subtype.val hl) (congrArg Subtype.val hr)
    · have hl' : e.val.1 = f.val.2 := congrArg Subtype.val hl
      have hr' : e.val.2 = f.val.1 := congrArg Subtype.val hr
      have hlt := ordered e
      rw [hl', hr'] at hlt
      exact (lt_asymm hlt (ordered f)).elim
  have hinternal : (inside S G.edges).card ≤ H.edgeFinset.card :=
    Finset.card_le_card_of_injective (f := edge) hinj
  have hH : H.CliqueFree 5 :=
    SimpleGraph.CliqueFree.comap
      (SimpleGraph.Copy.induce G.toSimpleGraph (S : Set (Vertex n))).isContained hG
  have hcard : Fintype.card (S : Set (Vertex n)) = 2 * b :=
    (Fintype.card_coe S).trans hS
  have hturan := SimpleGraph.CliqueFree.card_edgeFinset_le (r := 4) hH
  rw [hcard] at hturan
  have hbound : (inside S G.edges).card ≤ SimpleGraph.turanNumber (2 * b) 4 :=
    hinternal.trans hturan
  have hcoarse : 8 * SimpleGraph.turanNumber (2 * b) 4 ≤ 12 * b ^ 2 := calc
    _ ≤ 3 * (2 * b) ^ 2 := SimpleGraph.mul_turanNumber_le (n := 2 * b) (r := 4)
    _ = _ := by ring
  omega

/-- The order-four cut capacities bound the span indexed by `coord`.
At odd order the quotient is `(3 * n - 5) / 2`. -/
private theorem span_le_of_four_cut_weights {n span : ℕ} {coord : Fin span → ℕ} {b : ℕ → ℕ}
    (hn : 3 ≤ n) (hcoord : ∀ t, 1 ≤ coord t ∧ coord t < n)
    (hwidth : ∀ x, 0 < x → x < n → b x ≤ x ∧ x + b x ≤ n)
    (hzero : ∀ x, 0 < x → x < n → b x = 0 → ∀ t, coord t ≠ x)
    (hweight : ∀ x, 0 < x → x < n → 0 < b x →
      2 * (∑ t, weight x (b x) (coord t)) ≤ 3 * (b x : ℤ) ^ 2) :
    span ≤ (3 * n - 4) / 2 := by
  obtain ⟨hC0, hC1, hend⟩ := potential_endpoints (by omega : 2 ≤ n) hcoord
  let gap (x : ℕ) : ℤ := normalized n 4 coord x - (n : ℤ) * (x : ℤ) * ((n : ℤ) - x)
  have gap_zero : gap 0 = 0 := by simp [gap, normalized, hC0]
  have gap_end : gap n = 0 := by simp [gap, normalized]
  have gap_diff (x s : ℕ) (hs : s ≤ x) :
      2 * gap x - gap (x - s) - gap (x + s) =
        (n : ℤ) * (6 * (s : ℤ) ^ 2 - 4 * (∑ t, weight x s (coord t))) := by
    calc
      _ = 4 * (n : ℤ) *
            (potential coord (x - s) + potential coord (x + s) - 2 * potential coord x) -
          2 * (n : ℤ) * (s : ℤ) ^ 2 := by
        simp only [gap, normalized, Nat.cast_sub hs, Nat.cast_add]
        ring
      _ = _ := by
        rw [potential_diff coord x s hs]
        ring
  have cut_step (x : ℕ) (hx : 0 < x) (hxn : x < n) :
      ∃ s : ℕ, 0 < s ∧ s ≤ x ∧ x + s ≤ n ∧
        2 * (∑ t, weight x s (coord t)) ≤ 3 * (s : ℤ) ^ 2 := by
    by_cases hb : b x = 0
    · refine ⟨1, by decide, by omega, by omega, ?_⟩
      have hsum : (∑ t, weight x 1 (coord t)) = 0 := by
        apply Finset.sum_eq_zero
        intro t _
        have ht := hzero x hx hxn hb t
        unfold weight
        omega
      rw [hsum]
      decide
    · have hpos : 0 < b x := by omega
      obtain ⟨hl, hr⟩ := hwidth x hx hxn
      exact ⟨b x, hpos, hl, hr, hweight x hx hxn hpos⟩
  have gap_nonneg (x : ℕ) (hx : x ≤ n) : 0 ≤ gap x := by
    obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (Finset.range (n + 1)) gap (by simp)
    have hi_le : i ≤ n := by have := Finset.mem_range.mp hi; omega
    have min_le (j : ℕ) (hj : j ≤ n) : gap i ≤ gap j :=
      hmin j (Finset.mem_range.mpr (by omega))
    suffices hi_nonneg : 0 ≤ gap i from hi_nonneg.trans (min_le x hx)
    by_contra! hi_neg
    have hex : ∃ j : ℕ, j ≤ n ∧ gap j = gap i := ⟨i, hi_le, rfl⟩
    let j := Nat.find hex
    obtain ⟨hj_le, hj_eq⟩ : j ≤ n ∧ gap j = gap i := Nat.find_spec hex
    have hj_neg : gap j < 0 := by rwa [hj_eq]
    have hj_pos : 0 < j := by
      by_contra! h
      have hj0 : j = 0 := by omega
      rw [hj0, gap_zero] at hj_neg
      exact (lt_irrefl _) hj_neg
    have hj_interior : j < n := by
      by_contra! h
      have hjn : j = n := by omega
      rw [hjn, gap_end] at hj_neg
      exact (lt_irrefl _) hj_neg
    obtain ⟨s, hs, hl, hr, hw⟩ := cut_step j hj_pos hj_interior
    have hcoeff : 0 ≤ 6 * (s : ℤ) ^ 2 - 4 * (∑ t, weight j s (coord t)) := by omega
    have hdiff : 0 ≤ 2 * gap j - gap (j - s) - gap (j + s) := by
      rw [gap_diff j s hl]
      exact mul_nonneg (Int.natCast_nonneg n) hcoeff
    have hleft := min_le (j - s) (by omega)
    have hright := min_le (j + s) hr
    have hleft_eq : gap (j - s) = gap i := by omega
    have hleast : j ≤ j - s := Nat.find_min' hex (m := j - s) ⟨by omega, hleft_eq⟩
    omega
  have gap_at_endpoint (x : ℕ) (hx : 0 < x) (hxn : x < n)
      (hendpoint : x = 1 ∨ x + 1 = n) : (n : ℤ) ≤ gap x := by
    obtain ⟨s, hs, hl, hr, hw⟩ := cut_step x hx hxn
    have hs_one : s = 1 := by rcases hendpoint with h | h <;> omega
    subst s
    have hsum : (∑ t, weight x 1 (coord t)) ≤ 1 := by
      simp only [Nat.cast_one, one_pow, mul_one] at hw
      omega
    have hcoeff : (2 : ℤ) ≤ 6 * ((1 : ℕ) : ℤ) ^ 2 - 4 * (∑ t, weight x 1 (coord t)) := by
      simp only [Nat.cast_one, one_pow, mul_one]
      omega
    have hdiff := Int.mul_le_mul_of_nonneg_left hcoeff (Int.natCast_nonneg n)
    rw [← gap_diff x 1 hl] at hdiff
    have hleft := gap_nonneg (x - 1) (by omega)
    have hright := gap_nonneg (x + 1) hr
    omega
  have hleft := gap_at_endpoint 1 (by decide) (by omega) (Or.inl rfl)
  have hright := gap_at_endpoint (n - 1) (by omega) (by omega) (Or.inr (by omega))
  have hn_cast : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := Nat.cast_sub (by omega)
  have hgap_sum : gap 1 + gap (n - 1) =
      (n : ℤ) * (4 * (2 * (n : ℤ) - 2 - (span : ℤ)) - 2 * ((n : ℤ) - 1)) := by
    calc
      _ = 4 * (n : ℤ) * (potential coord n - potential coord (n - 1)) -
          2 * (n : ℤ) * ((n : ℤ) - 1) := by
        simp only [gap, normalized, hC1, hn_cast, Nat.cast_one]
        ring
      _ = _ := by
        rw [hend]
        ring
  have hmul : (n : ℤ) * 2 ≤
      (n : ℤ) * (4 * (2 * (n : ℤ) - 2 - (span : ℤ)) - 2 * ((n : ℤ) - 1)) := by
    rw [mul_two, ← hgap_sum]
    exact add_le_add hleft hright
  have hn_pos : (0 : ℤ) < (n : ℤ) := by omega
  have hspan := le_of_mul_le_mul_left hmul hn_pos
  omega

/-- The two old attachment vertices followed by the two new vertices. -/
private def attachmentVertex {n : ℕ} (u v : Vertex n) (i : Fin 4) : Vertex (n + 2) :=
  ⟨if i.val = 0 then u.val else if i.val = 1 then v.val else n + (i.val - 2), by
    have hu := u.isLt
    have hv := v.isLt
    have hi := i.isLt
    split_ifs <;> omega⟩

private def attachment {n : ℕ} (u v : Vertex n) : Finset (Vertex (n + 2)) :=
  Finset.univ.image (attachmentVertex u v)

private theorem attachment_card_le {n : ℕ} (u v : Vertex n) : (attachment u v).card ≤ 4 := by
  calc
    (attachment u v).card ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_image_le
    _ = 4 := by simp

private def attachmentPair (i : Fin 5) : Pair 4 :=
  ((![((2, 3), 1), ((0, 2), 2), ((1, 3), 2), ((0, 3), 3), ((1, 2), 3)] :
    Fin 5 → Pair 4 × ℕ) i).1

/-- Every added edge belongs to the attachment and has a fresh endpoint. -/
private theorem prependK4_edge_cases {n span : ℕ} (G : Coloring n span) (u v : Vertex n)
    (he : (u, v) ∈ G.edges) (hc : G.color (u, v) = 1)
    (e : Pair (n + 2)) (hm : e ∈ (G.prependK4 u v he hc).edges) :
    (G.toSimpleGraph.map (Fin.castAddEmb 2)).Adj e.1 e.2 ∨
      (e.1 ∈ attachment u v ∧ e.2 ∈ attachment u v ∧ n ≤ e.2.val) := by
  unfold Coloring.prependK4 at hm
  change e ∈ G.edges.map ((Fin.castAddEmb 2).prodMap (Fin.castAddEmb 2)) ∪
    (Finset.univ : Finset (Fin 5)).map _ at hm
  rcases Finset.mem_union.mp hm with hold | hnew
  · obtain ⟨p, hp, hpair⟩ := Finset.mem_map.mp hold
    apply Or.inl
    apply (SimpleGraph.map_adj (Fin.castAddEmb 2) G.toSimpleGraph e.1 e.2).mpr
    have hadj : G.toSimpleGraph.Adj p.1 p.2 := by
      change p.1 ≠ p.2 ∧ (p ∈ G.edges ∨ (p.2, p.1) ∈ G.edges)
      exact ⟨(G.ordered p hp).ne, Or.inl hp⟩
    exact ⟨p.1, p.2, hadj, congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩
  · obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hnew
    let p := attachmentPair i
    have hpair : (attachmentVertex u v p.1, attachmentVertex u v p.2) = e := hi
    have hfreshRole : ∀ j : Fin 5, 2 ≤ (attachmentPair j).2.val := by decide
    have hrole : 2 ≤ p.2.val := hfreshRole i
    have hfresh : n ≤ (attachmentVertex u v p.2).val := by
      change n ≤ (if p.2.val = 0 then u.val else if p.2.val = 1 then v.val
        else n + (p.2.val - 2))
      split_ifs <;> omega
    have hleft : attachmentVertex u v p.1 = e.1 := congrArg Prod.fst hpair
    have hright : attachmentVertex u v p.2 = e.2 := congrArg Prod.snd hpair
    exact Or.inr ⟨Finset.mem_image.mpr ⟨p.1, Finset.mem_univ _, hleft⟩,
      Finset.mem_image.mpr ⟨p.2, Finset.mem_univ _, hright⟩, hright ▸ hfresh⟩

/-- Attaching a four-clique along a color-one edge preserves freedom from cliques of size
`k` for `5 ≤ k`. -/
private theorem prependK4_preserves_cliqueFree {n span k : ℕ}
    (G : Coloring n span) (u v : Vertex n)
    (he : (u, v) ∈ G.edges) (hc : G.color (u, v) = 1)
    (hk : 5 ≤ k) (hG : G.toSimpleGraph.CliqueFree k) :
    (G.prependK4 u v he hc).toSimpleGraph.CliqueFree k := by
  let old : Vertex n ↪ Vertex (n + 2) := Fin.castAddEmb 2
  have adjCases {x y : Vertex (n + 2)}
      (h : (G.prependK4 u v he hc).toSimpleGraph.Adj x y) :
      (G.toSimpleGraph.map old).Adj x y ∨
        (x ∈ attachment u v ∧ y ∈ attachment u v ∧ (n ≤ x.val ∨ n ≤ y.val)) := by
    change x ≠ y ∧ ((x, y) ∈ (G.prependK4 u v he hc).edges ∨
      (y, x) ∈ (G.prependK4 u v he hc).edges) at h
    rcases h.2 with hxy | hyx
    · rcases prependK4_edge_cases G u v he hc (x, y) hxy with hold | ⟨hx, hy, hfresh⟩
      · exact Or.inl hold
      · exact Or.inr ⟨hx, hy, Or.inr hfresh⟩
    · rcases prependK4_edge_cases G u v he hc (y, x) hyx with hold | ⟨hy, hx, hfresh⟩
      · exact Or.inl hold.symm
      · exact Or.inr ⟨hx, hy, Or.inl hfresh⟩
  intro s hs
  have hcard := hs.card_eq
  by_cases hfresh : ∃ z ∈ s, n ≤ z.val
  · obtain ⟨z, hz, hzn⟩ := hfresh
    have inAttachment {x : Vertex (n + 2)} (hx : x ∈ s) (hzx : z ≠ x) :
        z ∈ attachment u v ∧ x ∈ attachment u v := by
      rcases adjCases (hs.isClique hz hx hzx) with hold | ⟨hz', hx', _⟩
      · obtain ⟨a, _, _, ha, _⟩ := (SimpleGraph.map_adj old G.toSimpleGraph z x).mp hold
        have halt : (old a).val < n := a.isLt
        rw [ha] at halt
        exact (Nat.not_lt_of_ge hzn halt).elim
      · exact ⟨hz', hx'⟩
    obtain ⟨x, hx, hxz⟩ := Finset.exists_mem_ne (by omega : 1 < s.card) z
    have hz' := (inAttachment hx hxz.symm).1
    have hsub : s ⊆ attachment u v := by
      intro y hy
      by_cases hzy : z = y
      · exact hzy ▸ hz'
      · exact (inAttachment hy hzy).2
    have hle := (Finset.card_le_card hsub).trans (attachment_card_le u v)
    omega
  · have hmap : (G.toSimpleGraph.map old).IsNClique k s := by
      refine ⟨?_, hcard⟩
      intro x hx y hy hxy
      rcases adjCases (hs.isClique hx hy hxy) with hold | ⟨_, _, hx' | hy'⟩
      · exact hold
      · exact (hfresh ⟨x, hx, hx'⟩).elim
      · exact (hfresh ⟨y, hy, hy'⟩).elim
    obtain ⟨t, ht, _⟩ := (SimpleGraph.isNClique_map_iff (by omega : 1 < k)).mp hmap
    exact hG t ht

/-- The attached graph is `K_k`-free exactly when `k ≥ 5` and the original graph is
`K_k`-free. -/
theorem prependK4_cliqueFree {n span k : ℕ} (G : Coloring n span) (u v : Vertex n)
    (he : (u, v) ∈ G.edges) (hc : G.color (u, v) = 1) :
    (G.prependK4 u v he hc).toSimpleGraph.CliqueFree k ↔
      5 ≤ k ∧ G.toSimpleGraph.CliqueFree k := by
  refine ⟨?_, fun ⟨hk, hG⟩ => prependK4_preserves_cliqueFree G u v he hc hk hG⟩
  intro hfree
  let old : Vertex n ↪ Vertex (n + 2) := Fin.castAddEmb 2
  have oldMem (e : Pair n) (hm : e ∈ G.edges) :
      (old.prodMap old) e ∈ (G.prependK4 u v he hc).edges := by
    unfold Coloring.prependK4
    exact Finset.mem_union_left _ (Finset.mem_map_of_mem _ hm)
  have oldAdj {x y : Vertex n} (hxy : G.toSimpleGraph.Adj x y) :
      (G.prependK4 u v he hc).toSimpleGraph.Adj (old x) (old y) := by
    change x ≠ y ∧ ((x, y) ∈ G.edges ∨ (y, x) ∈ G.edges) at hxy
    exact ⟨old.injective.ne hxy.1, hxy.2.imp (oldMem _) (oldMem _)⟩
  have oldCopy : SimpleGraph.Copy G.toSimpleGraph (G.prependK4 u v he hc).toSimpleGraph :=
    ⟨⟨old, oldAdj⟩, old.injective⟩
  refine ⟨?_, hfree.comap oldCopy.isContained⟩
  have slotMono : StrictMono (attachmentVertex u v) := by
    intro i j hij
    change i.val < j.val at hij
    have huv := G.ordered (u, v) he
    have hv := v.isLt
    change (if i.val = 0 then u.val else if i.val = 1 then v.val else n + (i.val - 2)) <
      (if j.val = 0 then u.val else if j.val = 1 then v.val else n + (j.val - 2))
    split_ifs <;> omega
  have rowMem (r : Fin 5) :
      (attachmentVertex u v (attachmentPair r).1, attachmentVertex u v (attachmentPair r).2) ∈
        (G.prependK4 u v he hc).edges := by
    unfold Coloring.prependK4
    apply Finset.mem_union_right
    exact Finset.mem_map.mpr ⟨r, Finset.mem_univ _, rfl⟩
  have slotAdj {i j : Fin 4} (hij : i < j) :
      (G.prependK4 u v he hc).toSimpleGraph.Adj
        (attachmentVertex u v i) (attachmentVertex u v j) := by
    refine ⟨(slotMono hij).ne, Or.inl ?_⟩
    have pairCases : ∀ i j : Fin 4, i < j →
        (i, j) = (0, 1) ∨ ∃ r, attachmentPair r = (i, j) := by decide
    rcases pairCases i j hij with hOld | ⟨r, hr⟩
    · have hi : i = 0 := congrArg Prod.fst hOld
      have hj : j = 1 := congrArg Prod.snd hOld
      subst i j
      exact oldMem (u, v) he
    · simpa only [hr] using rowMem r
  have hfour : (G.prependK4 u v he hc).toSimpleGraph.IsNClique 4 (attachment u v) := by
    constructor
    · intro x hx y hy hxy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
      rcases lt_or_gt_of_ne (fun h => hxy (congrArg (attachmentVertex u v) h)) with h | h
      · exact slotAdj h
      · exact (slotAdj h).symm
    · simp [attachment, Finset.card_image_of_injective _ slotMono.injective]
  by_contra! hk
  exact hfour.not_cliqueFree (hfree.mono (by omega))

private def baseEdges : List WitnessEdge := [⟨0, 1, 1⟩, ⟨1, 2, 2⟩]

private def baseColoring : Coloring 3 2 :=
  ((certificate_sound (n := 3) (span := 2) (count := 2) baseEdges [1, 1, 2]
    (by decide)).toColoring).val

/-- The two-edge path and successive four-clique attachments attain the odd-order span. -/
private theorem exists_cliqueFree_odd (g : ℕ) (hg : 1 ≤ g) :
    ∃ G : Coloring (2 * g + 1) (3 * g - 1), G.toSimpleGraph.CliqueFree 5 := by
  induction g, hg using Nat.le_induction with
  | base =>
    exact ⟨baseColoring, SimpleGraph.cliqueFree_of_card_lt (by simp)⟩
  | succ g hg ih =>
    rw [show 2 * (g + 1) + 1 = (2 * g + 1) + 2 by omega,
      show 3 * (g + 1) - 1 = (3 * g - 1) + 3 by omega]
    obtain ⟨G, hG⟩ := ih
    obtain ⟨⟨u, v⟩, he, hc⟩ := G.covers 1 (by decide) (by omega)
    exact ⟨G.prependK4 u v he hc, (prependK4_cliqueFree G u v he hc).2 ⟨le_rfl, hG⟩⟩

/-- For odd order at least three, the greatest span of a K₅-free interval
edge coloring is (3n - 5) / 2. -/
theorem isGreatest_cliqueFree_of_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    IsGreatest {w | ∃ G : Coloring n w, G.toSimpleGraph.CliqueFree 5}
      ((3 * n - 5) / 2) := by
  obtain ⟨g, rfl⟩ := hodd
  rw [show (3 * (2 * g + 1) - 5) / 2 = 3 * g - 1 by omega]
  refine ⟨exists_cliqueFree_odd g (by omega), ?_⟩
  rintro w ⟨G, hG⟩
  obtain ⟨coord, width, hcoord, hcut⟩ := G.exists_actual_even_cut_profile
  have hspan := span_le_of_four_cut_weights (coord := coord) (b := width) hn hcoord
    (fun x _ hx => ⟨(hcut x hx.le).1, (hcut x hx.le).2.1⟩)
    (fun x _ hx => (hcut x hx.le).2.2.1)
    (by
      intro x _ hx _
      obtain ⟨S, hS, hsum⟩ := (hcut x hx.le).2.2.2
      have hbound : 2 * ((inside S G.edges).card : ℤ) ≤ 3 * (width x : ℤ) ^ 2 := by
        exact_mod_cast twice_inside_card_le G hG S (width x) hS
      exact (mul_le_mul_of_nonneg_left hsum (show (0 : ℤ) ≤ 2 by decide)).trans hbound)
  show w ≤ 3 * g - 1
  omega

end IntervalColoring
