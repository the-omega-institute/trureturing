/- GID: D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/CliqueFreeSixAllOrders
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/CliqueFreeSixAllOrders
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Extremal.Turan, mathlib/module/Mathlib.Tactic.Linarith, mathlib/module/Mathlib.Tactic.NormNum]
   utility: none
   digest: The greatest K₇-free interval edge-coloring span at order n ≥ 2 is 1 at n = 2, 4 at n = 4, and ⌊(5n - 9)/3⌋ otherwise. -/

/-
 admission_basis: open-problem-resolution
 Direct frozen dependencies:
 - D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/CliqueFreeFourOdd
   statement_id: sha256:1b471456392d1a5988d9fb83d7c05fbc1b1ae314beb006478b883fcd128d3e13
 - D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/CliqueFreeSixOrderThree
   statement_id: sha256:ba86872834ec7701957e9b680893bb2e913ab5c84c37238b6a7c51060b9e674d
 - D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Coloring
   statement_id: sha256:58487ee5203a70926b2827aa43813876104d96feb8a5d42f148fd474498c3b8e
 - D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/EventCuts
   statement_id: sha256:f12adf72e47085ace9db0548d0bab2a240ba45ab8bbd8c6782959a98fc00ecef
 - D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Potential
   statement_id: sha256:509e3f5f23912b4d9c8daaa8358e34d4e77fd3472e648ce0070ded63ec38f3f8
 - D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/WitnessCertificate
   statement_id: sha256:17ef158ba4c8c6ef692b31a78c3c763257d585498820f0e893c7735f4e0c2487
 proof_shape and live content
 Rounded Turán cut bounds and a reflected discrete comparison yield the upper bound.
 The order-three witness extends by a pendant edge or a four-clique attachment.
 A single edge and its four-clique attachment attain the exceptional spans.
 The result supplies the remaining r = 6 orders in Lin, arXiv:2612.05310v1, §11.
-/

import D5.S3.Combinatorics.Graph.EdgeColouring.IntervalColoring.CliqueFreeFourOdd
import D5.S3.Combinatorics.Graph.EdgeColouring.IntervalColoring.CliqueFreeSixOrderThree
import D5.S3.Combinatorics.Graph.EdgeColouring.IntervalColoring.Coloring
import D5.S3.Combinatorics.Graph.EdgeColouring.IntervalColoring.EventCuts
import D5.S3.Combinatorics.Graph.EdgeColouring.IntervalColoring.Potential
import D5.S3.Combinatorics.Graph.EdgeColouring.IntervalColoring.WitnessCertificate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The greatest span of a K₇-free interval edge coloring at every order at least two.

Yu-Chia Lin, *The Takagi Function and the Maximum Span of Interval Edge-Colorings*,
[arXiv:2612.05310v1](https://arxiv.org/abs/2612.05310v1), Theorem 10.2 and §11. -/

set_option autoImplicit false

namespace IntervalColoring

open scoped BigOperators

private def upperComparator (n x : ℕ) : ℤ :=
  (n : ℤ) * (x : ℤ) * ((n : ℤ) - x) + 4 * (n : ℤ) * (nonzeroResidue x : ℤ) -
    4 * (x : ℤ) * (nonzeroResidue n : ℤ)

private theorem upperComparator_diff (n x b : ℕ) (hb : b ≤ x) :
    2 * upperComparator n x - upperComparator n (x - b) - upperComparator n (x + b) ≤
      (n : ℤ) * (2 * (b : ℤ) ^ 2 + 4 * (nonzeroResidue b : ℤ)) := by
  calc
    _ = (n : ℤ) * (2 * (b : ℤ) ^ 2 + 4 * (2 * (nonzeroResidue x : ℤ) -
          (nonzeroResidue (x - b) : ℤ) - (nonzeroResidue (x + b) : ℤ))) := by
      unfold upperComparator
      rw [Nat.cast_sub hb, Nat.cast_add]
      ring
    _ ≤ _ := by
      apply Int.mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg n)
      have hres := nonzeroResidue_diff x b hb
      omega

private theorem upper_span_le_of_cuts {n span : ℕ} {coord : Fin span → ℕ}
    (hn : 2 ≤ n) (hcoord : ∀ t, 1 ≤ coord t ∧ coord t < n)
    (hstep : ∀ x : ℕ, 0 < x → x < n →
      ∃ b : ℕ, 0 < b ∧ b ≤ x ∧ x + b ≤ n ∧
        3 * (∑ t, weight x b (coord t)) + 2 * (nonzeroResidue b : ℤ) ≤ 5 * (b : ℤ) ^ 2) :
    3 * (n : ℤ) * (span : ℤ) ≤ (n : ℤ) * (5 * (n : ℤ) - 9) + 4 * (nonzeroResidue n : ℤ) := by
  classical
  obtain ⟨hC0, hC1, hend⟩ := potential_endpoints hn hcoord
  let U := normalized n 6 coord
  have hU0 : U 0 = 0 := by simp [U, normalized, hC0]
  have hUn : U n = 0 := by simp [U, normalized]
  have hV0 : upperComparator n 0 = 0 := by simp [upperComparator, nonzeroResidue]
  have hVn : upperComparator n n = 0 := by simp [upperComparator]
  have step (x : ℕ) (hx : 0 < x) (hxn : x < n) :
      ∃ b : ℕ, 0 < b ∧ b ≤ x ∧ x + b ≤ n ∧
        (n : ℤ) * (2 * (b : ℤ) ^ 2 + 4 * (nonzeroResidue b : ℤ)) ≤
          2 * U x - U (x - b) - U (x + b) := by
    obtain ⟨b, hb, hbl, hbr, hweight⟩ := hstep x hx hxn
    refine ⟨b, hb, hbl, hbr, ?_⟩
    have hcoeff : 2 * (b : ℤ) ^ 2 + 4 * (nonzeroResidue b : ℤ) ≤
        6 * (2 * (b : ℤ) ^ 2 - ∑ t, weight x b (coord t)) := by omega
    dsimp only [U]
    rw [normalized_diff n 6 coord x b hbl, mul_comm (6 : ℤ) (n : ℤ), mul_assoc]
    exact Int.mul_le_mul_of_nonneg_left hcoeff (Int.natCast_nonneg n)
  have compare : ∀ x : ℕ, x ≤ n → upperComparator n x ≤ U x := by
    refine comparison_principle n U (upperComparator n) ?_ ?_ ?_
    · rw [hV0, hU0]
    · rw [hVn, hUn]
    · intro x hx hxn
      obtain ⟨b, hb, hbl, hbr, hdiff⟩ := step x hx hxn
      have hV := (upperComparator_diff n x b hbl).trans hdiff
      exact ⟨b, hb, hbl, hbr, by omega⟩
  -- Use the original cut at the reflected position. Its neighbors swap sides.
  have compareReflected : ∀ x : ℕ, x ≤ n → upperComparator n x ≤ U (n - x) := by
    refine comparison_principle n (fun x => U (n - x)) (upperComparator n) ?_ ?_ ?_
    · simpa only [Nat.sub_zero, hUn, hV0] using (le_refl (0 : ℤ))
    · simpa only [Nat.sub_self, hU0, hVn] using (le_refl (0 : ℤ))
    · intro x hx hxn
      obtain ⟨b, hb, hbl, hbr, hdiff⟩ :=
        step (n - x) (by omega) (by omega)
      have hleft : b ≤ x := by omega
      have hright : x + b ≤ n := by omega
      have hl : n - (x - b) = (n - x) + b := by omega
      have hr : n - (x + b) = (n - x) - b := by omega
      have hV := (upperComparator_diff n x b hleft).trans hdiff
      refine ⟨b, hb, hleft, hright, ?_⟩
      rw [hl, hr]
      omega
  have hres1 : nonzeroResidue 1 = 1 := by decide
  have hcast : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := Nat.cast_sub (by omega)
  have hends :
      2 * ((n : ℤ) * ((n : ℤ) + 3) - 4 * (nonzeroResidue n : ℤ)) ≤
        (n : ℤ) * (6 * (2 * (n : ℤ) - 2 - (span : ℤ))) := calc
    _ = upperComparator n 1 + upperComparator n 1 := by
      simp only [upperComparator, hres1, Nat.cast_one]
      ring
    _ ≤ U 1 + U (n - 1) :=
      add_le_add (compare 1 (by omega)) (compareReflected 1 (by omega))
    _ = _ := by
      simp only [U, normalized, hC1, hcast, Nat.cast_one]
      rw [← hend]
      ring
  ring_nf at hends ⊢
  linarith only [hends]

/-- The exact endpoint upper bound at every order of at least two. -/
private theorem Coloring.span_le_seven_raw {n span : ℕ} (hn : 2 ≤ n)
    (G : Coloring n span) (hG : G.toSimpleGraph.CliqueFree 7) :
    3 * (n : ℤ) * (span : ℤ) ≤ (n : ℤ) * (5 * (n : ℤ) - 9) + 4 * (nonzeroResidue n : ℤ) := by
  obtain ⟨coord, width, hcoord, hcut⟩ := G.exists_actual_even_cut_profile
  refine upper_span_le_of_cuts hn hcoord ?_
  intro x hx hxn
  obtain ⟨hbl, hbr, hzero, S, hS, hweight⟩ := hcut x hxn.le
  by_cases hb : width x = 0
  · refine ⟨1, by decide, by omega, by omega, ?_⟩
    have hsum : (∑ t, weight x 1 (coord t)) = 0 := by
      apply Finset.sum_eq_zero
      intro t _
      have ht := hzero hb t
      unfold weight
      omega
    rw [hsum]
    decide
  · refine ⟨width x, by omega, hbl, hbr, ?_⟩
    have hcap : 3 * ((inside S G.edges).card : ℤ) + 2 * (nonzeroResidue (width x) : ℤ) ≤
        5 * (width x : ℤ) ^ 2 := by
      exact_mod_cast round_cut_capacity _ _ (three_inside_card_le G hG S (width x) hS)
    omega

/-- The integral upper bounds, including the exceptional orders two and four. -/
private theorem Coloring.span_le_seven_all_orders {n span : ℕ} (hn : 2 ≤ n)
    (G : Coloring n span) (hG : G.toSimpleGraph.CliqueFree 7) :
    span ≤ if n = 2 then 1 else if n = 4 then 4 else (5 * n - 9) / 3 := by
  have hraw := Coloring.span_le_seven_raw hn G hG
  by_cases htwo : n = 2
  · subst n
    norm_num [nonzeroResidue] at hraw ⊢
    omega
  by_cases hfour : n = 4
  · subst n
    norm_num [nonzeroResidue] at hraw ⊢
    omega
  simp only [ite_eq_right htwo, ite_eq_right hfour]
  have hsmall : (nonzeroResidue n : ℤ) ≤ 1 := by
    unfold nonzeroResidue
    split_ifs <;> decide
  have hlarge : 5 ≤ n ∨ n = 3 := by omega
  have hfactored : (n : ℤ) * (3 * (span : ℤ) + 9 - 5 * (n : ℤ)) ≤
      4 * (nonzeroResidue n : ℤ) := by
    ring_nf at hraw ⊢
    linarith only [hraw]
  have hspan : 3 * span + 9 ≤ 5 * n := by
    rcases hlarge with hnlarge | rfl
    · by_contra! h
      have hgap : (1 : ℤ) ≤ 3 * (span : ℤ) + 9 - 5 * (n : ℤ) := by omega
      have hmul := Int.mul_le_mul_of_nonneg_left hgap (Int.natCast_nonneg n)
      rw [mul_one] at hmul
      omega
    · norm_num [nonzeroResidue] at hfactored
      omega
  omega

end IntervalColoring

namespace IntervalColoring

open Finset

/-- Append a leaf of color `w + 1` at an endpoint of a color-`w` edge. -/
private theorem exists_coloring_succ {n w : ℕ} (hw : 0 < w) (G : Coloring n w)
    (hG : G.toSimpleGraph.CliqueFree 7) :
    ∃ H : Coloring (n + 1) (w + 1), H.toSimpleGraph.CliqueFree 7 := by
  classical
  obtain ⟨topEdge, htop, htopColor⟩ := G.covers w (by omega) le_rfl
  let u := topEdge.1
  have hu : G.first u ≤ w ∧ w < G.stop u :=
    (G.spectrum u w).mp ⟨topEdge, htop, htopColor, by simp [u, ends]⟩
  have huStop : G.stop u = w + 1 := by
    by_contra h
    have hbounds : G.first u ≤ w + 1 ∧ w + 1 < G.stop u := by omega
    obtain ⟨e, he, hcolor, _⟩ := (G.spectrum u (w + 1)).mpr hbounds
    have hle := (G.palette e he).2
    omega

  let old : Vertex n ↪ Vertex (n + 1) := Fin.castSuccEmb
  let oldPair := old.prodMap old
  let leaf := Fin.last n
  let twig : Pair (n + 1) := (old u, leaf)
  have oldLt (x : Vertex n) : (old x).val < n := x.isLt
  have leafVal : leaf.val = n := rfl
  have oldNeLeaf (x : Vertex n) : old x ≠ leaf := by
    intro h
    exact (Nat.ne_of_lt (oldLt x)) ((congrArg Fin.val h).trans leafVal)
  let edges := insert twig (G.edges.map oldPair)
  let color (e : Pair (n + 1)) : ℕ :=
    if hy : e.2.val < n then
      if hx : e.1.val < n then G.color (⟨e.1.val, hx⟩, ⟨e.2.val, hy⟩) else 0
    else w + 1
  let first (z : Vertex (n + 1)) : ℕ :=
    if hz : z.val < n then G.first ⟨z.val, hz⟩ else w + 1
  let stop (z : Vertex (n + 1)) : ℕ :=
    if hz : z.val < n then
      if (⟨z.val, hz⟩ : Vertex n) = u then w + 2 else G.stop ⟨z.val, hz⟩
    else w + 2
  have colorOld (e : Pair n) : color (oldPair e) = G.color e := by
    change (if hy : (old e.2).val < n then
      if hx : (old e.1).val < n then
        G.color (⟨(old e.1).val, hx⟩, ⟨(old e.2).val, hy⟩)
      else 0
    else w + 1) = G.color e
    rw [dite_eq_left (oldLt e.2), dite_eq_left (oldLt e.1)]
    rfl
  have colorTwig : color twig = w + 1 := by
    simp [color, twig, leafVal]
  have endsOld (e : Pair n) : ends (oldPair e) = (ends e).map old := by
    change ({old e.1, old e.2} : Finset (Vertex (n + 1))) = (ends e).map old
    rw [ends, Finset.map_insert, Finset.map_singleton]
  have casesEdge {e : Pair (n + 1)} (he : e ∈ edges) :
      e = twig ∨ ∃ a ∈ G.edges, oldPair a = e := by
    rcases Finset.mem_insert.mp he with he | he
    · exact Or.inl he
    · exact Or.inr (Finset.mem_map.mp he)
  have memTwig : twig ∈ edges := Finset.mem_insert_self _ _
  have memOld (e : Pair n) (he : e ∈ G.edges) : oldPair e ∈ edges :=
    Finset.mem_insert_of_mem (Finset.mem_map_of_mem oldPair he)

  have incidence (z : Vertex (n + 1)) (t : ℕ) :
      (∃ e ∈ edges, color e = t ∧ z ∈ ends e) ↔
        (∃ a ∈ G.edges, G.color a = t ∧ z ∈ (ends a).map old) ∨
          (t = w + 1 ∧ (z = old u ∨ z = leaf)) := by
    constructor
    · rintro ⟨e, he, hc, hz⟩
      rcases casesEdge he with rfl | ⟨a, ha, rfl⟩
      · exact Or.inr ⟨hc.symm.trans colorTwig, by simpa [twig, ends] using hz⟩
      · exact Or.inl ⟨a, ha, (colorOld a).symm.trans hc, endsOld a ▸ hz⟩
    · rintro (⟨a, ha, hc, hz⟩ | ⟨ht, hz⟩)
      · exact ⟨oldPair a, memOld a ha, (colorOld a).trans hc, (endsOld a).symm ▸ hz⟩
      · exact ⟨twig, memTwig, colorTwig.trans ht.symm, by simpa [twig, ends] using hz⟩
  have spectrum (z : Vertex (n + 1)) (t : ℕ) :
      (∃ e ∈ edges, color e = t ∧ z ∈ ends e) ↔ first z ≤ t ∧ t < stop z := by
    rw [incidence]
    by_cases hz : z.val < n
    · let x : Vertex n := ⟨z.val, hz⟩
      have hx : old x = z := Fin.ext rfl
      rw [← hx]
      simp only [Finset.mem_map', oldNeLeaf, or_false, old.injective.eq_iff,
        G.spectrum, first, stop, dite_eq_left (oldLt x)]
      change ((G.first x ≤ t ∧ t < G.stop x) ∨ (t = w + 1 ∧ x = u)) ↔
        (G.first x ≤ t ∧ t < (if x = u then w + 2 else G.stop x))
      by_cases hxu : x = u
      · rw [hxu, ite_eq_left rfl, huStop]
        constructor
        · rintro (⟨hl, hr⟩ | ⟨ht, _⟩) <;> exact ⟨by omega, by omega⟩
        · rintro ⟨hl, hr⟩
          by_cases ht : t < w + 1
          · exact Or.inl ⟨hl, ht⟩
          · exact Or.inr ⟨by omega, rfl⟩
      · simp [hxu]
    · have hzLeaf : z = leaf := by
        apply Fin.ext
        have hlt := z.isLt
        rw [leafVal]
        omega
      subst z
      have hno (a : Pair n) : leaf ∉ (ends a).map old := by
        intro ha
        obtain ⟨x, _, hx⟩ := Finset.mem_map.mp ha
        exact oldNeLeaf x hx
      have hLeafBound : ¬ leaf.val < n := by simp [leafVal]
      simp only [hno, and_false, exists_false, false_or, eq_self, or_true, and_true, first, stop,
        dite_eq_right hLeafBound]
      omega

  let H : Coloring (n + 1) (w + 1) :=
    { edges := edges
      color := color
      first := first
      stop := stop
      spectrum := spectrum
      ordered := by
        intro e he
        rcases casesEdge he with rfl | ⟨a, ha, rfl⟩
        · change (old u).val < leaf.val
          rw [leafVal]
          exact oldLt u
        · exact G.ordered a ha
      palette := by
        intro e he
        rcases casesEdge he with rfl | ⟨a, ha, rfl⟩
        · rw [colorTwig]
          omega
        · rw [colorOld]
          exact ⟨(G.palette a ha).1, (G.palette a ha).2.trans (Nat.le_succ w)⟩
      proper := by
        intro e he f hf z hze hzf hc
        rcases casesEdge he with rfl | ⟨a, ha, rfl⟩ <;>
          rcases casesEdge hf with rfl | ⟨b, hb, rfl⟩
        · rfl
        · rw [colorTwig, colorOld] at hc
          have hle := (G.palette b hb).2
          omega
        · rw [colorOld, colorTwig] at hc
          have hle := (G.palette a ha).2
          omega
        · rw [endsOld] at hze hzf
          obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hze
          rw [colorOld, colorOld] at hc
          exact congrArg oldPair (G.proper a ha b hb x hx ((Finset.mem_map' old).mp hzf) hc)
      covers := by
        intro t ht htw
        by_cases h : t ≤ w
        · obtain ⟨e, he, hc⟩ := G.covers t ht h
          exact ⟨oldPair e, memOld e he, (colorOld e).trans hc⟩
        · exact ⟨twig, memTwig, colorTwig.trans (by omega)⟩ }

  refine ⟨H, ?_⟩
  have edgeAdj {x y : Vertex (n + 1)} (he : (x, y) ∈ edges) :
      (G.toSimpleGraph.map old).Adj x y ∨ (x = old u ∧ y = leaf) := by
    rcases casesEdge he with he | ⟨a, ha, he⟩
    · exact Or.inr ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
    · have hAdj : G.toSimpleGraph.Adj a.1 a.2 :=
        ⟨(G.ordered a ha).ne, Or.inl ha⟩
      exact Or.inl ((SimpleGraph.map_adj old G.toSimpleGraph x y).mpr
        ⟨a.1, a.2, hAdj, congrArg Prod.fst he, congrArg Prod.snd he⟩)
  have adjCases {x y : Vertex (n + 1)} (h : H.toSimpleGraph.Adj x y) :
      (G.toSimpleGraph.map old).Adj x y ∨
        (x = old u ∧ y = leaf) ∨ (x = leaf ∧ y = old u) := by
    change x ≠ y ∧ ((x, y) ∈ edges ∨ (y, x) ∈ edges) at h
    rcases h.2 with hxy | hyx
    · rcases edgeAdj hxy with hold | ht
      · exact Or.inl hold
      · exact Or.inr (Or.inl ht)
    · rcases edgeAdj hyx with hold | ⟨hy, hx⟩
      · exact Or.inl hold.symm
      · exact Or.inr (Or.inr ⟨hx, hy⟩)
  intro s hs
  have hcard := hs.card_eq
  by_cases hleaf : leaf ∈ s
  · have hsub : s ⊆ ({leaf, old u} : Finset (Vertex (n + 1))) := by
      intro x hx
      by_cases h : leaf = x
      · simp [← h]
      · rcases adjCases (hs.isClique hleaf hx h) with hold | ⟨he, _⟩ | ⟨_, he⟩
        · obtain ⟨a, _, _, ha, _⟩ :=
            (SimpleGraph.map_adj old G.toSimpleGraph leaf x).mp hold
          exact (oldNeLeaf a ha).elim
        · exact (oldNeLeaf u he.symm).elim
        · simp [he]
    have hle := Finset.card_le_card hsub
    have htwo : ({leaf, old u} : Finset (Vertex (n + 1))).card = 2 := by
      simp [(oldNeLeaf u).symm]
    omega
  · have hmap : (G.toSimpleGraph.map old).IsNClique 7 s := by
      refine ⟨?_, hcard⟩
      intro x hx y hy hxy
      rcases adjCases (hs.isClique hx hy hxy) with hold | ⟨_, he⟩ | ⟨he, _⟩
      · exact hold
      · exact (hleaf (he ▸ hy)).elim
      · exact (hleaf (he ▸ hx)).elim
    obtain ⟨t, ht, _⟩ := (SimpleGraph.isNClique_map_iff (by decide : 1 < 7)).mp hmap
    exact hG t ht

end IntervalColoring

namespace IntervalColoring
namespace AttachSix

open Finset

private def singleEdge : List WitnessEdge := [⟨0, 1, 1⟩]

/-- A single edge realizes span one at order two. -/
private def oneEdgeColoring : Coloring 2 1 :=
  ((certificate_sound (n := 2) (span := 1) (count := 1) singleEdge [1, 1]
    (by decide)).toColoring).val

private theorem exists_cliqueFree_seven_order_two :
    ∃ G : Coloring 2 1, G.toSimpleGraph.CliqueFree 7 :=
  ⟨oneEdgeColoring, SimpleGraph.cliqueFree_of_card_lt (by simp)⟩

/-- Attach a four-clique along a color-one edge of a positive-span witness. -/
private theorem exists_prependK4 {n span k : ℕ} (hk : 5 ≤ k) (hspan : 1 ≤ span)
    (h : ∃ G : Coloring n span, G.toSimpleGraph.CliqueFree k) :
    ∃ G : Coloring (n + 2) (span + 3), G.toSimpleGraph.CliqueFree k := by
  obtain ⟨G, hG⟩ := h
  obtain ⟨⟨u, v⟩, he, hc⟩ := G.covers 1 (by decide) hspan
  exact ⟨G.prependK4 u v he hc, IntervalColoring.prependK4_cliqueFree G u v he hc hk hG⟩

private theorem exists_cliqueFree_seven_order_four :
    ∃ G : Coloring 4 4, G.toSimpleGraph.CliqueFree 7 :=
  exists_prependK4 (by decide : 5 ≤ 7) (by decide : 1 ≤ 1)
    exists_cliqueFree_seven_order_two

/-- For g ≥ 1, order 3g + 2 admits a K₇-free witness of span 5g. -/
private theorem exists_cliqueFree_seven_of_three_mul_add_two {g : ℕ} (hg : 1 ≤ g) :
    ∃ G : Coloring (3 * g + 2) (5 * g), G.toSimpleGraph.CliqueFree 7 := by
  have hw : 1 ≤ 5 * g - 3 := by omega
  have h := exists_prependK4 (by decide : 5 ≤ 7) hw
    (isGreatest_cliqueFree_seven_of_three_mul hg).1
  rwa [show (5 * g - 3) + 3 = 5 * g by omega] at h

end AttachSix
end IntervalColoring

namespace IntervalColoring

theorem isGreatest_cliqueFree_seven_all_orders {n : ℕ} (hn : 2 ≤ n) :
    IsGreatest {w | ∃ G : Coloring n w, G.toSimpleGraph.CliqueFree 7}
      (if n = 2 then 1 else if n = 4 then 4 else (5 * n - 9) / 3) := by
  refine ⟨?_, ?_⟩
  · change ∃ G : Coloring n (if n = 2 then 1 else if n = 4 then 4 else (5 * n - 9) / 3),
      G.toSimpleGraph.CliqueFree 7
    by_cases htwo : n = 2
    · subst n
      exact AttachSix.exists_cliqueFree_seven_order_two
    by_cases hfour : n = 4
    · subst n
      exact AttachSix.exists_cliqueFree_seven_order_four
    rw [ite_eq_right htwo, ite_eq_right hfour]
    have hres : ∃ g : ℕ, n = 3 * g ∨ n = 3 * g + 1 ∨ n = 3 * g + 2 :=
      ⟨n / 3, by omega⟩
    obtain ⟨g, h | h | h⟩ := hres
    · subst n
      have hg : 1 ≤ g := by omega
      rw [show (5 * (3 * g) - 9) / 3 = 5 * g - 3 by omega]
      exact (isGreatest_cliqueFree_seven_of_three_mul hg).1
    · subst n
      have hg : 1 ≤ g := by omega
      obtain ⟨G, hG⟩ := (isGreatest_cliqueFree_seven_of_three_mul hg).1
      rw [show (5 * (3 * g + 1) - 9) / 3 = (5 * g - 3) + 1 by omega]
      exact exists_coloring_succ (by omega) G hG
    · subst n
      have hg : 1 ≤ g := by omega
      rw [show (5 * (3 * g + 2) - 9) / 3 = 5 * g by omega]
      exact AttachSix.exists_cliqueFree_seven_of_three_mul_add_two hg
  · intro w hw
    change ∃ G : Coloring n w, G.toSimpleGraph.CliqueFree 7 at hw
    obtain ⟨G, hG⟩ := hw
    exact Coloring.span_le_seven_all_orders hn G hG

end IntervalColoring
