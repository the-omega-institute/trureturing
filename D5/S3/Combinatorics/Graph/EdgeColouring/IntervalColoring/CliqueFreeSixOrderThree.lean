/- GID: D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/CliqueFreeSixOrderThree
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/CliqueFreeSixOrderThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Extremal.Turan, mathlib/module/Mathlib.Data.Finset.Max, mathlib/module/Mathlib.Data.Fintype.Prod, mathlib/module/Mathlib.Data.Nat.Find, mathlib/module/Mathlib.Tactic.IntervalCases, mathlib/module/Mathlib.Tactic.SplitIfs]
   utility: none
   digest: The greatest K₇-free interval edge-coloring span at order 3g is 5g - 3 for g ≥ 1. -/

/-
 admission_basis: open-problem-resolution
 Direct frozen dependencies:
 - D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/CliqueFreeFourOdd
   statement_id: sha256:80a97d530ed723b82562b251f7b6d87e839228dadde888b6f6a3c74d4518e874
 - D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Coloring
   statement_id: sha256:58487ee5203a70926b2827aa43813876104d96feb8a5d42f148fd474498c3b8e
 - D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/EventCuts
   statement_id: sha256:f12adf72e47085ace9db0548d0bab2a240ba45ab8bbd8c6782959a98fc00ecef
 - D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Potential
   statement_id: sha256:509e3f5f23912b4d9c8daaa8358e34d4e77fd3472e648ce0070ded63ec38f3f8
 - D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/WitnessCertificate
   statement_id: sha256:17ef158ba4c8c6ef692b31a78c3c763257d585498820f0e893c7735f4e0c2487
 proof_shape and live content
 Turán's theorem and rounding modulo three bound the cut weights.
 The discrete comparison principle and the endpoint identity give the upper bound.
 A symbolic row schedule attains the bound with at most three edges per color.
 The clique palettes share a color at their latest start, ruling out a seven-clique.
 The upper bound is Lin, arXiv:2612.05310v1, Theorem 10.2.
 Attainment for odd g supplies the remaining r = 6, n = 3g case in §11.
-/

import D5.S3.Combinatorics.Graph.EdgeColouring.IntervalColoring.CliqueFreeFourOdd
import D5.S3.Combinatorics.Graph.EdgeColouring.IntervalColoring.EventCuts
import D5.S3.Combinatorics.Graph.EdgeColouring.IntervalColoring.Potential
import D5.S3.Combinatorics.Graph.EdgeColouring.IntervalColoring.WitnessCertificate
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs

/-! The greatest span of a K₇-free interval edge coloring on 3g vertices.

Reference: Yu-Chia Lin, *The Takagi Function and the Maximum Span of Interval
Edge-Colorings*, [arXiv:2612.05310v1](https://arxiv.org/abs/2612.05310v1),
Theorem 10.2 and §11. -/

set_option autoImplicit false

namespace IntervalColoring

/-- If each color has at most three edges, the graph has no seven-vertex clique. -/
private theorem Coloring.cliqueFree_seven_of_matching_card_le_three {n w : ℕ}
    (G : Coloring n w) (hmatching : ∀ t : ℕ, (G.matching t).card ≤ 3) :
    G.toSimpleGraph.CliqueFree 7 := by
  intro S hS
  have hcard := hS.card_eq
  have hlarge : 1 < S.card := by omega
  have hnonempty : S.Nonempty := Finset.card_pos.mp (by omega)
  have storedEdgeColor (u v : Vertex n) (he : (u, v) ∈ G.edges) :
      ∃ t, u ∈ G.active t ∧ v ∈ G.active t := by
    let t := G.color (u, v)
    have hm : (u, v) ∈ G.matching t := by
      change (u, v) ∈ G.edges.filter (fun e => G.color e = t)
      exact Finset.mem_filter.mpr ⟨he, rfl⟩
    refine ⟨t, ?_⟩
    simp only [Coloring.active, Finset.mem_biUnion]
    exact ⟨⟨(u, v), hm, by simp [ends]⟩, ⟨(u, v), hm, by simp [ends]⟩⟩
  have sharedColor {u v : Vertex n} (hu : u ∈ S) (hv : v ∈ S) (hne : u ≠ v) :
      ∃ t, u ∈ G.active t ∧ v ∈ G.active t := by
    have hadj := hS.isClique hu hv hne
    change u ≠ v ∧ ((u, v) ∈ G.edges ∨ (v, u) ∈ G.edges) at hadj
    rcases hadj.2 with huv | hvu
    · exact storedEdgeColor u v huv
    · obtain ⟨t, hvt, hut⟩ := storedEdgeColor v u hvu
      exact ⟨t, hut, hvt⟩
  -- Finite interval Helly gives the latest palette start as a common color.
  obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image S G.first hnonempty
  have hall : S ⊆ G.active (G.first u) := by
    intro v hv
    have hstop : G.first u < G.stop v := by
      by_cases huv : u = v
      · subst v
        obtain ⟨z, hz, hzu⟩ := Finset.exists_mem_ne hlarge u
        obtain ⟨t, hut, _⟩ := sharedColor hu hz hzu.symm
        exact ((G.mem_active u t).mp hut).1.trans_lt ((G.mem_active u t).mp hut).2
      · obtain ⟨t, hut, hvt⟩ := sharedColor hu hv huv
        exact ((G.mem_active u t).mp hut).1.trans_lt ((G.mem_active v t).mp hvt).2
    exact (G.mem_active v (G.first u)).mpr ⟨hmax v hv, hstop⟩
  have hle := Finset.card_le_card hall
  rw [G.active_card (G.first u)] at hle
  have hsize := hmatching (G.first u)
  omega

end IntervalColoring

/-! The upper bound on the span of a K₇-free interval edge coloring at every order at least two.
See Lin, arXiv:2612.05310v1, Theorem 10.2 and §11. -/

set_option autoImplicit false

namespace IntervalColoring

open scoped BigOperators

def nonzeroResidue (x : ℕ) : ℕ := if x % 3 = 0 then 0 else 1

/-- If the step is nonzero modulo three, the two shifted positions cannot both
be zero modulo three. Otherwise all three positions have the same residue. -/
theorem nonzeroResidue_diff (x b : ℕ) (hb : b ≤ x) :
    2 * (nonzeroResidue x : ℤ) - (nonzeroResidue (x - b) : ℤ) -
      (nonzeroResidue (x + b) : ℤ) ≤ (nonzeroResidue b : ℤ) := by
  by_cases hbmod : b % 3 = 0
  · have hleft : (x - b) % 3 = x % 3 := by
      simpa only [Nat.add_mod (x - b) b 3, hbmod, Nat.add_zero, Nat.mod_mod] using
        congrArg (fun t : ℕ => t % 3) (Nat.sub_add_cancel hb)
    have hright : (x + b) % 3 = x % 3 := by
      simp only [Nat.add_mod x b 3, hbmod, Nat.add_zero, Nat.mod_mod]
    simp only [nonzeroResidue, hleft, hright, ite_eq_left hbmod, Nat.cast_zero]
    split_ifs <;> decide
  · have hshift : (x - b) % 3 ≠ 0 ∨ (x + b) % 3 ≠ 0 := by
      by_contra! hboth
      have heq : (x - b) + 2 * b = x + b := by omega
      have htwo : (2 * b) % 3 = 0 := by
        simpa only [Nat.add_mod (x - b) (2 * b) 3, hboth.1, hboth.2,
          Nat.zero_add, Nat.mod_mod] using congrArg (fun t : ℕ => t % 3) heq
      have hres : b % 3 = 1 ∨ b % 3 = 2 := by omega
      rw [Nat.mul_mod 2 b 3] at htwo
      rcases hres with h | h <;> simp [h] at htwo
    rcases hshift with hleft | hright
    · simp only [nonzeroResidue, ite_eq_right hleft, ite_eq_right hbmod, Nat.cast_one]
      split_ifs <;> decide
    · simp only [nonzeroResidue, ite_eq_right hright, ite_eq_right hbmod, Nat.cast_one]
      split_ifs <;> decide

/-- For widths nonzero modulo three, the upper bound is two above a multiple of three. -/
theorem round_cut_capacity (b T : ℕ) (hT : 3 * T ≤ 5 * b ^ 2) :
    3 * T + 2 * nonzeroResidue b ≤ 5 * b ^ 2 := by
  by_cases hb : b % 3 = 0
  · simpa [nonzeroResidue, hb] using hT
  · have hres : b % 3 = 1 ∨ b % 3 = 2 := by omega
    have hmod : (5 * b ^ 2) % 3 = 2 := by
      rw [Nat.mul_mod 5 (b ^ 2) 3, Nat.pow_mod b 2 3]
      rcases hres with h | h <;> rw [h]
    simp only [nonzeroResidue, ite_eq_right hb]
    omega

/-- The ordered pairs inside the cut inject into the edges of the induced graph. -/
theorem three_inside_card_le {n span : ℕ} (G : Coloring n span)
    (hG : G.toSimpleGraph.CliqueFree 7) (S : Finset (Vertex n)) (b : ℕ)
    (hS : S.card = 2 * b) : 3 * (inside S G.edges).card ≤ 5 * b ^ 2 := by
  classical
  let H := G.toSimpleGraph.induce (S : Set (Vertex n))
  have memInside (e : inside S G.edges) :
      e.val ∈ G.edges ∧ e.val.1 ∈ S ∧ e.val.2 ∈ S := by
    simpa only [inside, Finset.mem_filter] using e.property
  let toEdge (e : inside S G.edges) : H.edgeFinset := by
    let u : (S : Set (Vertex n)) := ⟨e.val.1, (memInside e).2.1⟩
    let v : (S : Set (Vertex n)) := ⟨e.val.2, (memInside e).2.2⟩
    refine ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr ?_⟩
    apply (SimpleGraph.mem_edgeSet (G := H)).mpr
    change e.val.1 ≠ e.val.2 ∧ (e.val ∈ G.edges ∨ (e.val.2, e.val.1) ∈ G.edges)
    exact ⟨(G.ordered _ (memInside e).1).ne, Or.inl (memInside e).1⟩
  have hinj : Function.Injective toEdge := by
    intro e f hef
    have hs := congrArg (fun a : H.edgeFinset =>
      Sym2.map (fun v : (S : Set (Vertex n)) => v.val) a.val) hef
    change s(e.val.1, e.val.2) = s(f.val.1, f.val.2) at hs
    rcases Sym2.eq_iff.mp hs with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · exact Subtype.ext (Prod.ext hl hr)
    · have he := G.ordered _ (memInside e).1
      rw [hl, hr] at he
      exact (lt_asymm he (G.ordered _ (memInside f).1)).elim
  have hinternal : (inside S G.edges).card ≤ H.edgeFinset.card :=
    Finset.card_le_card_of_injective (f := toEdge) hinj
  have hH : H.CliqueFree 7 := SimpleGraph.CliqueFree.comap
    (SimpleGraph.Copy.induce G.toSimpleGraph (S : Set (Vertex n))).isContained hG
  have hcard : Fintype.card (S : Set (Vertex n)) = 2 * b := (Fintype.card_coe S).trans hS
  have hturan := SimpleGraph.CliqueFree.card_edgeFinset_le (r := 6) hH
  rw [hcard] at hturan
  have hT := hinternal.trans hturan
  have hcoarse : 12 * SimpleGraph.turanNumber (2 * b) 6 ≤ 20 * b ^ 2 := calc
    _ ≤ 5 * (2 * b) ^ 2 := SimpleGraph.mul_turanNumber_le (n := 2 * b) (r := 6)
    _ = _ := by ring
  omega

private def sixComparator (n x : ℕ) : ℤ :=
  (n : ℤ) * (x : ℤ) * ((n : ℤ) - x) + 4 * (n : ℤ) * (nonzeroResidue x : ℤ)

private theorem sixComparator_diff (n x b : ℕ) (hb : b ≤ x) :
    2 * sixComparator n x - sixComparator n (x - b) - sixComparator n (x + b) ≤
      (n : ℤ) * (2 * (b : ℤ) ^ 2 + 4 * (nonzeroResidue b : ℤ)) := by
  calc
    _ = (n : ℤ) * (2 * (b : ℤ) ^ 2 + 4 * (2 * (nonzeroResidue x : ℤ) -
          (nonzeroResidue (x - b) : ℤ) - (nonzeroResidue (x + b) : ℤ))) := by
      unfold sixComparator
      rw [Nat.cast_sub hb, Nat.cast_add]
      ring
    _ ≤ _ := by
      apply Int.mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg n)
      have hres := nonzeroResidue_diff x b hb
      omega

/-- Interior cuts admit a positive step with the rounded Turán capacity bound. -/
private theorem exists_seven_cut_profile {n span : ℕ}
    (G : Coloring n span) (hG : G.toSimpleGraph.CliqueFree 7) :
    ∃ coord : Fin span → ℕ, (∀ t, 1 ≤ coord t ∧ coord t < n) ∧
      ∀ x : ℕ, 0 < x → x < n →
        ∃ b : ℕ, 0 < b ∧ b ≤ x ∧ x + b ≤ n ∧
          3 * (∑ t, weight x b (coord t)) + 2 * (nonzeroResidue b : ℤ) ≤ 5 * (b : ℤ) ^ 2 := by
  obtain ⟨coord, width, hcoord, hcut⟩ := G.exists_actual_even_cut_profile
  refine ⟨coord, hcoord, ?_⟩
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

private def upperComparator (n x : ℕ) : ℤ :=
  sixComparator n x - 4 * (x : ℤ) * (nonzeroResidue n : ℤ)

private theorem upperComparator_diff (n x b : ℕ) (hb : b ≤ x) :
    2 * upperComparator n x - upperComparator n (x - b) - upperComparator n (x + b) ≤
      (n : ℤ) * (2 * (b : ℤ) ^ 2 + 4 * (nonzeroResidue b : ℤ)) := by
  calc
    _ = 2 * sixComparator n x - sixComparator n (x - b) - sixComparator n (x + b) := by
      unfold upperComparator
      rw [Nat.cast_sub hb, Nat.cast_add]
      ring
    _ ≤ _ := sixComparator_diff n x b hb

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
  have hV0 : upperComparator n 0 = 0 := by simp [upperComparator, sixComparator, nonzeroResidue]
  have hVn : upperComparator n n = 0 := by simp [upperComparator, sixComparator]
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
      simp only [upperComparator, sixComparator, hres1, Nat.cast_one]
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
  obtain ⟨coord, hcoord, hstep⟩ := exists_seven_cut_profile G hG
  exact upper_span_le_of_cuts (coord := coord) hn hcoord hstep

/-- The integral upper bounds, including the exceptional orders two and four. -/
theorem Coloring.span_le_seven_all_orders {n span : ℕ} (hn : 2 ≤ n)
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

/-- A K₇-free interval edge coloring on `3 * g` vertices has span at most `5 * g - 3`. -/
private theorem Coloring.span_le_of_cliqueFree_seven {g span : ℕ} (hg : 1 ≤ g)
    (G : Coloring (3 * g) span) (hG : G.toSimpleGraph.CliqueFree 7) :
    span ≤ 5 * g - 3 := by
  have hspan := Coloring.span_le_seven_all_orders (by omega : 2 ≤ 3 * g) G hG
  rw [if_neg (by omega : 3 * g ≠ 2), if_neg (by omega : 3 * g ≠ 4)] at hspan
  omega

end IntervalColoring

/-! The symbolic attaining schedule for Lin, arXiv:2612.05310v1, §11, at order `3 * g`. -/

set_option autoImplicit false

namespace IntervalColoring
namespace WitnessSix

open Finset

private abbrev NatEdge := ℕ × ℕ

private inductive Block
  | initial
  | middle
  | terminal

private def Block.width : Block → ℕ
  | .initial => 3
  | .middle => 5
  | .terminal => 4

private def Block.lastVertex : Block → ℕ
  | .initial => 3
  | .middle => 6
  | .terminal => 4

-- The rows of the repeat and terminal blocks are relative to the first
-- boundary vertex. In the repeat block, the next boundary is slots 3–6.
private def Block.row : Block → ℕ → List NatEdge
  | .initial, 0 => [(0, 1)]
  | .initial, 1 => [(0, 3), (1, 2)]
  | .initial, 2 => [(0, 2), (1, 3)]
  | .middle, 0 => [(0, 3), (1, 2)]
  | .middle, 1 => [(0, 5), (1, 4), (2, 3)]
  | .middle, 2 => [(0, 4), (1, 3), (2, 5)]
  | .middle, 3 => [(1, 6), (2, 4), (3, 5)]
  | .middle, 4 => [(1, 5), (2, 6), (3, 4)]
  | .terminal, 0 => [(0, 3), (1, 2)]
  | .terminal, 1 => [(1, 4), (2, 3)]
  | .terminal, 2 => [(1, 3), (2, 4)]
  | .terminal, 3 => [(3, 4)]
  | _, _ => []

private theorem Block.bounds {b : Block} {r : ℕ} {e : NatEdge}
    (hr : r < b.width) (he : e ∈ b.row r) :
    e.1 < e.2 ∧ e.2 ≤ b.lastVertex := by
  rcases e with ⟨u, v⟩
  cases b <;> simp only [Block.width] at hr <;> interval_cases r <;>
    simp only [Block.row, Block.lastVertex, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at he ⊢ <;> omega

private theorem Block.nonempty {b : Block} {r : ℕ} (hr : r < b.width) :
    ∃ e, e ∈ b.row r := by
  cases b <;> simp only [Block.width] at hr <;> interval_cases r <;>
    exact ⟨_, List.mem_cons_self⟩

private theorem Block.length_le {b : Block} {r : ℕ} (hr : r < b.width) :
    (b.row r).length ≤ 3 := by
  cases b <;> simp only [Block.width] at hr <;> interval_cases r <;> decide

private theorem Block.unique {b : Block} {r s : ℕ} {e : NatEdge}
    (hr : r < b.width) (hs : s < b.width)
    (he : e ∈ b.row r) (hf : e ∈ b.row s) : r = s := by
  rcases e with ⟨u, v⟩
  cases b <;> simp only [Block.width] at hr hs <;> interval_cases r <;>
    interval_cases s <;>
    simp only [Block.row, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he hf <;>
    omega

private theorem Block.proper {b : Block} {r base v : ℕ} {e f : NatEdge}
    (hr : r < b.width) (he : e ∈ b.row r) (hf : f ∈ b.row r)
    (hv : v = base + e.1 ∨ v = base + e.2)
    (hw : v = base + f.1 ∨ v = base + f.2) : e = f := by
  rcases e with ⟨u, w⟩
  rcases f with ⟨x, y⟩
  cases b <;> simp only [Block.width] at hr <;> interval_cases r <;>
    simp only [Block.row, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he hf <;>
    apply Prod.ext <;> omega

private abbrev translate (base : ℕ) (e : NatEdge) : NatEdge :=
  (base + e.1, base + e.2)

private theorem translate_injective (base : ℕ) : Function.Injective (translate base) := by
  intro e f h
  have hl : base + e.1 = base + f.1 := congrArg Prod.fst h
  have hr : base + e.2 = base + f.2 := congrArg Prod.snd h
  exact Prod.ext (by omega) (by omega)

private theorem prefix_shared {r : ℕ} {e : NatEdge}
    (hr : r < Block.initial.width) (he : e ∈ Block.initial.row r) (h : 1 ≤ e.1) :
    e.1 = 1 ∧ e.2 ≤ 3 := by
  rcases e with ⟨u, v⟩
  change r < 3 at hr
  interval_cases r <;>
    simp only [Block.row, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he <;>
    omega

private theorem repeat_shared {r : ℕ} {e : NatEdge}
    (hr : r < Block.middle.width) (he : e ∈ Block.middle.row r) (h : 3 ≤ e.1) :
    e.1 = 3 ∧ e.2 ≤ 5 := by
  rcases e with ⟨u, v⟩
  change r < 5 at hr
  interval_cases r <;>
    simp only [Block.row, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he <;>
    omega

private theorem later_from_first {b : Block} {r : ℕ} {e : NatEdge}
    (hb : b = .middle ∨ b = .terminal)
    (hr : r < b.width) (he : e ∈ b.row r) (h : e.1 = 0) : 3 ≤ e.2 := by
  rcases e with ⟨u, v⟩
  rcases hb with rfl | rfl <;> simp only [Block.width] at hr <;> interval_cases r <;>
    simp only [Block.row, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he <;>
    omega

private theorem prefix_disjoint {b : Block} {j r s : ℕ} {e f : NatEdge}
    (hb : b = .middle ∨ b = .terminal)
    (hr : r < Block.initial.width) (hs : s < b.width)
    (he : e ∈ Block.initial.row r) (hf : f ∈ b.row s)
    (h : translate 0 e = translate (1 + 3 * j) f) : False := by
  have hl : 0 + e.1 = 1 + 3 * j + f.1 := congrArg Prod.fst h
  have hu : 0 + e.2 = 1 + 3 * j + f.2 := congrArg Prod.snd h
  obtain ⟨he₁, he₂⟩ := prefix_shared hr he (by omega)
  have hf₁ : f.1 = 0 := by omega
  have hf₂ := later_from_first hb hs hf hf₁
  omega

private theorem repeat_disjoint {b : Block} {i j r s : ℕ} {e f : NatEdge}
    (hb : b = .middle ∨ b = .terminal) (hij : i < j)
    (hr : r < Block.middle.width) (hs : s < b.width)
    (he : e ∈ Block.middle.row r) (hf : f ∈ b.row s)
    (h : translate (1 + 3 * i) e = translate (1 + 3 * j) f) : False := by
  have hl : 1 + 3 * i + e.1 = 1 + 3 * j + f.1 := congrArg Prod.fst h
  have hu : 1 + 3 * i + e.2 = 1 + 3 * j + f.2 := congrArg Prod.snd h
  obtain ⟨he₁, he₂⟩ := repeat_shared hr he (by omega)
  have hf₁ : f.1 = 0 := by omega
  have hf₂ := later_from_first hb hs hf hf₁
  omega

-- m is the number of repeat blocks. The prefix contributes three colors,
-- the repeats contribute five each, and the terminal contributes four.
private inductive Position (m : ℕ) : ℕ → Block → ℕ → ℕ → Prop
  | initial (r : ℕ) (hr : r < 3) : Position m (1 + r) .initial 0 r
  | middle (i r : ℕ) (hi : i < m) (hr : r < 5) :
      Position m (4 + 5 * i + r) .middle (1 + 3 * i) r
  | terminal (r : ℕ) (hr : r < 4) :
      Position m (4 + 5 * m + r) .terminal (1 + 3 * m) r

private theorem Position.offset_lt {m t base r : ℕ} {b : Block}
    (h : Position m t b base r) : r < b.width := by
  cases h <;> assumption

private theorem locate {m t : ℕ} (ht₁ : 1 ≤ t) (ht₂ : t ≤ 5 * m + 7) :
    ∃ b base r, Position m t b base r := by
  by_cases h : t < 4
  · have ht : t = 1 + (t - 1) := by omega
    -- Keep the offset expressed using the original color on both sides.
    have hp := Position.initial (m := m) (t - 1) (by omega)
    exact ⟨.initial, 0, t - 1, Eq.mp (congrArg (fun color => Position m color .initial 0 (t - 1)) ht.symm) hp⟩
  · let i := (t - 4) / 5
    let r := (t - 4) % 5
    have ht : t = 4 + 5 * i + r := by dsimp [i, r]; omega
    have hr : r < 5 := by dsimp [r]; omega
    by_cases hi : i < m
    · exact ⟨.middle, 1 + 3 * i, r, Eq.mp (congrArg (fun color => Position m color .middle (1 + 3 * i) r) ht.symm)
        (Position.middle (m := m) i r hi hr)⟩
    · have him : i = m := by omega
      have htm : t = 4 + 5 * m + r := by omega
      exact ⟨.terminal, 1 + 3 * m, r, Eq.mp (congrArg (fun color => Position m color .terminal (1 + 3 * m) r) htm.symm)
        (Position.terminal (m := m) r (by omega))⟩

private def rows (m t : ℕ) : List NatEdge :=
  if 1 ≤ t ∧ t ≤ 5 * m + 7 then
    if t < 4 then (Block.initial.row (t - 1)).map (translate 0)
    else
      let i := (t - 4) / 5
      let r := (t - 4) % 5
      let b := if i < m then Block.middle else Block.terminal
      (b.row r).map (translate (1 + 3 * i))
  else []

private theorem rows_at {m t base r : ℕ} {b : Block} (h : Position m t b base r) :
    rows m t = (b.row r).map (translate base) := by
  cases h with
  | initial r hr =>
    have hp : 1 ≤ 1 + r ∧ 1 + r ≤ 5 * m + 7 := by omega
    simp only [rows, ite_eq_left hp, ite_eq_left (show 1 + r < 4 by omega),
      show 1 + r - 1 = r by omega]
  | middle i r hi hr =>
    have hp : 1 ≤ 4 + 5 * i + r ∧ 4 + 5 * i + r ≤ 5 * m + 7 := by omega
    have hd : (4 + 5 * i + r - 4) / 5 = i := by omega
    have hm : (4 + 5 * i + r - 4) % 5 = r := by omega
    simp only [rows, ite_eq_left hp, ite_eq_right (show ¬ 4 + 5 * i + r < 4 by omega),
      hd, hm, ite_eq_left hi]
  | terminal r hr =>
    have hp : 1 ≤ 4 + 5 * m + r ∧ 4 + 5 * m + r ≤ 5 * m + 7 := by omega
    have hd : (4 + 5 * m + r - 4) / 5 = m := by omega
    have hm : (4 + 5 * m + r - 4) % 5 = r := by omega
    simp only [rows, ite_eq_left hp, ite_eq_right (show ¬ 4 + 5 * m + r < 4 by omega),
      hd, hm, ite_eq_right (Nat.lt_irrefl m)]

private theorem position_vertex_bound {m t base r : ℕ} {b : Block}
    (h : Position m t b base r) : base + b.lastVertex < 3 * m + 6 := by
  cases h <;> simp only [Block.lastVertex] <;> omega

private theorem rows_color_range {m t : ℕ} {e : NatEdge} (he : e ∈ rows m t) :
    1 ≤ t ∧ t ≤ 5 * m + 7 := by
  by_contra h
  simp only [rows, ite_eq_right h, List.not_mem_nil] at he

private theorem position_unique {m t u base base' r s : ℕ} {b b' : Block}
    (h : Position m t b base r) (k : Position m u b' base' s)
    {e f : NatEdge} (he : e ∈ b.row r) (hf : f ∈ b'.row s)
    (hef : translate base e = translate base' f) : t = u := by
  cases h with
  | initial r hr =>
    cases k with
    | initial s hs =>
      obtain rfl := translate_injective 0 hef
      rw [Block.unique hr hs he hf]
    | middle j s hj hs =>
      exact (prefix_disjoint (Or.inl rfl) hr hs he hf hef).elim
    | terminal s hs =>
      exact (prefix_disjoint (Or.inr rfl) hr hs he hf hef).elim
  | middle i r hi hr =>
    cases k with
    | initial s hs =>
      exact (prefix_disjoint (Or.inl rfl) hs hr hf he hef.symm).elim
    | middle j s hj hs =>
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact (repeat_disjoint (Or.inl rfl) hij hr hs he hf hef).elim
      · obtain rfl := translate_injective (1 + 3 * i) hef
        rw [Block.unique hr hs he hf]
      · exact (repeat_disjoint (Or.inl rfl) hji hs hr hf he hef.symm).elim
    | terminal s hs =>
      exact (repeat_disjoint (Or.inr rfl) hi hr hs he hf hef).elim
  | terminal r hr =>
    cases k with
    | initial s hs =>
      exact (prefix_disjoint (Or.inr rfl) hs hr hf he hef.symm).elim
    | middle j s hj hs =>
      exact (repeat_disjoint (Or.inr rfl) hj hs hr hf he hef.symm).elim
    | terminal s hs =>
      obtain rfl := translate_injective (1 + 3 * m) hef
      rw [Block.unique hr hs he hf]

private theorem rows_unique {m t u : ℕ} {e : NatEdge}
    (he : e ∈ rows m t) (hf : e ∈ rows m u) : t = u := by
  obtain ⟨ht₁, ht₂⟩ := rows_color_range he
  obtain ⟨hu₁, hu₂⟩ := rows_color_range hf
  obtain ⟨b, base, r, h⟩ := locate ht₁ ht₂
  obtain ⟨b', base', s, k⟩ := locate hu₁ hu₂
  rw [rows_at h] at he
  rw [rows_at k] at hf
  obtain ⟨p, hp, hpe⟩ := List.mem_map.mp he
  obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hf
  exact position_unique h k hp hq (hpe.trans hqe.symm)

-- A nonzero vertex has the form 1 + 3*j + a with a < 3.
-- In block j it is p for a = 0, q for a = 1, or r for a = 2.
private def firstAt (j a : ℕ) : ℕ :=
  if a = 0 then
    if j = 0 then 1 else if j = 1 then 4 else 5 * j - 3
  else
    if j = 0 then 2 else 5 * j

private def stopAt (m j a : ℕ) : ℕ :=
  if j < m then
    if a = 0 then 5 * j + 7 else 5 * j + 9
  else if j = m then
    if a = 0 then 5 * j + 5 else 5 * j + 7
  else
    5 * m + 8

private def firstColor (v : ℕ) : ℕ :=
  if v = 0 then 1 else firstAt ((v - 1) / 3) ((v - 1) % 3)

private def stopColor (m v : ℕ) : ℕ :=
  if v = 0 then 4 else stopAt m ((v - 1) / 3) ((v - 1) % 3)

private theorem palette_window (m v : ℕ) :
    1 ≤ firstColor v ∧ stopColor m v ≤ 5 * m + 8 := by
  simp only [firstColor, stopColor, firstAt, stopAt]
  split_ifs <;> omega

private theorem shifted_incidence {base v : ℕ} {l : List NatEdge} :
    (∃ e ∈ l.map (translate base), v = e.1 ∨ v = e.2) ↔
      l.any (fun e => decide (v = base + e.1 ∨ v = base + e.2)) = true := by
  simp only [List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨e, he, hv⟩
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
    exact ⟨f, hf, hv⟩
  · rintro ⟨f, hf, hv⟩
    exact ⟨translate base f, List.mem_map.mpr ⟨f, hf, rfl⟩, hv⟩

private theorem incident_cons (base v u w : ℕ) (es : List NatEdge) :
    (((u, w) :: es).any (fun e => decide (v = base + e.1 ∨ v = base + e.2)) = true) ↔
      (v = base + u ∨ v = base + w) ∨
        es.any (fun e => decide (v = base + e.1 ∨ v = base + e.2)) = true := by
  rw [List.any_cons, Bool.or_eq_true]
  change (decide (v = base + u ∨ v = base + w) = true ∨ _) ↔ _
  rw [decide_eq_true_eq]

private theorem position_spectrum_zero {m t base r : ℕ} {b : Block}
    (h : Position m t b base r) :
    (b.row r).any (fun e => decide ((0 : ℕ) = base + e.1 ∨ 0 = base + e.2)) = true ↔
      1 ≤ t ∧ t < 4 := by
  cases h with
  | initial r hr =>
    interval_cases r <;>
      simp only [Block.row, incident_cons, List.any_nil, Bool.false_eq_true, or_false] <;>
      decide
  | middle i r hi hr =>
    interval_cases r <;>
      simp only [Block.row, incident_cons, List.any_nil, Bool.false_eq_true, or_false] <;>
      omega
  | terminal r hr =>
    interval_cases r <;>
      simp only [Block.row, incident_cons, List.any_nil, Bool.false_eq_true, or_false] <;>
      omega

-- Each branch checks a row of a fixed block table. The repeat index i
-- and the vertex group j are arbitrary in the arithmetic comparisons.
set_option maxHeartbeats 2000000 in
private theorem position_spectrum_nonzero {m t base r j a : ℕ} {b : Block}
    (h : Position m t b base r) (ha : a < 3) (hv : 1 + 3 * j + a < 3 * m + 6) :
    (b.row r).any (fun e =>
      decide (1 + 3 * j + a = base + e.1 ∨ 1 + 3 * j + a = base + e.2)) = true ↔
      firstAt j a ≤ t ∧ t < stopAt m j a := by
  cases h with
  | initial r hr =>
    interval_cases r <;>
      simp only [Block.row, incident_cons, List.any_nil, Bool.false_eq_true, or_false] <;>
      interval_cases a <;> simp [firstAt, stopAt] <;> split_ifs <;> omega
  | middle i r hi hr =>
    interval_cases r <;>
      simp only [Block.row, incident_cons, List.any_nil, Bool.false_eq_true, or_false] <;>
      interval_cases a <;> simp [firstAt, stopAt] <;> split_ifs <;> omega
  | terminal r hr =>
    interval_cases r <;>
      simp only [Block.row, incident_cons, List.any_nil, Bool.false_eq_true, or_false] <;>
      interval_cases a <;> simp [firstAt, stopAt] <;> split_ifs <;> omega

private theorem rows_spectrum {m v : ℕ} (hv : v < 3 * m + 6) (t : ℕ) :
    (∃ e ∈ rows m t, v = e.1 ∨ v = e.2) ↔ firstColor v ≤ t ∧ t < stopColor m v := by
  by_cases ht : 1 ≤ t ∧ t ≤ 5 * m + 7
  · obtain ⟨b, base, r, h⟩ := locate ht.1 ht.2
    rw [rows_at h, shifted_incidence]
    by_cases hz : v = 0
    · subst v
      change _ ↔ 1 ≤ t ∧ t < 4
      exact position_spectrum_zero h
    · simp only [firstColor, stopColor, ite_eq_right hz]
      let j := (v - 1) / 3
      let a := (v - 1) % 3
      have hja : 1 + 3 * j + a = v := by dsimp [j, a]; omega
      have ha : a < 3 := by dsimp [a]; omega
      have hv' : 1 + 3 * j + a < 3 * m + 6 := hja.symm ▸ hv
      have hs := position_spectrum_nonzero h ha hv'
      rw [hja] at hs
      exact hs
  · constructor
    · rintro ⟨e, he, _⟩
      exact (ht (rows_color_range he)).elim
    · rintro ⟨hl, hu⟩
      obtain ⟨hf, hs⟩ := palette_window m v
      exact (ht ⟨by omega, by omega⟩).elim

private structure Schedule (n span : ℕ) where
  row : ℕ → List NatEdge
  first : ℕ → ℕ
  stop : ℕ → ℕ
  bounds : ∀ {t e}, e ∈ row t → e.1 < e.2 ∧ e.2 < n ∧ 1 ≤ t ∧ t ≤ span
  unique : ∀ {t u e}, e ∈ row t → e ∈ row u → t = u
  proper : ∀ {t e f v}, e ∈ row t → f ∈ row t →
    (v = e.1 ∨ v = e.2) → (v = f.1 ∨ v = f.2) → e = f
  covers : ∀ {t}, 1 ≤ t → t ≤ span → ∃ e, e ∈ row t
  spectrum : ∀ v, v < n → ∀ t,
    (∃ e ∈ row t, v = e.1 ∨ v = e.2) ↔ first v ≤ t ∧ t < stop v
  length_le : ∀ t, (row t).length ≤ 3

private def schedule (m : ℕ) : Schedule (3 * m + 6) (5 * m + 7) where
  row := rows m
  first := firstColor
  stop := stopColor m
  bounds {t e} he := by
    obtain ⟨ht₁, ht₂⟩ := rows_color_range he
    obtain ⟨b, base, r, h⟩ := locate ht₁ ht₂
    rw [rows_at h] at he
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
    obtain ⟨hl, hu⟩ := Block.bounds h.offset_lt hf
    have hb := position_vertex_bound h
    change base + f.1 < base + f.2 ∧ base + f.2 < 3 * m + 6 ∧ 1 ≤ t ∧ t ≤ 5 * m + 7
    exact ⟨by omega, by omega, ht₁, ht₂⟩
  unique := rows_unique
  proper {t e f v} he hf hv hw := by
    obtain ⟨ht₁, ht₂⟩ := rows_color_range he
    obtain ⟨b, base, r, h⟩ := locate ht₁ ht₂
    rw [rows_at h] at he hf
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hf
    exact congrArg (translate base) (Block.proper h.offset_lt hp hq hv hw)
  covers {t} ht₁ ht₂ := by
    obtain ⟨b, base, r, h⟩ := locate ht₁ ht₂
    obtain ⟨e, he⟩ := Block.nonempty h.offset_lt
    rw [rows_at h]
    exact ⟨translate base e, List.mem_map.mpr ⟨e, he, rfl⟩⟩
  spectrum _ hv t := rows_spectrum hv t
  length_le t := by
    by_cases ht : 1 ≤ t ∧ t ≤ 5 * m + 7
    · obtain ⟨b, base, r, h⟩ := locate ht.1 ht.2
      rw [rows_at h, List.length_map]
      exact Block.length_le h.offset_lt
    · simp [rows, ht]

private def rawPair {n : ℕ} (e : Pair n) : NatEdge := (e.1.val, e.2.val)

private theorem rawPair_injective {n : ℕ} : Function.Injective (@rawPair n) := by
  intro e f h
  exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))

private theorem mem_ends_iff {n : ℕ} {v : Vertex n} {e : Pair n} :
    v ∈ ends e ↔ v.val = (rawPair e).1 ∨ v.val = (rawPair e).2 := by
  simp only [ends, Finset.mem_insert, Finset.mem_singleton, ← Fin.val_inj, rawPair]

variable {n span : ℕ}

private noncomputable def Schedule.edges (S : Schedule n span) : Finset (Pair n) := by
  classical
  exact Finset.univ.filter fun e => ∃ t : ℕ, rawPair e ∈ S.row t

private theorem Schedule.mem_edges {S : Schedule n span} {e : Pair n} :
    e ∈ S.edges ↔ ∃ t : ℕ, rawPair e ∈ S.row t := by
  simp only [Schedule.edges, Finset.mem_filter, Finset.mem_univ, true_and]

private noncomputable def Schedule.color (S : Schedule n span) (e : Pair n) : ℕ := by
  classical
  exact if h : ∃ t : ℕ, rawPair e ∈ S.row t then Nat.find h else 0

private theorem Schedule.color_mem {S : Schedule n span} {e : Pair n} (he : e ∈ S.edges) :
    rawPair e ∈ S.row (S.color e) := by
  classical
  have h := Schedule.mem_edges.mp he
  rw [Schedule.color, dite_eq_left h]
  exact Nat.find_spec h

private theorem Schedule.realizeRow {S : Schedule n span} {t : ℕ} {e : NatEdge}
    (he : e ∈ S.row t) : ∃ p ∈ S.edges, S.color p = t ∧ rawPair p = e := by
  have h := S.bounds he
  let p : Pair n := (⟨e.1, h.1.trans h.2.1⟩, ⟨e.2, h.2.1⟩)
  have hp : rawPair p = e := Prod.ext rfl rfl
  have hm : rawPair p ∈ S.row t := hp.symm ▸ he
  have hp' : p ∈ S.edges := Schedule.mem_edges.mpr ⟨t, hm⟩
  exact ⟨p, hp', S.unique (Schedule.color_mem hp') hm, hp⟩

private noncomputable def Schedule.toColoring (S : Schedule n span) : Coloring n span where
  edges := S.edges
  color := S.color
  ordered e he := (S.bounds (Schedule.color_mem he)).1
  palette e he := (S.bounds (Schedule.color_mem he)).2.2
  proper e he f hf v hv hw hc := by
    have he' := Schedule.color_mem he
    have hf' := Schedule.color_mem hf
    rw [hc] at he'
    exact rawPair_injective (S.proper he' hf' (mem_ends_iff.mp hv) (mem_ends_iff.mp hw))
  covers t ht₁ ht₂ := by
    obtain ⟨e, he⟩ := S.covers ht₁ ht₂
    obtain ⟨p, hp, hc, _⟩ := Schedule.realizeRow he
    exact ⟨p, hp, hc⟩
  first v := S.first v.val
  stop v := S.stop v.val
  spectrum v t := by
    rw [← S.spectrum v.val v.isLt t]
    constructor
    · rintro ⟨e, he, hc, hv⟩
      have hm := Schedule.color_mem he
      rw [hc] at hm
      exact ⟨rawPair e, hm, mem_ends_iff.mp hv⟩
    · rintro ⟨e, he, hv⟩
      obtain ⟨p, hp, hc, hpair⟩ := Schedule.realizeRow he
      rw [← hpair] at hv
      exact ⟨p, hp, hc, mem_ends_iff.mpr hv⟩

private theorem Schedule.matching_card_le (S : Schedule n span) (t : ℕ) :
    (S.toColoring.matching t).card ≤ 3 := by
  calc
    (S.toColoring.matching t).card ≤ (S.row t).toFinset.card := by
      apply Finset.card_le_card_of_injOn rawPair
      · intro p hp
        change p ∈ S.edges.filter (fun e => S.color e = t) at hp
        obtain ⟨he, hc⟩ := Finset.mem_filter.mp hp
        exact List.mem_toFinset.mpr (hc ▸ Schedule.color_mem he)
      · intro p hp q hq h
        exact rawPair_injective h
    _ ≤ (S.row t).length := List.toFinset_card_le (S.row t)
    _ ≤ 3 := S.length_le t

/-- An attaining interval edge-coloring with at most three edges of each color. -/
private theorem witnessSix (g : ℕ) (hg : 1 ≤ g) :
    ∃ G : Coloring (3 * g) (5 * g - 3), ∀ t : ℕ, (G.matching t).card ≤ 3 := by
  by_cases h : g = 1
  · subst g
    obtain ⟨G, _⟩ := (isGreatest_cliqueFree_of_odd (n := 3) (by decide) (by decide)).1
    refine ⟨G, ?_⟩
    intro t
    have hactive : (G.active t).card ≤ 3 := by
      simpa using Finset.card_le_univ (G.active t)
    rw [G.active_card t] at hactive
    omega
  · have hn : 3 * (g - 2) + 6 = 3 * g := by omega
    have hs : 5 * (g - 2) + 7 = 5 * g - 3 := by omega
    rw [← hn, ← hs]
    exact ⟨(schedule (g - 2)).toColoring, (schedule (g - 2)).matching_card_le⟩

end WitnessSix
end IntervalColoring

namespace IntervalColoring

/-- At order `3 * g` with `g ≥ 1`, the greatest K₇-free interval
edge-coloring span is `5 * g - 3`. -/
theorem isGreatest_cliqueFree_seven_of_three_mul {g : ℕ} (hg : 1 ≤ g) :
    IsGreatest {w | ∃ G : Coloring (3 * g) w, G.toSimpleGraph.CliqueFree 7} (5 * g - 3) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨G, hmatching⟩ := WitnessSix.witnessSix g hg
    exact ⟨G, Coloring.cliqueFree_seven_of_matching_card_le_three G hmatching⟩
  · rintro w ⟨G, hG⟩
    exact Coloring.span_le_of_cliqueFree_seven hg G hG

end IntervalColoring
