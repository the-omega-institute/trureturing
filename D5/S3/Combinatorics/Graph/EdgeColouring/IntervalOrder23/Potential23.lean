/- GID: D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder23/Potential23
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder23/Potential23
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder23/Optimum23.span_le38; premises=D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder23/Potential23.comparison_diff
   digest: A solver-free normalized integer profile and closed comparison arithmetic exclude span 39 at order 23. -/

/-
 admission_basis: open-problem-resolution
 Direct frozen dependencies:
 - D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Coloring
   statement_id: sha256:58487ee5203a70926b2827aa43813876104d96feb8a5d42f148fd474498c3b8e
 - D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/EventCuts
   statement_id: sha256:f12adf72e47085ace9db0548d0bab2a240ba45ab8bbd8c6782959a98fc00ecef
 - D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Potential
   statement_id: sha256:7f8d4d4c77cc489a5cf209e5999797c95d7e437b5bef0b177ba3d0a699a752c2
 proof_shape and live content
 comparison_diff supplies the closed arithmetic premise for the pointwise bound.
 normalized_profile gives the necessary inequalities from an arbitrary coloring.
 The closed row checks feed noColoring39, which span_le38 uses after truncation.
 The seven-row endpoint chains close H = 57 on [8,19] and H = 58 on [4,15].
 The mathematical source is Lin, arXiv:2612.05310v1, §§3 and 11. The Lean proof is repository-derived.
-/

import D5.S3.Combinatorics.Graph.EdgeColouring.IntervalColoring.EventCuts
import Mathlib.Data.Fintype.Fin

/-! The order-23 span-39 obstruction for Lin's odd-order question (#41163). -/

set_option autoImplicit false

namespace IntervalOrder23

open IntervalColoring Finset
open scoped BigOperators

/-- Lin's order-23 comparison table scaled by 2047. -/
private def comparison (x : Nat) : Int :=
  ([0, 5027, 8007, 9584, 11920, 12631, 13027, 14928, 15652, 15527, 15027, 13772,
    13772, 15027, 15527, 15652, 14928, 13027, 12631, 11920, 9584, 8007, 5027, 0] : List Int)[x]?.getD 0

private theorem comparison_diff (x w : Nat) (hx : x ≤ 23) (hw : w ≤ x)
    (hr : x + w ≤ 23) :
    2 * comparison x - comparison (x - w) - comparison (x + w) ≤ 2047 * (w : Int) := by
  have checked : ∀ x : Fin 24, ∀ w : Fin 12,
      w.val ≤ x.val → x.val + w.val ≤ 23 →
      2 * comparison x.val - comparison (x.val - w.val) - comparison (x.val + w.val) ≤
        2047 * (w.val : Int) := by decide
  exact checked ⟨x, by omega⟩ ⟨w, by omega⟩ hw hr

private def lowerBound (H : Int) (x : Nat) : Int :=
  (comparison x + 89 * (69 - H) * (x : Int) + 2046) / 2047

private def step (w : Nat) : Nat := max 1 w

private def demand (w : Nat) : Int := if w = 0 then 2 else w

private lemma step_bounds {n x w : Nat} (hx : 0 < x) (hx' : x < n)
    (hl : w ≤ x) (hr : x + w ≤ n) : step w ≤ x ∧ x + step w ≤ n := by
  unfold step
  omega

private lemma to_cut_profile {n span : Nat} {c : Fin span → Nat} {b : Nat → Nat}
    (p : RefinedCutProfile n c b) : IsCutProfile n c := by
  refine ⟨p.coords, ?_⟩
  intro x hx hx'
  by_cases hzero : b x = 0
  · exact Or.inl (p.zero x hx hx' hzero)
  · obtain ⟨hl, hr⟩ := p.widths x (by omega)
    exact Or.inr ⟨b x, by omega, hl, hr, p.capacity x hx hx' (by omega)⟩

private def shiftedPotential {span : Nat} (c : Fin span → Nat) (x : Nat) : Int :=
  3 * (x : Int) - potential c x

private lemma cut_demand {n span : Nat} {c : Fin span → Nat} {b : Nat → Nat}
    (p : RefinedCutProfile n c b) (x : Nat) (hx : 0 < x) (hx' : x < n) :
    demand (b x) ≤ 2 * shiftedPotential c x -
      shiftedPotential c (x - step (b x)) - shiftedPotential c (x + step (b x)) := by
  let s := step (b x)
  have hw := p.widths x (by omega)
  have hs : s ≤ x := (step_bounds hx hx' hw.1 hw.2).1
  have hd := potential_diff c x s hs
  change demand (b x) ≤ 2 * shiftedPotential c x -
    shiftedPotential c (x - s) - shiftedPotential c (x + s)
  unfold shiftedPotential
  rw [Nat.cast_sub hs, Nat.cast_add]
  by_cases hzero : b x = 0
  · have hs1 : s = 1 := by simp [s, step, hzero]
    have hweights : ∑ t, weight x 1 (c t) = 0 := by
      apply Finset.sum_eq_zero
      intro t _
      have ht := p.zero x hx hx' hzero t
      unfold weight
      omega
    rw [hs1, hweights] at hd
    rw [hs1]
    simp only [demand, hzero, ite_true]
    omega
  · have hpos : 0 < b x := by omega
    have hstep : s = b x := by
      simp [s, step, Nat.max_eq_right (by omega : 1 ≤ b x)]
    have hcap := p.capacity x hx hx' hpos
    rw [show (b x : Int) * (2 * (b x : Int) - 1) =
      2 * (b x : Int) ^ 2 - (b x : Int) by ring] at hcap
    rw [hstep] at hd ⊢
    simp only [demand, ite_eq_right hzero]
    omega

private structure Profile (H : Int) (z : Nat → Int) (b : Nat → Nat) : Prop where
  atOne : z 1 = 3
  atTwentyTwo : z 22 = 71 - H
  lower : ∀ x ≤ 23, lowerBound H x ≤ z x
  widths : ∀ x ≤ 23, b x ≤ x ∧ x + b x ≤ 23
  triangular : ∀ x, 0 < x → x < 23 →
    demand (b x) ≤ 2 * z x - z (x - step (b x)) - z (x + step (b x))
  window : ∀ x y, 0 < x → x ≤ y → y < 23 → y - x < b x + b y →
    2 * ((y - x : Nat) + 1 : Int) - 22 ≤ z x - z (x - 1) + z y - z (y + 1)

private theorem normalized_profile (G : Coloring 23 39) :
    ∃ H : Int, ∃ z : Nat → Int, ∃ b : Nat → Nat,
      57 ≤ H ∧ H ≤ 58 ∧ Profile H z b := by
  obtain ⟨c, b, p⟩ := G.exists_refined_cut_profile
  let C := potential c
  let H := C 23
  let z := shiftedPotential c
  have pointwise := comparison_pointwise_bound (k := 89) (V := comparison)
    (by decide) (by decide) (to_cut_profile p) (by decide) (by decide)
    (fun x w hx hw hr => by simpa using comparison_diff x w hx hw hr)
  obtain ⟨_, hC1, hend⟩ := potential_endpoints (by decide : 2 ≤ 23) p.coords
  change C 1 = 0 at hC1
  change H - C 22 = 5 at hend
  have hC22 : C 22 = H - 5 := by omega
  have hleft := pointwise 1 (by decide)
  have hright := pointwise 22 (by decide)
  change (5027 : Int) ≤ 89 * (1 * H - 23 * C 1) at hleft
  change (5027 : Int) ≤ 89 * (22 * H - 23 * C 22) at hright
  rw [hC1] at hleft
  rw [hC22] at hright
  refine ⟨H, z, b, by omega, by omega, ?_⟩
  refine ⟨?_, ?_, ?_, p.widths, cut_demand p, ?_⟩
  · change 3 - C 1 = 3
    rw [hC1, sub_zero]
  · change 66 - C 22 = 71 - H
    omega
  · intro x hx
    have hp := pointwise x hx
    change comparison x ≤ 89 * ((x : Int) * H - 23 * C x) at hp
    have heq : 2047 * z x - (comparison x + 89 * (69 - H) * (x : Int)) =
        89 * ((x : Int) * H - 23 * C x) - comparison x := by
      dsimp only [z, shiftedPotential, H, C]
      ring
    unfold lowerBound
    omega
  · intro x y hx hxy hy hover
    have hcount := (p.window x y hx hxy hy hover).trans (min_le_left _ _)
    have hpot := potential_window c x y hx hxy
    dsimp only [z, shiftedPotential]
    rw [Nat.cast_sub (by omega : 1 ≤ x), Nat.cast_add]
    omega

private abbrev ForcesWidth (H : Int) (x : Nat) (u : Int) (q : Nat) : Prop :=
  ∀ w : Fin 12, w.val ≤ x → x + w.val ≤ 23 →
    demand w.val ≤ 2 * u - lowerBound H (x - step w.val) - lowerBound H (x + step w.val) →
    w.val = q

private def leftUpper (H : Int) (x : Nat) (u : Int) (w : Nat) : Int :=
  2 * u - lowerBound H (x + step w) - demand w

private def rightUpper (H : Int) (x : Nat) (u : Int) (w : Nat) : Int :=
  2 * u - lowerBound H (x - step w) - demand w

/-- Filter the actual width using the row and propagate upper bounds to both neighbors. -/
private lemma force_row {H : Int} {z : Nat → Int} {b : Nat → Nat}
    (p : Profile H z b) {x : Nat} {u : Int} {q : Nat} (check : ForcesWidth H x u q)
    (hx : 0 < x) (hx' : x < 23) (hu : z x ≤ u) :
    b x = q ∧ z (x - step q) ≤ leftUpper H x u q ∧
      z (x + step q) ≤ rightUpper H x u q := by
  have hw := p.widths x (by omega)
  have hs := step_bounds hx hx' hw.1 hw.2
  have ht := p.triangular x hx hx'
  have hl := p.lower (x - step (b x)) (by omega)
  have hr := p.lower (x + step (b x)) hs.2
  have hrow : demand (b x) ≤
      2 * u - lowerBound H (x - step (b x)) - lowerBound H (x + step (b x)) := by omega
  have hq : b x = q := check ⟨b x, by omega⟩ hw.1 hw.2 hrow
  rw [hq] at ht hl hr
  refine ⟨hq, ?_, ?_⟩
  · unfold leftUpper
    omega
  · unfold rightUpper
    omega

private def endpoint (j : Fin 2) : Int := 57 + (j.val : Int)

private abbrev PassRight (H : Int) (x : Nat) (u : Int) (w : Nat) (v : Int) : Prop :=
  ForcesWidth H x u w ∧ rightUpper H x u w ≤ v

private abbrev PassLeft (H : Int) (x : Nat) (u : Int) (w : Nat) (v : Int) : Prop :=
  ForcesWidth H x u w ∧ leftUpper H x u w ≤ v

/-- The same six rows apply at both endpoints. Each check includes the bound passed forward. -/
private theorem shared_rows : ∀ j : Fin 2,
    PassRight (endpoint j) 1 3 1 5 ∧
    PassRight (endpoint j) 2 5 2 8 ∧
    PassRight (endpoint j) 4 8 4 12 ∧
    PassLeft (endpoint j) 22 (71 - endpoint j) 1 (72 - endpoint j) ∧
    PassLeft (endpoint j) 21 (72 - endpoint j) 2 (73 - endpoint j) ∧
    PassLeft (endpoint j) 19 (73 - endpoint j) 4 (73 - endpoint j) := by
  intro j
  have hval : j.val = 0 ∨ j.val = 1 := by
    have hj := j.isLt
    omega
  have hj : j = 0 ∨ j = 1 := hval.imp (fun h => Fin.ext h) (fun h => Fin.ext h)
  rcases hj with rfl | rfl <;>
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    decide

private lemma shared_bounds (j : Fin 2) {z : Nat → Int} {b : Nat → Nat}
    (p : Profile (endpoint j) z b) :
    b 4 = 4 ∧ z 4 ≤ 8 ∧ z 8 ≤ 12 ∧ b 19 = 4 ∧
      z 19 ≤ 73 - endpoint j ∧ z 15 ≤ 73 - endpoint j := by
  obtain ⟨r1, r2, r4, r22, r21, r19⟩ := shared_rows j
  have hz2 : z 2 ≤ 5 :=
    (force_row p r1.1 (by decide) (by decide) p.atOne.le).2.2.trans r1.2
  have hz4 : z 4 ≤ 8 :=
    (force_row p r2.1 (by decide) (by decide) hz2).2.2.trans r2.2
  obtain ⟨hb4, _, hz8⟩ := force_row p r4.1 (by decide) (by decide) hz4
  have hz21 : z 21 ≤ 72 - endpoint j :=
    (force_row p r22.1 (by decide) (by decide) p.atTwentyTwo.le).2.1.trans r22.2
  have hz19 : z 19 ≤ 73 - endpoint j :=
    (force_row p r21.1 (by decide) (by decide) hz21).2.1.trans r21.2
  obtain ⟨hb19, hz15, _⟩ := force_row p r19.1 (by decide) (by decide) hz19
  exact ⟨hb4, hz4, hz8.trans r4.2, hb19, hz19, hz15.trans r19.2⟩

private lemma close_window {H : Int} {z : Nat → Int} {b : Nat → Nat}
    (p : Profile H z b) (x y : Nat) (ux uy : Int)
    (hx : 0 < x) (hy : y < 23) (hlen : y = x + 11)
    (hux : z x ≤ ux) (huy : z y ≤ uy) (hover : y - x < b x + b y)
    (hslope : ux - lowerBound H (x - 1) + uy - lowerBound H (y + 1) ≤ 1) : False := by
  have hw := p.window x y hx (by omega) hy hover
  have hl := p.lower (x - 1) (by omega)
  have hr := p.lower (y + 1) (by omega)
  have hgap : y - x = 11 := by omega
  rw [hgap] at hw
  omega

private theorem terminal_row_57 : ForcesWidth 57 8 12 8 := by decide

private theorem terminal_row_58 : ForcesWidth 58 15 15 8 := by decide

/-- No interval edge-coloring of order 23 has span 39. -/
theorem noColoring39 : IsEmpty (IntervalColoring.Coloring 23 39) := by
  refine ⟨?_⟩
  intro G
  obtain ⟨H, z, b, hHlo, hHhi, p⟩ := normalized_profile G
  have hcase : H = 57 ∨ H = 58 := by omega
  rcases hcase with rfl | rfl
  · obtain ⟨_, _, hz8, hb19, hz19, _⟩ := shared_bounds (0 : Fin 2) p
    have hb8 := (force_row p terminal_row_57 (by decide) (by decide) hz8).1
    exact close_window p 8 19 12 16 (by decide) (by decide) (by decide) hz8 hz19
      (by omega) (by decide)
  · obtain ⟨hb4, hz4, _, _, _, hz15⟩ := shared_bounds (1 : Fin 2) p
    have hb15 := (force_row p terminal_row_58 (by decide) (by decide) hz15).1
    exact close_window p 4 15 8 15 (by decide) (by decide) (by decide) hz4 hz15
      (by omega) (by decide)

end IntervalOrder23
