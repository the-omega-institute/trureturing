/- GID: D5/S3/Combinatorics/Graph/Incidence/SignedK4Divergence
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Incidence/SignedK4Divergence
   mirror-E: none(waiver:registration-template-not-established)
   anchors: []
   utility: none
   digest: The sharp signed K4 divergence inequality and all permitted equality outputs. -/

import D5.S3.Fourier.CharacterSelection.SignedIncidenceTotalUnimodularity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Choose
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs

/-!
The six edges are 01, 02, 03, 12, 13, 23, with positive coefficients
directed from the smaller endpoint to the larger one. Divergence is incoming
minus outgoing mass, using the repository's integer signed incidence matrix.
The finite geometric lemma checks only the 729 edge assignments. Output
arithmetic is proved separately at one vertex and then summed, without
enumerating the 81 output vectors for every assignment.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.Incidence.SignedK4Divergence

open Finset
open D5.S3.Fourier.CharacterSelection.SignedIncidenceTotalUnimodularity

/-- The smaller endpoints of 01, 02, 03, 12, 13, 23. -/
def tail : Fin 6 → Fin 4 := ![0, 0, 0, 1, 1, 2]

/-- The larger endpoints in the same edge order. -/
def head : Fin 6 → Fin 4 := ![1, 2, 3, 2, 3, 3]

/-- Incoming minus outgoing signed edge mass. -/
def divergence (a : Fin 6 → ℤ) (v : Fin 4) : ℤ :=
  ∑ e, signedIncidence tail head v e * a e

/-- Support size, as an integer so that the slack has no truncated subtraction. -/
def wt {n : ℕ} (f : Fin n → ℤ) : ℤ := ∑ i, if f i = 0 then 0 else 1

/-- A unit flow from `s` to `t`, at the level of vertex divergence. -/
def root (s t v : Fin 4) : ℤ :=
  (if v = t then 1 else 0) - (if v = s then 1 else 0)

/-- Exactly the three edges of a triangle, leaving one vertex isolated. -/
def triangle (a : Fin 6 → ℤ) : Prop :=
  wt a = 3 ∧ ∃ z : Fin 4, ∀ e, tail e = z ∨ head e = z → a e = 0

/-- The five sharp configurations, including their complete output constraints.
The last configuration is the diamond with a source and sink of degree three. -/
def EqualityCases (a : Fin 6 → ℤ) (r : Fin 4 → ℤ) : Prop :=
  (a = 0 ∧ r = 0) ∨
  (wt a = 1 ∧ ∀ v, r v = 0 ∨ r v = 3 * divergence a v) ∨
  (triangle a ∧ divergence a = 0 ∧ r = 0) ∨
  (triangle a ∧ ∃ s t : Fin 4, s ≠ t ∧
    divergence a = (fun v => 2 * root s t v) ∧ r = (fun v => 3 * root s t v)) ∨
  (wt a = 5 ∧ ∃ s t : Fin 4, s ≠ t ∧
    divergence a = (fun v => 3 * root s t v) ∧ r = divergence a)

private def vertexCost (d : ℤ) : ℤ := min |d| (2 - |d|)

private def optimalOutput (d r : ℤ) : Prop :=
  (d = 0 ∧ r = 0) ∨
  (|d| = 1 ∧ (r = 0 ∨ r = 3 * d)) ∨
  (|d| = 2 ∧ 2 * r = 3 * d) ∨
  (|d| = 3 ∧ r = d)

private theorem vertex_arithmetic (d r : ℤ) (hd : -3 ≤ d ∧ d ≤ 3)
    (hr : r = -3 ∨ r = 0 ∨ r = 3) :
    vertexCost d ≤ |r - d| - (if r = 0 then 0 else 1) ∧
    (|r - d| - (if r = 0 then 0 else 1) = vertexCost d ↔ optimalOutput d r) := by
  obtain ⟨hlo, hhi⟩ := hd
  interval_cases d <;> rcases hr with rfl | rfl | rfl <;>
    norm_num [vertexCost, optimalOutput]

private def geometricShapes (a : Fin 6 → ℤ) : Prop :=
  a = 0 ∨ wt a = 1 ∨
  (triangle a ∧ divergence a = 0) ∨
  (triangle a ∧ ∃ s t : Fin 4, s ≠ t ∧
    divergence a = (fun v => 2 * root s t v)) ∨
  (wt a = 5 ∧ ∃ s t : Fin 4, s ≠ t ∧
    divergence a = (fun v => 3 * root s t v))

private def geometry (a : Fin 6 → ℤ) : Prop :=
  (∀ v, -3 ≤ divergence a v ∧ divergence a v ≤ 3) ∧
  (wt a = 1 → ∀ v, -1 ≤ divergence a v ∧ divergence a v ≤ 1) ∧
  (if a = 0 then 0 else 3) ≤ wt a + ∑ v, vertexCost (divergence a v) ∧
  (wt a + ∑ v, vertexCost (divergence a v) = (if a = 0 then 0 else 3) ↔
    geometricShapes a)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem geometry_codes : ∀ b₀ b₁ b₂ b₃ b₄ b₅ : Fin 3,
    geometry ![(b₀ : ℤ) - 1, (b₁ : ℤ) - 1, (b₂ : ℤ) - 1,
      (b₃ : ℤ) - 1, (b₄ : ℤ) - 1, (b₅ : ℤ) - 1] := by
  unfold geometry geometricShapes triangle
  decide

private theorem edge_geometry (a : Fin 6 → ℤ)
    (ha : ∀ e, a e = -1 ∨ a e = 0 ∨ a e = 1) : geometry a := by
  have hex (e : Fin 6) : ∃ b : Fin 3, a e = (b : ℤ) - 1 := by
    rcases ha e with h | h | h
    · exact ⟨0, by simpa using h⟩
    · exact ⟨1, by simpa using h⟩
    · exact ⟨2, by simpa using h⟩
  choose b hb using hex
  have heq : a = ![(b 0 : ℤ) - 1, (b 1 : ℤ) - 1, (b 2 : ℤ) - 1,
      (b 3 : ℤ) - 1, (b 4 : ℤ) - 1, (b 5 : ℤ) - 1] := by
    funext e
    fin_cases e <;> simpa using hb _
  rw [heq]
  exact geometry_codes _ _ _ _ _ _

private theorem optimal_zero (r : ℤ) : optimalOutput 0 r ↔ r = 0 := by
  simp [optimalOutput]

private theorem optimal_one (d r : ℤ) (hd : -1 ≤ d ∧ d ≤ 1) :
    optimalOutput d r ↔ r = 0 ∨ r = 3 * d := by
  obtain ⟨hlo, hhi⟩ := hd
  interval_cases d <;> simp [optimalOutput]

private theorem optimal_two (s t v : Fin 4) (r : ℤ) :
    optimalOutput (2 * root s t v) r ↔ r = 3 * root s t v := by
  simp only [root]
  split_ifs <;> norm_num [optimalOutput] <;> omega

private theorem optimal_three (s t v : Fin 4) (r : ℤ) :
    optimalOutput (3 * root s t v) r ↔ r = 3 * root s t v := by
  simp only [root]
  split_ifs <;> norm_num [optimalOutput]

private theorem shapes_outputs (a : Fin 6 → ℤ) (r : Fin 4 → ℤ) (hg : geometry a) :
    geometricShapes a ∧ (∀ v, optimalOutput (divergence a v) (r v)) ↔
      EqualityCases a r := by
  have hzero : divergence (0 : Fin 6 → ℤ) = 0 := by
    funext v
    simp [divergence]
  constructor
  · rintro ⟨hs, ho⟩
    rcases hs with h | h | ⟨ht, hd⟩ | ⟨ht, s, t, hst, hd⟩ | ⟨hw, s, t, hst, hd⟩
    · refine Or.inl ⟨h, ?_⟩
      funext v
      exact (optimal_zero _).mp (by simpa [h, hzero] using ho v)
    · exact Or.inr (Or.inl ⟨h, fun v => (optimal_one _ _ (hg.2.1 h v)).mp (ho v)⟩)
    · refine Or.inr (Or.inr (Or.inl ⟨ht, hd, ?_⟩))
      funext v
      exact (optimal_zero _).mp (by simpa [hd] using ho v)
    · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨ht, s, t, hst, hd, ?_⟩)))
      funext v
      exact (optimal_two s t v _).mp (by simpa [hd] using ho v)
    · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨hw, s, t, hst, hd, ?_⟩)))
      funext v
      simpa [hd] using (optimal_three s t v _).mp (by simpa [hd] using ho v)
  · intro he
    rcases he with ⟨ha, hr⟩ | ⟨hw, hr⟩ | ⟨ht, hd, hr⟩ |
      ⟨ht, s, t, hst, hd, hr⟩ | ⟨hw, s, t, hst, hd, hr⟩
    · refine ⟨Or.inl ha, ?_⟩
      intro v
      simp [ha, hr, hzero, optimalOutput]
    · exact ⟨Or.inr (Or.inl hw), fun v => (optimal_one _ _ (hg.2.1 hw v)).mpr (hr v)⟩
    · refine ⟨Or.inr (Or.inr (Or.inl ⟨ht, hd⟩)), ?_⟩
      intro v
      simp [hd, hr, optimalOutput]
    · refine ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨ht, s, t, hst, hd⟩))), ?_⟩
      intro v
      rw [hd, hr]
      exact (optimal_two s t v _).mpr rfl
    · refine ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨hw, s, t, hst, hd⟩))), ?_⟩
      intro v
      rw [hd, hr, hd]
      exact (optimal_three s t v _).mpr rfl

/-- For every ternary signed K4 edge row `a`, and every output row `r` in
`{-3,0,3}`, put `X = r - divergence a`. Then
`wt(a) + ‖X‖₁ ≥ 3*[a ≠ 0] + wt(r)`. Equality holds exactly for the five
configurations in `EqualityCases`, with all their output restrictions.
No zero-sum assumption on `r` is imposed. -/
theorem signed_k4_divergence (a : Fin 6 → ℤ) (r : Fin 4 → ℤ)
    (ha : ∀ e, a e = -1 ∨ a e = 0 ∨ a e = 1)
    (hr : ∀ v, r v = -3 ∨ r v = 0 ∨ r v = 3) :
    let X := r - divergence a
    (if a = 0 then 0 else 3) + wt r ≤ wt a + ∑ v, |X v| ∧
    (wt a + ∑ v, |X v| = (if a = 0 then 0 else 3) + wt r ↔
      EqualityCases a r) := by
  dsimp only
  have hg := edge_geometry a ha
  let gap : Fin 4 → ℤ := fun v =>
    |r v - divergence a v| - (if r v = 0 then 0 else 1) - vertexCost (divergence a v)
  have hn (v : Fin 4) : 0 ≤ gap v := by
    have h := (vertex_arithmetic _ _ (hg.1 v) (hr v)).1
    dsimp [gap]
    omega
  have hsum : 0 ≤ ∑ v, gap v := Finset.sum_nonneg (fun v _ => hn v)
  have hid : wt a + ∑ v, |(r - divergence a) v| =
      wt r + (wt a + ∑ v, vertexCost (divergence a v)) + ∑ v, gap v := by
    simp only [gap, wt, Pi.sub_apply, Finset.sum_sub_distrib]
    omega
  have heq : (wt a + ∑ v, |(r - divergence a) v| =
      (if a = 0 then 0 else 3) + wt r) ↔
      geometricShapes a ∧ ∀ v, optimalOutput (divergence a v) (r v) := by
    constructor
    · intro h
      have hgeom : wt a + ∑ v, vertexCost (divergence a v) =
          (if a = 0 then 0 else 3) := by have := hg.2.2.1; omega
      have hz : ∑ v, gap v = 0 := by omega
      refine ⟨hg.2.2.2.mp hgeom, ?_⟩
      intro v
      have hle : gap v ≤ ∑ u, gap u :=
        Finset.single_le_sum (fun u _ => hn u) (Finset.mem_univ v)
      have hv : |r v - divergence a v| - (if r v = 0 then 0 else 1) =
          vertexCost (divergence a v) := by have := hn v; dsimp [gap] at *; omega
      exact (vertex_arithmetic _ _ (hg.1 v) (hr v)).2.mp hv
    · rintro ⟨hs, ho⟩
      have hgeom := hg.2.2.2.mpr hs
      have hz : ∑ v, gap v = 0 := by
        apply Finset.sum_eq_zero
        intro v _
        have hv := (vertex_arithmetic _ _ (hg.1 v) (hr v)).2.mpr (ho v)
        dsimp [gap]
        omega
      omega
  exact ⟨by have := hg.2.2.1; omega, heq.trans (shapes_outputs a r hg)⟩

end D5.S3.Combinatorics.Graph.Incidence.SignedK4Divergence
