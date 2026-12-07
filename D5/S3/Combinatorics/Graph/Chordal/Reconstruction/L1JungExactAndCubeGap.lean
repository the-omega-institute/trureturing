/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/L1JungExactAndCubeGap
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Chordal/Reconstruction/L1JungExactAndCubeGap
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact Jung constants in dimensions eight and nine and cubic savings in even dimension. -/

import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.L1JungGap.ChordalTransfer
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.L1JungGap.DimTenBound
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.L1JungGap.EvenDimCubeGap
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.L1JungGap.SylvesterWitness

/-! # Exact ambient Jung constants and dimension-dependent savings in real ell-one -/

namespace SimpleGraph.L1JungGap

open LpHullGap (CoordinateSpace)

local instance jungMainExponent : Fact (1 ≤ ENNReal.ofReal (1 : ℝ)) := ⟨by simp⟩

private theorem sylvester_lower {d : ℕ} (hd : 7 ≤ d) {r : ℝ} (hr : FiniteJungBound d r) :
    7 / 8 ≤ r := by
  classical
  obtain ⟨y, hdiam, _, hradius⟩ := exists_sylvester_cloud hd
  let s := Finset.univ.image y
  have hs : s.Nonempty := ⟨y 0, Finset.mem_image_of_mem y (Finset.mem_univ 0)⟩
  obtain ⟨c, hc⟩ := hr s hs (by
    intro a ha b hb
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
    by_cases h : i = j
    · subst j
      rw [sub_self, norm_zero]
      exact zero_le_one
    · exact (hdiam i j h).le)
  obtain ⟨i, hi⟩ := hradius c
  exact hi.trans (hc (y i) (Finset.mem_image_of_mem y (Finset.mem_univ i)))

/-- The sharp diameter-one radius bound for finite clouds in eight coordinates. -/
theorem finiteJungBound_eight_iff (r : ℝ) : FiniteJungBound 8 r ↔ 7 / 8 ≤ r := by
  refine ⟨sylvester_lower (by decide), fun hr s hs hdiam => ?_⟩
  obtain ⟨c, hc⟩ := (FiniteJungBound.of_le (by decide : 8 ≤ 9) finiteJungBound_nine) s hs hdiam
  exact ⟨c, fun y hy => (hc y hy).trans hr⟩

/-- The sharp diameter-one radius bound for finite clouds in nine coordinates. -/
theorem finiteJungBound_nine_iff (r : ℝ) : FiniteJungBound 9 r ↔ 7 / 8 ≤ r := by
  refine ⟨sylvester_lower (by decide), fun hr s hs hdiam => ?_⟩
  obtain ⟨c, hc⟩ := finiteJungBound_nine s hs hdiam
  exact ⟨c, fun y hy => (hc y hy).trans hr⟩

/-- The ambient Jung constant in dimension eight is exactly seven eighths. -/
theorem jungBound_eight_iff (r : ℝ) : JungBound 8 r ↔ 7 / 8 ≤ r :=
  (jungBound_iff_finiteJungBound r).trans (finiteJungBound_eight_iff r)

/-- The ambient Jung constant in dimension nine is exactly seven eighths. -/
theorem jungBound_nine_iff (r : ℝ) : JungBound 9 r ↔ 7 / 8 ≤ r :=
  (jungBound_iff_finiteJungBound r).trans (finiteJungBound_nine_iff r)

/-- In dimension ten the finite bounds range from the Sylvester lower witness
to the six-shore upper cap, which is strictly below seventeen nineteenths. -/
theorem finiteJungBound_ten_interval :
    FiniteJungBound 10 (25 / 28) ∧
      (∀ r, FiniteJungBound 10 r → 7 / 8 ≤ r) ∧ (25 / 28 : ℝ) < 17 / 19 :=
  ⟨finiteJungBound_ten, fun _ => sylvester_lower (by decide), by norm_num⟩

/-- The ambient Jung constant in dimension ten lies between seven eighths and twenty-five twenty-eighths. -/
theorem jungBound_ten :
    JungBound 10 (25 / 28) ∧ (∀ r, JungBound 10 r → 7 / 8 ≤ r) ∧
      (25 / 28 : ℝ) < 17 / 19 := by
  refine ⟨(jungBound_iff_finiteJungBound _).mpr finiteJungBound_ten, ?_, by norm_num⟩
  exact fun r hr => sylvester_lower (by decide) ((jungBound_iff_finiteJungBound r).mp hr)

/-- The cubic improvement in every even dimension with odd half-dimension at least seven. -/
theorem jungBound_even {h : ℕ} (hh : 7 ≤ h) (hodd : Odd h) :
    JungBound (2 * h) (evenJungCap h (1 / 10)) :=
  (jungBound_iff_finiteJungBound _).mpr (finiteJungBound_even_of_coefficient hh hodd (Or.inl rfl))

/-- The larger cubic coefficient applies for odd half-dimension at least thirteen. -/
theorem jungBound_even_sharp {h : ℕ} (hh : 13 ≤ h) (hodd : Odd h) :
    JungBound (2 * h) (evenJungCap h (1 / 4)) :=
  (jungBound_iff_finiteJungBound _).mpr
    (finiteJungBound_even_of_coefficient (by omega) hodd (Or.inr ⟨hh, rfl⟩))

section Chordal

open ChordalResidualExtension (Skew Triangle holonomy)

variable {V : Type*} [Finite V] {G : SimpleGraph V}

/-- The ambient bound in eight coordinates gives the stated uniform chordal cap. -/
theorem chordal_reconstruction_eight (hG : G.IsChordal) (g : V → V → CoordinateSpace 1 8)
    (hg : Skew g) (ht : ∀ x y z, Triangle G x y z → ‖holonomy g x y z‖ ≤ 1) :
    ∃ u : V → CoordinateSpace 1 8, ∀ x y, G.Adj x y → ‖g x y + u x - u y‖ ≤ 7 := by
  obtain ⟨u, hu⟩ := chordal_reconstruction_le_of_ambientJung hG (by norm_num) (by norm_num)
    ((finiteJungBound_eight_iff (7 / 8)).mpr le_rfl) g hg ht
  exact ⟨u, fun x y hxy => by norm_num at hu ⊢; exact hu x y hxy⟩

/-- The ambient bound in nine coordinates gives the stated uniform chordal cap. -/
theorem chordal_reconstruction_nine (hG : G.IsChordal) (g : V → V → CoordinateSpace 1 9)
    (hg : Skew g) (ht : ∀ x y z, Triangle G x y z → ‖holonomy g x y z‖ ≤ 1) :
    ∃ u : V → CoordinateSpace 1 9, ∀ x y, G.Adj x y → ‖g x y + u x - u y‖ ≤ 7 := by
  obtain ⟨u, hu⟩ := chordal_reconstruction_le_of_ambientJung hG (by norm_num) (by norm_num)
    ((finiteJungBound_nine_iff (7 / 8)).mpr le_rfl) g hg ht
  exact ⟨u, fun x y hxy => by norm_num at hu ⊢; exact hu x y hxy⟩

/-- The ambient bound in ten coordinates gives the stated uniform chordal cap. -/
theorem chordal_reconstruction_ten (hG : G.IsChordal) (g : V → V → CoordinateSpace 1 10)
    (hg : Skew g) (ht : ∀ x y z, Triangle G x y z → ‖holonomy g x y z‖ ≤ 1) :
    ∃ u : V → CoordinateSpace 1 10, ∀ x y, G.Adj x y → ‖g x y + u x - u y‖ ≤ 25 / 3 := by
  obtain ⟨u, hu⟩ := chordal_reconstruction_le_of_ambientJung hG (by norm_num) (by norm_num)
    finiteJungBound_ten_interval.1 g hg ht
  exact ⟨u, fun x y hxy => by norm_num at hu ⊢; exact hu x y hxy⟩

/-- Both cubic Jung bounds give chordal residual caps in their respective dimensions. -/
theorem chordal_reconstruction_even (hG : G.IsChordal) {h : ℕ} {κ : ℝ}
    (hh : 7 ≤ h) (hodd : Odd h) (hκ : κ = 1 / 10 ∨ 13 ≤ h ∧ κ = 1 / 4)
    (g : V → V → CoordinateSpace 1 (2 * h)) (hg : Skew g)
    (ht : ∀ x y z, Triangle G x y z → ‖holonomy g x y z‖ ≤ 1) :
    ∃ u : V → CoordinateSpace 1 (2 * h), ∀ x y, G.Adj x y →
      ‖g x y + u x - u y‖ ≤ evenJungCap h κ / (1 - evenJungCap h κ) := by
  have hj : JungBound (2 * h) (evenJungCap h κ) := by
    rcases hκ with rfl | ⟨hh', rfl⟩
    · exact jungBound_even hh hodd
    · exact jungBound_even_sharp hh' hodd
  let q := evenJungCap h κ
  have hf := (jungBound_iff_finiteJungBound q).mp hj
  have hq₀ : 0 ≤ q := by
    obtain ⟨c, hc⟩ := hf {0} (Finset.singleton_nonempty _) (by
      intro a ha b hb
      rw [Finset.mem_singleton] at ha hb
      subst a
      subst b
      simp)
    exact (norm_nonneg _).trans (hc 0 (Finset.mem_singleton_self _))
  have hq₁ : q < 1 := by
    have hh' : (7 : ℝ) ≤ h := by exact_mod_cast hh
    have hd : (0 : ℝ) < (h : ℝ) ^ 2 - h - 1 := by nlinarith
    have hκ' : 0 ≤ κ := by rcases hκ with rfl | ⟨_, rfl⟩ <;> norm_num
    have ha : 0 < ((h : ℝ) - 1) / (2 * ((h : ℝ) ^ 2 - h - 1)) :=
      div_pos (by linarith) (by positivity)
    have hb : 0 ≤ κ / (h : ℝ) ^ 3 := div_nonneg hκ' (by positivity)
    dsimp [q, evenJungCap]
    linarith
  exact chordal_reconstruction_le_of_ambientJung hG hq₀ hq₁ hf g hg ht

end Chordal

end SimpleGraph.L1JungGap
