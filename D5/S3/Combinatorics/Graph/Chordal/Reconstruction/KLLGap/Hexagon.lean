/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/Hexagon
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/Hexagon
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The hexagonal plane attains the limiting reconstruction lower bound four thirds on finite chordal graphs. -/

import OmegaBuild.Commands
import D5.S3.Combinatorics.Graph.Chordal.ThreeTreeBanachSharpBounds
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

compile_only_with_mathlib

/-! # Sharp lower bound in the hexagonal plane

The zero-sum subspace of three real coordinates carries the supremum norm.
The periodic path-power witness gives reconstruction bounds converging to
four thirds, within the subclass of chordal graphs of clique number at most four.
-/

namespace KLLChordalGap

open SimpleGraph

noncomputable section

private def planeEquiv : pathHexagon ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun x := (x.val 0, x.val 1)
  invFun p := ⟨![p.1, p.2, -p.1 - p.2], by
    change ∑ r : Fin 3, (![p.1, p.2, -p.1 - p.2] : Fin 3 → ℝ) r = 0
    rw [Fin.sum_univ_three]
    simp⟩
  left_inv x := by
    apply Subtype.ext
    funext r
    have hx : ∑ i : Fin 3, x.val i = 0 := x.property
    rw [Fin.sum_univ_three] at hx
    fin_cases r <;> simp
    linarith
  right_inv p := by
    simp
  map_add' x y := by rfl
  map_smul' c x := by rfl

/-- The existing zero-sum hexagonal space has real dimension two. -/
theorem finrank_pathHexagon : Module.finrank ℝ pathHexagon = 2 := by
  rw [planeEquiv.finrank_eq, Module.finrank_prod, Module.finrank_self]

/-- For every positive tolerance a finite chordal graph forces the residual
of every fit in a two-dimensional hexagonal normed space above the bound
four thirds minus that tolerance. -/
theorem kll_chordal_dim_two_tight {ε : ℝ} (hε : 0 < ε) :
    Module.finrank ℝ pathHexagon = 2 ∧
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (g : Fin n → Fin n → pathHexagon),
      G.IsChordal ∧
      (∀ i j, g j i = -g i j) ∧
      (∀ i j k, G.Adj i j → G.Adj j k → G.Adj i k →
        ‖g i j + g j k + g k i‖ ≤ 1) ∧
      ∀ u : Fin n → pathHexagon, ∃ x y, G.Adj x y ∧
        (4 / 3 : ℝ) - ε < ‖g x y + u x - u y‖ := by
  obtain ⟨m, hm⟩ := exists_nat_gt (16 / ε)
  have hmpos : (0 : ℝ) < (m : ℝ) :=
    (div_pos (by norm_num) hε).trans hm
  have hm1 : 1 ≤ m := by exact_mod_cast hmpos
  have hprod := (div_lt_iff₀ hε).mp hm
  have hstrict : (4 / 3 : ℝ) - ε < (4 * m : ℝ) / (3 * m + 4) := by
    apply (lt_div_iff₀ (by positivity : 0 < (3 * m + 4 : ℝ))).mpr
    nlinarith only [hprod, mul_pos hε (show (0 : ℝ) < 4 by norm_num)]
  obtain ⟨g, hg, hc, hl⟩ := pathPowerThree_banach_lower_four_thirds m hm1
  obtain ⟨l, r, _, h, hi⟩ := BanachPathPower.pathPower_isIntervalGraph (3 * m + 3) 3
  have hChordal := (intervalGraph_isChordal_and_two_approximate_gain_potential
    (H := Multiplicative ℝ) l r h hi (fun _ _ => 1) 0 le_rfl (by simp) (by simp)).1
  refine ⟨finrank_pathHexagon, 3 * m + 3, pathPowerThree (3 * m + 3), g, hChordal, hg, ?_, ?_⟩
  · intro i j k hij hjk hik
    rw [hg i k]
    exact (by simpa only [sub_eq_add_neg] using hc i j k hij hjk hik)
  · intro u
    obtain ⟨x, y, hxy, hbound⟩ := hl u
    refine ⟨x, y, hxy, hstrict.trans_le ?_⟩
    have heq : g x y - (u y - u x) = g x y + u x - u y := by abel
    rw [← heq]
    exact hbound

#print axioms finrank_pathHexagon
#print axioms kll_chordal_dim_two_tight

end

end KLLChordalGap
