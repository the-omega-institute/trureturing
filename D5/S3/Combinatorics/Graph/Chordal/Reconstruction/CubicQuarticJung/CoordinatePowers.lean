/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/CubicQuarticJung/CoordinatePowers
   generality: G
   mirror-B: none(waiver:covered-by-cubic-and-quartic-schatten-exact-separation-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Powered coordinate distances and maxima of finite Jung costs. -/

import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.LpHullGap.SignProjection

/-! # Finite Jung costs -/

namespace SimpleGraph.CubicQuarticJung

open LpHullGap (CoordinateSpace)
open scoped ENNReal

noncomputable section

scoped instance coordinateThreeExponent : Fact (1 ≤ ENNReal.ofReal (3 : ℝ)) :=
  ⟨by norm_num⟩

scoped instance coordinateSixExponent : Fact (1 ≤ ENNReal.ofReal (6 : ℝ)) :=
  ⟨by norm_num⟩

/-- The maximum ordered pair cost of a nonempty list. The empty list has cost zero. -/
def finiteDiameter {E : Type*} {k : ℕ} (cost : E → E → ℝ) (X : Fin k → E) : ℝ := by
  classical
  exact if h : Nonempty (Fin k) then
    letI := h
    Finset.univ.sup' Finset.univ_nonempty (fun p : Fin k × Fin k => cost (X p.1) (X p.2))
  else 0

/-- The maximum site cost at a center. The empty list has cost zero. -/
def finiteRadius {E : Type*} {k : ℕ} (cost : E → E → ℝ) (X : Fin k → E) (z : E) : ℝ := by
  classical
  exact if h : Nonempty (Fin k) then
    letI := h
    Finset.univ.sup' Finset.univ_nonempty (fun i => cost (X i) z)
  else 0

theorem pair_le_finiteDiameter {E : Type*} {k : ℕ}
    (cost : E → E → ℝ) (X : Fin k → E) (i j : Fin k) :
    cost (X i) (X j) ≤ finiteDiameter cost X := by
  rw [finiteDiameter, dif_pos ⟨i⟩]
  exact Finset.le_sup' (fun p : Fin k × Fin k => cost (X p.1) (X p.2)) (Finset.mem_univ (i, j))

theorem site_le_finiteRadius {E : Type*} {k : ℕ}
    (cost : E → E → ℝ) (X : Fin k → E) (z : E) (i : Fin k) :
    cost (X i) z ≤ finiteRadius cost X z := by
  rw [finiteRadius, dif_pos ⟨i⟩]
  exact Finset.le_sup' (fun j => cost (X j) z) (Finset.mem_univ i)

theorem finiteDiameter_eq_of_equidistant {E : Type*} {k : ℕ} {cost : E → E → ℝ}
    {X : Fin k → E} {D : ℝ} (hk : 2 ≤ k) (hD : 0 ≤ D) (hzero : ∀ x, cost x x = 0)
    (hpair : ∀ i j, i ≠ j → cost (X i) (X j) = D) :
    finiteDiameter cost X = D := by
  let i : Fin k := ⟨0, by omega⟩
  let j : Fin k := ⟨1, by omega⟩
  have hij : i ≠ j := fun h => by simpa [i, j] using congrArg Fin.val h
  refine le_antisymm ?_ ((hpair i j hij).symm.trans_le (pair_le_finiteDiameter cost X i j))
  rw [finiteDiameter, dif_pos ⟨i⟩]
  refine Finset.sup'_le _ _ fun p _ => ?_
  by_cases h : p.1 = p.2
  · rw [h, hzero]
    exact hD
  · exact (hpair _ _ h).le

/-- Summing the powered scalar distances gives the powered real coordinate norm. -/
theorem coordinateDistPow_eq_norm_pow {p d : ℕ}
    (hp : 0 < p) (x y : CoordinateSpace p d) :
    (∑ t : Fin d, |x t - y t| ^ p) = ‖x - y‖ ^ p := by
  have h := LpHullGap.coordinate_norm_rpow (p := (p : ℝ)) (by exact_mod_cast hp) (x - y)
  simpa only [Real.rpow_natCast, PiLp.sub_apply] using h.symm

end

end SimpleGraph.CubicQuarticJung
