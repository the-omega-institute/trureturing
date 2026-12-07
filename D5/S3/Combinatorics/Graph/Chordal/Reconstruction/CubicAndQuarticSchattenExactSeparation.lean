/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/CubicAndQuarticSchattenExactSeparation
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Chordal/Reconstruction/CubicAndQuarticSchattenExactSeparation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp cubic and five-point quartic real Jung bounds and the common four-dimensional Schatten witness. -/

import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicQuarticJung.RealL3Exact
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicQuarticJung.RealL4FivePoint
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicQuarticJung.RealL6Upper
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicQuarticJung.SchattenFourByFourWitness

/-! # Exact cubic and quartic Jung bounds and the two Schatten separations -/

namespace SimpleGraph.CubicAndQuarticSchattenExactSeparation

open LpHullGap (CoordinateSpace)
open CubicQuarticJung
open scoped CubicQuarticJung QuarticJung

noncomputable section

/-- The sharp cubic radius bound for every finite real coordinate dimension and list size. -/
theorem real_l3_upper {k d : ℕ} (hk : 2 ≤ k) (X : Fin k → CoordinateSpace 3 d) :
    ∃ z : CoordinateSpace 3 d, ∀ i,
      ‖X i - z‖ ^ 3 ≤ ((k : ℝ) - 1) / (2 * ((k : ℝ) + 2)) *
        finiteDiameter (fun x y => ‖x - y‖ ^ 3) X :=
  CubicQuarticJung.real_l3_upper hk X

/-- The ordered-pair cloud attains the sharp cubic bound at every list size. -/
theorem real_l3_attainment {k : ℕ} (hk : 2 ≤ k) :
    ∃ X : Fin k → CoordinateSpace 3 (k * (k - 1)),
      (∀ i, ‖X i‖ ^ 3 = 2 * ((k : ℝ) - 1)) ∧
      (∀ i j, i ≠ j → ‖X i - X j‖ ^ 3 = 4 * ((k : ℝ) + 2)) ∧
      (∀ t, ∑ i, X i t * |X i t| = 0) ∧
      ∀ z, ((k : ℝ) - 1) / (2 * ((k : ℝ) + 2)) *
        finiteDiameter (fun x y => ‖x - y‖ ^ 3) X ≤
        finiteRadius (fun x y => ‖x - y‖ ^ 3) X z :=
  CubicQuarticJung.real_l3_attainment hk

/-- Every real five-site cloud has quartic radius power at most 2/11 of its diameter power. -/
theorem real_l4_five_point_upper {d : ℕ} (X : Fin 5 → CoordinateSpace 4 d) :
    ∃ z : CoordinateSpace 4 d, ∀ i,
      ‖X i - z‖ ^ 4 ≤ (2 / 11 : ℝ) * finiteDiameter (fun x y => ‖x - y‖ ^ 4) X :=
  CubicQuarticJung.real_l4_five_point_upper X

/-- The five-site quartic radius bound is attained in twenty real coordinates. -/
theorem real_l4_five_point_attainment :
    ∃ X : Fin 5 → CoordinateSpace 4 20,
      (∀ i, ‖X i‖ ^ 4 = 8) ∧
      (∀ i j, i ≠ j → ‖X i - X j‖ ^ 4 = 44) ∧
      (∀ t, ∑ i, (X i t) ^ 3 = 0) ∧
      ∀ z, (2 / 11 : ℝ) * finiteDiameter (fun x y => ‖x - y‖ ^ 4) X ≤
        finiteRadius (fun x y => ‖x - y‖ ^ 4) X z :=
  CubicQuarticJung.real_l4_five_point_attainment

/-- In every finite real coordinate dimension, four sites have sextic radius power
at most 3/64 of their diameter power. -/
theorem real_l6_four_point_upper {d : ℕ} (X : Fin 4 → CoordinateSpace 6 d) :
    ∃ z : CoordinateSpace 6 d, ∀ i,
      ‖X i - z‖ ^ 6 ≤ (3 / 64 : ℝ) * finiteDiameter (fun x y => ‖x - y‖ ^ 6) X :=
  CubicQuarticJung.real_l6_upper X

/-- The common integer witness gives the improved quartic Schatten separation. -/
theorem schatten4_four_by_four_lower :
    (∀ Z : Matrix4, (9 / 56 : ℝ) *
      finiteDiameter (fun a b => schatten4Pow (a - b)) schattenFourByFourSite ≤
      finiteRadius (fun a b => schatten4Pow (a - b)) schattenFourByFourSite Z) ∧
    (3 / 20 : ℝ) < 85153 / 532832 ∧ (85153 / 532832 : ℝ) < 9 / 56 := by
  refine ⟨fun Z => ?_, by norm_num, by norm_num⟩
  have hD : finiteDiameter (fun a b => schatten4Pow (a - b)) schattenFourByFourSite = 1792 :=
    finiteDiameter_eq_of_equidistant (by decide) (by norm_num) (by simp [schatten4Pow])
      schatten_four_by_four_cost4.2.1
  rw [hD, show (9 / 56 : ℝ) * 1792 = 288 by norm_num]
  exact schatten_four_by_four_cost4.2.2 Z

/-- The same integer witness strictly separates the sextic Schatten bound from
the dimension-independent real coordinate bound. -/
theorem schatten6_four_by_four_lower :
    (∀ Z : Matrix4, (27 / 416 : ℝ) *
      finiteDiameter (fun a b => schatten6Pow (a - b)) schattenFourByFourSite ≤
      finiteRadius (fun a b => schatten6Pow (a - b)) schattenFourByFourSite Z) ∧
    (3 / 64 : ℝ) < 27 / 416 := by
  refine ⟨fun Z => ?_, by norm_num⟩
  have hD : finiteDiameter (fun a b => schatten6Pow (a - b)) schattenFourByFourSite = 53248 :=
    finiteDiameter_eq_of_equidistant (by decide) (by norm_num) (by simp [schatten6Pow])
      schatten_four_by_four_cost6.2.1
  rw [hD, show (27 / 416 : ℝ) * 53248 = 3456 by norm_num]
  exact schatten_four_by_four_cost6.2.2 Z

end

end SimpleGraph.CubicAndQuarticSchattenExactSeparation
