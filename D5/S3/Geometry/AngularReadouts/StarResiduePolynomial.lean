/- GID: D5/S3/Geometry/AngularReadouts/StarResiduePolynomial
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/StarResiduePolynomial
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The normalized residue-witness polynomial is multilinear in nine variables per original leaf, has total degree at most the number of leaves, and specializes to every successful width-two evaluation. -/
import D5.S3.Geometry.AngularReadouts.StarWidthTwoWindows

namespace D5.S3.Geometry.AngularReadouts.StarResiduePolynomial
open MixedStarGaps StarQuotientWeights MvPolynomial
set_option autoImplicit false
variable {n : ℕ}
abbrev Poly (n : ℕ) := MvPolynomial (Fin n × Fin 9) ℚ

open scoped Classical in
noncomputable def polynomial {V : Type} [Fintype V] [DecidableEq V] (qs : List (Check V)) : MvPolynomial (V × Fin 9) ℚ :=
  ∑ c : Original qs, ∏ i, X (i,c.val i)

theorem degree (qs : List (Check (Fin n))) : (polynomial qs).totalDegree ≤ n := by
  classical
  apply totalDegree_finsetSum_le
  intro c _
  exact (totalDegree_finsetProd ..).trans (by simp [totalDegree_X])

theorem multilinear (qs : List (Check (Fin n))) (i : Fin n) (x : Fin 9) :
    (polynomial qs).degreeOf (i,x) ≤ 1 := by
  classical
  apply (degreeOf_sum_le ..).trans
  apply Finset.sup_le
  intro c _
  apply (degreeOf_prod_le ..).trans
  have bound (j : Fin n) : ((X (j,c.val j) : Poly n).degreeOf (i,x)) ≤ if i=j then 1 else 0 := by
    rw [degreeOf_X]
    split <;> split <;> simp_all
  exact (Finset.sum_le_sum (fun j _ => bound j)).trans (by simp)

theorem evaluates (qs : List (Check (Fin n))) (w : Fin n → Fin 9 → ℚ) (s : ℚ)
    (ok : StarWidthTwoWindows.compute qs w = some s) :
    MvPolynomial.eval (fun p => w p.1 p.2) (polynomial qs) = s := by
  classical
  rw [StarWidthTwoWindows.weighted qs w s ok]
  simp [polynomial,map_sum,map_prod]

end D5.S3.Geometry.AngularReadouts.StarResiduePolynomial
