/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/AlgebraicPolarNodes
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Algebraic Polar Nodes for the cancelling-ray coefficient proof. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Taylor.Coefficient

open Real
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapWeakGap
open MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Quadrature

noncomputable section

namespace NymanTaylor

def nodeCoefficientInDirection (rho k s slope : ℝ) (v : ℝ × ℝ) (β w : ℝ) : ℝ :=
  let r := √(contactLevel rho)
  let c := rayMixedPolynomial rho k s slope (r • v) v 0
  let g := raySeparationPolynomial rho k s slope (r • v) v 0
  let F := (polarCutoffSeries (rayEnergyPolynomial rho k s slope (r • v) v 0)
    (faceLevelSeries rho k s slope) (c.eval 0) (g.eval 0) β).truncTotal 3
  let base := (r*w) • v
  let C := radialScalePolynomial w (rayMixedPolynomial rho k s slope base v 0)
  let G := radialScalePolynomial w (raySeparationPolynomial rho k s slope base v 0)
  let A := (polarWeightSeries C G (G.eval 0) r
    (4*w/(√(5*anchorScaleCoefficient rho 1)*√(radialCoefficient rho rho 1)))).truncTotal 3
  let f (i j : ℕ) := F.coeff (exponent i j)
  let a (i j : ℕ) := A.coeff (exponent i j)
  let b₁ := -f 1 0/(2*r)
  let b₂ := -(f 2 0+f 1 1*b₁+b₁^2)/(2*r)
  a 2 0+a 1 1*b₁+a 0 2*b₁^2+a 0 1*b₂

private theorem nodeCoefficientInDirection_polar (rho k s slope θ β w : ℝ) :
    nodeCoefficientInDirection rho k s slope (polarDirection rho θ) β w =
      nodeQuadraticCoefficient rho k s slope θ β w := rfl

def algebraicReflectedNode (rho k s slope c : ℝ) : ℝ :=
  let d := c/√(5*anchorScaleCoefficient rho 1)
  let z := √(1-c^2)/√(radialCoefficient rho rho 1)
  let L (v : ℝ × ℝ) :=
    (125/216)*nodeCoefficientInDirection rho k s slope v (√(1/3)) (3/5)+
      (1/8)*nodeCoefficientInDirection rho k s slope v (√(1/3)) 1
  (L (d,z)-L (d,-z))/√(1-c^2)

private theorem algebraicReflectedNode_eq (rho k s slope : ℝ) {c : ℝ}
    (hc₁ : -1 ≤ c) (hc₂ : c ≤ 1) :
    let L (θ : ℝ) := (125/216)*nodeQuadraticCoefficient rho k s slope θ (√(1/3)) (3/5)+
      (1/8)*nodeQuadraticCoefficient rho k s slope θ (√(1/3)) 1
    (L (arccos c)-L (-arccos c))/√(1-c^2) = algebraicReflectedNode rho k s slope c := by
  intro L
  simp only [L, ← nodeCoefficientInDirection_polar, algebraicReflectedNode, polarDirection,
    cos_neg, sin_neg, cos_arccos hc₁ hc₂, sin_arccos, neg_div]

theorem reducedQuadraticCoefficient_eq_algebraic (rho k s slope : ℝ) :
    let R := algebraicReflectedNode rho k s slope
    let cₛ := √smallNodeSquared
    let cₗ := √largeNodeSquared
    reducedQuadraticCoefficient rho k s slope =
      smallWeight*(R (-cₛ)+R cₛ)+largeWeight*(R (-cₗ)+R cₗ) := by
  intro R cs cl
  have hRadical : √(6/5 : ℝ) ≤ 2 := (sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩
  have hs : cs ≤ 1 := (sqrt_le_iff).2 ⟨by norm_num,
    by unfold smallNodeSquared; linarith [sqrt_nonneg (6/5 : ℝ)]⟩
  have hl : cl ≤ 1 := (sqrt_le_iff).2 ⟨by norm_num,
    by unfold largeNodeSquared; linarith⟩
  have hs' : -1 ≤ cs := by linarith [sqrt_nonneg smallNodeSquared]
  have hl' : -1 ≤ cl := by linarith [sqrt_nonneg largeNodeSquared]
  have hns : -1 ≤ -cs := by linarith
  have hns' : -cs ≤ 1 := by linarith
  have hnl : -1 ≤ -cl := by linarith
  have hnl' : -cl ≤ 1 := by linarith
  unfold reducedQuadraticCoefficient
  change _ = smallWeight*(algebraicReflectedNode rho k s slope (-cs)+
    algebraicReflectedNode rho k s slope cs)+largeWeight*(algebraicReflectedNode rho k s slope (-cl)+
    algebraicReflectedNode rho k s slope cl)
  rw [← algebraicReflectedNode_eq rho k s slope hns hns',
    ← algebraicReflectedNode_eq rho k s slope hs' hs,
    ← algebraicReflectedNode_eq rho k s slope hnl hnl',
    ← algebraicReflectedNode_eq rho k s slope hl' hl]


end NymanTaylor
