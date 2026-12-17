/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FixedCapSubcritical/Term
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Integer coefficient triples and exponents for the subcritical determinant. -/

import Mathlib.Tactic

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapSubcriticalDeterminant

structure RootCoefficient where
  constant : ℤ
  linear : ℤ
  quadratic : ℤ
  deriving DecidableEq

structure Term where
  firstPower : ℕ
  secondPower : ℕ
  thirdPower : ℕ
  coefficient : RootCoefficient
  deriving DecidableEq

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapSubcriticalDeterminant
