/- GID: D5/S3/Analytic/PetojevicTamura/Selberg/SelbergEnd
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Selberg End. -/

-- Mathematical precedent: GoldbachLean (Steve Hubbard).
-- Source at https://github.com/sthubbar/goldbach-lean/tree/05fe86a4649a4bb2728244a8805ec6bbc822d250/entries/languascozaccagnini2012/LeanLab/
--   PNTPort/Selberg/AdditiveBlocksB.lean
-- Local composition uses the finite-zero and left-line suppliers in the selberg_sum_b route.
-- License and notice: docs/reports/third-party/goldbach-lean/.
module

public import D5.S3.Analytic.PetojevicTamura.Selberg.SelbergSupply
public import D5.S3.Analytic.PetojevicTamura.Selberg.SelbergZeros

namespace PetojevicTamura.SelbergPort

/-- The Selberg supplier from the remaining contour and zero-distribution estimates. -/
public theorem selbergSumBound_of_finiteZeroBounds
    (rh : RiemannHypothesis)
    (headCount : ZeroHeadCount) (finiteMean : FiniteZeroMeanBound)
    (decay : LeftLineDecay) (formula : LeftLineFormula) : SelbergSumBound :=
  let weights := summableWeights_of_headCount rh headCount
  selbergSumBound_of_zeroWindow_and_leftLine rh weights
    (zeroWindowMean_of_finiteBounds rh weights headCount finiteMean) decay formula

end PetojevicTamura.SelbergPort
