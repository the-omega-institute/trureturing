/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/TableTaylor
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Table Taylor for the cancelling-ray coefficient proof. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.CoefficientTable
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.CheckableTaylor

namespace NymanTaylor

def CheckableTaylor.materialize {dimension n : ℕ} (a : CheckableTaylor (Fin dimension) n) :
    CheckableTaylor (Fin dimension) n where
  expression := a.expression
  enclosure := a.enclosure.map fun I => I.materialize (monomialList dimension n)
  sound J hJ := by
    obtain ⟨I, hI, rfl⟩ := Option.map_eq_some_iff.mp hJ
    exact JetBounds.materialize_sound _ mem_monomialList (a.sound I hI)

set_option maxRecDepth 4096 in
example : (monomialList 4 5).length = 70 := by decide

end NymanTaylor
