/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/WindowTaylor
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Window Taylor for the cancelling-ray coefficient proof. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.TableBinomial
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.DegreeWindow

open Finset Finsupp

namespace NymanTaylor

structure WindowTaylor (dimension n : ℕ) where
  expression : TaylorExpression (Fin dimension)
  table : Option (List ((Fin dimension →₀ ℕ) × Bounds))
  sound : ∀ T, table = some T → JetBounds.Encloses (lookupCoefficient T) expression.series n

variable {dimension n : ℕ}

@[noinline] def WindowTaylor.pack (a : CheckableTaylor (Fin dimension) n) : WindowTaylor dimension n where
  expression := a.expression
  table := a.enclosure.map fun I => I.coefficientTable (monomialWindow dimension n)
  sound T hT := by
    obtain ⟨I, hI, rfl⟩ := Option.map_eq_some_iff.mp hT
    intro m hm
    rw [lookupCoefficient_eq_materialize]
    exact (JetBounds.materialize_sound _ (fun m hm => (mem_monomialWindow m).mpr hm) (a.sound I hI)) m hm

@[noinline] def WindowTaylor.unpack (a : WindowTaylor dimension n) : CheckableTaylor (Fin dimension) n where
  expression := a.expression
  enclosure := a.table.map fun T => lookupCoefficient T
  sound I hI := by
    obtain ⟨T, hT, rfl⟩ := Option.map_eq_some_iff.mp hI
    exact a.sound T hT


end NymanTaylor
