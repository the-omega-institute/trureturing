import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Arith.Robin.Primorial.SquareIndexPrimorialCriterion
import Reg.Support.SingleDependentReadout

/-! Source reconstruction for the signed primorial criterion. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter
open _root_.D5.S3.Arith.Robin.PrimorialRobinSlope
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace Reg.D5.S3.Arith.Robin.Primorial.SquareIndexPrimorialCriterion

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ j =>
    let p := (squareIndexPrime j : ℝ)
    p ^ 2 * Real.log p * slope (squareIndexPrime j)) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law R := ∀ {η : ℝ}, η = 1 ∨ η = -1 →
    (RiemannHypothesis ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j : ℕ in atTop,
      let p := (squareIndexPrime j : ℝ)
      η * R.readout () () j ≤ C * (Real.sqrt p * Real.log p ^ 2))

private theorem actual_law : arena.Law actual := by
  intro η hη
  exact riemannHypothesis_iff_sampledSlopeBound hη

end Reg.D5.S3.Arith.Robin.Primorial.SquareIndexPrimorialCriterion
