import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Arith.Robin.Analytic.LcmPowerEndpointRH
import Reg.Support.DependentFamily

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Arith.Robin.Analytic.LcmPowerEndpointExpansion

namespace Reg.D5.S3.Arith.Robin.Analytic.LcmPowerEndpointRH

abbrev signature : Signature where
  Params := Unit
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ m => sigmaKappa (3 / 2) (Nat.lcmUpto m))
    (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ _hRH : RiemannHypothesis,
    ∃ M₀ : ℕ, 3 ≤ M₀ ∧ ∀ m : ℕ, M₀ ≤ m →
      (Real.exp Real.eulerMascheroniConstant * (Nat.lcmUpto m : ℝ) *
        Real.log (Real.log (Nat.lcmUpto m : ℝ))) ^ (3 / 2 : ℝ) /
          (riemannZeta ((3 / 2 : ℝ) : ℂ)).re < R.readout () () m

theorem actual_law : arena.Law actual :=
  @_root_.D5.S3.Arith.Robin.Analytic.LcmPowerEndpointRH.result

theorem source_bridge :
    (type_of% @_root_.D5.S3.Arith.Robin.Analytic.LcmPowerEndpointRH.result) ↔
      arena.Law actual := Iff.rfl

/-- Refuting any alternative for this exact conditional law entails RH. -/
theorem variation_requires_rh :
    (∃ R : Realization signature, ¬ arena.Law R) → RiemannHypothesis := by
  classical
  rintro ⟨R, hR⟩
  by_contra hn
  apply hR
  intro hRH
  exact False.elim (hn hRH)

/- Applying `LcmPowerEndpointRH.result` to `_root_.riemannHypothesis` from
`D5.S3.Zeros.GRH` gives the actual endpoint inequality. The RH binder and empty
anchors are part of the literal audit contract. `variation_requires_rh` records
that rejection entails RH by vacuity under its negation. With RH supplied, a
rejected family must fail the eventual inequality. A lawful enrolled-template
readout, whole-family variation, sensitivity, actual observational dependence,
and current binding evidence are still required for registration. -/

end Reg.D5.S3.Arith.Robin.Analytic.LcmPowerEndpointRH
