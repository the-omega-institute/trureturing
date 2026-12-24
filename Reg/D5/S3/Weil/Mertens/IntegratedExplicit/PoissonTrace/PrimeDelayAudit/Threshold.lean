import D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.PrimeDelayAudit.Threshold
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.PrimeDelayAudit.Threshold

open _root_.D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.PrimeDelayAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

private abbrev signature := SingleDependentReadout.signature Unit
  (fun _ => ℕ) (fun _ => Bool)

private def actual : Realization signature :=
  realize signature (fun _ _ p => decide (11 ≤ p)) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => false) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ (p : ℕ), p.Prime → (UniformInverseBound p ↔ r.readout () () p = true)

private theorem rejects_erasure : ¬ arena.Law erased := by
  intro claim
  have eleven := (prime_uniform_stability_iff (p := 11) (by decide)).2 (by decide)
  have bad := (claim 11 (by decide)).1 eleven
  change false = true at bad
  contradiction

def source : Registration arena (type_of% (@prime_uniform_stability_iff)) where
  actual := actual
  bridge := by
    change (∀ {p : ℕ}, p.Prime → (UniformInverseBound p ↔ 11 ≤ p)) ↔ _
    constructor
    · intro h p hp
      change UniformInverseBound p ↔ decide (11 ≤ p) = true
      simpa using h hp
    · intro h p hp
      have eq := h p hp
      change UniformInverseBound p ↔ decide (11 ≤ p) = true at eq
      simpa using eq
  variation := ⟨by
    intro p hp
    change UniformInverseBound p ↔ decide (11 ≤ p) = true
    simpa using prime_uniform_stability_iff hp, erased, rejects_erasure⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual erased rejects_erasure
  dependence := by
    rintro ⟨⟩
    exact ⟨(),2,11,by decide⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@prime_uniform_stability_iff) (Realization signature) Unit Unit where
  unitName := `D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.PrimeDelayAudit.Threshold.prime_uniform_stability_iff.audit
  realizationName := `Reg.D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.PrimeDelayAudit.Threshold.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ p => decide (11 ≤ p)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.PrimeDelayAudit.Threshold
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.PrimeDelayAudit.Threshold
