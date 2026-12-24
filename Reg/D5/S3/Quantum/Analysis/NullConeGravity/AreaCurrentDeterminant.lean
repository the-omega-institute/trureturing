import D5.S3.Quantum.Analysis.NullConeGravity.AreaCurrentDeterminant
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Tactic.NormNum

/-! Source-equivalent two-momentum current registration. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Quantum.Analysis.NullConeGravity.AreaCurrentDeterminant

open _root_.D5.S3.Quantum.Analysis.NullConeGravity.AreaCurrentDeterminant
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit
    (fun _ => MomentumPair) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ d => currentDeterminant d) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    let observe := R.readout () ()
    ∀ d : MomentumPair, 0 < d.mass → d.left ≠ d.right →
      let m := d.mass
      let k := d.left
      let l := d.right
      let A := dispersion m k
      let B := dispersion m l
      let d₁ := velocity m k
      let d₂ := velocity m l
      let c := secant m k l
      HasDerivAt (dispersion m) d₁ k ∧ HasDerivAt (dispersion m) d₂ l ∧
      (0 < d₁ ∧ 0 < d₂) ∧
      c = 1 + (k + l) / (energy m k + energy m l) ∧
      c = 2 * A * B / (A * B + m ^ 2) ∧
      observe d = -(4 * m ^ 2 * A ^ 2 * B ^ 2 * (A - B) ^ 2) /
        ((A ^ 2 + m ^ 2) * (B ^ 2 + m ^ 2) * (A * B + m ^ 2) ^ 2) ∧
      observe d < 0 ∧
      d₁ * d₂ ^ 2 + 2 * c * d₂ * (-c) + d₂ * (-c) ^ 2 < 0

private abbrev sample : MomentumPair := ⟨4, 0, 3⟩

private abbrev varied : MomentumPair := ⟨4, 0, -3⟩

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have hh := (h sample (by norm_num [sample]) (by norm_num [sample])).2.2.2.2.2.2.1
  change (0 : ℝ) < 0 at hh
  exact (lt_irrefl _) hh

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), sample, varied, ?_⟩
  change currentDeterminant sample ≠ currentDeterminant varied
  have h4 : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h5 : Real.sqrt 25 = 5 := by
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [sample, varied, currentDeterminant, velocity, secant, dispersion, energy, h4, h5]

def source : Registration arena (type_of% @area_current_determinant) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨area_current_determinant, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@area_current_determinant) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Analysis.NullConeGravity.AreaCurrentDeterminant.area_current_determinant.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.NullConeGravity.AreaCurrentDeterminant.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ d => currentDeterminant d) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.NullConeGravity.AreaCurrentDeterminant
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Analysis.NullConeGravity.AreaCurrentDeterminant
