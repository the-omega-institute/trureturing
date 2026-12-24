import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Combinatorics.SpectralGraph.Cographs.MannaMandalTuraEccentricityDensity

/-! Source registration for the strict lower endpoint of the common eigenvalue interval. -/

namespace Reg.D5.S3.Combinatorics.SpectralGraph.Cographs.MannaMandalTuraEccentricityDensity

open LeanInformationAudit Matrix
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.SpectralGraph.Cographs.MannaMandalTuraEccentricityDensity
open _root_.D5.S3.Combinatorics.SpectralGraph.MannaMandalTuraCographDistanceGapRefutation (P4Free)

noncomputable section
set_option autoImplicit false

abbrev intervalSignature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization intervalSignature :=
  realize intervalSignature (fun _ _ a => a) (fun e => nomatch e)

def collapsed : Realization intervalSignature :=
  realize intervalSignature (fun _ _ _ => -2) (fun e => nomatch e)

abbrev arena : Arena where
  signature := intervalSignature
  Law R := ∀ a b : ℝ, -4 < a → a < b → b < -2 →
    ∃ (V : Type) (finite : Fintype V) (G : SimpleGraph V) (lam : ℝ) (v : V → ℝ),
      G.Connected ∧ P4Free G ∧ R.readout () () a < lam ∧ lam < b ∧ v ≠ 0 ∧
        (letI := finite
         eccentricityMatrix false G *ᵥ v = lam • v ∧
         eccentricityMatrix true G *ᵥ v = lam • v)

private theorem collapsed_fails : ¬ arena.Law collapsed := by
  intro h
  obtain ⟨_, _, _, lam, _, _, _, hlo, hhi, _⟩ :=
    h (-3) (-(5/2)) (by norm_num) (by norm_num) (by norm_num)
  change (-2 : ℝ) < lam at hlo
  linarith

def family : Registration arena (type_of% @result) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result, collapsed, collapsed_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual collapsed collapsed_fails
  dependence := by
    intro _
    refine ⟨(), -3, -(5/2), ?_⟩
    change (-3 : ℝ) ≠ -(5/2)
    norm_num

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    result (Realization intervalSignature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.SpectralGraph.Cographs.MannaMandalTuraEccentricityDensity.result.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.SpectralGraph.Cographs.MannaMandalTuraEccentricityDensity.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize intervalSignature (fun _ _ a => a) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SpectralGraph.Cographs.MannaMandalTuraEccentricityDensity
    definition := some {
      owner := `D5.S3.Combinatorics.SpectralGraph.Cographs.MannaMandalTuraEccentricityDensity
      name := `D5.S3.Combinatorics.SpectralGraph.Cographs.MannaMandalTuraEccentricityDensity.claim
      path := #[] }
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body",
        "arg", "body", "arg", "body", "arg", "body", "arg", "body", "arg", "body",
        "arg", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.SpectralGraph.Cographs.MannaMandalTuraEccentricityDensity
