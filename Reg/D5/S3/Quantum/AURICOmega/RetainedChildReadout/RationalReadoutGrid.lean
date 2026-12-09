import D5.S3.Quantum.AURICOmega.RetainedChildReadout.RationalReadoutGrid
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Quantum.AURICOmega.RetainedChildReadout.RationalReadoutGrid

open _root_.D5.S3.Quantum.AURICOmega.RetainedChildReadout
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support
open LeanInformationAudit Matrix
open scoped ComplexOrder

set_option autoImplicit false

private abbrev signature := SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ d => d^2) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {I H : Type} [Fintype I] [Fintype H]
    (Y : Matrix (I × H) (I × H) ℂ),
    Y.PosSemidef → Y.trace = 1 →
    ∀ (G : Matrix (I × H) (I × H) GaussianInt) (d : ℕ), 0 < d →
    Y = (1 / (d : ℝ) : ℝ) • G.map GaussianInt.toComplex →
    ∃ S : ℕ, 0 < S ∧ S ≤ R.readout () () d ∧
      ∀ i j, ∃ a : ℤ, densityReading Y i j = (a : ℝ) / S

private theorem rejects : ¬ arena.Law rejected := by
  intro law
  let Y : Matrix (Unit × Unit) (Unit × Unit) ℂ := 1
  let G : Matrix (Unit × Unit) (Unit × Unit) GaussianInt := 1
  have rational : Y = (1 / (1 : ℝ) : ℝ) • G.map GaussianInt.toComplex := by
    ext i j
    have h : i = j := Subsingleton.elim _ _
    subst j
    simp [Y, G]
  obtain ⟨S, positive, upper, _⟩ := law Y (by simp [Y, Matrix.PosSemidef.one])
    (by simp [Y]) G 1 (by decide) (by simpa using rational)
  change S ≤ 0 at upper
  omega

def source : Registration arena (type_of% (@gaussian_density_grid.{0,0})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@gaussian_density_grid.{0,0}, rejected, rejects⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual rejected rejects
  dependence := by
    rintro ⟨⟩
    exact ⟨(), 1, 2, by decide⟩

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@gaussian_density_grid.{0,0}) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.RetainedChildReadout.gaussian_density_grid.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.RetainedChildReadout.RationalReadoutGrid.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ d => d^2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.RetainedChildReadout.RationalReadoutGrid
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "arg", "body", "arg", "fn", "arg", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.AURICOmega.RetainedChildReadout.RationalReadoutGrid
