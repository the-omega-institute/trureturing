import D5.S3.Quantum.AURICOmega.ProjectiveDepth.UniformSideLaw
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

noncomputable section

namespace Reg.D5.S3.Quantum.AURICOmega.ProjectiveDepth.UniformSideLaw

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.ProjectiveDepth.UniformSideLaw

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℝ)

private def observed : Realization signature :=
  realize signature (fun _ _ n => zeroResidueMass n) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law r := ∀ n, r.readout () () n = (1 + 2 * (-(1/2 : ℝ))^n) / 3

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have h0 := h 0
  norm_num [erased, realize] at h0

def source : Registration arena (type_of% @zeroResidueMass_formula) where
  actual := observed
  bridge := Iff.rfl
  variation := ⟨zeroResidueMass_formula, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law observed erased erased_fails
  dependence := by
    intro _
    refine ⟨(), (0 : ℕ), (1 : ℕ), ?_⟩
    change zeroResidueMass 0 ≠ zeroResidueMass 1
    norm_num [zeroResidueMass]

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@zeroResidueMass_formula) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.ProjectiveDepth.UniformSideLaw.zeroResidueMass_formula.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.ProjectiveDepth.UniformSideLaw.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature observed.readout observed.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.ProjectiveDepth.UniformSideLaw
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.AURICOmega.ProjectiveDepth.UniformSideLaw
