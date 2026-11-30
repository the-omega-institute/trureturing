import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.Divergence.SpectralReadout.GaussianReadoutIdentification

/-! Source-bound registration of the absolute-multiplicity comparison. -/

noncomputable section

namespace Reg.D5.S3.Quantum.Divergence.SpectralReadout.GaussianReadoutIdentification

open _root_.D5.S3.Quantum.Divergence.SpectralReadout.GaussianReadoutIdentification
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ → Prop)

private def actual : Realization signature :=
  realize signature (fun _ _ x y => x = y) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law F := ∀ {m n d : ℕ}
    {A : Matrix (Fin m) (Fin m) ℂ} {B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hm : m ≤ d) (hn : n ≤ d)
    (htrace : A.trace = B.trace) (X : Finset ℝ) (hcount : 2 * d ≤ X.card)
    (hxpos : ∀ x ∈ X, 0 < x)
    (_hagree : ∀ x ∈ X, spectralReadout hA.eigenvalues x = spectralReadout hB.eigenvalues x),
    ∀ t : ℝ, t ≠ 0 →
      F.readout () () (absMultiplicity hA.eigenvalues t) (absMultiplicity hB.eigenvalues t)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hzero : (0 : Matrix (Fin 0) (Fin 0) ℂ).IsHermitian := Matrix.isHermitian_zero
  exact h (d := 0) hzero hzero le_rfl le_rfl rfl ∅ (by simp) (by simp) (by simp) 1 one_ne_zero

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  intro he
  exact Nat.one_ne_zero (Eq.mp (congrFun he 0) rfl)

def family : Registration arena (type_of% @absMultiplicity_eq_of_hermitian_readouts_eq) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@absMultiplicity_eq_of_hermitian_readouts_eq, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@absMultiplicity_eq_of_hermitian_readouts_eq) (Realization signature) Unit Unit := {
  unitName := `D5.S3.Quantum.Divergence.SpectralReadout.GaussianReadoutIdentification.absMultiplicity_eq_of_hermitian_readouts_eq.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Divergence.SpectralReadout.GaussianReadoutIdentification.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Divergence.SpectralReadout.GaussianReadoutIdentification
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Reg.D5.S3.Quantum.Divergence.SpectralReadout.GaussianReadoutIdentification
