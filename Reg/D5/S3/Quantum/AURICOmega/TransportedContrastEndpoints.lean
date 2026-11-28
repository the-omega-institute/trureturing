import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.AURICOmega.TransportedContrastEndpoints

/-! Squared mixed coefficients in the binary criterion and its reflected Gram specialization. -/

namespace Reg.D5.S3.Quantum.AURICOmega.TransportedContrastEndpoints

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.TransportedContrastEndpoints
  (binary_quadratic_nonneg_iff reflected_balanced_nonneg_iff)
open LeanInformationAudit

set_option autoImplicit false

open scoped Matrix

noncomputable section

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℚ) (fun _ => ℚ)

private def actual : Realization signature :=
  realize signature (fun _ _ d => d ^ 2) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

namespace Binary

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (a b c : ℚ),
    (∀ u v : ℚ, 0 ≤ a * u ^ 2 + b * u * v + c * v ^ 2) ↔
    0 ≤ a ∧ 0 ≤ c ∧ R.readout () () b ≤ 4 * a * c

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have bad := ((h 0 0 0).1 (by intro u v; simp)).2.2
  change (1 : ℚ) ≤ 4 * 0 * 0 at bad
  norm_num at bad

def family : Registration arena (type_of% @binary_quadratic_nonneg_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@binary_quadratic_nonneg_iff, rejected, rejected_law⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := fun _ => ⟨(), 0, 1, by change (0 : ℚ) ^ 2 ≠ (1 : ℚ) ^ 2; norm_num⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@binary_quadratic_nonneg_iff) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.TransportedContrastEndpoints.Binary.unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.TransportedContrastEndpoints.Binary.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ d => d ^ 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.TransportedContrastEndpoints
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Binary

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (G : Matrix (Fin 4) (Fin 4) ℚ)
    (_ : ∀ i, G i i = 1) (_ : G.IsSymm)
    (_ : G 0 3 = G 1 2) (_ : G 1 3 = G 0 2),
    (∀ u v : ℚ, let c := ![u, -u, v, -v]
      0 ≤ ∑ i, ∑ j, c i * c j * G i j) ↔
    0 ≤ 1 - G 0 1 ∧ 0 ≤ 1 - G 2 3 ∧
      R.readout () () (G 0 2 - G 1 2) ≤ (1 - G 0 1) * (1 - G 2 3)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let G : Matrix (Fin 4) (Fin 4) ℚ := fun _ _ => 1
  have hdiag (i) : G i i = 1 := rfl
  have hsym : G.IsSymm := rfl
  have truth := (reflected_balanced_nonneg_iff G hdiag hsym rfl rfl).2 (by norm_num [G])
  have bad := ((h G hdiag hsym rfl rfl).1 truth).2.2
  change (1 : ℚ) ≤ (1 - 1) * (1 - 1) at bad
  norm_num at bad

def family : Registration arena (type_of% @reflected_balanced_nonneg_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@reflected_balanced_nonneg_iff, rejected, rejected_law⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := fun _ => ⟨(), 0, 1, by change (0 : ℚ) ^ 2 ≠ (1 : ℚ) ^ 2; norm_num⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@reflected_balanced_nonneg_iff) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.TransportedContrastEndpoints.unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.TransportedContrastEndpoints.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ d => d ^ 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.TransportedContrastEndpoints
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.AURICOmega.TransportedContrastEndpoints
