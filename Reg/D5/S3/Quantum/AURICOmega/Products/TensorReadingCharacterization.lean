import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.AURICOmega.Products.TensorReadingCharacterization
import Reg.Support.DependentFamily

/-! Source-bound audit of the characterizations of the tensor reading.

The audited observation is the value `κ 1 (Pi.mulSingle a v)` in the first item of the list of
equivalent conditions, as a function of the unit quaternion `v`. The rejected law replaces it by
zero: then the first item fails for the tensor reading of one cell, because the single-cell
reading of `1` and itself is one. -/

namespace Reg.D5.S3.Quantum.AURICOmega.Products.TensorReadingCharacterization

open _root_.D5.S3.Quantum.AURICOmega.Products.TensorReadingCharacterization
open _root_.D5.S3.Quantum.AURICOmega.Products.TensorReadingFeatureRank
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReading
open _root_.D5.S3.Quantum.AURICOmega.QuaternionComparisonModel
open _root_.D5.S3.Quantum.AURICOmega.TernaryComparisonGroup
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open scoped Quaternion InnerProductSpace

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.longLine false
noncomputable section

/-! The reading against a configuration supported in one cell, as a function of its value there. -/
namespace Tensor

abbrev signature : Signature where
  Params := Σ N : ℕ, Σ _ : ((Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ), Fin N
  State _ := unitary ℍ[ℝ]
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ p v => p.2.1 1 (Pi.mulSingle p.2.2 v)) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => (0 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} (_hN : 1 ≤ N)
    (κ : (Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ),
    List.TFAE [
      (∀ g h x y : Fin N → unitary ℍ[ℝ], κ (g * x * h) (g * y * h) = κ x y) ∧
        (∀ (a : Fin N) (v : unitary ℍ[ℝ]),
          r.readout () ⟨N, κ, a⟩ v = quaternionModel.kappa 1 v) ∧
        ∀ (n : ℕ) (p : Fin n → Fin N → unitary ℍ[ℝ]) (c : Fin n → ℝ),
          0 ≤ ∑ i, ∑ j, c i * c j * (2 * κ (p i) (p j) - 1),
      IsMarginalReading κ ∧ 2 ^ N ≤ 2 * ∑ A : Finset (Fin N), κ 1 (signFlip A),
      κ = tensorReading N]

theorem rejected : ¬ arena.Law constant := by
  intro h
  have e : (_ ∧ (∀ (_ : Fin 1) (v : unitary ℍ[ℝ]), (0 : ℝ) = quaternionModel.kappa 1 v) ∧ _) ↔
      tensorReading 1 = tensorReading 1 := (h (N := 1) le_rfl (tensorReading 1)).out 1 3
  have h1 : (0 : ℝ) = quaternionModel.kappa 1 1 := (e.2 rfl).2.1 0 1
  rw [quaternionModel.kappa_self] at h1
  norm_num at h1

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨⟨1, fun _ y => ((y 0 : ℍ[ℝ])).re, 0⟩, 1, -1, fun h => ?_⟩
  have h' : (((Pi.mulSingle (0 : Fin 1) (1 : unitary ℍ[ℝ]) : Fin 1 → unitary ℍ[ℝ]) 0) : ℍ[ℝ]).re =
      (((Pi.mulSingle (0 : Fin 1) (-1 : unitary ℍ[ℝ]) : Fin 1 → unitary ℍ[ℝ]) 0) : ℍ[ℝ]).re := h
  rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same, Unitary.coe_neg, OneMemClass.coe_one,
    Quaternion.re_neg, Quaternion.re_one] at h'
  norm_num at h'

def source_registration : Registration arena (type_of% @tfae_tensorReading) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@tfae_tensorReading, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end Tensor

def tfae_tensorReading_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@tfae_tensorReading) (Realization Tensor.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.TensorReadingCharacterization.tfae_tensorReading_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.TensorReadingCharacterization.Tensor.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨Tensor.arena⟩
  objectArena := .source ⟨Tensor.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Tensor.arena ⟨Tensor.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Tensor.signature (fun _ p v => p.2.1 1 (Pi.mulSingle p.2.2 v)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.TensorReadingCharacterization
    definition := none
    coordinates := #[0, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "arg", "fn", "arg", "arg", "fn", "arg", "body", "body", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }


end

end Reg.D5.S3.Quantum.AURICOmega.Products.TensorReadingCharacterization
