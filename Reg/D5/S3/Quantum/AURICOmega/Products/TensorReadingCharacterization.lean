import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.AURICOmega.Products.TensorReadingCharacterization
import Reg.Support.DependentFamily

/-! Source-bound audit of the characterizations of the tensor reading.

The audited observation is the last item of the list of equivalent conditions, the statement
`κ = tensorReading N`, as a function of `κ`. The rejected law replaces it by `True`: then the
first item would hold for the zero function of one cell, whose value at the configuration of
ones and itself is zero rather than one. -/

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

/-! The statement that a function of two configurations is the tensor reading. -/
namespace Tensor

abbrev signature : Signature where
  Params := ℕ
  State N := (Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Prop
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ N κ => κ = tensorReading N) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => True) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} (_hN : 1 ≤ N)
    (κ : (Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ),
    List.TFAE [
      (∀ g h x y : Fin N → unitary ℍ[ℝ], κ (g * x * h) (g * y * h) = κ x y) ∧
        (∀ (a : Fin N) (v : unitary ℍ[ℝ]),
          κ 1 (Pi.mulSingle a v) = quaternionModel.kappa 1 v) ∧
        ∀ (n : ℕ) (p : Fin n → Fin N → unitary ℍ[ℝ]) (c : Fin n → ℝ),
          0 ≤ ∑ i, ∑ j, c i * c j * (2 * κ (p i) (p j) - 1),
      IsMarginalReading κ ∧ 2 ^ N ≤ 2 * ∑ A : Finset (Fin N), κ 1 (signFlip A),
      r.readout () N κ]

/-- The value of the configuration of ones against the configuration that is one in cell `0`
is zero for the zero function, while the single-cell reading of `1` and `1` is one. -/
private theorem zero_ne_kappa :
    (fun _ _ => (0 : ℝ)) (1 : Fin 1 → unitary ℍ[ℝ]) (Pi.mulSingle (0 : Fin 1) (1 : unitary ℍ[ℝ]) : Fin 1 → unitary ℍ[ℝ]) ≠
      quaternionModel.kappa 1 1 := by
  rw [quaternionModel.kappa_self]
  norm_num

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h1 := ((h (N := 1) le_rfl fun _ _ => 0).out 1 3).2 trivial
  exact zero_ne_kappa (h1.2.1 0 1)

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨1, tensorReading 1, fun _ _ => 0, fun h => ?_⟩
  have h' : (tensorReading 1 = tensorReading 1) = ((fun _ _ => (0 : ℝ)) = tensorReading 1) := h
  have h2 : IsMarginalReading (N := 1) (fun _ _ => (0 : ℝ)) ∧
      2 ^ 1 ≤ 2 * ∑ A : Finset (Fin 1), (fun _ _ => (0 : ℝ)) (1 : Fin 1 → unitary ℍ[ℝ]) (signFlip A) :=
    ((tfae_tensorReading le_rfl fun _ _ => (0 : ℝ)).out 3 2).1 (cast h' rfl)
  have hm := h2.1
  exact zero_ne_kappa (hm.marginal 0 1)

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
  readout := some (realize Tensor.signature (fun _ N κ => κ = tensorReading N) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.TensorReadingCharacterization
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end

end Reg.D5.S3.Quantum.AURICOmega.Products.TensorReadingCharacterization
