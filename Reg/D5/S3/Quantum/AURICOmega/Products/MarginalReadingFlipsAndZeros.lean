import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.AURICOmega.Products.MarginalReadingFlipsAndZeros
import Reg.Support.DependentFamily

/-! Source-bound audits of the flip values of a mixture and of the zero set of the tensor reading.

The audited observations are the sum of the weights with the signs `(-1) ^ |S ∩ A|`, as a function
of the set `A` of flipped cells, and the tensor reading, as a function of the second configuration.
Each rejected law replaces the observation by the constant zero. For no cells and total weight one
the mixture is one, and for no cells the tensor reading is one while no set of cells is odd; these
two cases are the counterexamples. -/

namespace Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingFlipsAndZeros

open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReadingFlipsAndZeros
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReading
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification
open _root_.D5.S3.Quantum.AURICOmega.Products.TensorReadingFeatureRank (tensorReading)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open scoped Quaternion InnerProductSpace

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

/-! The signed sum of the weights, as a function of the set of flipped cells. -/
namespace Flip

abbrev signature : Signature where
  Params := Σ N : ℕ, (Finset (Fin N) → ℝ)
  State p := Finset (Fin p.1)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ p A => ∑ S, p.2 S * (-1) ^ (S ∩ A).card) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => (0 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} (c : Finset (Fin N) → ℝ) (x : Fin N → unitary ℍ[ℝ]) (A : Finset (Fin N)),
    mixture c x (x * signFlip A) = r.readout () ⟨N, c⟩ A

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : mixture (N := 0) (fun _ => 1) 1 (1 * signFlip ∅) = 0 := h (fun _ => 1) 1 ∅
  rw [mixture_mul_signFlip] at h0
  simp at h0

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨⟨1, fun S => if S = Finset.univ then 1 else 0⟩, ∅, Finset.univ, ?_⟩
  simp only [actual, realize]
  norm_num [ite_mul]

def source_registration : Registration arena (type_of% @mixture_mul_signFlip) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@mixture_mul_signFlip, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end Flip

def mixture_mul_signFlip_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@mixture_mul_signFlip) (Realization Flip.signature) Unit Unit := {
  unitName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingFlipsAndZeros.mixture_mul_signFlip_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingFlipsAndZeros.Flip.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨Flip.arena⟩
  objectArena := .source ⟨Flip.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Flip.arena ⟨Flip.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Flip.signature
    (fun _ p A => ∑ S, p.2 S * (-1) ^ (S ∩ A).card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingFlipsAndZeros
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! The tensor reading, as a function of the second configuration. -/
namespace Zero

abbrev signature : Signature where
  Params := Σ N : ℕ, (Fin N → unitary ℍ[ℝ])
  State p := Fin p.1 → unitary ℍ[ℝ]
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ p y => tensorReading p.1 p.2 y) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => (0 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} (x y : Fin N → unitary ℍ[ℝ]),
    r.readout () ⟨N, x⟩ y = 0 ↔ ∃ A : Finset (Fin N), Odd A.card ∧ y = x * signFlip A

theorem rejected : ¬ arena.Law constant := by
  intro h
  obtain ⟨A, hA, -⟩ := (h (N := 0) 1 1).1 rfl
  rw [Subsingleton.elim A ∅, Finset.card_empty] at hA
  exact Nat.not_odd_zero hA

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨⟨1, 1⟩, 1, -1, ?_⟩
  change tensorReading 1 1 1 ≠ tensorReading 1 1 (-1)
  simp only [tensorReading, Pi.one_apply, Pi.neg_apply, Unitary.coe_neg, OneMemClass.coe_one,
    inner_neg_right, real_inner_self_eq_norm_sq, norm_one]
  norm_num

def source_registration : Registration arena (type_of% @tensorReading_eq_zero_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@tensorReading_eq_zero_iff, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end Zero

def tensorReading_eq_zero_iff_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@tensorReading_eq_zero_iff) (Realization Zero.signature) Unit Unit := {
  unitName :=
  `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingFlipsAndZeros.tensorReading_eq_zero_iff_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingFlipsAndZeros.Zero.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨Zero.arena⟩
  objectArena := .source ⟨Zero.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Zero.arena ⟨Zero.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Zero.signature
    (fun _ p y => tensorReading p.1 p.2 y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingFlipsAndZeros
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end

end Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingFlipsAndZeros
