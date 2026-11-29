import LeanInformationAuditInterface.Contract.Registration
import D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedDigraphEvolutionAlgebra
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Field.ULift
import Mathlib.Data.Rat.Defs

/-! Source-bound readouts of constant products on the two tagged vertex copies. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedDigraphEvolutionAlgebra

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.QuadraticForms.EvolutionAlgebras.PairedDigraphEvolutionAlgebra (Coordinates)
open _root_.D5.S3.QuadraticForms.EvolutionAlgebras.PairedDigraphRingPoints (naturalBasis)
open _root_.D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedDigraphEvolutionAlgebra

noncomputable section

abbrev Inputs.{k,v} := Σ K : Type k, Σ V : Type v, Σ _ : Field K, Σ _ : Fintype V,
  Σ _ : ℕ, V → V → K

abbrev signature.{k,v} : Signature :=
  Reg.Support.UniverseSingleReadout.signature Inputs.{k,v} (fun p => p.2.1)
    (fun p => Coordinates p.1 p.2.1)

def firstReadout.{k,v} : Realization signature.{k,v} :=
  realize signature (fun _ p x =>
    letI := p.2.2.1
    letI := p.2.2.2.1
    product p.2.2.2.2.2 p.2.2.2.2.1 (fun _ => naturalBasis (.inl x))) (fun a => nomatch a)

def secondReadout.{k,v} : Realization signature.{k,v} :=
  realize signature (fun _ p x =>
    letI := p.2.2.1
    letI := p.2.2.2.1
    product p.2.2.2.2.2 p.2.2.2.2.1 (fun _ => naturalBasis (.inr x))) (fun a => nomatch a)

def zeroReadout.{k,v} : Realization signature.{k,v} :=
  realize signature (fun _ p _ => letI := p.2.2.1; 0) (fun a => nomatch a)

abbrev firstArena.{k,v} : Arena where
  signature := signature.{k,v}
  Law readout := ∀ {K : Type k} {V : Type v} [field : Field K] [finite : Fintype V]
    {m : ℕ} (w : V → V → K) (_hm : 0 < m) (x : V),
    readout.readout () ⟨K, V, field, finite, m, w⟩ x =
      naturalBasis (.inl x) + naturalBasis (.inr x) + ∑ u, w x u • naturalBasis (.inl u)

abbrev secondArena.{k,v} : Arena where
  signature := signature.{k,v}
  Law readout := ∀ {K : Type k} {V : Type v} [field : Field K] [finite : Fintype V]
    {m : ℕ} (w : V → V → K) (_hm : 0 < m) (x : V),
    readout.readout () ⟨K, V, field, finite, m, w⟩ x = naturalBasis (.inl x)

private abbrev TestField.{k} := ULift.{k} ℚ
private abbrev TestVertices.{v} := ULift.{v} Bool
private def testWeight.{k,v} : TestVertices.{v} → TestVertices.{v} → TestField.{k} := fun _ _ => 0
private abbrev testInputs.{k,v} : Inputs.{k,v} :=
  ⟨TestField, TestVertices, inferInstance, inferInstance, 1, testWeight⟩

private theorem firstRejected.{k,v} : ¬ firstArena.{k,v}.Law zeroReadout.{k,v} := by
  intro law
  let x : TestVertices.{v} := ⟨false⟩
  have he := congr_fun (law testWeight.{k,v} Nat.one_pos x) (.inr x)
  change (0 : TestField.{k}) = _ at he
  simp [testWeight, naturalBasis] at he

private theorem secondRejected.{k,v} : ¬ secondArena.{k,v}.Law zeroReadout.{k,v} := by
  intro law
  let x : TestVertices.{v} := ⟨false⟩
  have he := congr_fun (law testWeight.{k,v} Nat.one_pos x) (.inl x)
  change (0 : TestField.{k}) = _ at he
  simp [naturalBasis] at he

private theorem firstDepends.{k,v} :
    ObservationalDependence signature.{k,v} firstReadout.{k,v} := by
  intro role
  let x : TestVertices.{v} := ⟨false⟩
  let y : TestVertices.{v} := ⟨true⟩
  refine ⟨testInputs, x, y, fun h => ?_⟩
  change product testWeight 1 (fun _ => naturalBasis (.inl x)) =
    product testWeight 1 (fun _ => naturalBasis (.inl y)) at h
  rw [product_e testWeight Nat.one_pos, product_e testWeight Nat.one_pos] at h
  have he := congr_fun h (.inr x)
  simp [testWeight, naturalBasis, x, y] at he

private theorem secondDepends.{k,v} :
    ObservationalDependence signature.{k,v} secondReadout.{k,v} := by
  intro role
  let x : TestVertices.{v} := ⟨false⟩
  let y : TestVertices.{v} := ⟨true⟩
  refine ⟨testInputs, x, y, fun h => ?_⟩
  change product testWeight 1 (fun _ => naturalBasis (.inr x)) =
    product testWeight 1 (fun _ => naturalBasis (.inr y)) at h
  rw [product_f testWeight Nat.one_pos, product_f testWeight Nat.one_pos] at h
  have he := congr_fun h (.inl x)
  simp [naturalBasis, x, y] at he

def firstRegistration.{k,v} : Registration firstArena.{k,v} (type_of% @product_e.{k,v}) where
  actual := firstReadout
  bridge := Iff.rfl
  variation := ⟨@product_e, zeroReadout, firstRejected⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ firstRejected
  dependence := firstDepends

def secondRegistration.{k,v} : Registration secondArena.{k,v} (type_of% @product_f.{k,v}) where
  actual := secondReadout
  bridge := Iff.rfl
  variation := ⟨@product_f, zeroReadout, secondRejected⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ secondRejected
  dependence := secondDepends

def firstAudit.{k,v} : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@product_e.{k,v}) (Realization signature.{k,v}) Unit Unit where
  unitName :=
    `D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedDigraphEvolutionAlgebra.product_e.__information_unit
  realizationName := ``firstRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨firstArena⟩
  objectArena := .source ⟨firstArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source firstArena ⟨firstRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature firstReadout.readout firstReadout.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedDigraphEvolutionAlgebra
    definition := none
    coordinates := #[0, 1, 4, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def secondAudit.{k,v} : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@product_f.{k,v}) (Realization signature.{k,v}) Unit Unit where
  unitName :=
    `D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedDigraphEvolutionAlgebra.product_f.__information_unit
  realizationName := ``secondRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨secondArena⟩
  objectArena := .source ⟨secondArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source secondArena ⟨secondRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature secondReadout.readout secondReadout.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedDigraphEvolutionAlgebra
    definition := none
    coordinates := #[0, 1, 4, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedDigraphEvolutionAlgebra
