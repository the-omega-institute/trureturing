import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Arith.ResidueRings.MesyanConstantSums

/-!
Source-bound registrations observing left multiplication by the candidate
additive submonoid. The state is the submonoid it acts on.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Arith.ResidueRings.MesyanConstantSums

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Arith.ResidueRings.MesyanConstantSums
open CategoryTheory CategoryTheory.Limits
open scoped Pointwise

noncomputable section

universe u

private abbrev EmptyCategory := Discrete PEmpty.{u+1}

private theorem empty_ids (j : EmptyCategory.{u}) : (𝟙 j : j ⟶ j) ≠ 0 :=
  j.as.elim

private theorem empty_bot_ne_top :
    (⊥ : AddSubmonoid (CategoryModel EmptyCategory.{u})) ≠ ⊤ := by
  intro h
  have hm : CategoryModel.top ∈ (⊥ : AddSubmonoid (CategoryModel EmptyCategory.{u})) :=
    h.symm ▸ AddSubmonoid.mem_top _
  exact (category_model_spec EmptyCategory empty_ids).1 (AddSubmonoid.mem_bot.mp hm)

private theorem single_role_sensitive {A : Arena}
    (actual bad : Realization A.signature)
    (hrole : ∀ i j : A.signature.Role, i = j)
    (hanchor : IsEmpty A.signature.Anchor) (hbad : ¬ A.Law bad) :
    Sensitivity A actual := by
  constructor
  · intro i
    exact ⟨bad, fun j hj => (hj (hrole j i)).elim,
      funext fun e => (hanchor.false e).elim, hbad⟩
  · intro e
    exact (hanchor.false e).elim

private abbrev ModelParams := (J : Type u) × (cat : Category.{u} J) ×
  (zeros : @HasZeroMorphisms J cat) ×
  @AddSubmonoid (@CategoryModel J cat zeros) (by
    letI := cat
    letI := zeros
    infer_instance)

private abbrev modelSignature : Signature where
  Params := ModelParams.{u}
  State := fun ⟨J, cat, zeros, _⟩ => letI := cat; letI := zeros; AddSubmonoid (CategoryModel J)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ ⟨J, cat, zeros, _⟩ => letI := cat; letI := zeros; AddSubmonoid (CategoryModel J)
  Anchor := Empty
  finiteAnchor := inferInstance

private def modelObserved : Realization modelSignature.{u} :=
  realize modelSignature (fun _ ⟨_, _, _, E⟩ M => E * M) (fun e => nomatch e)

private def modelErased : Realization modelSignature.{u} :=
  realize modelSignature (fun _ ⟨_, _, _, _⟩ _ => ⊥) (fun e => nomatch e)

private def modelArena : Arena.{u+1, u, 0, u, 0} where
  signature := modelSignature
  Law := fun F => ∀ (J : Type u) [c : Category.{u} J] [z : HasZeroMorphisms J]
    (hid : ∀ j : J, (𝟙 j : j ⟶ j) ≠ 0),
    (.top : CategoryModel J) ≠ 0 ∧
    (∀ a b : CategoryModel J, a ≠ 0 → b ≠ 0 → a + b = .top) ∧
    (∃ E : AddSubmonoid (CategoryModel J),
      ∀ M : AddSubmonoid (CategoryModel J), E * M = M ∧ M * E = M) ∧
    (∀ E : AddSubmonoid (CategoryModel J),
      (∀ M : AddSubmonoid (CategoryModel J), F.readout () ⟨J, c, z, E⟩ M = M ∧ M * E = M) ↔
        ∀ a : CategoryModel J, a ∈ E ↔
          a = 0 ∨ a = .top ∨ ∃ j : J, a = .arrow j j (𝟙 j) (hid j)) ∧
    ((∃ e : CategoryModel J, ∀ a : CategoryModel J, e * a = a ∧ a * e = a) ↔
      Subsingleton J) ∧
    (IsEmpty J → ∀ a : CategoryModel J, .top * a = a ∧ a * .top = a)

private theorem model_erased_fails : ¬ modelArena.{u}.Law modelErased := by
  intro h
  have spec := category_model_spec (EmptyCategory.{u}) empty_ids
  obtain ⟨E, hE⟩ := spec.2.2.1
  have hm := (spec.2.2.2.1 E).1 hE
  exact empty_bot_ne_top (((h _ empty_ids).2.2.2.1 E).2 hm ⊤).1

private theorem model_dependence : ObservationalDependence modelSignature.{u} modelObserved := by
  intro i
  change Unit at i
  cases i
  obtain ⟨E, hE⟩ := (category_model_spec (EmptyCategory.{u}) empty_ids).2.2.1
  refine ⟨⟨EmptyCategory.{u}, inferInstance, inferInstance, E⟩, ⊥, ⊤, ?_⟩
  change E * ⊥ ≠ E * ⊤
  rw [(hE ⊥).1, (hE ⊤).1]
  exact empty_bot_ne_top

def modelFamily : Registration modelArena.{u} (type_of% (@category_model_spec.{u})) where
  actual := realize modelSignature (fun _ ⟨_, _, _, E⟩ M => E * M) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@category_model_spec.{u}, modelErased, model_erased_fails⟩
  sensitivity := single_role_sensitive (A := modelArena) modelObserved modelErased
    (fun _ _ => Subsingleton.elim (α := Unit) _ _)
    (show IsEmpty Empty from inferInstance) model_erased_fails
  dependence := model_dependence

def modelRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@category_model_spec.{u}) (Realization modelSignature.{u}) Unit Unit where
  unitName := `D5.S3.Arith.ResidueRings.MesyanConstantSums.category_model_spec.__information_unit
  realizationName := `Reg.D5.S3.Arith.ResidueRings.MesyanConstantSums.modelFamily
  realizationSource := none
  generated := false
  arena := .source ⟨modelArena⟩
  objectArena := .source ⟨modelArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source modelArena ⟨modelFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize modelSignature (fun _ ⟨_, _, _, E⟩ M => E * M) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.ResidueRings.MesyanConstantSums
    definition := none
    coordinates := #[0, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg", "arg", "fn", "arg",
        "body", "fn", "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev ClassificationParams := (R : Type u) × (s : NonUnitalSemiring R) ×
  @AddSubmonoid R (by letI := s; infer_instance)

private abbrev classificationSignature : Signature where
  Params := ClassificationParams.{u}
  State := fun ⟨R, s, _⟩ => letI := s; AddSubmonoid R
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ ⟨R, s, _⟩ => letI := s; AddSubmonoid R
  Anchor := Empty
  finiteAnchor := inferInstance

private def classificationObserved : Realization classificationSignature.{u} :=
  realize classificationSignature (fun _ ⟨_, _, E⟩ M => E * M) (fun e => nomatch e)

private def classificationErased : Realization classificationSignature.{u} :=
  realize classificationSignature (fun _ ⟨_, _, _⟩ _ => ⊥) (fun e => nomatch e)

private def classificationArena : Arena.{u+1, u, 0, u, 0} where
  signature := classificationSignature
  Law := fun F => ∀ {R : Type u} [s : NonUnitalSemiring R] {t : R}
    (_ht : t ≠ 0) (_hs : ∀ x y : R, x ≠ 0 → y ≠ 0 → x + y = t) (E : AddSubmonoid R),
    (∀ M : AddSubmonoid R, F.readout () ⟨R, s, E⟩ M = M ∧ M * E = M) ↔
      ∃ (J : Type u) (cat : Category.{u} J),
        letI := cat
        ∃ zeros : HasZeroMorphisms J,
          letI := zeros
          ∃ (p : R ≃+* CategoryModel J) (hid : ∀ j : J, (𝟙 j : j ⟶ j) ≠ 0),
            p t = .top ∧
            (∀ x : R, x ∈ E ↔ p x = 0 ∨ p x = .top ∨
              ∃ j : J, p x = .arrow j j (𝟙 j) (hid j)) ∧
            ((∃ e : R, ∀ x : R, e * x = x ∧ x * e = x) ↔ Subsingleton J)

private theorem classification_erased_fails :
    ¬ classificationArena.{u}.Law classificationErased := by
  intro h
  have spec := category_model_spec (EmptyCategory.{u}) empty_ids
  obtain ⟨E, hE⟩ := spec.2.2.1
  have hrepresentation := (product_unit_iff_category spec.1 spec.2.1 E).1 hE
  have hwrong := ((h spec.1 spec.2.1 E).2 hrepresentation ⊤).1
  exact empty_bot_ne_top hwrong

private theorem classification_dependence :
    ObservationalDependence classificationSignature.{u} classificationObserved := by
  intro i
  change Unit at i
  cases i
  obtain ⟨E, hE⟩ := (category_model_spec (EmptyCategory.{u}) empty_ids).2.2.1
  refine ⟨⟨CategoryModel EmptyCategory.{u}, inferInstance, E⟩, ⊥, ⊤, ?_⟩
  change E * ⊥ ≠ E * ⊤
  rw [(hE ⊥).1, (hE ⊤).1]
  exact empty_bot_ne_top

def classificationFamily : Registration classificationArena.{u}
    (type_of% (@product_unit_iff_category.{u})) where
  actual := realize classificationSignature (fun _ ⟨_, _, E⟩ M => E * M) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@product_unit_iff_category.{u}, classificationErased, classification_erased_fails⟩
  sensitivity := single_role_sensitive (A := classificationArena)
    classificationObserved classificationErased
    (fun _ _ => Subsingleton.elim (α := Unit) _ _) (show IsEmpty Empty from inferInstance)
    classification_erased_fails
  dependence := classification_dependence

def classificationRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@product_unit_iff_category.{u}) (Realization classificationSignature.{u}) Unit Unit where
  unitName :=
    `D5.S3.Arith.ResidueRings.MesyanConstantSums.product_unit_iff_category.__information_unit
  realizationName := `Reg.D5.S3.Arith.ResidueRings.MesyanConstantSums.classificationFamily
  realizationSource := none
  generated := false
  arena := .source ⟨classificationArena⟩
  objectArena := .source ⟨classificationArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source classificationArena ⟨classificationFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize classificationSignature (fun _ ⟨_, _, E⟩ M => E * M)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.ResidueRings.MesyanConstantSums
    definition := none
    coordinates := #[0, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg",
        "body", "fn", "arg", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Arith.ResidueRings.MesyanConstantSums
