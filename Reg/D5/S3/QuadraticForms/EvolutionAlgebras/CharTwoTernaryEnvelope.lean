import LeanInformationAuditInterface.Contract.Registration
import D5.S3.QuadraticForms.EvolutionAlgebras.CharTwoTernaryEnvelope
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Field.ZMod

/-! Source-bound observations for the sharp lower bound and the alternating witness. -/

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.QuadraticForms.EvolutionAlgebras.CharTwoTernaryEnvelope
open _root_.D5.S3.QuadraticForms.EvolutionAlgebras.DerivationAnnihilatorObstruction
  (IsEvolutionAlgebra)
open _root_.D5.S3.QuadraticForms.EvolutionAlgebras.DerivationAnnihilatorObstruction.Annihilator
  (square)

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe v k a

namespace Reg.D5.S3.QuadraticForms.EvolutionAlgebras.CharTwoTernaryEnvelope

private local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

namespace Minimum

private abbrev BilinearProduct (K : Type k) (A : Type a)
    [Field K] [AddCommGroup A] [Module K A] :=
  A →ₗ[K] A →ₗ[K] A

abbrev SourceProduct :=
  Σ (K : Type k) (A : Type a) (field : Field K) (group : AddCommGroup A)
    (module : @Module K A field.toSemiring group.toAddCommMonoid),
    @BilinearProduct K A field group module

abbrev signature : Signature := Reg.Support.UniverseSingleReadout.signature
  SourceProduct.{k,a} (fun p => p.2.1) (fun p => p.2.1)

def actual : Realization signature.{k,a} :=
  realize signature (fun _ p x => p.2.2.2.2.2 x x) (fun e => nomatch e)

def rejected : Realization signature.{k,a} :=
  realize signature (fun _ p _ => @Zero.zero p.2.1 p.2.2.2.1.toZero)
    (fun e => nomatch e)

/-- The diagonal evaluation in the alternation premise can be varied independently. -/
abbrev arena : Arena where
  signature := signature.{k,a}
  Law r := ∀ {K : Type k} {A : Type a} [field : Field K] [group : AddCommGroup A]
    [module : Module K A] [CharP K 2] (μ : A →ₗ[K] A →ₗ[K] A),
    Module.finrank K A = 3 → (∀ x y, μ x y = μ y x) →
      (∀ x, r.readout () ⟨K,A,field,group,module,μ⟩ x = 0) →
      square μ = ⊤ → MinimumEvolutionDimensionIsSix.{v} μ

private abbrev Binary := ULift.{k} (ZMod 2)
private abbrev Coord := Fin 3 → ULift.{a} (ZMod 2)

private def coordEquiv : Coord.{a} ≃ₗ[Binary.{k}] (Fin 3 → Binary.{k}) where
  toFun x i := ⟨(x i).down⟩
  invFun x i := ⟨(x i).down⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem coord_finrank : Module.finrank Binary.{k} Coord.{a} = 3 := by
  rw [coordEquiv.{k,a}.finrank_eq]
  simp [Binary]

private def coordProduct : Coord.{a} →ₗ[Binary.{k}] Coord.{a} →ₗ[Binary.{k}] Coord.{a} :=
  LinearMap.mul Binary.{k} Coord.{a}

private theorem rejected_law : ¬ arena.{v,k,a}.Law rejected := by
  intro h
  have hperfect : square coordProduct.{k,a} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    exact Submodule.subset_span ⟨x, 1, by simp [coordProduct]⟩
  have hmin := h coordProduct.{k,a} (coord_finrank.{k,a}) (fun x y => mul_comm x y)
    (fun _ => rfl) hperfect
  -- The target lives independently of the universes of the field and the source.
  let e : Coord.{a} ≃ₗ[Binary.{k}] Coord.{v} :=
    coordEquiv.{k,a}.trans coordEquiv.{k,v}.symm
  let : FiniteDimensional Binary.{k} Coord.{v} :=
    Module.Finite.equiv coordEquiv.{k,v}.symm
  have hevol : IsEvolutionAlgebra coordProduct.{k,v} := by
    refine ⟨fun x y => mul_comm x y, Fin 3,
      (Pi.basisFun Binary.{k} (Fin 3)).map coordEquiv.{k,v}.symm, ?_⟩
    intro i j hij
    ext l
    by_cases hli : l = i
    · subst l
      simp [coordProduct, coordEquiv, Pi.basisFun_apply, Pi.single_apply, hij]
    · simp [coordProduct, coordEquiv, Pi.basisFun_apply, Pi.single_apply, hli]
  have hmul : PreservesProduct coordProduct.{k,a} coordProduct.{k,v} e.toLinearMap :=
    fun _ _ => rfl
  have hbad := hmin.2 Coord.{v} coordProduct.{k,v} e.toLinearMap hevol e.injective hmul
  rw [coord_finrank.{k,v}] at hbad
  omega

private theorem dependence : ObservationalDependence signature.{k,a} actual := by
  intro i
  refine ⟨⟨Binary.{k}, Coord.{a}, inferInstance, inferInstance, inferInstance, coordProduct⟩,
    0, 1, ?_⟩
  change (0 : Coord.{a}) * 0 ≠ 1 * 1
  simp

def family : Registration arena.{v,k,a} (type_of% @minimum_evolution_dimension_eq_six.{v,k,a}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨minimum_evolution_dimension_eq_six, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@minimum_evolution_dimension_eq_six.{v,k,a}) (Realization signature.{k,a}) Unit Unit where
  unitName :=
    `D5.S3.QuadraticForms.EvolutionAlgebras.CharTwoTernaryEnvelope.minimum_evolution_dimension_eq_six.__information_unit
  realizationName :=
    `Reg.D5.S3.QuadraticForms.EvolutionAlgebras.CharTwoTernaryEnvelope.Minimum.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuadraticForms.EvolutionAlgebras.CharTwoTernaryEnvelope
    definition := none
    coordinates := #[0,1,6]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body",
        "domain","body","fn","arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Minimum

namespace Witness

abbrev SourcePoint := Σ (K : Type k) (_ : Field K), Triple K

abbrev signature : Signature := Reg.Support.UniverseSingleReadout.signature
  SourcePoint.{k} (fun p => Triple p.1) (fun p => Triple p.1)

def actual : Realization signature.{k} := realize signature
  (fun _ p y => @ternaryProduct p.1 p.2.1 p.2.2 y) (fun e => nomatch e)

def rejected : Realization signature.{k} := realize signature
  (fun _ p _ => by letI := p.2.1; exact 0) (fun e => nomatch e)

/-- Vary the first ordered mixed product in the commutativity clause. -/
abbrev arena : Arena where
  signature := signature.{k}
  Law r := ∀ (K : Type k) [field : Field K] [CharP K 2],
    let b := Pi.basisFun K (Fin 3)
    Module.finrank K (Triple K) = 3 ∧
      (∀ x y, r.readout () ⟨K,field,x⟩ y = ternaryProduct K y x) ∧
      (∀ x, ternaryProduct K x x = 0) ∧
      square (ternaryProduct K) = ⊤ ∧
      (ternaryProduct K (b 0) (b 1) = b 0 ∧
        ternaryProduct K (b 0) (b 2) = b 1 ∧
        ternaryProduct K (b 1) (b 2) = b 2) ∧
      MinimumEvolutionDimensionIsSix.{v} (ternaryProduct K)

private theorem rejected_law : ¬ arena.{v,k}.Law rejected := by
  intro h
  let K := ULift.{k} (ZMod 2)
  let b := Pi.basisFun K (Fin 3)
  have hzero := (h K).2.1 (b 1) (b 0)
  change 0 = ternaryProduct K (b 0) (b 1) at hzero
  rw [(ternary_product_attains_six.{0,k} K).2.2.2.2.1.1] at hzero
  exact b.ne_zero 0 hzero.symm

private theorem dependence : ObservationalDependence signature.{k} actual := by
  intro i
  let K := ULift.{k} (ZMod 2)
  let b := Pi.basisFun K (Fin 3)
  refine ⟨⟨K,inferInstance,b 0⟩, 0, b 1, ?_⟩
  change ternaryProduct K (b 0) 0 ≠ ternaryProduct K (b 0) (b 1)
  rw [map_zero, (ternary_product_attains_six.{0,k} K).2.2.2.2.1.1]
  exact (b.ne_zero 0).symm

def family : Registration arena.{v,k} (type_of% @ternary_product_attains_six.{v,k}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨ternary_product_attains_six, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@ternary_product_attains_six.{v,k}) (Realization signature.{k}) Unit Unit where
  unitName :=
    `D5.S3.QuadraticForms.EvolutionAlgebras.CharTwoTernaryEnvelope.ternary_product_attains_six.__information_unit
  realizationName :=
    `Reg.D5.S3.QuadraticForms.EvolutionAlgebras.CharTwoTernaryEnvelope.Witness.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuadraticForms.EvolutionAlgebras.CharTwoTernaryEnvelope
    definition := none
    coordinates := #[0,4]
    readouts := #[{
      path := #["body","body","body","body","arg","fn","arg","body","body","fn","arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Witness

end Reg.D5.S3.QuadraticForms.EvolutionAlgebras.CharTwoTernaryEnvelope
end
