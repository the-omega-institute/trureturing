import LeanInformationAuditInterface.Contract.Registration
import D5.S3.QuadraticForms.EvolutionAlgebras.UncountableRankOneEnvelope
import Reg.Support.SingleDependentReadout

/-! The source product is observed at the left side of the commutativity clause.
The ordered input and all other conjuncts of the original statement are retained. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.QuadraticForms.EvolutionAlgebras.UncountableRankOneEnvelope

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.QuadraticForms.EvolutionAlgebras.UncountableRankOneEnvelope
open _root_.D5.S3.QuadraticForms.EvolutionAlgebras.DerivationAnnihilatorObstruction.Annihilator
  (square)

noncomputable section

private abbrev K := ZMod 2

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature A (fun _ => A) (fun _ => A)

def actual : Realization signature :=
  realize signature (fun _ x y => multiplication x y) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena.{v,w} : Arena where
  signature := signature
  Law R :=
    (∀ x y, R.readout () x y = multiplication y x) ∧
    (∀ x y z, multiplication (multiplication x y) z = multiplication x (multiplication y z)) ∧
    Cardinal.aleph0 < Module.rank K A ∧
    Module.rank K (square multiplication) = 1 ∧
    Submodule.span K {a : A | ∃ x y z, multiplication (multiplication x y) z = a} = ⊥ ∧
    (∀ x, Module.rank K (LinearMap.range (multiplication x)) ≤ 1) ∧
    ∀ (E : Type v) [AddCommGroup E] [Module K E] (ν : E →ₗ[K] E →ₗ[K] E),
      (∃ (ι : Type w) (b : Module.Basis ι K E), ∀ i j, i ≠ j → ν (b i) (b j) = 0) →
      ¬ ∃ f : A →ₗ[K] E, Function.Injective f ∧
        ∀ x y, f (multiplication x y) = ν (f x) (f y)

private def sequenceOne : A := ((fun _ => 1, 0), 0)

private def testerZero : A := ((0, Finsupp.single 0 1), 0)

private theorem product_ne_zero : multiplication sequenceOne testerZero ≠ 0 := by
  intro h
  have hscalar := congrArg Prod.snd h
  change
    Finsupp.linearCombination K (fun n : ℕ => (LinearMap.proj n : (ℕ → K) →ₗ[K] K))
      (0 : ℕ →₀ K) (0 : ℕ → K) +
      Finsupp.linearCombination K (fun n : ℕ => (LinearMap.proj n : (ℕ → K) →ₗ[K] K))
        (Finsupp.single 0 1) (fun _ : ℕ => (1 : K)) = (0 : K) at hscalar
  simpa [Finsupp.linearCombination_single] using hscalar

private theorem rejected_law.{v,w} : ¬ arena.{v,w}.Law rejected := by
  intro law
  exact product_ne_zero (law.1 testerZero sequenceOne).symm

def source_registration.{v,w} :
    Registration arena.{v,w} (type_of% @registered_obstruction.{v,w}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨registered_obstruction.{v,w}, rejected, rejected_law.{v,w}⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.{v,w}.Law
    actual rejected rejected_law.{v,w}
  dependence := by
    intro role
    refine ⟨sequenceOne, testerZero, 0, ?_⟩
    change multiplication sequenceOne testerZero ≠ multiplication sequenceOne 0
    simpa using product_ne_zero

def registration.{v,w} : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@registered_obstruction.{v,w}) (Realization signature) Unit Unit where
  unitName := Lean.Name.str ``registered_obstruction "__information_unit"
  realizationName := ``source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{v,w}⟩
  objectArena := .source ⟨arena.{v,w}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{v,w} ⟨source_registration.{v,w}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ x y => multiplication x y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuadraticForms.EvolutionAlgebras.UncountableRankOneEnvelope
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["fn", "arg", "body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.QuadraticForms.EvolutionAlgebras.UncountableRankOneEnvelope
