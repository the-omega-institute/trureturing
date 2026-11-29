import LeanInformationAuditInterface.Contract.Registration
import D5.S3.QuadraticForms.EvolutionAlgebras.WeightedTernaryCyclicFour
import Reg.Support.DependentFamily

/-! The observation is the idempotent-weighted action on an input vector. -/

set_option autoImplicit false

noncomputable section

namespace Reg.D5.S3.QuadraticForms.EvolutionAlgebras.WeightedTernaryCyclicFour

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.QuadraticForms.EvolutionAlgebras.WeightedTernaryCyclicFour
open scoped BigOperators

universe u

abbrev mixtureParameter := Σ R : Type u, Σ _ : CommRing R, Fin 4 → R

abbrev signature : Signature where
  Params := mixtureParameter.{u}
  State p := Coordinates p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Coordinates p.1
  Anchor := Empty
  finiteAnchor := inferInstance

def mixedReadout : Realization signature.{u} :=
  realize signature (fun _ p x =>
    letI := p.2.1
    ∑ n, p.2.2 n • (@J p.1 p.2.1 ^ (n : ℕ)).val x) (fun e => nomatch e)

def zeroReadout : Realization signature.{u} :=
  realize signature (fun _ p _ _ => @Zero.zero p.1 p.2.1.toZero) (fun e => nomatch e)

abbrev mixtureArena : Arena where
  signature := signature.{u}
  Law obs := ∀ {R : Type u} [inst : CommRing R] (_ : IsUnit (2 : R))
    (f : Automorphisms R), ∃! q : Fin 4 → R, CompleteOrthogonalIdempotents q ∧
      ∀ x, f.val x = obs.readout () ⟨R, inst, q⟩ x

private theorem rejected : ¬ mixtureArena.{u}.Law zeroReadout := by
  intro h
  let R := ULift.{u} ℚ
  have h₂ : IsUnit (2 : R) := isUnit_iff_ne_zero.mpr (by decide)
  obtain ⟨q, hq, _⟩ := h h₂ (1 : Automorphisms R)
  have he := congrFun (hq.2 (fun _ => 1)) (Sum.inl false)
  change (1 : R) = 0 at he
  exact one_ne_zero he

def mixtureFamily : Registration mixtureArena.{u} (type_of% (@unique_idempotent_mixture.{u})) where
  actual := mixedReadout
  bridge := Iff.rfl
  variation := ⟨@unique_idempotent_mixture, zeroReadout, rejected⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨zeroReadout, ?_, rfl, rejected⟩
      intro j hj
      exact (hj (Subsingleton.elim _ _)).elim
    · intro i
      exact nomatch i
  dependence := by
    intro i
    let R := ULift.{u} ℚ
    let q : Fin 4 → R := fun n => if n = 0 then 1 else 0
    refine ⟨⟨R, inferInstance, q⟩, (fun _ => 1), (fun _ => 0), ?_⟩
    intro h
    change (∑ n, q n • (J (R := R) ^ (n : ℕ)).val (fun _ => 1)) =
      ∑ n, q n • (J (R := R) ^ (n : ℕ)).val (fun _ => 0) at h
    have he := congrFun h (Sum.inl false)
    simpa [Fin.sum_univ_four, q] using he

def mixtureRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@unique_idempotent_mixture.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.QuadraticForms.EvolutionAlgebras.WeightedTernaryCyclicFour.unique_idempotent_mixture.__information_unit
  realizationName := `Reg.D5.S3.QuadraticForms.EvolutionAlgebras.WeightedTernaryCyclicFour.mixtureFamily
  realizationSource := none
  generated := false
  arena := .source ⟨mixtureArena⟩
  objectArena := .source ⟨mixtureArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source mixtureArena ⟨mixtureFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x =>
    letI := p.2.1
    ∑ n, p.2.2 n • (@J p.1 p.2.1 ^ (n : ℕ)).val x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuadraticForms.EvolutionAlgebras.WeightedTernaryCyclicFour
    definition := none
    coordinates := #[0, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "arg", "body", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev coefficientRing := Σ R : Type u, CommRing R

abbrev squareSignature : Signature where
  Params := coefficientRing.{u}
  State p := Coordinates p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Coordinates p.1
  Anchor := Empty
  finiteAnchor := inferInstance

def squareReadout : Realization squareSignature.{u} :=
  realize squareSignature (fun _ p x => (@J p.1 p.2 ^ (2 : ℕ)).val x) (fun e => nomatch e)

def identityReadout : Realization squareSignature.{u} :=
  realize squareSignature (fun _ _ x => x) (fun e => nomatch e)

abbrev squareArena : Arena where
  signature := squareSignature.{u}
  Law obs := ∀ {R : Type u} [inst : CommRing R] (x : Coordinates R),
    obs.readout () ⟨R, inst⟩ x = -x

private theorem identity_rejected : ¬ squareArena.{u}.Law identityReadout := by
  intro h
  let R := ULift.{u} ℚ
  have he := congrFun (h (R := R) (fun _ => 1)) (Sum.inl false)
  change (1 : R) = -1 at he
  exact (by decide : (1 : R) ≠ -1) he

def squareFamily : Registration squareArena.{u} (type_of% (@J_square.{u})) where
  actual := squareReadout
  bridge := Iff.rfl
  variation := ⟨@J_square, identityReadout, identity_rejected⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨identityReadout, ?_, rfl, identity_rejected⟩
      intro j hj
      exact (hj (Subsingleton.elim _ _)).elim
    · intro i
      exact nomatch i
  dependence := by
    intro i
    let R := ULift.{u} ℚ
    refine ⟨⟨R, inferInstance⟩, (fun _ => 1), (fun _ => 0), ?_⟩
    intro h
    change (J (R := R) ^ 2).val (fun _ => 1) = (J (R := R) ^ 2).val (fun _ => 0) at h
    rw [J_square, J_square] at h
    have he := congrFun (neg_injective h) (Sum.inl false)
    exact (one_ne_zero : (1 : R) ≠ 0) he

def squareRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@J_square.{u}) (Realization squareSignature.{u}) Unit Unit where
  unitName := `D5.S3.QuadraticForms.EvolutionAlgebras.WeightedTernaryCyclicFour.J_square.__information_unit
  realizationName := `Reg.D5.S3.QuadraticForms.EvolutionAlgebras.WeightedTernaryCyclicFour.squareFamily
  realizationSource := none
  generated := false
  arena := .source ⟨squareArena⟩
  objectArena := .source ⟨squareArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source squareArena ⟨squareFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize squareSignature (fun _ p x => (@J p.1 p.2 ^ (2 : ℕ)).val x)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuadraticForms.EvolutionAlgebras.WeightedTernaryCyclicFour
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev tableSignature : Signature where
  Params := coefficientRing.{u}
  State _ := Fin 3 → Index
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Coordinates p.1
  Anchor := Empty
  finiteAnchor := inferInstance

def tableReadout : Realization tableSignature.{u} :=
  realize tableSignature (fun _ p t => @product p.1 p.2 (@basis p.1 p.2 ∘ t))
    (fun e => nomatch e)

def constantReadout : Realization tableSignature.{u} :=
  realize tableSignature (fun _ p _ _ => @One.one p.1 p.2.toOne) (fun e => nomatch e)

abbrev tableArena : Arena where
  signature := tableSignature.{u}
  Law obs := ∀ {R : Type u} [inst : CommRing R],
    let e (v : Bool) := basis (R := R) (.inl v)
    let f (v : Bool) := basis (R := R) (.inr v)
    product (fun _ => e false) = e false + f false + e true ∧
    product (fun _ => e true) = e true + f true - e false ∧
    product (fun _ => f false) = e false ∧
    product (fun _ => f true) = e true ∧
    (∀ t : Fin 3 → Index, (∃ k l, t k ≠ t l) → obs.readout () ⟨R, inst⟩ t = 0)

private def mixedTuple (n : Fin 3) : Index := if n = 0 then .inl false else .inl true

private theorem mixedTuple_mixed : ∃ k l, mixedTuple k ≠ mixedTuple l :=
  ⟨0, 1, by decide⟩

private theorem constant_rejected : ¬ tableArena.{u}.Law constantReadout := by
  intro h
  let R := ULift.{u} ℚ
  have he := congrFun ((h (R := R)).2.2.2.2 mixedTuple mixedTuple_mixed) (Sum.inl false)
  exact (one_ne_zero : (1 : R) ≠ 0) he

def tableFamily : Registration tableArena.{u} (type_of% (@multiplication_table.{u})) where
  actual := tableReadout
  bridge := Iff.rfl
  variation := ⟨@multiplication_table, constantReadout, constant_rejected⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨constantReadout, ?_, rfl, constant_rejected⟩
      intro j hj
      exact (hj (Subsingleton.elim _ _)).elim
    · intro i
      exact nomatch i
  dependence := by
    intro i
    let R := ULift.{u} ℚ
    refine ⟨⟨R, inferInstance⟩, (fun _ => .inr false), mixedTuple, ?_⟩
    intro h
    change product (fun _ => basis (R := R) (.inr false)) =
      product (basis (R := R) ∘ mixedTuple) at h
    have ht := multiplication_table (R := R)
    rw [ht.2.2.1, ht.2.2.2.2 mixedTuple mixedTuple_mixed] at h
    exact (basis (R := R)).linearIndependent.ne_zero (.inl false) h

def tableRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@multiplication_table.{u}) (Realization tableSignature.{u}) Unit Unit where
  unitName := `D5.S3.QuadraticForms.EvolutionAlgebras.WeightedTernaryCyclicFour.multiplication_table.__information_unit
  realizationName := `Reg.D5.S3.QuadraticForms.EvolutionAlgebras.WeightedTernaryCyclicFour.tableFamily
  realizationSource := none
  generated := false
  arena := .source ⟨tableArena⟩
  objectArena := .source ⟨tableArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source tableArena ⟨tableFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize tableSignature
    (fun _ p t => @product p.1 p.2 (@basis p.1 p.2 ∘ t)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuadraticForms.EvolutionAlgebras.WeightedTernaryCyclicFour
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg", "arg", "arg",
        "body", "body", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.QuadraticForms.EvolutionAlgebras.WeightedTernaryCyclicFour
