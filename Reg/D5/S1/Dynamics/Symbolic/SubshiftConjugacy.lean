import D5.S1.Dynamics.Symbolic.SubshiftConjugacy
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observations of the letter map of a letterwise conjugacy and of the number of points of a
period. -/

namespace Reg.D5.S1.Dynamics.Symbolic.SubshiftConjugacy

open _root_.D5.S1.Dynamics.Symbolic.SubshiftConjugacy
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Set SymbolicDynamics SymbolicDynamics.FullShift

noncomputable section

universe u v

set_option linter.checkUnivs false

/-! ### The letter map of a letterwise conjugacy -/

private abbrev LetterParams := Σ X : Type u, Σ Y : Type v, X → Y

private abbrev letterSignature := signature LetterParams.{u, v} (fun p => p.1) (fun p => p.2.1)

private def letterActual : Realization letterSignature.{u, v} :=
  realize letterSignature (fun _ p x => p.2.2 x) (fun e => nomatch e)

/-- The letter map frozen at one letter. -/
private def letterErased : Realization letterSignature.{u, v} :=
  realize letterSignature (fun _ p x => p.2.2 (Classical.choice ⟨x⟩)) (fun e => nomatch e)

private abbrev letterArena : Arena where
  signature := letterSignature.{u, v}
  Law R := ∀ {X : Type u} {Y : Type v} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] {S : Subshift X ℤ} {T : Subshift Y ℤ} {φ : X → Y},
    Continuous φ → BijOn (fun x k => φ (x k)) S.carrier T.carrier →
    ∃ e : S.carrier ≃ₜ T.carrier,
      (∀ x k, (e x : ℤ → Y) k = R.readout () ⟨X, Y, φ⟩ ((x : ℤ → X) k)) ∧
      ∀ x : S.carrier,
        (e ⟨shift 1 (x : ℤ → X), S.mapsTo 1 x.2⟩ : ℤ → Y) = shift 1 (e x : ℤ → Y)

private theorem letterErased_rejected : ¬ letterArena.{u, v}.Law letterErased := by
  intro h
  let φ : ULift.{u} Bool → ULift.{v} Bool := fun x => ⟨x.down⟩
  have hφ : BijOn (fun x k => φ (x k)) (fullShift (ULift.{u} Bool) ℤ).carrier
      (fullShift (ULift.{v} Bool) ℤ).carrier := by
    refine ⟨fun _ _ => mem_univ _, fun x _ x' _ hx => funext fun k => ?_, fun y _ =>
      ⟨fun k => ⟨(y k).down⟩, mem_univ _, rfl⟩⟩
    have := congrArg ULift.down (congrFun hx k)
    exact congrArg ULift.up this
  obtain ⟨e, he, -⟩ := h (S := fullShift (ULift.{u} Bool) ℤ) (T := fullShift (ULift.{v} Bool) ℤ)
    continuous_of_discreteTopology hφ
  have h1 : (e ⟨fun _ => ⟨true⟩, mem_univ _⟩ : ℤ → ULift.{v} Bool) =
      e ⟨fun _ => ⟨false⟩, mem_univ _⟩ := funext fun k => by
    rw [he, he]
    rfl
  have h2 := congrArg (fun z : (fullShift (ULift.{u} Bool) ℤ).carrier => (z : ℤ → ULift Bool) 0)
    (e.injective (Subtype.ext h1))
  exact absurd h2 (by decide)

private theorem letterDependence : ObservationalDependence letterSignature.{u, v}
    letterActual := by
  rintro ⟨⟩
  refine ⟨⟨ULift.{u} Bool, ULift.{v} Bool, fun x => ⟨x.down⟩⟩, ⟨true⟩, ⟨false⟩, ?_⟩
  decide

def letterSource : Registration letterArena.{u, v}
    (type_of% @exists_homeomorph_of_letter.{u, v}) where
  actual := letterActual
  bridge := Iff.rfl
  variation := ⟨@exists_homeomorph_of_letter, letterErased, letterErased_rejected⟩
  sensitivity := sensitivity letterArena.Law letterActual letterErased letterErased_rejected
  dependence := letterDependence

def letterAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_homeomorph_of_letter.{u, v}) (Realization letterSignature.{u, v}) Unit Unit where
  unitName := .str ``exists_homeomorph_of_letter "audit"
  realizationName := ``letterSource
  realizationSource := none
  generated := false
  arena := .source ⟨letterArena⟩
  objectArena := .source ⟨letterArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source letterArena ⟨letterSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize letterSignature (fun _ p x => p.2.2 x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Dynamics.Symbolic.SubshiftConjugacy
    definition := none
    coordinates := #[0, 1, 8]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "arg", "body", "fn", "arg", "body", "body", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! ### The number of points of period `n` -/

private abbrev PeriodicParams := Σ X : Type u, Σ _ : TopologicalSpace X, Subshift X ℤ

private abbrev periodicSignature := signature PeriodicParams.{u} (fun _ => ℕ) (fun _ => ℕ∞)

private def periodicActual : Realization periodicSignature.{u} :=
  realize periodicSignature
    (fun _ p n => {x | x ∈ @Subshift.carrier p.1 p.2.1 ℤ _ p.2.2 ∧ ∀ k, x (k + n) = x k}.encard)
    (fun e => nomatch e)

private def periodicErased : Realization periodicSignature.{u} :=
  realize periodicSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev periodicArena : Arena where
  signature := periodicSignature.{u}
  Law R := ∀ {X : Type u} {Y : Type v} [tX : TopologicalSpace X] [TopologicalSpace Y]
    {S : Subshift X ℤ} {T : Subshift Y ℤ}, Conjugate S T → ∀ n : ℕ,
    R.readout () ⟨X, tX, S⟩ n = {y | y ∈ T.carrier ∧ ∀ k, y (k + n) = y k}.encard

private theorem periodicErased_rejected : ¬ periodicArena.{u, v}.Law periodicErased := by
  intro h
  obtain ⟨e, -, he⟩ := exists_homeomorph_of_letter (S := fullShift PUnit.{u + 1} ℤ)
    (T := fullShift PUnit.{v + 1} ℤ) (φ := fun _ => PUnit.unit) continuous_const
    ⟨fun _ _ => mem_univ _, fun _ _ _ _ _ => Subsingleton.elim _ _,
      fun y _ => ⟨fun _ => PUnit.unit, mem_univ _, Subsingleton.elim _ _⟩⟩
  have h0 : {y | y ∈ (fullShift PUnit.{v + 1} ℤ).carrier ∧ ∀ k, y (k + (1 : ℕ)) = y k}.encard =
      0 := (h ⟨e, he⟩ 1).symm
  have hmem : (fun _ => PUnit.unit : ℤ → PUnit.{v + 1}) ∈
      {y | y ∈ (fullShift PUnit.{v + 1} ℤ).carrier ∧ ∀ k, y (k + (1 : ℕ)) = y k} :=
    ⟨mem_univ _, fun _ => rfl⟩
  rw [encard_eq_zero] at h0
  rw [h0] at hmem
  exact hmem

/-- A sequence of period one is constant. -/
private theorem eq_const_of_periodic {Z : Type*} {x : ℤ → Z} (h : ∀ k, x (k + (1 : ℕ)) = x k)
    (k : ℤ) : x k = x 0 := by
  have h' : ∀ k, x (k + 1) = x k := fun k => by simpa using h k
  induction k using Int.induction_on with
  | zero => rfl
  | succ k ih => rw [h', ih]
  | pred k ih => rw [← h' (-(k : ℤ) - 1), sub_add_cancel, ih]

private theorem periodicDependence : ObservationalDependence periodicSignature.{u}
    periodicActual := by
  rintro ⟨⟩
  refine ⟨⟨ULift.{u} Bool, inferInstance, fullShift (ULift.{u} Bool) ℤ⟩, 0, 1, ?_⟩
  change {x : ℤ → ULift.{u} Bool | x ∈ (fullShift (ULift.{u} Bool) ℤ).carrier ∧
      ∀ k, x (k + ((0 : ℕ) : ℤ)) = x k}.encard ≠
    {x : ℤ → ULift.{u} Bool | x ∈ (fullShift (ULift.{u} Bool) ℤ).carrier ∧
      ∀ k, x (k + ((1 : ℕ) : ℤ)) = x k}.encard
  have h0 : {x : ℤ → ULift.{u} Bool | x ∈ (fullShift (ULift.{u} Bool) ℤ).carrier ∧
      ∀ k, x (k + ((0 : ℕ) : ℤ)) = x k} = univ :=
    eq_univ_of_forall fun x => ⟨mem_univ _, fun k => by rw [Nat.cast_zero, add_zero]⟩
  have h1 : {x : ℤ → ULift.{u} Bool | x ∈ (fullShift (ULift.{u} Bool) ℤ).carrier ∧
      ∀ k, x (k + ((1 : ℕ) : ℤ)) = x k}.Finite :=
    (finite_range fun c : ULift.{u} Bool => fun _ : ℤ => c).subset fun x hx =>
      ⟨x 0, funext fun k => (eq_const_of_periodic hx.2 k).symm⟩
  have : Nontrivial (ULift.{u} Bool) := ⟨⟨true⟩, ⟨false⟩, by decide⟩
  rw [h0, encard_univ, ENat.card_eq_top_of_infinite]
  exact h1.encard_lt_top.ne'

def periodicSource : Registration periodicArena.{u, v}
    (type_of% @encard_periodic_of_conjugate.{u, v}) where
  actual := periodicActual
  bridge := Iff.rfl
  variation := ⟨@encard_periodic_of_conjugate, periodicErased, periodicErased_rejected⟩
  sensitivity := sensitivity periodicArena.Law periodicActual periodicErased
    periodicErased_rejected
  dependence := periodicDependence

def periodicAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@encard_periodic_of_conjugate.{u, v}) (Realization periodicSignature.{u}) Unit Unit where
  unitName := .str ``encard_periodic_of_conjugate "audit"
  realizationName := ``periodicSource
  realizationSource := none
  generated := false
  arena := .source ⟨periodicArena⟩
  objectArena := .source ⟨periodicArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source periodicArena ⟨periodicSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize periodicSignature
    (fun _ p n => {x | x ∈ @Subshift.carrier p.1 p.2.1 ℤ _ p.2.2 ∧ ∀ k, x (k + n) = x k}.encard)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Dynamics.Symbolic.SubshiftConjugacy
    definition := none
    coordinates := #[0, 4]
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

end Reg.D5.S1.Dynamics.Symbolic.SubshiftConjugacy
