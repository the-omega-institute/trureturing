import D5.S0.Computability.GuardedRules.Commutation
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observation of total maps in the commutation criteria for guarded rules. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S0.Computability.GuardedRules.Commutation

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.D5.S0.Computability.GuardedRules.Commutation

universe u v

/-- The rule on one register that adds one. -/
private noncomputable def add : Rule PUnit.{u + 1} := ⟨Finsupp.single PUnit.unit 1, 0⟩

/-- The rule on one register that removes one. -/
private noncomputable def remove : Rule PUnit.{u + 1} := ⟨0, Finsupp.single PUnit.unit 1⟩

private theorem add_reduced : add.{u}.Reduced := fun i => by simp [add]

private theorem remove_reduced : remove.{u}.Reduced := fun i => by simp [remove]

private theorem add_ne_id : add.{u}.T ≠ fun s => s := fun h => by
  simpa [add, Rule.T] using DFunLike.congr_fun (congrFun h 0) PUnit.unit

private theorem trivial_eq_id : (⟨0, 0⟩ : Rule PUnit.{u + 1}).T = fun s => s := by
  funext s
  simp [Rule.T]

namespace CommuteIff

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Type u) (fun I => Rule I) (fun I => (I →₀ ℕ) → (I →₀ ℕ))

private noncomputable def actual : Realization signature.{u} :=
  realize signature (fun _ _ r => r.T) (fun e => nomatch e)

/-- The total map of the first rule is replaced by the identity, which commutes with everything. -/
private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ s => s) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {I : Type u} (r r' : Rule I),
      Function.Commute (R.readout () I r) r'.T ↔
      (r.disp = 0 ∨ r'.disp = 0) ∨
      (r.disp = r'.disp ∧ ∀ i, r.disp i ≠ 0 → r.d i = r'.d i) ∨
      ((∀ i, r.disp i ≠ 0 → r'.d i ≤ min (r.a i) (r.d i)) ∧
        ∀ i, r'.disp i ≠ 0 → r.d i ≤ min (r'.a i) (r'.d i))

private theorem rejected_fails : ¬ arena.{u}.Law rejected := by
  intro law
  have h := (law add remove).1 fun _ => rfl
  rcases h with (h | h) | h | h
  · simpa [Rule.disp, add] using congrFun h PUnit.unit
  · simpa [Rule.disp, remove] using congrFun h PUnit.unit
  · have := congrFun h.1 PUnit.unit
    norm_num [Rule.disp, add, remove] at this
  · simpa [Rule.disp, add, remove] using h.1 PUnit.unit

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨PUnit.{u + 1}, add, ⟨0, 0⟩, fun h => add_ne_id (h.trans ?_)⟩
  exact trivial_eq_id

noncomputable def source :
    Registration arena.{u} (type_of% @commute_iff.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@commute_iff, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@commute_iff.{u})
    (Realization signature.{u}) Unit Unit where
  unitName := .str ``commute_iff "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature (fun _ _ r => r.T) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.GuardedRules.Commutation
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CommuteIff

namespace CommuteIffOfReduced

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Type u) (fun I => Rule I) (fun I => (I →₀ ℕ) → (I →₀ ℕ))

private noncomputable def actual : Realization signature.{u} :=
  realize signature (fun _ _ r => r.T) (fun e => nomatch e)

/-- The total map of the first rule is replaced by the identity, which commutes with everything. -/
private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ s => s) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {I : Type u} {r r' : Rule I} (_ : r.Reduced) (_ : r'.Reduced),
      (Function.Commute (R.readout () I r) r'.T ↔ r = r' ∨ conflictSet r r' = ∅) ∧
    (r ≠ r' → ∀ i ∈ conflictSet r r',
      r.T (r'.T (r.d + r'.d - Finsupp.single i 1)) ≠ r'.T (r.T (r.d + r'.d - Finsupp.single i 1)))

private theorem rejected_fails : ¬ arena.{u}.Law rejected := by
  intro law
  rcases (law add_reduced remove_reduced).1.1 fun _ => rfl with h | h
  · simpa [add, remove] using DFunLike.congr_fun (congrArg Rule.a h) PUnit.unit
  · have hi : PUnit.unit ∈ conflictSet add.{u} remove := by simp [conflictSet, add, remove]
    rw [h] at hi
    exact hi

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨PUnit.{u + 1}, add, ⟨0, 0⟩, fun h => add_ne_id (h.trans ?_)⟩
  exact trivial_eq_id

noncomputable def source :
    Registration arena.{u} (type_of% @commute_iff_of_reduced.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@commute_iff_of_reduced, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@commute_iff_of_reduced.{u})
    (Realization signature.{u}) Unit Unit where
  unitName := .str ``commute_iff_of_reduced "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature (fun _ _ r => r.T) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.GuardedRules.Commutation
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CommuteIffOfReduced

namespace SeparatedIff

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ I : Type u, Σ J : Type v, J → Rule I) (fun p => p.2.1)
    (fun p => (p.1 →₀ ℕ) → (p.1 →₀ ℕ))

private noncomputable def actual : Realization signature.{u,v} :=
  realize signature (fun _ p j => (p.2.2 j).T) (fun e => nomatch e)

/-- Every total map is replaced by the identity, so that all rules seem to commute. -/
private def rejected : Realization signature.{u,v} :=
  realize signature (fun _ _ _ s => s) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u,v}
  Law R := ∀ {I : Type u} {J : Type v} {r : J → Rule I},
      Separated r ↔ (∀ j, (r j).Reduced) ∧
      (Pairwise fun j t => Function.Commute (R.readout () ⟨I, J, r⟩ j) (r t).T) ∧
      ∀ j t, j ≠ t → r j = r t → (r j).d = 0

private theorem rejected_fails : ¬ arena.{u,v}.Law rejected := by
  intro law
  let r : ULift.{v} Bool → Rule PUnit.{u + 1} := fun b =>
    ⟨0, Finsupp.single PUnit.unit (if b.down then 1 else 2)⟩
  have hinj : Function.Injective r := fun j t h => by
    have := DFunLike.congr_fun (congrArg Rule.d h) PUnit.unit
    rcases j with ⟨_ | _⟩ <;> rcases t with ⟨_ | _⟩ <;> simp [r] at this ⊢
  have h := (law (r := r)).2 ⟨fun _ _ => by simp [r], fun _ _ _ _ => rfl,
    fun _ _ hne h => absurd (hinj h) hne⟩
  have := h.1 ⟨true⟩ ⟨false⟩ (by simp) PUnit.unit
  simp [r] at this

private theorem dependence : ObservationalDependence signature.{u,v} actual := by
  intro _
  refine ⟨⟨PUnit.{u + 1}, ULift.{v} Bool, fun b => if b.down then add else ⟨0, 0⟩⟩, ⟨true⟩,
    ⟨false⟩,
    fun h => add_ne_id ?_⟩
  have h1 : add.{u}.T = (⟨0, 0⟩ : Rule PUnit.{u + 1}).T := by
    simpa [actual, realize] using h
  exact h1.trans trivial_eq_id

noncomputable def source :
    Registration arena.{u,v} (type_of% @separated_iff.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@separated_iff, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@separated_iff.{u,v})
    (Realization signature.{u,v}) Unit Unit where
  unitName := .str ``separated_iff "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨source.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature (fun _ p j => (p.2.2 j).T) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.GuardedRules.Commutation
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "fn", "arg", "arg", "body", "body", "fn",
        "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SeparatedIff

end Reg.D5.S0.Computability.GuardedRules.Commutation
