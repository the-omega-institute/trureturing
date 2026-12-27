import D5.S0.Computability.GuardedRules.ReducedSchedules
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observation of end states of words and of rounds for commuting reduced rules. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S0.Computability.GuardedRules.ReducedSchedules

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.D5.S0.Computability.GuardedRules.Commutation
open _root_.D5.S0.Computability.GuardedRules.FiringSequences
open _root_.D5.S0.Computability.GuardedRules.ReducedSchedules

universe u v

/-- One register holding the value one. -/
private noncomputable def one : PUnit.{u + 1} →₀ ℕ := Finsupp.single PUnit.unit 1

/-- The rule on one register that removes one. -/
private noncomputable def remove : Rule PUnit.{u + 1} := ⟨0, one⟩

namespace HaltsOfCommuting

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ I : Type u, Σ J : Type v, Σ _ : J → Rule I, (I →₀ ℕ))
    (fun p => List p.2.1) (fun p => p.1 →₀ ℕ)

private noncomputable def actual : Realization signature.{u,v} :=
  realize signature (fun _ p w => run p.2.2.1 w p.2.2.2) (fun e => nomatch e)

/-- Every word is sent to the zero state. -/
private def rejected : Realization signature.{u,v} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u,v}
  Law R := ∀ {I : Type u} {J : Type v} {r : J → Rule I} [DecidableEq J] (_ : ∀ j, (r j).Reduced)
    (_ : Function.Injective r)
    (_ : Pairwise fun j t => Function.Commute (r j).T (r t).T),
      ((∃ s w, IsMaximalWord r s w) ↔ ∀ j, (r j).d ≠ 0) ∧
    ((∀ j, (r j).d ≠ 0) → ∀ s : I →₀ ℕ,
      {j | firingCount (r j) s ≠ 0}.Finite ∧
      ∑ᶠ j, firingCount (r j) s ≤ s.sum (fun _ n => n) ∧
      (¬ ∃ σ, IsInfiniteFiring r s σ) ∧ (∃ w, IsMaximalWord r s w) ∧
      (∀ w, IsMaximalWord r s w ↔ ∀ j, w.count j = firingCount (r j) s) ∧
      ∀ w, IsMaximalWord r s w →
        w.length = ∑ᶠ j, firingCount (r j) s ∧ ∀ i, (R.readout () ⟨I, J, r, s⟩ w i : ℤ) =
          finalState r s i)

private theorem rejected_fails : ¬ arena.{u,v}.Law rejected := by
  intro law
  have h := ((law (I := PUnit) (J := PEmpty) (r := fun j => j.elim) (fun j => j.elim)
    (fun j => j.elim) (fun j => j.elim)).2 (fun j => j.elim) one).2.2.2.2.2 []
    ⟨trivial, fun j => j.elim⟩
  have h1 := h.2 PUnit.unit
  simp [rejected, realize, one, finalState, finsum_of_isEmpty] at h1

private theorem dependence : ObservationalDependence signature.{u,v} actual := by
  intro _
  refine ⟨⟨PUnit.{u + 1}, PUnit.{v + 1}, fun _ => remove, one⟩, [], [PUnit.unit], fun h => ?_⟩
  have h1 : one.{u} = remove.{u}.T one := h
  have h2 := DFunLike.congr_fun h1 PUnit.unit
  simp [remove, Rule.T, one] at h2

noncomputable def source :
    Registration arena.{u,v} (type_of% @halts_of_commuting.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@halts_of_commuting, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@halts_of_commuting.{u,v})
    (Realization signature.{u,v}) Unit Unit where
  unitName := .str ``halts_of_commuting "__information_unit"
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
    (realize signature (fun _ p w => run p.2.2.1 w p.2.2.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.GuardedRules.ReducedSchedules
    definition := none
    coordinates := #[0, 1, 2, 8]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "body", "body",
        "arg", "arg", "arg", "arg", "arg", "body", "body", "arg", "body", "fn", "arg", "arg",
        "fn", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end HaltsOfCommuting

namespace RunOfCommuting

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ I : Type u, Σ J : Type v, Σ _ : J → Rule I, (I →₀ ℕ))
    (fun p => List p.2.1) (fun p => p.1 →₀ ℕ)

private noncomputable def actual : Realization signature.{u,v} :=
  realize signature (fun _ p w => run p.2.2.1 w p.2.2.2) (fun e => nomatch e)

/-- Every word is sent to the zero state. -/
private def rejected : Realization signature.{u,v} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u,v}
  Law R := ∀ {I : Type u} {J : Type v} {r : J → Rule I} [DecidableEq J] (_ : ∀ j, (r j).Reduced)
      (_ : ∀ j, (r j).d ≠ 0)
    (_ : Function.Injective r) (_ : Pairwise fun j t => Function.Commute (r j).T (r t).T)
    (s : I →₀ ℕ) (w : List J),
      (∀ i, (R.readout () ⟨I, J, r, s⟩ w i : ℤ) =
      s i + ∑ᶠ j, ((min (w.count j) (firingCount (r j) s) : ℕ) : ℤ) * (r j).disp i) ∧
    ((∀ i, (run r w s i : ℤ) = finalState r s i) ↔ ∀ j, firingCount (r j) s ≤ w.count j)

private theorem rejected_fails : ¬ arena.{u,v}.Law rejected := by
  intro law
  have h1 := (law (I := PUnit) (J := PEmpty) (r := fun j => j.elim) (fun j => j.elim)
    (fun j => j.elim) (fun j => j.elim) (fun j => j.elim) one []).1 PUnit.unit
  simp [rejected, realize, one, finsum_of_isEmpty] at h1

private theorem dependence : ObservationalDependence signature.{u,v} actual := by
  intro _
  refine ⟨⟨PUnit.{u + 1}, PUnit.{v + 1}, fun _ => remove, one⟩, [], [PUnit.unit], fun h => ?_⟩
  have h1 : one.{u} = remove.{u}.T one := h
  have h2 := DFunLike.congr_fun h1 PUnit.unit
  simp [remove, Rule.T, one] at h2

noncomputable def source :
    Registration arena.{u,v} (type_of% @run_of_commuting.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@run_of_commuting, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@run_of_commuting.{u,v})
    (Realization signature.{u,v}) Unit Unit where
  unitName := .str ``run_of_commuting "__information_unit"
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
    (realize signature (fun _ p w => run p.2.2.1 w p.2.2.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.GuardedRules.ReducedSchedules
    definition := none
    coordinates := #[0, 1, 2, 8]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "body", "fn", "arg", "arg", "fn", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RunOfCommuting

namespace RoundsOfCommuting

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ I : Type u, Σ J : Type v, Σ _ : J → Rule I, (I →₀ ℕ))
    (fun p => List (Finset p.2.1)) (fun p => p.1 →₀ ℕ)

private noncomputable def actual : Realization signature.{u,v} :=
  realize signature (fun _ p Ws => runRounds p.2.2.1 Ws p.2.2.2) (fun e => nomatch e)

/-- Every list of rounds is sent to the zero state. -/
private def rejected : Realization signature.{u,v} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u,v}
  Law R := ∀ {I : Type u} {J : Type v} {r : J → Rule I} (_ : ∀ j, (r j).Reduced)
      (_ : ∀ j, (r j).d ≠ 0)
    (_ : Function.Injective r) (_ : Pairwise fun j t => Function.Commute (r j).T (r t).T)
    (s : I →₀ ℕ),
      (∀ j, j ∈ enabledSet r s ↔ (r j).d ≤ s) ∧ ∑ j ∈ enabledSet r s, (r j).d ≤ s ∧
    (∀ n, RoundsFirable r (greedy r n s) s ∧
      (Halted r (runRounds r (greedy r n s) s) ↔ ⨆ j, firingCount (r j) s ≤ n)) ∧
    (∀ Ws, RoundsFirable r Ws s → Halted r (runRounds r Ws s) →
      ⨆ j, firingCount (r j) s ≤ Ws.length ∧ ∀ i, (R.readout () ⟨I, J, r, s⟩ Ws i : ℤ) =
        finalState r s i) ∧
    (∀ ws : List (List J), (∀ w ∈ ws, w.Nodup) → IsMaximalWord r s ws.flatten →
      ⨆ j, firingCount (r j) s ≤ ws.length)

private theorem rejected_fails : ¬ arena.{u,v}.Law rejected := by
  intro law
  have h := (law (I := PUnit) (J := PEmpty) (r := fun j => j.elim) (fun j => j.elim)
    (fun j => j.elim) (fun j => j.elim) (fun j => j.elim) one).2.2.2.1 []
    trivial fun j => j.elim
  have h1 := h.2 PUnit.unit
  simp [rejected, realize, one, finalState, finsum_of_isEmpty] at h1

private theorem dependence : ObservationalDependence signature.{u,v} actual := by
  intro _
  refine ⟨⟨PUnit.{u + 1}, PUnit.{v + 1}, fun _ => remove, one⟩, [], [{PUnit.unit}], fun h => ?_⟩
  have h1 : one.{u} = fireSet (fun _ : PUnit.{v + 1} => remove.{u}) {PUnit.unit} one := h
  have h2 := DFunLike.congr_fun h1 PUnit.unit
  simp [fireSet, remove, one] at h2

noncomputable def source :
    Registration arena.{u,v} (type_of% @rounds_of_commuting.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@rounds_of_commuting, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@rounds_of_commuting.{u,v})
    (Realization signature.{u,v}) Unit Unit where
  unitName := .str ``rounds_of_commuting "__information_unit"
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
    (realize signature (fun _ p Ws => runRounds p.2.2.1 Ws p.2.2.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.GuardedRules.ReducedSchedules
    definition := none
    coordinates := #[0, 1, 2, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg", "arg",
        "arg", "fn", "arg", "body", "body", "body", "arg", "body", "fn", "arg", "arg", "fn",
        "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RoundsOfCommuting

end Reg.D5.S0.Computability.GuardedRules.ReducedSchedules
