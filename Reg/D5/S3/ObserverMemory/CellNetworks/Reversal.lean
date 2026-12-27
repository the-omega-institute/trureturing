import D5.S3.ObserverMemory.CellNetworks.Reversal
import Mathlib.GroupTheory.Perm.Support
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Reversed ticks, public histories, and trajectories under varying controls. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.ObserverMemory.CellNetworks.Reversal

open Equiv
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.D5.S3.ObserverMemory.CellNetworks.Symmetries
open _root_.D5.S3.ObserverMemory.CellNetworks.Reversal

universe u

/-- One cell with `d` axes and no neighbours. -/
private noncomputable def isolated (d : ℕ) : Network d PUnit.{u + 1} where
  graph := ⊥
  locallyFinite _ := (Set.toFinite _).fintype
  label _ _ := 1

/-- The world of the isolated cell with all bits zero and all digits `2`. -/
private def still : PUnit.{u + 1} → Cell 1 := fun _ => ⟨0, 0, fun _ => (0, 1)⟩

/-- This world does not change. -/
private theorem step_still : (isolated.{u} 1).step 0 still = still := by
  funext i
  have h1 : (isolated.{u} 1).field (fun j => (still j).n) i = 0 :=
    Finset.sum_eq_zero fun j hj => ((isolated.{u} 1).graph.mem_neighborFinset i j |>.1 hj).elim
  have h2 : ∀ k : ZMod 1, (0 : ZMod 2) + door (0, 1) 0 0 + 0 = 0 ∧
      rot ((0, 1) + 0) = (0, 1) := by decide
  have h3 : (isolated.{u} 1).step 0 still i = ⟨0, 0 + doors 0 (fun _ => (0, 1)) +
      (isolated.{u} 1).field (fun j => (still j).n) i, turn ((fun _ => (0, 1)) + 0)⟩ := rfl
  rw [h3, h1]
  exact Cell.ext rfl (funext fun k => (h2 k).1) (funext fun k => (h2 k).2)

private theorem history_still (t : ℤ) : history (isolated.{u} 1) 0 still t = 0 := by
  funext i
  change (((isolated.{u} 1).step 0 ^ t) still i).n = 0
  rw [Perm.zpow_apply_eq_self_of_apply_eq_self step_still]
  rfl

/-- The public history of the all-zero world is not symmetric in time. -/
private theorem history_zero : ∃ t : ℤ, history (isolated.{u} 1) 0 zeroWorld t ≠
    history (isolated.{u} 1) 0 zeroWorld (-t) :=
  no_reversed_history (isolated.{u} 1) (isolated.{u} 1) 1 0 zeroWorld

namespace TimeReversal

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ d : ℕ, Σ V : Type u, Σ _ : Network d V, V → Word d)
    (fun p => p.2.1 → Cell p.1)
    (fun p => p.2.1 → Cell p.1)

private noncomputable def actual : Realization signature.{u} :=
  realize signature (fun _ p a =>
    p.2.2.1.tick turn.symm (fun i => turn (p.2.2.2 i) + fun _ => (1, 0)) a)
    (fun e => nomatch e)

/-- Every world is declared to be sent to the all-zero world. -/
private noncomputable def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => fun _ => ⟨0, 0, 0⟩) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law F := ∀ {d : ℕ} {V : Type u} (N : Network d V) (c : V → Word d),
    (∀ W, mirror N (mirror N W) = W) ∧
    ∀ W, mirror N ((N.step c).symm (mirror N W)) = F.readout () ⟨d, V, N, c⟩ W

private theorem rejected_fails : ¬ arena.{u}.Law rejected := by
  intro law
  have h : ∀ W, (isolated.{u} 1).tick turn.symm (fun i => turn ((0 : PUnit.{u + 1} → Word 1) i) +
      fun _ => (1, 0)) W = fun _ => ⟨0, 0, 0⟩ := fun W =>
    ((time_reversal (isolated.{u} 1) 0).2 W).symm.trans ((law (isolated.{u} 1) 0).2 W)
  have h1 := Equiv.injective _ ((h still).trans (h zeroWorld).symm)
  have h2 : ((0, 1) : Digit) = 0 := congrFun (congrArg Cell.u (congrFun h1 PUnit.unit)) 0
  exact absurd h2 (by decide)

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨⟨1, PUnit, isolated 1, 0⟩, still, zeroWorld, fun h => ?_⟩
  have h1 := Equiv.injective _ h
  have h2 : ((0, 1) : Digit) = 0 := congrFun (congrArg Cell.u (congrFun h1 PUnit.unit)) 0
  exact absurd h2 (by decide)

noncomputable def source : Registration arena.{u} (type_of% @time_reversal.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@time_reversal.{u}, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@time_reversal.{u})
    (Realization signature.{u}) Unit Unit where
  unitName := .str ``time_reversal "__information_unit"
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
    (realize signature (fun _ p a =>
    p.2.2.1.tick turn.symm (fun i => turn (p.2.2.2 i) + fun _ => (1, 0)) a)
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ObserverMemory.CellNetworks.Reversal
    definition := none
    coordinates := #[0, 1, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end TimeReversal

namespace ReversedHistoryIff

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ d : ℕ, Σ V : Type u, Σ _ : Network d V, Σ _ : V → Word d, V → Cell d)
    (fun _ => ℤ)
    (fun p => p.2.1 → Bits p.1)

private noncomputable def actual : Realization signature.{u} :=
  realize signature (fun _ p a => history p.2.2.1 p.2.2.2.1 p.2.2.2.2 (-a))
    (fun e => nomatch e)

/-- All reversed public histories are declared to vanish. -/
private noncomputable def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => fun _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law F := ∀ {d : ℕ} {V : Type u} (N : Network d V) (c c' : V → Word d) (W : V → Cell d),
    (∃ W', ∀ t, history N c' W' t = F.readout () ⟨d, V, N, c, W⟩ t) ↔
      ∀ i, ∃ u' : Word d, ∀ s : ℤ,
        doors (history N c W s i) ((turnBy (c' i) ^ (-s)) u') =
          doors (history N c W s i) ((turnBy (c i) ^ s) (W i).u)

private theorem rejected_fails : ¬ arena.{u}.Law rejected := by
  intro law
  have h := (law (isolated.{u} 1) 0 0 zeroWorld).1 ⟨still, history_still⟩
  obtain ⟨W', hW'⟩ := (reversed_history_iff (isolated.{u} 1) 0 0 zeroWorld).2 h
  obtain ⟨t, ht⟩ := no_reversed_history (isolated.{u} 1) (isolated.{u} 1) 1 0 W'
  exact ht (hW' t)

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  obtain ⟨t, ht⟩ := history_zero.{u}
  refine ⟨⟨1, PUnit, isolated 1, 0, zeroWorld⟩, -t, t, fun h => ht ?_⟩
  have h' : history (isolated.{u} 1) 0 zeroWorld (- -t) =
      history (isolated.{u} 1) 0 zeroWorld (-t) := h
  rwa [neg_neg] at h'

noncomputable def source : Registration arena.{u} (type_of% @reversed_history_iff.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@reversed_history_iff.{u}, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@reversed_history_iff.{u})
    (Realization signature.{u}) Unit Unit where
  unitName := .str ``reversed_history_iff "__information_unit"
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
    (realize signature (fun _ p a => history p.2.2.1 p.2.2.2.1 p.2.2.2.2 (-a))
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ObserverMemory.CellNetworks.Reversal
    definition := none
    coordinates := #[0, 1, 2, 3, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "arg", "body",
        "body", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ReversedHistoryIff

namespace NoReversedHistory

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ d : ℕ, Σ V : Type u, Σ _ : Network d V, Σ _ : V → Word d, V → Cell d)
    (fun _ => ℤ)
    (fun p => p.2.1 → Bits p.1)

private noncomputable def actual : Realization signature.{u} :=
  realize signature (fun _ p a => history p.2.2.1 p.2.2.2.1 p.2.2.2.2 a)
    (fun e => nomatch e)

/-- Every public history is declared to be the reversed history of the all-zero world. -/
private noncomputable def rejected : Realization signature.{u} :=
  realize signature (fun _ p a => history p.2.2.1 0 zeroWorld (-a)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law F := ∀ {d : ℕ} {V : Type u} (N : Network d V) [Nonempty V] (N' : Network d V)
    (g : Relabelling d V) (c' : V → Word d) (W' : V → Cell d),
    ∃ t, F.readout () ⟨d, V, N', c', W'⟩ t ≠ g.words (history N 0 zeroWorld (-t))

private theorem rejected_fails : ¬ arena.{u}.Law rejected := by
  intro law
  obtain ⟨t, ht⟩ := law (isolated.{u} 1) (isolated.{u} 1) 1 0 zeroWorld
  exact ht rfl

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  obtain ⟨t, ht⟩ := history_zero.{u}
  exact ⟨⟨1, PUnit, isolated 1, 0, zeroWorld⟩, t, -t, ht⟩

noncomputable def source : Registration arena.{u} (type_of% @no_reversed_history.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@no_reversed_history.{u}, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@no_reversed_history.{u})
    (Realization signature.{u}) Unit Unit where
  unitName := .str ``no_reversed_history "__information_unit"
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
    (realize signature (fun _ p a => history p.2.2.1 p.2.2.2.1 p.2.2.2.2 a)
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ObserverMemory.CellNetworks.Reversal
    definition := none
    coordinates := #[0, 1, 4, 6, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg", "body",
        "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end NoReversedHistory

namespace ExistsControls

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ d : ℕ, Σ V : Type u, Σ _ : Network d V, Σ _ : ℤ → V → Word d, ℤ → V → Cell d)
    (fun _ => ℤ)
    (fun p => p.2.1 → Cell p.1)

private noncomputable def actual : Realization signature.{u} :=
  realize signature (fun _ p a => p.2.2.1.step (p.2.2.2.1 a) (p.2.2.2.2 a))
    (fun e => nomatch e)

/-- Every tick is declared to end in the all-zero world. -/
private noncomputable def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => fun _ => ⟨0, 0, 0⟩) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law F := ∀ {d : ℕ} {V : Type u} (N : Network d V) (ν : ℤ → V → Bits d),
    ∃ (c : ℤ → V → Word d) (X : ℤ → V → Cell d),
      (∀ t, X (t + 1) = F.readout () ⟨d, V, N, c, X⟩ t) ∧ ∀ t i, (X t i).n = ν t i

private theorem rejected_fails : ¬ arena.{u}.Law rejected := by
  intro law
  obtain ⟨c, X, h1, h2⟩ := law (isolated.{u} 1) fun _ _ _ => 1
  have h3 := h2 (0 + 1) PUnit.unit
  rw [h1] at h3
  have h4 : (0 : ZMod 2) = 1 := congrFun h3 0
  exact absurd h4 (by decide)

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨⟨1, PUnit, isolated 1, 0, fun t => if t = 0 then still else zeroWorld⟩, 0, 1,
    fun h => ?_⟩
  have h1 : (if (0 : ℤ) = 0 then still else zeroWorld : PUnit.{u + 1} → Cell 1) =
    if (1 : ℤ) = 0 then still else zeroWorld := Equiv.injective _ h
  have h2 : ((0, 1) : Digit) = 0 := congrFun (congrArg Cell.u (congrFun h1 PUnit.unit)) 0
  exact absurd h2 (by decide)

noncomputable def source : Registration arena.{u} (type_of% @exists_controls.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_controls.{u}, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_controls.{u})
    (Realization signature.{u}) Unit Unit where
  unitName := .str ``exists_controls "__information_unit"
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
    (realize signature (fun _ p a => p.2.2.1.step (p.2.2.2.1 a) (p.2.2.2.2 a))
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ObserverMemory.CellNetworks.Reversal
    definition := none
    coordinates := #[0, 1, 2, 4, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "arg", "body", "fn", "arg", "body",
        "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ExistsControls

namespace NoUniformReversal

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ d : ℕ, Σ V : Type u, Σ _ : Relabelling d V, ℤ → V → Cell d)
    (fun _ => ℤ)
    (fun p => p.2.1 → Bits p.1)

private noncomputable def actual : Realization signature.{u} :=
  realize signature (fun _ p a => p.2.2.1.words fun i => (p.2.2.2 (-a) i).n)
    (fun e => nomatch e)

/-- All reversed and relabelled public histories are declared to vanish. -/
private noncomputable def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => fun _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law F := ∀ {d : ℕ} {V : Type u} (N : Network d V) [Nonempty V] (N' : Network d V)
    (g : Relabelling d V) (c c' : ℤ → V → Word d),
    ∃ X : ℤ → V → Cell d, (∀ t, X (t + 1) = N.step (c t) (X t)) ∧
      ∀ Y : ℤ → V → Cell d, (∀ t, Y (t + 1) = N'.step (c' t) (Y t)) →
        ∃ t, (fun i => (Y t i).n) ≠ F.readout () ⟨d, V, g, X⟩ t

private theorem rejected_fails : ¬ arena.{u}.Law rejected := by
  intro law
  obtain ⟨X, -, h⟩ := law (isolated.{u} 1) (isolated.{u} 1) 1 0 0
  obtain ⟨t, ht⟩ := h (fun _ => still) fun _ => step_still.symm
  exact ht rfl

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨⟨1, PUnit, 1, fun t _ => ⟨0, fun _ => t, 0⟩⟩, 0, 1, fun h => ?_⟩
  have h0 : (((-0 : ℤ)) : ZMod 2) = ((-1 : ℤ) : ZMod 2) := congrFun (congrFun h PUnit.unit) 0
  exact absurd h0 (by decide)

noncomputable def source : Registration arena.{u} (type_of% @no_uniform_reversal.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@no_uniform_reversal.{u}, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@no_uniform_reversal.{u})
    (Realization signature.{u}) Unit Unit where
  unitName := .str ``no_uniform_reversal "__information_unit"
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
    (realize signature (fun _ p a => p.2.2.1.words fun i => (p.2.2.2 (-a) i).n)
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ObserverMemory.CellNetworks.Reversal
    definition := none
    coordinates := #[0, 1, 5, 8]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg", "body",
        "arg", "body", "body", "arg", "body", "arg"]
      stateBinder := 11
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end NoUniformReversal

end Reg.D5.S3.ObserverMemory.CellNetworks.Reversal
