import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S0.Computability.WordNetwork.BiTagUniversalSource

namespace Reg.D5.S0.Computability.WordNetwork.BiTagUniversalSource

open _root_.D5.S0.Computability.WordNetwork.BiTagUniversalSource
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Turing PartrecToTM2

abbrev signature := Reg.Support.SingleDependentReadout.signature
  Unit (fun _ => List Alphabet) (fun _ => Option Nat)

def actual : Realization signature :=
  realize signature (fun _ _ right => decodeOutput right) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => none) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law := fun r => ∀ {right : List Alphabet} {y : Nat},
    mainTrack (ListBlank.mk right) = ListBlank.mk ((trList [y]).map some).reverse →
    r.readout () () right = some y

private def zeroTape : List Alphabet := [⟨true, fun _ => some Γ'.cons⟩]

private theorem zero_track :
    mainTrack (ListBlank.mk zeroTape) = ListBlank.mk ((trList [0]).map some).reverse := by
  simp [mainTrack, mainCell, zeroTape, trList] <;> rfl

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro law
  have impossible : (none : Option Nat) = some 0 := law zero_track
  cases impossible

private theorem actual_depends : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), zeroTape, [], ?_⟩
  change decodeOutput zeroTape ≠ decodeOutput []
  rw [decode_output zero_track]
  intro same
  have impossible : (some 0 : Option Nat) = none := same
  cases impossible

def family : Registration arena (type_of% (@decode_output)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@decode_output, rejected, rejected_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_fails
  dependence := actual_depends

noncomputable def registration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@decode_output) (Realization signature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagUniversalSource.decode_output.__information_unit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagUniversalSource.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ right => decodeOutput right) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagUniversalSource
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

namespace FullTrack

abbrev signature := Reg.Support.SingleDependentReadout.signature
  Unit (fun _ => ListBlank Alphabet) (fun _ => ListBlank (Option Γ'))

def actual : Realization signature :=
  realize signature (fun _ _ tape => mainTrack tape) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => ListBlank.mk []) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law := fun r => ∃ u : ToPartrec.Code,
    (letI : Inhabited Λ' := ⟨trNormal u Cont'.halt⟩
     TM0.Supports (sourceMachine u) (support u : Set NativeLabel)) ∧
    ∀ (program : PartrecCode) (argument : Nat),
      (evaluate u (query program argument)).map (r.readout () ()) =
        (fun y => ListBlank.mk ((trList [y]).map some).reverse) <$>
          program.eval argument

private theorem rejected_fails : ¬ arena.Law rejected := by
  rintro ⟨u, _, law⟩
  let written := ListBlank.mk ((trList [0]).map some).reverse
  have expected : written ∈
      (fun y => ListBlank.mk ((trList [y]).map some).reverse) <$>
        Nat.Partrec.Code.zero.eval 0 := by
    rw [Part.map_eq_map, Part.mem_map_iff]
    refine ⟨0, ?_, rfl⟩
    change 0 ∈ Part.some (0 : Nat)
    exact Part.mem_some 0
  rw [← law Nat.Partrec.Code.zero 0, Part.mem_map_iff] at expected
  obtain ⟨_, _, observed⟩ := expected
  have empty : (ListBlank.mk [] : ListBlank (Option Γ')) = written := observed
  have impossible : (none : Option Γ') = some Γ'.cons := by
    simpa [written, trList] using congrArg ListBlank.head empty
  cases impossible

private theorem actual_depends : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), ListBlank.mk zeroTape, ListBlank.mk [], ?_⟩
  change mainTrack (ListBlank.mk zeroTape) ≠ mainTrack (ListBlank.mk [])
  rw [zero_track]
  intro same
  have marked : (ListBlank.mk ((trList [0]).map some).reverse : ListBlank (Option Γ')) =
      ListBlank.mk [] := same
  have impossible : (some Γ'.cons : Option Γ') = none := by
    simpa [trList] using congrArg ListBlank.head marked
  cases impossible

def family : Registration arena (type_of% (@fixed_single_tape)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨fixed_single_tape, rejected, rejected_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_fails
  dependence := actual_depends

noncomputable def registration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@fixed_single_tape) (Realization signature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagUniversalSource.fixed_single_tape.__information_unit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagUniversalSource.FullTrack.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ tape => mainTrack tape) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagUniversalSource
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "body", "arg", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FullTrack


namespace QueryExact

private abbrev signature := Reg.Support.SingleDependentReadout.signature
  Unit (fun _ => Nat) (fun _ => Part Nat)

private def actual : Realization signature :=
  realize signature (fun _ _ e => (Nat.Partrec.Code.ofNatCode e).eval 0) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => Part.none) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (program : PartrecCode) (argument : Nat),
    R.readout () () (query program argument) = program.eval argument

private theorem rejected_fails : ¬ arena.Law erased := by
  intro law
  have bad := law Nat.Partrec.Code.zero 0
  change Part.none = Part.some (0 : Nat) at bad
  exact Part.none_ne_some _ bad

private theorem actual_depends : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), query Nat.Partrec.Code.zero 0, query Nat.Partrec.Code.succ 0, ?_⟩
  change (Nat.Partrec.Code.ofNatCode (query Nat.Partrec.Code.zero 0)).eval 0 ≠
    (Nat.Partrec.Code.ofNatCode (query Nat.Partrec.Code.succ 0)).eval 0
  rw [exact_query, exact_query]
  intro same
  change Part.some (0 : Nat) = Part.some 1 at same
  cases Part.some_injective same

def family : Registration arena (type_of% @exact_query) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exact_query, erased, rejected_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased rejected_fails
  dependence := actual_depends

noncomputable def registration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@exact_query) (Realization signature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagUniversalSource.exact_query.__information_unit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagUniversalSource.QueryExact.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ e => (Nat.Partrec.Code.ofNatCode e).eval 0) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagUniversalSource
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end QueryExact

namespace NativeTrack

private abbrev arena : Arena where
  signature := FullTrack.signature
  Law R := ∀ {u : ToPartrec.Code} (hu : Universal u) (e : Nat),
    (evaluate u e).map (R.readout () ()) =
      (fun y => ListBlank.mk ((trList [y]).map some).reverse) <$>
        (Nat.Partrec.Code.ofNatCode e).eval 0

private theorem rejected_fails : ¬ arena.Law FullTrack.rejected := by
  intro law
  obtain ⟨u, universal⟩ := fixed_code
  have bad := law universal (query Nat.Partrec.Code.zero 0)
  change (evaluate u (query Nat.Partrec.Code.zero 0)).map
      (fun _ => ListBlank.mk []) =
    (fun y => ListBlank.mk ((trList [y]).map some).reverse) <$>
      (Nat.Partrec.Code.ofNatCode (query Nat.Partrec.Code.zero 0)).eval 0 at bad
  rw [exact_query] at bad
  let written := ListBlank.mk ((trList [0]).map some).reverse
  have expected : written ∈
      (fun y => ListBlank.mk ((trList [y]).map some).reverse) <$>
        Nat.Partrec.Code.zero.eval 0 := by
    rw [Part.map_eq_map, Part.mem_map_iff]
    refine ⟨0, ?_, rfl⟩
    change 0 ∈ Part.some (0 : Nat)
    exact Part.mem_some 0
  rw [← bad, Part.mem_map_iff] at expected
  obtain ⟨_, _, observed⟩ := expected
  have empty : (ListBlank.mk [] : ListBlank (Option Γ')) = written := observed
  have impossible : (none : Option Γ') = some Γ'.cons := by
    simpa [written, trList] using congrArg ListBlank.head empty
  cases impossible

def family : Registration arena (type_of% @native_observation) where
  actual := FullTrack.actual
  bridge := Iff.rfl
  variation := ⟨@native_observation, FullTrack.rejected, rejected_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law
    FullTrack.actual FullTrack.rejected rejected_fails
  dependence := FullTrack.family.dependence

noncomputable def registration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@native_observation) (Realization FullTrack.signature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagUniversalSource.native_observation.__information_unit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagUniversalSource.NativeTrack.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize FullTrack.signature (fun _ _ tape => mainTrack tape) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagUniversalSource
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end NativeTrack


namespace UniversalCode

private abbrev signature := Reg.Support.SingleDependentReadout.signature
  Unit (fun _ => ToPartrec.Code) (fun _ => ToPartrec.Code)

private def actual : Realization signature :=
  realize signature (fun _ _ u => u) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => ToPartrec.Code.zero') (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∃ u : ToPartrec.Code, Universal (R.readout () () u)

private theorem rejected_fails : ¬ arena.Law erased := by
  rintro ⟨_, counterexample⟩
  have evaluated := counterexample (query Nat.Partrec.Code.succ 0)
  change ToPartrec.Code.zero'.eval [query Nat.Partrec.Code.succ 0] =
    List.singleton <$> (Nat.Partrec.Code.ofNatCode (query Nat.Partrec.Code.succ 0)).eval 0
    at evaluated
  rw [exact_query] at evaluated
  simp only [ToPartrec.Code.zero'_eval, Part.pure_eq_some] at evaluated
  change Part.some (0 :: [query Nat.Partrec.Code.succ 0]) =
    Part.some (List.singleton (1 : Nat)) at evaluated
  have unequal : (0 : Nat) = 1 :=
    congrArg List.headI (Part.some_injective evaluated)
  cases unequal

private theorem actual_depends : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), ToPartrec.Code.zero', ToPartrec.Code.succ, ?_⟩
  change ToPartrec.Code.zero' ≠ ToPartrec.Code.succ
  intro same
  cases same

def family : Registration arena (type_of% @fixed_code) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨fixed_code, erased, rejected_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased rejected_fails
  dependence := actual_depends

noncomputable def registration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@fixed_code) (Realization signature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagUniversalSource.fixed_code.__information_unit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagUniversalSource.UniversalCode.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ u => u) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagUniversalSource
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end UniversalCode

namespace SourceSupport

private abbrev signature := Reg.Support.SingleDependentReadout.signature
  Unit (fun _ => ToPartrec.Code) (fun _ => Finset NativeLabel)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ _ u => support u) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ u : ToPartrec.Code,
    letI : Inhabited Λ' := ⟨trNormal u Cont'.halt⟩
    TM0.Supports (sourceMachine u) (R.readout () () u : Set NativeLabel)

private theorem rejected_fails : ¬ arena.Law erased := by
  intro lawful
  exact Finset.notMem_empty _
    (show _ ∈ (∅ : Finset NativeLabel) from (lawful ToPartrec.Code.zero').1)

private abbrev haltLabel : Λ' := .ret Cont'.halt
private abbrev tailLabel : Λ' := trNormal ToPartrec.Code.tail Cont'.halt
private abbrev zeroLabel : Λ' := trNormal ToPartrec.Code.zero' Cont'.halt

private abbrev afterPop : TM2.Stmt Track Λ' Store :=
  .branch (fun s => s.elim true natEnd) (.goto fun _ => haltLabel) (.goto fun _ => tailLabel)

private abbrev afterPush : TM2.Stmt Track Λ' Store := .goto fun _ => haltLabel

private abbrev popState : SingleLabel :=
  .go K'.main (.pop fun _ value => value) afterPop

private abbrev pushState : SingleLabel :=
  .go K'.main (.push fun _ => Γ'.cons) afterPush

private abbrev loadThenReturn : TM1.Stmt Alphabet SingleLabel Store :=
  .load (fun _ _ => none) (.goto fun _ _ => TM2to1.Λ'.ret afterPop)

private theorem mem_support_iff {u : ToPartrec.Code}
    {s : TM1.Stmt Alphabet SingleLabel Store} :
    ((some s, none) : NativeLabel) ∈ support u ↔
      ∃ label ∈ TM2to1.trSupp stackProgram (codeSupp u Cont'.halt),
        s ∈ TM1.stmts₁ (singleProgram label) := by
  classical
  change (some s, (none : Store)) ∈ Finset.product
    (TM1.stmts singleProgram (TM2to1.trSupp stackProgram (codeSupp u Cont'.halt)))
    (Finset.univ : Finset Store) ↔ _
  rw [Finset.product_eq_sprod]
  refine (Finset.mem_product
    (s := TM1.stmts singleProgram (TM2to1.trSupp stackProgram (codeSupp u Cont'.halt)))
    (t := (Finset.univ : Finset Store)) (p := (some s, none))).trans ?_
  rw [TM1.stmts]
  exact (and_iff_left (Finset.mem_univ (none : Store))).trans
    (Finset.some_mem_insertNone.trans Finset.mem_biUnion)

private theorem tail_mem :
    ((some loadThenReturn, none) : NativeLabel) ∈ support ToPartrec.Code.tail := by
  classical
  refine mem_support_iff.2 ⟨popState, ?_, ?_⟩
  · have entry : tailLabel ∈ codeSupp ToPartrec.Code.tail Cont'.halt :=
      codeSupp_self _ _ (trStmts₁_self _)
    refine Finset.mem_biUnion.2 ⟨tailLabel, entry, Finset.mem_insert_of_mem ?_⟩
    change popState ∈ TM2to1.trStmts₁ (.pop K'.main (fun _ value => value) afterPop)
    rw [TM2to1.trStmts₁]
    exact Finset.mem_union.2 (Or.inl (Finset.mem_insert_self _ _))
  · rw [singleProgram, popState, TM2to1.tr, TM2to1.trStAct, TM1.stmts₁]
    apply Finset.mem_insert_of_mem
    refine Finset.mem_union.2 (Or.inl ?_)
    rw [TM1.stmts₁]
    exact Finset.mem_insert_of_mem (Finset.mem_union.2 (Or.inl TM1.stmts₁_self))

private theorem zero_stack_labels {label : SingleLabel}
    (nested : label ∈ TM2to1.trStmts₁ (stackProgram zeroLabel)) :
    label = pushState ∨ label = TM2to1.Λ'.ret afterPush := by
  classical
  rw [stackProgram, zeroLabel, trNormal, PartrecToTM2.tr_push] at nested
  simpa only [TM2to1.trStmts₁, Finset.union_empty, Finset.mem_insert,
    Finset.mem_singleton, Option.getD_some, pushState, afterPush, haltLabel] using nested

private theorem zero_statement_not_mem {label : SingleLabel}
    (hLabel : label ∈ TM2to1.trSupp stackProgram (codeSupp ToPartrec.Code.zero' Cont'.halt)) :
    loadThenReturn ∉ TM1.stmts₁ (singleProgram label) := by
  classical
  intro hStmt
  obtain ⟨entry, hEntry, hLabel⟩ := Finset.mem_biUnion.1 hLabel
  have entries : entry = zeroLabel ∨ entry = haltLabel := by
    simpa only [codeSupp_zero, contSupp_halt, Finset.union_empty, trNormal, trStmts₁,
      Finset.mem_insert, Finset.mem_singleton] using hEntry
  rcases entries with rfl | rfl
  · rcases Finset.mem_insert.1 hLabel with rfl | hNested
    · simp only [singleProgram, TM2to1.tr, stackProgram, zeroLabel, trNormal,
        PartrecToTM2.tr_push, TM2to1.trNormal, TM1.stmts₁, Finset.mem_insert,
        Finset.mem_union, Finset.mem_singleton, loadThenReturn, reduceCtorEq, or_false] at hStmt
    · rcases zero_stack_labels hNested with rfl | rfl
      · simp only [singleProgram, pushState, TM2to1.tr, TM2to1.trStAct, TM1.stmts₁,
          Finset.mem_insert, Finset.mem_union, Finset.mem_singleton,
          loadThenReturn, reduceCtorEq, or_false] at hStmt
      · simp only [singleProgram, afterPush, TM2to1.tr, TM2to1.trNormal, TM1.stmts₁,
          Finset.mem_insert, Finset.mem_union, Finset.mem_singleton,
          loadThenReturn, reduceCtorEq, or_false] at hStmt
  · rcases Finset.mem_insert.1 hLabel with rfl | hNested
    · simp only [singleProgram, TM2to1.tr, stackProgram, haltLabel, PartrecToTM2.tr_ret_halt,
        TM2to1.trNormal, TM1.stmts₁, Finset.mem_insert, Finset.mem_singleton,
        loadThenReturn, TM1.Stmt.load.injEq, reduceCtorEq, and_false, or_false] at hStmt
    · rw [stackProgram, haltLabel, PartrecToTM2.tr_ret_halt] at hNested
      simpa only [TM2to1.trStmts₁, Finset.notMem_empty] using hNested

private theorem zero_not_mem :
    ((some loadThenReturn, none) : NativeLabel) ∉ support ToPartrec.Code.zero' := by
  intro included
  obtain ⟨label, hLabel, hStmt⟩ := mem_support_iff.1 included
  exact zero_statement_not_mem hLabel hStmt

private theorem actual_depends : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), ToPartrec.Code.tail, ToPartrec.Code.zero', ?_⟩
  change support ToPartrec.Code.tail ≠ support ToPartrec.Code.zero'
  intro same
  exact zero_not_mem (same ▸ tail_mem)

noncomputable def family : Registration arena (type_of% @source_support) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@source_support, erased, rejected_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased rejected_fails
  dependence := actual_depends

noncomputable def registration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@source_support) (Realization signature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagUniversalSource.source_support.__information_unit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagUniversalSource.SourceSupport.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ u => support u) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagUniversalSource
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SourceSupport

end Reg.D5.S0.Computability.WordNetwork.BiTagUniversalSource
