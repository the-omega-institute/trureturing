import D5.S3.Combinatorics.Permutation.UnlabelledPermutationComposition
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

open _root_.D5.S3.Combinatorics.Permutation.UnlabelledPermutationComposition
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open Reg.Support.UniverseSingleReadout (signature sensitivity)

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Permutation.UnlabelledPermutationComposition

noncomputable section
universe u v w

private abbrev Code (P : Σ _ : Type u, Type v) := P.1 → P.2

set_option linter.checkUnivs false in
private abbrev sig := signature (Σ _ : Type u, Type v) Code Code

private def actual : Realization sig.{u,v} :=
  realize sig (fun _ _ b => b) (fun e => nomatch e)

private def rejected : Realization sig.{u,v} :=
  realize sig (fun _ _ b i => b (Classical.choice ⟨i⟩)) (fun e => nomatch e)

private abbrev Index := ULift.{u} Bool
private abbrev Key := ULift.{v} (Bool × Bool)
private abbrev Value := ULift.{w} Bool

private def leftKey (i : Index.{u}) : Key.{v} := ⟨(false, i.down)⟩
private def rightKey (i : Index.{u}) : Key.{v} := ⟨(true, i.down)⟩
private def value (i : Index.{u}) : Value.{w} := ⟨i.down⟩

private theorem left_injective : Function.Injective leftKey.{u,v} := by
  intro x y h
  exact ULift.ext (congrArg (fun p : Key.{v} => p.down.2) h)

private theorem right_injective : Function.Injective rightKey.{u,v} := by
  intro x y h
  exact ULift.ext (congrArg (fun p : Key.{v} => p.down.2) h)

private theorem value_injective : Function.Injective value.{u,w} := by
  intro x y h
  exact ULift.ext (congrArg (fun p : Value.{w} => p.down) h)

private theorem key_overlap_small :
    ({j | rightKey.{u,v} j ∈ Set.range leftKey.{u,v}} : Set Index.{u}).ncard ≤ 1 := by
  rw [Set.ncard_le_one_iff_subsingleton]
  intro k hk
  obtain ⟨j, hj⟩ := hk
  have hfalse : False := Bool.noConfusion (congrArg (fun p : Key.{v} => p.down.1) hj)
  exact hfalse.elim

private theorem rejected_not_injective :
    ¬ Function.Injective (rejected.{u,v}.readout () ⟨Index.{u}, Key.{v}⟩ rightKey.{u,v}) := by
  intro h
  have he : (ULift.up false : Index.{u}) = ULift.up true := h rfl
  exact Bool.noConfusion (congrArg ULift.down he)

private theorem depends_on_code :
    ∀ _ : Unit, ∃ P p q, actual.{u,v}.readout () P p ≠ actual.{u,v}.readout () P q := by
  intro _
  refine ⟨⟨Index.{u}, Key.{v}⟩, leftKey.{u,v}, rightKey.{u,v}, ?_⟩
  intro h
  exact Bool.noConfusion (congrArg (fun p : Key.{v} => p.down.1)
    (congrFun h (ULift.up false : Index.{u})))

namespace Composite

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{u,v}
  Law R := ∀ {I : Type u} {K : Type v} {V : Type w} [Fintype I]
    (a b : I → K) (c d : I → V),
    (∃ decode : Multiset (K × V) → Equiv.Perm I,
      ∀ p : Equiv.Perm I × Equiv.Perm I, decode (observe a b c d p) = p.1.trans p.2) ↔
    Function.Injective a ∧ Function.Injective (R.readout () ⟨I, K⟩ b) ∧
      Function.Injective c ∧ Function.Injective d ∧
      let U := ({j | b j ∈ Set.range a} : Set I)
      let W := ({k | c k ∈ Set.range d} : Set I)
      U.ncard ≤ 1 ∨ W.ncard ≤ 1 ∨ (U = W ∧ U.ncard = 2)

private theorem bad : ¬ arena.{u,v,w}.Law rejected.{u,v} := by
  intro H
  have hd := (composite_recovery_iff leftKey.{u,v} rightKey.{u,v} value.{u,w} value.{u,w}).mpr
    ⟨left_injective, right_injective, value_injective, value_injective, Or.inl key_overlap_small⟩
  exact rejected_not_injective ((H leftKey rightKey value.{u,w} value.{u,w}).mp hd).2.1

def source : Registration arena.{u,v,w} (type_of% @composite_recovery_iff.{u,v,w}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@composite_recovery_iff.{u,v,w}, rejected, bad.{u,v,w}⟩
  sensitivity := sensitivity arena.Law actual rejected bad.{u,v,w}
  dependence := depends_on_code

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@composite_recovery_iff.{u,v,w}) (Realization sig.{u,v}) Unit Unit where
  unitName := .str ``composite_recovery_iff "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v,w}⟩
  objectArena := .source ⟨arena.{u,v,w}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u,v,w} ⟨source.{u,v,w}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ b => b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.UnlabelledPermutationComposition
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Composite

namespace Factors

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{u,v}
  Law R := ∀ {I : Type u} {K : Type v} {V : Type w} [Fintype I]
    (a b : I → K) (c d : I → V),
    (∃ decode : Multiset (K × V) → Equiv.Perm I × Equiv.Perm I,
      ∀ p : Equiv.Perm I × Equiv.Perm I, decode (observe a b c d p) = p) ↔
    Function.Injective a ∧ Function.Injective (R.readout () ⟨I, K⟩ b) ∧
      Function.Injective c ∧ Function.Injective d ∧
      (({j | b j ∈ Set.range a} : Set I).ncard ≤ 1 ∨
       ({k | c k ∈ Set.range d} : Set I).ncard ≤ 1)

private theorem bad : ¬ arena.{u,v,w}.Law rejected.{u,v} := by
  intro H
  have hd := (factor_recovery_iff leftKey.{u,v} rightKey.{u,v} value.{u,w} value.{u,w}).mpr
    ⟨left_injective, right_injective, value_injective, value_injective, Or.inl key_overlap_small⟩
  exact rejected_not_injective ((H leftKey rightKey value.{u,w} value.{u,w}).mp hd).2.1

def source : Registration arena.{u,v,w} (type_of% @factor_recovery_iff.{u,v,w}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@factor_recovery_iff.{u,v,w}, rejected, bad.{u,v,w}⟩
  sensitivity := sensitivity arena.Law actual rejected bad.{u,v,w}
  dependence := depends_on_code

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@factor_recovery_iff.{u,v,w}) (Realization sig.{u,v}) Unit Unit where
  unitName := .str ``factor_recovery_iff "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v,w}⟩
  objectArena := .source ⟨arena.{u,v,w}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u,v,w} ⟨source.{u,v,w}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ b => b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.UnlabelledPermutationComposition
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Factors

end
end Reg.D5.S3.Combinatorics.Permutation.UnlabelledPermutationComposition
