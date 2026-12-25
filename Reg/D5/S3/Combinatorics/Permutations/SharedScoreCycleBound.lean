import D5.S3.Combinatorics.Permutations.SharedScoreCycleBound
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Source-bound audits for feasibility and sharp success via permutation cycles. -/

open Equiv Equiv.Perm
open _root_.D5.S3.Combinatorics.Permutations.SharedScoreCycleBound
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Module
open Reg.Support.UniverseSingleReadout (signature sensitivity)

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Permutations.SharedScoreCycleBound

universe u

noncomputable section

private abbrev Inputs := Σ I : Type u, Σ _ : Fintype I, Σ _ : LinearOrder I, Perm I
private abbrev Rows (p : Inputs.{u}) := Finset p.1
private abbrev Test := ULift.{u} (Fin 2)

private def testSwap : Perm Test.{u} := swap ⟨0⟩ ⟨1⟩

private theorem full_empty {I : Type u} [Fintype I] [LinearOrder I] (σ : Perm I) :
    fullCycles σ ∅ = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro c hc
  obtain ⟨hcf, hsub⟩ := Finset.mem_filter.mp hc
  obtain ⟨i, hi⟩ := (mem_cycleFactorsFinset_iff.mp hcf).1.nonempty_support
  simpa using hsub hi

private theorem mem_full_univ {I : Type u} [Fintype I] [LinearOrder I] (σ : Perm I)
    (hc : σ.IsCycle) : σ ∈ fullCycles σ Finset.univ :=
  Finset.mem_filter.mpr ⟨mem_cycleFactorsFinset_iff.mpr ⟨hc, fun _ _ => rfl⟩,
    fun _ _ => Finset.mem_univ _⟩

namespace Feasibility

private abbrev sig := signature Inputs.{u} Rows (fun p => Finset (Perm p.1))

private def actual : Realization sig.{u} :=
  realize sig (fun _ p T => @fullCycles p.1 p.2.1 p.2.2.1 p.2.2.2 T) (fun e => nomatch e)

private def rejected : Realization sig.{u} :=
  realize sig (fun _ _ _ => {1}) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u}
  Law R := ∀ {I : Type u} [F : Fintype I] [L : LinearOrder I] (σ : Perm I)
    (T : Finset I) (_hm : T ⊆ σ.support),
    (∃ b : I → I → ℝ, ∃ v : I → ℝ, successes σ T b v = T) ↔
      R.readout () ⟨I, F, L, σ⟩ T = ∅

private theorem bad : ¬ arena.{u}.Law rejected.{u} := by
  intro h
  have hh := (h testSwap.{u} ∅ (Finset.empty_subset _)).mp
    ⟨0, 0, by simp [successes]⟩
  change ({1} : Finset (Perm Test.{u})) = ∅ at hh
  simp at hh

def source : Registration arena.{u} (type_of% @feasible_iff.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨feasible_iff, rejected, bad⟩
  sensitivity := sensitivity arena.Law actual rejected bad
  dependence := by
    intro _
    refine ⟨⟨Test.{u}, inferInstance, inferInstance, testSwap⟩, ∅, Finset.univ, ?_⟩
    change fullCycles testSwap.{u} ∅ ≠ fullCycles testSwap.{u} Finset.univ
    rw [full_empty]
    have hmem := mem_full_univ testSwap.{u}
      (isCycle_swap (by decide : (⟨0⟩ : Test.{u}) ≠ ⟨1⟩))
    intro he
    rw [← he] at hmem
    simp at hmem

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@feasible_iff.{u}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``feasible_iff "audit"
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
  readout := some (realize sig (fun _ p T => @fullCycles p.1 p.2.1 p.2.2.1 p.2.2.2 T)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutations.SharedScoreCycleBound
    definition := none
    coordinates := #[0, 1, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Feasibility

namespace SharpBound

private abbrev sig := signature Inputs.{u} Rows (fun _ => ℕ)

private def actual : Realization sig.{u} :=
  realize sig (fun _ _ S => S.card) (fun e => nomatch e)

private def rejected : Realization sig.{u} :=
  realize sig (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u}
  Law R := ∀ {I : Type u} [F : Fintype I] [L : LinearOrder I] (σ : Perm I)
    (S : Finset I) (_hm : S ⊆ σ.support),
    (∀ b : I → I → ℝ, ∀ v : I → ℝ,
      (successes σ S b v).card ≤ S.card - (fullCycles σ S).card) ∧
    ∃ b : I → I → ℝ, ∃ v : I → ℝ,
      (successes σ S b v).card = R.readout () ⟨I, F, L, σ⟩ S - (fullCycles σ S).card

private theorem bad : ¬ arena.{u}.Law rejected.{u} := by
  intro h
  obtain ⟨b, v, hEq⟩ := (h testSwap.{u} ∅ (Finset.empty_subset _)).2
  change (successes testSwap ∅ b v).card = 1 - (fullCycles testSwap ∅).card at hEq
  simp [successes, full_empty] at hEq

def source : Registration arena.{u} (type_of% @sharp_success_bound.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨sharp_success_bound, rejected, bad⟩
  sensitivity := sensitivity arena.Law actual rejected bad
  dependence := by
    intro _
    refine ⟨⟨Test.{u}, inferInstance, inferInstance, testSwap⟩, ∅, {⟨0⟩}, ?_⟩
    change (∅ : Finset Test.{u}).card ≠ ({⟨0⟩} : Finset Test.{u}).card
    simp

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@sharp_success_bound.{u}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``sharp_success_bound "audit"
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
  readout := some (realize sig (fun _ _ S => S.card)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutations.SharedScoreCycleBound
    definition := none
    coordinates := #[0, 1, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "arg", "body",
        "arg", "body", "arg", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SharpBound

end

end Reg.D5.S3.Combinatorics.Permutations.SharedScoreCycleBound
