import D5.S3.Combinatorics.Permutations.WeightedPermutationFailure
import Mathlib.Analysis.InnerProductSpace.PiL2
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

open _root_.D5.S3.Combinatorics.Permutations.WeightedPermutationFailure
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open Reg.Support.UniverseSingleReadout (signature sensitivity)

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Permutations.WeightedPermutationFailure

noncomputable section

universe u v

private abbrev Test := ULift.{u} Bool
private abbrev first : Test.{u} := ⟨false⟩
private abbrev second : Test.{u} := ⟨true⟩

private theorem different : (first : Test.{u}) ≠ second := fun h =>
  Bool.noConfusion (congrArg ULift.down h)

namespace Contrast

private abbrev sig := signature (Type u) Finset (fun _ => ℕ)

private def actual : Realization sig.{u} :=
  realize sig (fun _ _ S => S.card) (fun e => nomatch e)

private def rejected : Realization sig.{u} :=
  realize sig (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u}
  Law Q := ∀ {I : Type u} {R : Type v} [Fintype I] [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (a b : I → R) (C : I → I → R) (x : I)
    (S : Finset I) (σ : Equiv.Perm S) (_hS : 2 ≤ S.card)
    (_ha : ∀ J : Finset I, x ∉ J → J.card = S.card - 1 →
      ∑ i ∈ J, a i ≤ (J.card : R) * a x)
    (_hC : ∑ m : S, (C m m - C m (σ m)) ≤ 0),
    (Fintype.card I - 1).factorial ≤
      (Q.readout () I S - 1) * (contrastFailures a b C x S σ).card

private instance liftedIntOrder : IsStrictOrderedRing (ULift.{v} ℤ) :=
  Function.Injective.isStrictOrderedRing ULift.down rfl rfl
    (fun _ _ => rfl) (fun _ _ => rfl) Iff.rfl Iff.rfl

private theorem bad : ¬ arena.{u,v}.Law rejected.{u} := by
  intro h
  let S : Finset Test.{u} := Finset.univ
  have hsize : 2 ≤ S.card := by simp [S]
  have ho := h (R := ULift.{v} ℤ) 0 0 0 first S 1 hsize (by simp) (by simp)
  change (Fintype.card Test.{u} - 1).factorial ≤ (1 - 1) *
    (contrastFailures (R := ULift.{v} ℤ) 0 0 0 first S 1).card at ho
  simp at ho

def source : Registration arena.{u,v} (type_of% @contrast_failure_bound.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨contrast_failure_bound, rejected, bad⟩
  sensitivity := sensitivity arena.Law actual rejected bad
  dependence := by
    intro _
    refine ⟨Test.{u}, ∅, {first}, ?_⟩
    change (∅ : Finset Test.{u}).card ≠ ({first} : Finset Test.{u}).card
    simp

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@contrast_failure_bound.{u,v}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``contrast_failure_bound "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨source.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ S => S.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutations.WeightedPermutationFailure
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Contrast

namespace Exchange

private abbrev Table (I : Type u) := I → I → ℝ
private abbrev sig := signature (Type u) Table Table

private def actual : Realization sig.{u} :=
  realize sig (fun _ _ C => C) (fun e => nomatch e)

private def rejected : Realization sig.{u} :=
  realize sig (fun _ _ _ _ _ => -3) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u}
  Law Q := ∀ {I : Type u} {E : Type v} [Fintype I] [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u : I → E) (g : I → ℝ → ℝ) (b C : I → I → ℝ)
    {x j : I} (_hxj : x ≠ j) (_hgx : StrictMono (g x)) (_hgj : StrictMono (g j))
    (A : Equiv.Perm I),
    let A' := swapRows x j A
    Wins (weights u g x) (b x) C x A → Wins (weights u g x) (b x) C x A' →
    Wins (weights u g j) (b j) C j A → Wins (weights u g j) (b j) C j A' →
    weights u g x j < weights u g x x ∧ weights u g j x < weights u g j j ∧
      C (A x) (A j) + C (A j) (A x) < Q.readout () I C (A x) (A x) + C (A j) (A j)

private def unit (i : Test.{u}) : EuclideanSpace ℝ Test.{v} :=
  EuclideanSpace.single (ULift.up i.down) 1
private def table (i k : Test.{u}) : ℝ := if i = k then 1 else 0

private theorem win (x : Test.{u}) (A : Equiv.Perm Test.{u}) :
    Wins (weights unit.{u,v} (fun _ => id) x) 0 table x A := by
  intro k hk
  have value (i : Test.{u}) :
      score (weights unit.{u,v} (fun _ => id) x) 0 table A (A i) =
        inner ℝ (unit.{u,v} x) (unit.{u,v} i) := by
    unfold score
    rw [Pi.zero_apply, zero_add, Fintype.sum_eq_single i]
    · simp [table, weights]
    · intro j hj
      simp [table, hj]
  have hne : A.symm k ≠ x := fun h => hk ((A.apply_symm_apply k).symm.trans (congrArg A h))
  rw [← A.apply_symm_apply k, value, value]
  simp [unit, EuclideanSpace.inner_single_left, hne.symm]

private theorem bad : ¬ arena.{u,v}.Law rejected.{u} := by
  intro h
  let A : Equiv.Perm Test.{u} := 1
  let g : Test.{u} → ℝ → ℝ := fun _ => id
  let A' := swapRows first second A
  have ht := h unit.{u,v} g 0 table different strictMono_id strictMono_id A
    (win.{u,v} first A) (win.{u,v} first A') (win.{u,v} second A) (win.{u,v} second A')
  have hC := ht.2.2
  change table first second + table second first < -3 + table second second at hC
  norm_num [table, different, different.symm] at hC

def source : Registration arena.{u,v} (type_of% @swap_success.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨swap_success, rejected, bad⟩
  sensitivity := sensitivity arena.Law actual rejected bad
  dependence := by
    intro _
    refine ⟨Test.{u}, 0, fun _ _ => 1, ?_⟩
    intro h
    exact zero_ne_one (congrFun (congrFun h first) second)

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@swap_success.{u,v}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``swap_success "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨source.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ C => C) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutations.WeightedPermutationFailure
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "arg", "arg", "fn", "arg", "fn", "fn"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Exchange

namespace Pool

private abbrev Inputs := Σ I : Type u, I × I
private abbrev Pool (p : Inputs.{u}) := Finset (Equiv.Perm p.1)
private abbrev sig := signature Inputs.{u} Pool (fun p => Finset (Pool p))

private def actual : Realization sig.{u} :=
  realize sig (fun _ p P => swapPairs p.2.1 p.2.2 P) (fun e => nomatch e)

private def rejected : Realization sig.{u} :=
  realize sig (fun _ _ _ => {∅}) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u}
  Law Q := ∀ {I : Type u} {E : Type v} [Fintype I] [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u : I → E) (g : I → ℝ → ℝ) (b C : I → I → ℝ)
    {x j : I} (_hxj : x ≠ j) (_hgx : StrictMono (g x)) (_hgj : StrictMono (g j))
    (_hweight : weights u g x x ≤ weights u g x j) (P : Finset (Equiv.Perm I)),
    (Q.readout () ⟨I, x, j⟩ P).card ≤
      (failureEvents (weights u g) b C (by classical exact {x, j}) P).card

private theorem bad : ¬ arena.{u,v}.Law rejected.{u} := by
  intro h
  have ho := h (fun _ : Test.{u} => (0 : EuclideanSpace ℝ Test.{v})) (fun _ => id) 0 0 different
    strictMono_id strictMono_id (by rfl) ∅
  change ({∅} : Finset (Finset (Equiv.Perm Test.{u}))).card ≤ _ at ho
  simp [failureEvents] at ho

def source : Registration arena.{u,v} (type_of% @pool_failure_bound.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨pool_failure_bound, rejected, bad⟩
  sensitivity := sensitivity arena.Law actual rejected bad
  dependence := by
    classical
    intro _
    refine ⟨⟨Test.{u}, first, second⟩, ∅, {1, swapRows first second 1}, ?_⟩
    change swapPairs first second (∅ : Finset (Equiv.Perm Test.{u})) ≠
      swapPairs first second {1, swapRows first second 1}
    simp [swapPairs, Finset.filter_eq_self.2]

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@pool_failure_bound.{u,v}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``pool_failure_bound "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨source.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p P => swapPairs p.2.1 p.2.2 P) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutations.WeightedPermutationFailure
    definition := none
    coordinates := #[0, 9, 10]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 15
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Pool

end

end Reg.D5.S3.Combinatorics.Permutations.WeightedPermutationFailure
