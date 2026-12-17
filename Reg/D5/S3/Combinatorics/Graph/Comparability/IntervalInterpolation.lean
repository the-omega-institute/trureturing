import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Combinatorics.Graph.Comparability.IntervalInterpolation

/-! The direct recovery readout as the number of pieces varies. -/

namespace Reg.D5.S3.Combinatorics.Graph.Comparability.IntervalInterpolation

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.Graph.Comparability
open _root_.D5.S3.Combinatorics.Graph.Comparability.FixedFamily

abbrev Params := Σ α : Type, Σ _ : List α, Σ _ : α → α → Bool, Σ _ : Nat → α, Nat

abbrev recoverySignature : Signature.{1, 0, 0, 0, 0} where
  Params := Params
  State _ := Nat
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ a := Option (Nat × List (Cut a.2.2.2.2) × List a.1)
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization recoverySignature :=
  realize recoverySignature (fun _ ⟨_, rank, before, chain, c⟩ p =>
    recoverLongChain rank before chain c p) (fun e => nomatch e)

def rejected : Realization recoverySignature :=
  realize recoverySignature (fun _ _ _ => none) (fun e => nomatch e)

abbrev arena : Arena.{1, 0, 0, 0, 0} where
  signature := recoverySignature
  Law R := ∀ {α : Type} {ranking : List α} {before : α → α → Bool}
    {chain : ℕ → α} {c p : ℕ},
    0 < p → (2 * p + 3) * p ≤ c → ranking.Nodup →
    (∀ i ≤ c, chain i ∈ ranking) → (∀ u, before u u = false) →
    (∀ {u v w}, before u v = true → before v w = true → before u w = true) →
    (∀ {i j}, i < j → j ≤ c → before (chain i) (chain j) = true) →
    MaximalChainIn ranking before chain c →
    ∃ (h : ℕ) (path : List (Cut c)) (members : List α),
      R.readout () ⟨α, ranking, before, chain, c⟩ p = some (h, path, members) ∧
      2 * p + 2 ≤ h ∧ h < ranking.length ∧
      AcceptedPath (intervalCount ranking before chain) h p path ∧
      members = assemble ranking before chain h path ∧ ∀ j ≤ c, chain j ∈ members

private def rank : List (Fin 6) := List.finRange 6
private def before (u v : Fin 6) : Bool := decide (u.val < v.val)
private def vertex (i : Nat) : Fin 6 := Fin.ofNat 6 i

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  obtain ⟨h, path, members, found, _⟩ :=
    law (ranking := rank) (before := before) (chain := vertex) (c := 5) (p := 1)
      (by decide) (by decide) (List.nodup_finRange 6) (by simp [rank])
      (by simp [before]) (by
        intro u v w uv vw
        simpa only [before, decide_eq_true_eq] using
          Nat.lt_trans (of_decide_eq_true uv) (of_decide_eq_true vw))
      (by
        intro i j hij hj
        simp [before, vertex, Nat.mod_eq_of_lt (show i < 6 by omega),
          Nat.mod_eq_of_lt (show j < 6 by omega), hij])
      (by
        intro v _ _
        exact ⟨v.val, by omega, by ext; simp [vertex]⟩)
  change (none : Option (Nat × List (Cut 5) × List (Fin 6))) = some (h, path, members) at found
  cases found

def family : Registration arena (type_of% (@recoverLongChain_of_bilinear)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@recoverLongChain_of_bilinear, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro other distinct
      exact (distinct (Subsingleton.elim _ _)).elim
    · intro a
      exact nomatch a
  dependence := by
    rintro ⟨⟩
    refine ⟨⟨Fin 6, rank, before, vertex, 5⟩, 1, 2, ?_⟩
    intro h
    have test := congrArg Option.isSome h
    change true = false at test
    cases test

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@recoverLongChain_of_bilinear) (Realization recoverySignature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Graph.Comparability.FixedFamily.recoverLongChain_of_bilinear.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Comparability.IntervalInterpolation.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize recoverySignature (fun _ ⟨_, rank, before, chain, c⟩ p =>
    recoverLongChain rank before chain c p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Comparability.IntervalInterpolation
    definition := none
    coordinates := #[0, 1, 2, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "body", "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.Comparability.IntervalInterpolation
