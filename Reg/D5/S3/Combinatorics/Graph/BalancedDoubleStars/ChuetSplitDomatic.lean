import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Combinatorics.Graph.BalancedDoubleStars.ChuetSplitDomatic

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.BalancedDoubleStars.ChuetSplitDomatic

open LeanInformationAudit Finset SimpleGraph
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.Graph.BalancedDoubleStars.AffinePalette (doubleStar)
open _root_.D5.S3.Combinatorics.Graph.BalancedDoubleStars.ChuetSplitDomatic

universe u

abbrev signature : Signature.{0, 0, 0, 0, 0} where
  Params := ℕ
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ r δ => binding r δ) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena.{0, 0, 0, 0, 0} where
  signature := signature
  Law R := ∀ (r : ℕ), 1 ≤ r →
    (∀ δ : ℕ, 0 < R.readout () r δ) ∧
    (∀ k : ℕ, ∃ d : ℕ, ∀ δ ≥ d, k ≤ binding r δ) ∧
    (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj] {C I : Finset V},
      G.IsClique (C : Set V) → G.IsIndepSet (I : Set V) →
      C ∪ I = univ → Disjoint C I → (¬ Nonempty (doubleStar r r ↪g G)) →
      (∃ color : V → Fin (binding r G.minDegree), IsDomatic G color) ∧
      (∀ k : ℕ, 1 ≤ k → k - 1 ≤ G.minDegree → r * (k - 1) ≤ G.minDegree + 1 →
        ∃ color : V → Fin k, IsDomatic G color))

private theorem rejected_law : ¬ (arena.{u}).Law rejected := by
  intro h
  exact Nat.lt_irrefl 0 ((h 1 (by decide)).1 0)

abbrev sourceScope := type_of% (@result.{u})

def familyRegistration : Registration arena.{u} sourceScope.{u} where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result.{u}, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j h
      exact (h (Subsingleton.elim j i)).elim
    · intro i
      exact nomatch i
  dependence := by
    intro ⟨⟩
    exact ⟨1, 0, 1, by decide⟩

def registration :
    Contract.Registration.{0,0,1,0,0,0,0,0,0,0,0,0}
    (@result.{u}) (Realization signature) Unit Unit where
  unitName := Lean.Name.str ``result "__information_unit"
  realizationName := ``familyRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨familyRegistration.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ r δ => binding r δ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.BalancedDoubleStars.ChuetSplitDomatic
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `Elab.async, value := .bool true },
    { name := `internal.cmdlineSnapshots, value := .bool true },
    { name := `linter.mathlibStandardSet, value := .bool true },
    { name := `maxSynthPendingDepth, value := .nat 3 },
    { name := `relaxedAutoImplicit, value := .bool false }]

end Reg.D5.S3.Combinatorics.Graph.BalancedDoubleStars.ChuetSplitDomatic
