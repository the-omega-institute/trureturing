import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Combinatorics.Graph.ModularEdgeColoring.GuoWuProblem52

open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.GuoWu52
open scoped Classical
open LeanInformationAudit

namespace Reg.GuoWu52.Problem52

abbrev signature : Signature where
  Params := ℕ
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ k t => ceilingPalette k t) (fun a => nomatch a)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun a => nomatch a)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ k t : ℕ, 0 < t → t < k →
    ∃ G : SimpleGraph (Vertices k t),
      G.Connected ∧
      G.IsBipartiteWith (X k t : Set _) (Y k t : Set _) ∧
      X k t ∪ Y k t = Finset.univ ∧
      (X k t).card = 2 * k - t ∧ (Y k t).card = 2 * k ∧
      (A k t).card = t ∧ A k t ⊆ X k t ∧
      (∀ v, G.degree v = if v ∈ A k t then 2 * k else k) ∧
      (G.induce (X k t : Set _)).edgeFinset.card = 0 ∧
      IsLeast {q : ℕ | ∃ φ : G.edgeSet → Fin q, GuoWu.IsModularEdgeColoring k φ}
        (R.readout () k t)

private theorem rejects : ¬ arena.Law rejected := by
  intro h
  obtain ⟨G, _, hbip, _, hX, hY, hA, hAX, hdeg, _, hleast⟩ := h 2 1 (by decide) (by decide)
  obtain ⟨φ, hφ⟩ := hleast.1
  have bound := GuoWu.bipartite_lower_bound (k := 2) (t := 1) φ (X 2 1) (Y 2 1) (A 2 1)
    (by decide) (by decide) hX hY hA hAX hbip (fun v _ => hdeg v)
    (fun v hv => by
      rw [hdeg, ite_eq_right]
      intro hvA
      exact Set.disjoint_left.mp hbip.disjoint (hAX hvA) hv) hφ
  exact (by decide : ¬ 3 ≤ 0) bound

def evidence : Registration arena (type_of% problem52_sharp_bipartite) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨problem52_sharp_bipartite, rejected, rejects⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejects⟩
      intro j h
      exact (h (Subsingleton.elim _ _)).elim
    · intro a
      exact nomatch a
  dependence := by
    intro i
    exact ⟨2, 0, 1, (by decide : ceilingPalette 2 0 ≠ ceilingPalette 2 1)⟩


def sharpnessRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@problem52_sharp_bipartite) (Realization signature) Unit Unit where
  unitName := Lean.Name.str ``problem52_sharp_bipartite "__information_unit"
  realizationName := ``evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ k t => ceilingPalette k t) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.ModularEdgeColoring.GuoWuProblem52
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "arg", "arg", "arg", "arg", "arg", "arg", "arg", "arg", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `Elab.async, value := .bool true },
    { name := `internal.cmdlineSnapshots, value := .bool true },
    { name := `linter.mathlibStandardSet, value := .bool true },
    { name := `maxSynthPendingDepth, value := .nat 3 },
    { name := `relaxedAutoImplicit, value := .bool false }]


end Reg.GuoWu52.Problem52
