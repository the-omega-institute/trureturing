import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.DecayRamsey.Superexponential
import Reg.Support.DependentFamily

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open SimpleGraph

namespace Reg.D5.S3.Combinatorics.Graph.DecayRamsey.Superexponential

/-- Read the complete graph's edge capacity at each graph order. -/
abbrev signature : Signature where
  Params := Unit
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

noncomputable def actual : Realization signature :=
  realize signature (fun _ _ n => (n.choose 2 : ℝ)) (fun e => nomatch e)

noncomputable def rejected : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

/-- Keep the complete profile claim and vary the edge capacity in its density bound. -/
abbrev arena : Arena where
  signature := signature
  Law r :=
    ∃ a : ℕ → ℝ,
      (∀ i, 0 < a i) ∧ Antitone a ∧ Summable a ∧ 1 < (∑' i, a i) ∧
      (∃ δ : ℝ, 0 < δ ∧ ∃ I : ℕ, 2 ≤ I ∧
        ∀ i : ℕ, I ≤ i + 1 → a i ≤ ((i + 1 : ℕ) : ℝ) ^ (-δ * ((i + 1 : ℕ) : ℝ))) ∧
      ∀ N₀ : ℕ, ∃ n : ℕ, max N₀ 2 ≤ n ∧
        ∃ c : TopEdgeLabeling (Fin n) ℕ,
          (∀ i, (c.labelGraph i).CliqueFree 3) ∧
          ∀ i, ((c.labelGraph i).edgeSet.ncard : ℝ) ≤ a i * r.readout () () n

private theorem rejected_law : ¬ arena.Law rejected := by
  rintro ⟨a, hpos, _, _, _, _, hgraphs⟩
  obtain ⟨n, _, c, _, hbound⟩ := hgraphs 0
  have h := hbound 0
  change ((c.labelGraph 0).edgeSet.ncard : ℝ) ≤ a 0 * (-1) at h
  have hnonneg : 0 ≤ ((c.labelGraph 0).edgeSet.ncard : ℝ) := Nat.cast_nonneg _
  linarith [hpos 0]

noncomputable def source_registration : Registration arena DecayRamsey.claim where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨DecayRamsey.result, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j h
      exact False.elim (h (Subsingleton.elim _ _))
    · intro i
      exact nomatch i
  dependence := by
    intro ⟨⟩
    exact ⟨(), 0, 2, by norm_num [actual, realize]⟩

noncomputable def registration :
    Contract.Registration.{0,0,1,0,0,0,0,0,0,0,0,0}
      (@_root_.DecayRamsey.result)
      (type_of% (realize signature (fun _ _ n => (n.choose 2 : ℝ)) (fun e => nomatch e)))
      Unit Unit := {
  unitName := Lean.Name.str ``DecayRamsey.result "__information_unit",
  realizationName := ``source_registration,
  realizationSource := none,
  generated := false,
  arena := .source ⟨arena⟩,
  objectArena := .source ⟨arena⟩,
  catalog := Lean.Name.anonymous,
  localNames := false,
  realization := .source arena ⟨source_registration⟩,
  correspondence := { stage := .evidence, objectStage := .evidence },
  bundleNonempty := .absent,
  readout := some (realize signature (fun _ _ n => (n.choose 2 : ℝ)) (fun e => nomatch e)),
  variation := .absent,
  sensitivity := .absent,
  partialSensitivity := none,
  escapeFrom := none,
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.DecayRamsey.Superexponential,
    definition := some {
      owner := `D5.S3.Combinatorics.Graph.DecayRamsey.Superexponential,
      name := `DecayRamsey.claim,
      path := #[] },
    coordinates := #[],
    readouts := #[{
      path := #["arg", "body", "arg", "arg", "arg", "arg", "arg", "body",
        "arg", "body", "arg", "arg", "body", "arg", "body", "arg", "arg"],
      stateBinder := 2,
      functionOperand := false,
      stateOperand := none,
      booleanPredicate := false }] },
  continuation := .unknown,
  familyRecord := none,
  options := #[{ name := `Elab.async, value := .bool true },
    { name := `internal.cmdlineSnapshots, value := .bool true },
    { name := `linter.mathlibStandardSet, value := .bool true },
    { name := `maxSynthPendingDepth, value := .nat 3 },
    { name := `pp.unicode.fun, value := .bool true },
    { name := `relaxedAutoImplicit, value := .bool false }] }

end Reg.D5.S3.Combinatorics.Graph.DecayRamsey.Superexponential
