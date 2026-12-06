import D5.S3.VertexAlgebra.Moonshine.UniformCircleTrace
import Reg.Support.DependentFamily
import Mathlib.Tactic.NormNum

/-!
Candidate for Reg/D5/S3/VertexAlgebra/Moonshine/UniformCircleTrace.lean.
Prepared outside the checkout; this candidate has NOT been elaborated or compiled.
It supplies the mathematical DependentFamily.Registration candidate, not a public
Contract.Registration or a declared_validated source-binding certificate.

Inputs, read in /Users/macstudio/omega/trureturing-01a124be:
* D5/S3/VertexAlgebra/Moonshine/UniformCircleTrace.lean:70 (full original telescope).
* D5/S3/ConceptDynamics/InformationEscape/DependentFamily.lean:15 (universe-polymorphic
  signature), :39 (variation), :43 (sensitivity), :52 (dependence), :57 (proof record).
* Reg/Support/SingleDependentReadout.lean:7 and :18 (Type-0 single-role pattern).
* Reg/D5/S3/LinearAlgebra/Matrix/PhaseDualDefect.lean:19 and :44 (illustrative use).
* Reg/Support/DependentFamily.lean:10 (existing realize template enrollment).
* tools/lean-inspector/LeanInformationAudit/CompiledSourceScope.lean:493 and :520
  (dependent Sigma packing and exact selected observation checks).
* tools/lean-inspector/LeanInformationAudit/CompiledSourceContract.lean:153
  (compiled source reconstruction and binding obligations).
* AGENTS.md:266 and docs/develop/spec/golden-ledger-repo-spec.md:155.

Registered research source:
https://github.com/the-omega-institute/trureturing-requests/issues/1669#issuecomment-7463099715

The single observed operand is the LEFT occurrence of the squared chord
  ‖z i j - 1‖ ^ 2.
The entire right-hand sum and every original premise remain unchanged in Law.
No legality hypothesis is hidden in the state type. In particular, changing the
readout never changes the original unit-phase or row/column product hypotheses.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.VertexAlgebra.Moonshine.UniformCircleTrace

open _root_.D5.S3.VertexAlgebra.Moonshine.UniformCircleTrace
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open scoped BigOperators

universe u v

/-- Original ordinary-data coordinates, in their original lexical order.
Fintype dictionaries remain quantified in Law; the observation does not use them. -/
abbrev Parameters : Type (max (u + 1) (v + 1)) :=
  Σ α : Type u, Σ β : Type v, Σ _ : α, β

abbrev PhaseTable (p : Parameters.{u, v}) : Type (max u v) := p.1 → p.2.1 → ℂ

/-- The universe-polymorphic counterpart of SingleDependentReadout.signature.
That helper itself takes Type-0 parameters, so it cannot pack both index types. -/
abbrev signature : Signature.{max (u + 1) (v + 1), max u v, 0, 0, 0} where
  Params := Parameters.{u, v}
  State := PhaseTable
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u, v} :=
  realize signature (fun _ p z => ‖z p.2.2.1 p.2.2.2 - 1‖ ^ 2)
    (fun e => nomatch e)

/-- A complete-family intervention, equal to one at every coordinate and state. -/
def rejected : Realization signature.{u, v} :=
  realize signature (fun _ _ _ => (1 : ℝ)) (fun e => nomatch e)

/-- The complete source theorem, with exactly its left squared chord observed.
The binder order, modes, two universes, both Fintype dictionaries, all hypotheses,
both designated indices, and the untouched total defect are retained. -/
abbrev arena : Arena where
  signature := signature.{u, v}
  Law R := ∀ {α : Type u} {β : Type v} [Fintype α] [Fintype β]
    (z : α → β → ℂ) (hunit : ∀ a b, ‖z a b‖ = 1)
    (hrow : ∀ a, ∏ b, z a b = 1) (hcol : ∀ b, ∏ a, z a b = 1)
    (hm : 2 ≤ Fintype.card α) (hn : 2 ≤ Fintype.card β) (i : α) (j : β),
    ((Fintype.card α : ℝ) * (Fintype.card β : ℝ)) *
        R.readout () ⟨α, β, i, j⟩ z ≤
      ((Fintype.card α : ℝ) - 1) * ((Fintype.card β : ℝ) - 1) *
        ∑ a, ∑ b, ‖z a b - 1‖ ^ 2

private abbrev TwoRows := ULift.{u} (Fin 2)
private abbrev TwoCols := ULift.{v} (Fin 2)

private def twoPoint : Parameters.{u, v} :=
  ⟨TwoRows.{u}, TwoCols.{v}, ULift.up 0, ULift.up 0⟩

private def ones : TwoRows.{u} → TwoCols.{v} → ℂ := fun _ _ => 1
private def minusOnes : TwoRows.{u} → TwoCols.{v} → ℂ := fun _ _ => -1

/-- Legality is used only to certify the concrete dependence/failure fixtures;
the arena above keeps the original hypotheses individually and in source order. -/
private def LegalPhase {α : Type u} {β : Type v} [Fintype α] [Fintype β]
    (z : α → β → ℂ) : Prop :=
  (∀ a b, ‖z a b‖ = 1) ∧ (∀ a, ∏ b, z a b = 1) ∧
    (∀ b, ∏ a, z a b = 1) ∧ 2 ≤ Fintype.card α ∧ 2 ≤ Fintype.card β

private theorem ones_legal : LegalPhase ones.{u, v} := by
  simp [LegalPhase, ones, TwoRows, TwoCols]

private theorem minusOnes_legal : LegalPhase minusOnes.{u, v} := by
  simp [LegalPhase, minusOnes, TwoRows, TwoCols]

/-- Both states are legal normalized unit-phase tables in the SAME parameter
fiber. Every row and column of the minus-ones table has product (-1)^2 = 1;
the actual observed squared chords are respectively 0 and 4. -/
private theorem legal_tables_separated :
    LegalPhase ones.{u, v} ∧ LegalPhase minusOnes.{u, v} ∧
      actual.readout () twoPoint.{u, v} ones ≠
        actual.readout () twoPoint.{u, v} minusOnes := by
  refine ⟨ones_legal, minusOnes_legal, ?_⟩
  change ‖(1 : ℂ) - 1‖ ^ 2 ≠ ‖(-1 : ℂ) - 1‖ ^ 2
  norm_num

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  rcases ones_legal.{u, v} with ⟨hunit, hrow, hcol, hm, hn⟩
  have bad := h ones hunit hrow hcol hm hn (ULift.up 0) (ULift.up 0)
  -- This is 4 * 1 ≤ 1 * 1 * 0, with all source hypotheses satisfied.
  norm_num [rejected, realize, ones, TwoRows, TwoCols] at bad

/-- The single role changes; there are no other roles or anchors to vary.
This is the SingleDependentReadout.sensitivity proof at the required universes. -/
private theorem actual_sensitivity : Sensitivity arena.{u, v} actual := by
  constructor
  · intro role
    refine ⟨rejected, ?_, ?_, rejected_law⟩
    · intro other hne
      exact (hne (Subsingleton.elim _ _)).elim
    · funext e
      exact nomatch e
  · intro e
    exact nomatch e

private theorem actual_dependence : ObservationalDependence signature.{u, v} actual := by
  intro role
  refine ⟨twoPoint, ones, minusOnes, ?_⟩
  exact legal_tables_separated.{u, v}.2.2

/-- Mathematical source-registration candidate. The bridge is deliberately
reflexive: kernel elaboration must check literal definitional agreement with the
full type of the existing source declaration, rather than a weaker implication. -/
def rectangleChordRecoveryEvidence : Registration arena.{u, v}
    (type_of% (@rectangle_chord_recovery.{u, v})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@rectangle_chord_recovery.{u, v}, rejected, rejected_law⟩
  sensitivity := actual_sensitivity
  dependence := actual_dependence

/-
Public Contract completion is intentionally separate from the proof record.

The source owner is D5.S3.VertexAlgebra.Moonshine.UniformCircleTrace; the target is
D5.S3.VertexAlgebra.Moonshine.UniformCircleTrace.rectangle_chord_recovery.
The intended coordinates are α, β, i, j; the state is the original z binder.
No raw Expr path, lexical ordinal, Contract.Registration, or binding certificate
is fabricated here. The integrating owner must, against the actual compiled type:

1. Compile this candidate in the corresponding Reg mirror with the pinned tools,
   checking the type_of% bridge, both rigid universes, and accepted axiom closure.
2. Locate the left squared-chord operand in ConstantInfo.type; derive and verify
   its raw path and z state-binder ordinal plus the dependency-closed coordinates.
   Check the Sigma packing against CompiledSourceScope.validateFields, including
   any source-required dictionary capture. Preserve every unselected clause.
3. Supply a typed public Contract.Registration using .source arena and this proof
   record, an explicit lawful DependentFamily.realize template application as its
   readout, familyRecord := none, escapeFrom := none, and continuation := .unknown.
   The existing Reg.Support.DependentFamily enrollment is the template authority.
4. Run the existing inspector to obtain actual source-equivalence binding evidence
   and assess the four slots. Until that succeeds, this is not a completed audit.

The unknown continuation asserts only an unknown residual. It gives no certificate
of analytic sharpness, physical realization, undecidability, or inexhaustibility.
No source theorem, public Contract, inspector, or waiver is modified by this file.
-/

end Reg.D5.S3.VertexAlgebra.Moonshine.UniformCircleTrace
