import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.EdgeOrbits
import Reg.Support.SingleDependentReadout

/-! Source-bound observations for Burnside's graph counts and identity edge orbits. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.EdgeOrbits

open LinPiersonClone
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (sensitivity)

private abbrev singleSignature := _root_.Reg.Support.SingleDependentReadout.signature

private theorem graph_count_positive (n : ℕ) : 0 < graphCount n :=
  Nat.card_pos_iff.mpr ⟨⟨Quotient.mk _ ⊥⟩, inferInstance⟩

namespace IdentityEdgeOrbits

abbrev signature : Signature :=
  singleSignature Unit (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ n => n.choose 2) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ n : ℕ,
    edgeOrbitCount (1 : Equiv.Perm (Fin n)) = R.readout () () n

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hb := h 2
  change edgeOrbitCount (1 : Equiv.Perm (Fin 2)) = 0 at hb
  rw [edgeOrbitCount_one] at hb
  exact (by decide : Nat.choose 2 2 ≠ 0) hb

def source_registration : Registration arena (type_of% (@LinPiersonClone.edgeOrbitCount_one)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@LinPiersonClone.edgeOrbitCount_one, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨(), 0, 2, ?_⟩
    change (0 : ℕ).choose 2 ≠ (2 : ℕ).choose 2
    decide

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@LinPiersonClone.edgeOrbitCount_one) (Realization signature) Unit Unit where
  unitName := .str
    `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.EdgeOrbits.IdentityEdgeOrbits
    "edgeOrbitCount_one_unit"
  realizationName := .str
    `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.EdgeOrbits.IdentityEdgeOrbits
    "source_registration"
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => n.choose 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.EdgeOrbits
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end IdentityEdgeOrbits

namespace Burnside

abbrev signature : Signature :=
  singleSignature Unit (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ n => n.factorial) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ n : ℕ, graphCount n * R.readout () () n =
    ∑ p : Equiv.Perm (Fin n), 2 ^ edgeOrbitCount p

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hb := h 0
  rw [← graphCount_burnside] at hb
  change graphCount 0 * 0 = graphCount 0 * (0 : ℕ).factorial at hb
  exact (graph_count_positive 0).ne' (by simpa using hb.symm)

def source_registration : Registration arena (type_of% (@LinPiersonClone.graphCount_burnside)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@LinPiersonClone.graphCount_burnside, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨(), 1, 2, ?_⟩
    change (1 : ℕ).factorial ≠ (2 : ℕ).factorial
    decide

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@LinPiersonClone.graphCount_burnside) (Realization signature) Unit Unit where
  unitName := .str
    `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.EdgeOrbits.Burnside
    "graphCount_burnside_unit"
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.EdgeOrbits.Burnside.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => n.factorial) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.EdgeOrbits
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Burnside

end Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.EdgeOrbits
