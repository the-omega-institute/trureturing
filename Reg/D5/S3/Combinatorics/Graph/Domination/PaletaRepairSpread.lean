import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.Domination.PaletaRepairSpread
import Reg.Support.DependentFamily
import Reg.Support.SingleDependentReadout

/-! # Source readouts for the cyclic repair extrema and unbounded spread -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.Domination.PaletaRepairSpread

open _root_.D5.S3.Combinatorics.Graph.Domination.Paleta
open _root_.D5.S3.Combinatorics.CayleySumCodes.PerfectCodeTransversal (IsPerfectCode)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

namespace Family

private abbrev signature : Signature where
  Params := Unit
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def arena : Arena where
  signature := signature
  Law R := ∀ {k : ℕ}, 0 < k →
    Fintype.card (Vertex k) = 5 * k ∧ (cyclic k).Connected ∧
    (∀ v, (cyclic k).degree v = 4) ∧
    (∀ D : Finset (Vertex k), IsPerfectCode (cyclic k) (D : Set (Vertex k)) ↔
      D = bCode k ∨ D = cCode k ∨ ∃ f, D = transversal f) ∧
    FullyRepairable (cyclic k) ∧ RepairExtrema (cyclic k) 2 (R.readout () () k)

private def actual : Realization signature :=
  realize signature (fun _ _ k => 2 * k) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hcost := (@h 1 (by decide)).2.2.2.2.2
  have hle : 2 ≤ 0 := hcost.2.2 hcost.1.1
  omega

private def source : Registration arena (type_of% (@cyclic_family)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@cyclic_family, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_law
  dependence := by
    intro _
    refine ⟨(), (1 : ℕ), (2 : ℕ), ?_⟩
    change (2 * 1 : ℕ) ≠ 2 * 2
    decide

def registration : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@cyclic_family) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.Domination.Paleta.cyclic_family.__information_unit
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ k => 2 * k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Domination.PaletaRepairSpread
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "arg", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{name := `autoImplicit, value := .bool false},
    {name := `relaxedAutoImplicit, value := .bool false}]

end Family

namespace Spread

private abbrev signature : Signature where
  Params := ℕ
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def arena : Arena where
  signature := signature
  Law R := ∀ M : ℕ,
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (lo hi : ℕ),
      G.Connected ∧ (∃ u v, G.Adj u v) ∧
      (∃ D : Finset V, IsPerfectCode G (D : Set V)) ∧
      FullyRepairable G ∧ RepairExtrema G lo hi ∧ M < R.readout () lo hi

private def actual : Realization signature :=
  realize signature (fun _ lo hi => hi - lo) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hlt⟩ := h 0
  exact (Nat.lt_irrefl 0) hlt

private def source : Registration arena (type_of% (@repair_spread_unbounded)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨repair_spread_unbounded, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_law
  dependence := by
    intro _
    refine ⟨(2 : ℕ), (2 : ℕ), (4 : ℕ), ?_⟩
    change (2 - 2 : ℕ) ≠ 4 - 2
    decide

def registration : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@repair_spread_unbounded) (Realization signature) ℕ Unit where
  unitName := `D5.S3.Combinatorics.Graph.Domination.Paleta.repair_spread_unbounded.__information_unit
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ lo hi => hi - lo) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Domination.PaletaRepairSpread
    definition := none
    coordinates := #[5]
    readouts := #[{
      path := #["body", "arg", "body", "arg", "body", "arg", "body", "arg", "body",
        "arg", "body", "arg", "body", "arg", "arg", "arg", "arg", "arg", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{name := `autoImplicit, value := .bool false},
    {name := `relaxedAutoImplicit, value := .bool false}]

end Spread

end Reg.D5.S3.Combinatorics.Graph.Domination.PaletaRepairSpread
