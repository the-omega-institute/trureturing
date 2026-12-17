import D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicCatalog
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The coverage predicate on lists of graph masks. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicCatalog

open _root_.D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicCatalog
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ (fun _ => List ℕ) (fun _ => Prop)

private def actual : Realization signature :=
  realize signature (fun _ n codes => Covers n codes) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => False) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law R := ∀ n, 1 ≤ n → n ≤ 10 → R.readout () n (catalog n)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact h 1 (by decide) (by decide)

def coverageFamily : Registration arena (type_of% @covers_through_ten) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨covers_through_ten, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro _
    refine ⟨(1 : ℕ), ([0] : List ℕ), ([] : List ℕ), ?_⟩
    intro h
    have bad : Covers 1 [] := h.mp covers_one
    let G : SimpleGraph (Fin 1) := ⊥
    let _ : DecidableRel G.Adj := fun u v => by dsimp [G]; infer_instance
    have hc : G.Connected := SimpleGraph.Connected.of_subsingleton
    obtain ⟨c, hm, _⟩ := bad G hc (by intro v; simp [G])
    exact List.not_mem_nil hm

def coverageAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@covers_through_ten) (Realization signature) Unit Unit where
  unitName := Lean.Name.str ``covers_through_ten "__information_unit"
  realizationName := ``coverageFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨coverageFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ n codes => Covers n codes) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicCatalog
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicCatalog
