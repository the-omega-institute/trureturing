import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Poset.UMEL.CoronFerroniLiQuestion83Refutation
import Reg.Support.SingleDependentReadout

/-! Source-bound Whitney-number observation on every flat and rank increment. -/

set_option autoImplicit false
set_option maxRecDepth 10000

namespace Reg.D5.S3.Combinatorics.Poset.UMEL.CoronFerroniLiQuestion83Refutation

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.Poset.UMEL.CoronFerroniLiQuestion83Refutation
open AG3

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ (fun _ => Flat) (fun _ => ℕ)

noncomputable def actual : Realization signature :=
  realize signature (fun _ k s => CFL.whitney s k) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (s : Flat) (k : ℕ),
    R.readout () k s = whitneyExpected (rank s.val) k

private theorem bottom_rank : rank (⊥ : Flat).val = 0 := by decide +kernel

private theorem top_rank : rank (⊤ : Flat).val = 4 := by decide +kernel

private theorem rejected_not_law : ¬ arena.Law rejected := by
  intro h
  have hbot := h ⊥ 1
  change 0 = whitneyExpected (rank (⊥ : Flat).val) 1 at hbot
  rw [bottom_rank] at hbot
  contradiction

noncomputable def family : Registration arena (type_of% (@whitney_eq)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨whitney_eq, rejected, rejected_not_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_not_law
  dependence := by
    intro role
    refine ⟨1, ⊥, ⊤, ?_⟩
    change CFL.whitney (⊥ : Flat) 1 ≠ CFL.whitney (⊤ : Flat) 1
    rw [whitney_eq, whitney_eq, bottom_rank, top_rank]
    decide

noncomputable def audit :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@whitney_eq) (Realization signature) Type Unit where
  unitName := `D5.S3.Combinatorics.Poset.UMEL.CoronFerroniLiQuestion83Refutation.AG3.whitney_eq.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Poset.UMEL.CoronFerroniLiQuestion83Refutation.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ k s => CFL.whitney s k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Poset.UMEL.CoronFerroniLiQuestion83Refutation
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false }]

end Reg.D5.S3.Combinatorics.Poset.UMEL.CoronFerroniLiQuestion83Refutation
