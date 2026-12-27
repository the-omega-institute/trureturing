import D5.S3.Combinatorics.Polycubes.GroupedRounding.OneExceptionResidueLoss
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The common readout of the attained grid threshold in the two loss bounds. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.OneExceptionResidueLoss

open Finset
open _root_.D5.S3.Combinatorics.Polycubes
open _root_.D5.S3.Combinatorics.Polycubes.GroupedRounding.OneExceptionResidueLoss
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open GroupedFillTick IntervalGroupedScore IntervalRowFiber MembershipParityFill
open LeanInformationAudit

private abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℤ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ p => (p : ℝ)) (fun e => nomatch e)

private def shifted : Realization signature :=
  realize signature (fun _ _ p => (p : ℝ) - 5) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law V := ∀ {k m r : ℕ}
    (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M),
    Function.Surjective rows → ∀ exception : ↥(groups M),
    (∀ g, g ≠ exception → (changes (groupMember rows) g).card ≤ 2) →
    ∀ s : ℝ, s ∈ realScores M r rows →
    let off := rowOffset M r (fun i => (rows i).val)
    ∃ p : ℤ, achieves (groupedBest M r rows) p ∧
      let readout := V.readout () () p
      s - 3 ≤ readout ∧ ((∀ i, (off i - off 0) % 4 = 0) → s - 1 ≤ readout)

private def cover : Finset (Finset (Fin 1)) := {univ}

private def rows : Fin 1 → ↥cover := fun _ => ⟨univ, mem_singleton_self _⟩

private def exception : ↥(groups cover) :=
  ⟨mask cover 0, mem_image_of_mem _ (mem_univ _)⟩

private theorem rejects_shift : ¬ arena.Law shifted := by
  intro law
  have complete : Function.Surjective rows := by
    intro row
    refine ⟨0, Subtype.ext ?_⟩
    exact (mem_singleton.mp row.property).symm
  have hs : (0 : ℝ) ∈ realScores cover 0 rows := by
    refine ⟨fun _ => 0, fun _ => ⟨le_rfl, by simp [groupCapacity]⟩, fun i => ?_⟩
    simp [originalRows, rowOffset, low]
  obtain ⟨p, ⟨n, eq, hn⟩, bound, _⟩ := law (r := 0) cover rows complete exception
    (fun g _ => by simp [changes]) 0 hs
  have hgrid : groupedBest cover 0 rows = some 0 := by decide +kernel
  rw [hgrid, Option.some.injEq] at eq
  subst n
  change (0 : ℝ) - 3 ≤ (p : ℝ) - 5 at bound
  have h : (p : ℝ) ≤ 0 := by exact_mod_cast hn
  linarith

def lossFamily : Registration arena (type_of% @single_exception_residue_loss) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@single_exception_residue_loss, shifted, rejects_shift⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejects_shift
  dependence := by
    intro _
    exact ⟨(), 0, 1, by simp [actual, signature, realize]⟩

def lossAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@single_exception_residue_loss) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Polycubes.GroupedRounding.OneExceptionResidueLoss.single_exception_residue_loss.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.OneExceptionResidueLoss.lossFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨lossFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ p => (p : ℝ)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.GroupedRounding.OneExceptionResidueLoss
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "arg", "body", "arg", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.OneExceptionResidueLoss
