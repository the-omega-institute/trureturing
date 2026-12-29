import D5.S3.ConceptDynamics.Restoration.OffDiagonalPairRecovery
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Exact-source registration of the off-diagonal pair classification. -/

namespace Reg.D5.S3.ConceptDynamics.Restoration.OffDiagonalPairRecovery

open _root_.D5.S3.ConceptDynamics.Restoration.OffDiagonalPairRecovery
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

universe u v

private abbrev signatureD := signature (Type u) Set Set

private def actual : Realization signatureD.{u} :=
  realize signatureD (fun _ _ D => D) (fun e => nomatch e)

private def erased : Realization signatureD.{u} :=
  realize signatureD (fun _ _ _ => ∅) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := signatureD.{u}
  Law R :=
    ∀ {U : Type u} {L : Type v} (D : Set U) (f g : U → L) (forbidden : L) (r z s w : U),
      (Recoverable D f g forbidden r z ∧ Recoverable D f g forbidden s w ∧ g r ≠ g s) ↔
        (PairStructure (R.readout () U D) f g forbidden r s ∧ z = s ∧ w = r ∧
          ∀ y x, Recoverable D f g forbidden y x ↔
            (y = r ∧ x = s) ∨ (y = s ∧ x = r))

private abbrev Position := ULift.{u} Bool
private abbrev Label := ULift.{v} (Fin 3)

private def labels (a : Position.{u}) : Label.{v} := if a.down then ⟨1⟩ else ⟨0⟩

private theorem recovered (r : Position.{u}) :
    Recoverable Set.univ (fun _ => (⟨0⟩ : Label.{v})) labels ⟨2⟩ r ⟨!r.down⟩ := by
  refine ⟨⟨Set.mem_univ _, ?_, ?_⟩, ?_⟩
  · cases r with
    | up b => cases b <;> decide
  · cases r with
    | up b => cases b <;> decide
  · rintro ⟨y⟩ ⟨z⟩ hl
    refine ⟨rfl, ?_⟩
    cases r with
    | up b =>
      cases b <;> cases y <;> cases z <;> simp_all [Legal, labels]

private theorem bad : ¬ arena.{u, v}.Law erased.{u} := by
  intro h
  let r : Position.{u} := ⟨false⟩
  let s : Position.{u} := ⟨true⟩
  have hl := (h Set.univ (fun _ => ⟨0⟩) labels ⟨2⟩ r s s r).mp
    ⟨recovered r, recovered s, by decide⟩
  have he : (∅ : Set Position.{u}) = {r, s} := hl.1.1
  have hm : r ∈ ({r, s} : Set Position.{u}) := by simp
  rw [← he] at hm
  exact hm

def source : Registration arena.{u, v} (type_of% @two_readouts_iff.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@two_readouts_iff.{u, v}, erased, bad⟩
  sensitivity := sensitivity arena.Law actual erased bad
  dependence := by
    intro _
    refine ⟨Position.{u}, ∅, Set.univ, ?_⟩
    intro h
    have hm : (⟨false⟩ : Position.{u}) ∈ (Set.univ : Set Position.{u}) := Set.mem_univ _
    change (∅ : Set Position.{u}) = Set.univ at h
    rw [← h] at hm
    exact hm

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@two_readouts_iff.{u, v}) (Realization signatureD.{u}) Unit Unit where
  unitName := .str ``two_readouts_iff "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨source.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signatureD (fun _ _ D => D) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Restoration.OffDiagonalPairRecovery
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "fn", "arg", "fn", "fn", "fn", "fn", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.ConceptDynamics.Restoration.OffDiagonalPairRecovery
