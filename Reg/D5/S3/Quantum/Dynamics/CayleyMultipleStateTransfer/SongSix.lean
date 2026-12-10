import D5.S3.Quantum.Dynamics.CayleyMultipleStateTransfer.SongSix
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

/-! Observation of the normalized transfer grid of the six-point witness. -/

namespace Reg.D5.S3.Quantum.Dynamics.CayleyMultipleStateTransfer.SongSix

open _root_.D5.S3.Quantum.Dynamics.CayleyMultipleStateTransfer
open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open SongQuestion4

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable local instance : DecidableEq Quaternion.Q := Classical.decEq _
noncomputable local instance : Fintype Quaternion.Q := @Fintype.ofFinite _ Quaternion.q_finite
local instance : DecidableEq Witness.D := (inferInstance : DecidableEq Abelian.D)
local instance : Fintype Witness.D := (inferInstance : Fintype Abelian.D)

private abbrev signature : Signature where
  Params := Unit
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Set TimeCircle
  Anchor := Empty
  finiteAnchor := inferInstance

private noncomputable def actual : Realization signature :=
  realize signature (fun _ _ h => (grid h : Set TimeCircle)) (fun e => nomatch e)

private noncomputable def rejected : Realization signature :=
  realize signature (fun _ _ _ => (grid 1 : Set TimeCircle)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ u : Witness.G, Realizes Witness.connections u SongSix.period (r.readout () () 6)

private theorem grid_six_ne_one : (grid 6 : Set TimeCircle) ≠ (grid 1 : Set TimeCircle) := by
  intro h
  have hcard := congrArg (fun Λ : Set TimeCircle => Nat.card Λ) h
  change Nat.card (grid 6) = Nat.card (grid 1) at hcard
  rw [grid_card (by decide : 0 < 6), grid_card (by decide : 0 < 1)] at hcard
  omega

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hbad := h 1
  change Realizes Witness.connections (1 : Witness.G) SongSix.period
    (grid 1 : Set TimeCircle) at hbad
  have hone := (realizes_iff_normalizedTimes _ _ _ _).mp hbad
  have hsix := (realizes_iff_normalizedTimes _ _ _ _).mp
    (SongSix.connected_oriented_cayley_six_grid 1)
  exact grid_six_ne_one (hsix.2.2.2.trans hone.2.2.2.symm)

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  exact ⟨(), 6, 1, grid_six_ne_one⟩

noncomputable def source_registration :
    Registration arena (type_of% @SongSix.connected_oriented_cayley_six_grid) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨SongSix.connected_oriented_cayley_six_grid, rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected,
    fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩,
    fun e => nomatch e⟩
  dependence := dependence

/-- The observed set is the normalized grid, with its denominator as state. -/
noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@SongSix.connected_oriented_cayley_six_grid) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Dynamics.CayleyMultipleStateTransfer.SongSix.unit
  realizationName := `Reg.D5.S3.Quantum.Dynamics.CayleyMultipleStateTransfer.SongSix.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ h => (grid h : Set TimeCircle)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.CayleyMultipleStateTransfer.SongSix
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.Dynamics.CayleyMultipleStateTransfer.SongSix
