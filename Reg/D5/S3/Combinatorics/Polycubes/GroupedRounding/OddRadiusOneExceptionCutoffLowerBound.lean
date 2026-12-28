import D5.S3.Combinatorics.Polycubes.GroupedRounding.OddRadiusOneExceptionCutoffLowerBound
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Reg.D5.S3.Combinatorics.Polycubes.ThresholdCoverSearch

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.OddRadiusOneExceptionCutoffLowerBound

open _root_.D5.S3.Combinatorics.Polycubes.GroupedRounding.OddRadiusOneExceptionCutoffLowerBound
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℕ) (fun _ => ℕ)

private def cutoffReadout : Realization signature :=
  realize signature (fun _ _ pairedAxes => pairedAxes - 6) (fun e => nomatch e)

private def successorReadout : Realization signature :=
  realize signature (fun _ _ pairedAxes => pairedAxes - 6 + 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ k : ℕ, 8 ≤ k → Witness k (R.readout () () (2*(k/2)))

private theorem rejects_successor : ¬ arena.Law successorReadout := by
  intro law
  have bad : Witness 8 3 := law 8 (by decide)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, least⟩ := bad
  have impossible : (3 : ℕ) ≤ 2 := by
    apply least.2
    intro h radius
    exact least.1 h (by omega)
  omega

def cutoffFamily : Registration arena (type_of% @physical_lower_bound) where
  actual := cutoffReadout
  bridge := Iff.rfl
  variation := ⟨@physical_lower_bound, successorReadout, rejects_successor⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejects_successor
  dependence := by
    intro _
    refine ⟨(), 6, 7, ?_⟩
    change (6 : ℕ) - 6 ≠ 7 - 6
    decide

def cutoffAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@physical_lower_bound) (Realization signature) Unit Unit where
  unitName := Lean.Name.str
    `D5.S3.Combinatorics.Polycubes.GroupedRounding.OddRadiusOneExceptionCutoffLowerBound.physical_lower_bound
    "__information_unit"
  realizationName :=
    `Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.OddRadiusOneExceptionCutoffLowerBound.cutoffFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨cutoffFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ pairedAxes => pairedAxes - 6) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.GroupedRounding.OddRadiusOneExceptionCutoffLowerBound
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

open _root_.D5.S3.Combinatorics.Polycubes.CooperativeFillTime
open _root_.D5.S3.Combinatorics.Polycubes.ConvexFillRate
open _root_.D5.S3.Combinatorics.Polycubes.IntervalThresholdObstruction
open _root_.D5.S3.Combinatorics.Polycubes.MembershipParityFill
open _root_.D5.S3.Combinatorics.Polycubes.OrderedFillProbe
open Reg.D5.S3.Combinatorics.Polycubes.ThresholdCoverSearch

private abbrev reachabilityArena : Arena where
  signature := positiveSetSignature
  Law T := ∀ {k : ℕ} (M : Finset (Finset (Fin k))) (_ : M.Nonempty),
    (∃ (w : Fin k → ℕ) (q : ℕ), ∀ S, (∃ U ∈ M, U ⊆ S) ↔ winning w q S) ↔
    ∃ (d : ℕ) (L R : Fin d → ℕ) (D : ℕ) (e : Fin k ≃ Axis L R),
      (feasibleVectors L R D).Nonempty ∧ k ≤ D ∧
      ∀ S, (∃ U ∈ M, U ⊆ S) ↔
        S ∈ (thresholdSigns (marginGap L R ∘ e)
          (2 * (D : ℤ) - baseCapacity L R)).image (T.readout () k)

private theorem reject_empty_positive_sets : ¬ reachabilityArena.Law emptyPositiveSetReadout := by
  intro law
  let M : Finset (Finset (Fin 1)) := {Finset.univ}
  have threshold : ∃ (w : Fin 1 → ℕ) (q : ℕ),
      ∀ S, (∃ U ∈ M, U ⊆ S) ↔ winning w q S := by
    refine ⟨fun _ => 1, 1, fun S => ?_⟩
    by_cases h : (0 : Fin 1) ∈ S
    · have full : S = Finset.univ := by
        ext i
        have eq : i = 0 := Subsingleton.elim _ _
        simp [eq, h]
      simp [full, M, winning]
    · have empty : S = ∅ := by
        ext i
        have eq : i = 0 := Subsingleton.elim _ _
        simp [eq, h]
      simp [empty, M, winning]
  obtain ⟨_, _, _, _, _, _, _, cover⟩ := (law M (Finset.singleton_nonempty _)).mp threshold
  have membership := (cover Finset.univ).mp
    ⟨Finset.univ, Finset.mem_singleton_self _, Finset.Subset.rfl⟩
  obtain ⟨_, _, eq⟩ := Finset.mem_image.mp membership
  change (∅ : Finset (Fin 1)) = Finset.univ at eq
  apply Finset.notMem_empty (0 : Fin 1)
  rw [eq]
  exact Finset.mem_univ _

def reachabilityFamily : Registration reachabilityArena (type_of% @natural_threshold_iff_reachable_cover) where
  actual := positiveSetReadout
  bridge := Iff.rfl
  variation := ⟨@natural_threshold_iff_reachable_cover, emptyPositiveSetReadout,
    reject_empty_positive_sets⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ reject_empty_positive_sets
  dependence := positiveSetDependence

def reachabilityRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@natural_threshold_iff_reachable_cover) (Realization positiveSetSignature) Unit Unit where
  unitName := Lean.Name.str (Lean.Name.str
    `D5.S3.Combinatorics.Polycubes.GroupedRounding.OddRadiusOneExceptionCutoffLowerBound
    "natural_threshold_iff_reachable_cover") "__information_unit"
  realizationName :=
    `Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.OddRadiusOneExceptionCutoffLowerBound.reachabilityFamily
  realizationSource := none
  generated := false
  arena := .source ⟨reachabilityArena⟩
  objectArena := .source ⟨reachabilityArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source reachabilityArena ⟨reachabilityFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize positiveSetSignature (fun _ _ sign => posSet sign) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.GroupedRounding.OddRadiusOneExceptionCutoffLowerBound
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "body", "arg", "body", "arg", "body",
        "arg", "body", "arg", "body", "arg", "arg", "body", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.OddRadiusOneExceptionCutoffLowerBound
