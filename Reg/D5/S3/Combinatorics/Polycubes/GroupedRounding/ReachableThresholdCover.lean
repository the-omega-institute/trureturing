import D5.S3.Combinatorics.Polycubes.GroupedRounding.ReachableThresholdCover
import Reg.D5.S3.Combinatorics.Polycubes.ThresholdCoverSearch

/-! A dependent readout of the positive axes in the cover-realizability equivalence. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.ReachableThresholdCover

open _root_.D5.S3.Combinatorics.Polycubes.CooperativeFillTime
open _root_.D5.S3.Combinatorics.Polycubes.ConvexFillRate
open _root_.D5.S3.Combinatorics.Polycubes.IntervalThresholdObstruction
open _root_.D5.S3.Combinatorics.Polycubes.MembershipParityFill
open _root_.D5.S3.Combinatorics.Polycubes.OrderedFillProbe
open _root_.D5.S3.Combinatorics.Polycubes.GroupedRounding.ReachableThresholdCover
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Reg.D5.S3.Combinatorics.Polycubes.ThresholdCoverSearch
open LeanInformationAudit

private abbrev arena : Arena where
  signature := positiveSetSignature
  Law T := ∀ {k : ℕ} (M : Finset (Finset (Fin k))) (_ : M.Nonempty),
    (∃ (w : Fin k → ℕ) (q : ℕ), ∀ S, (∃ U ∈ M, U ⊆ S) ↔ winning w q S) ↔
    ∃ (d : ℕ) (L R : Fin d → ℕ) (D : ℕ) (e : Fin k ≃ Axis L R),
      (feasibleVectors L R D).Nonempty ∧ k ≤ D ∧
      ∀ S, (∃ U ∈ M, U ⊆ S) ↔
        S ∈ (thresholdSigns (marginGap L R ∘ e)
          (2 * (D : ℤ) - baseCapacity L R)).image (T.readout () k)

private theorem reject_empty_positive_sets : ¬ arena.Law emptyPositiveSetReadout := by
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

def reachabilityFamily : Registration arena (type_of% @natural_threshold_iff_reachable_cover) where
  actual := positiveSetReadout
  bridge := Iff.rfl
  variation := ⟨@natural_threshold_iff_reachable_cover, emptyPositiveSetReadout,
    reject_empty_positive_sets⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ reject_empty_positive_sets
  dependence := positiveSetDependence

def reachabilityRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@natural_threshold_iff_reachable_cover) (Realization positiveSetSignature) Unit Unit where
  unitName := Lean.Name.str (Lean.Name.str
    `D5.S3.Combinatorics.Polycubes.GroupedRounding.ReachableThresholdCover
    "natural_threshold_iff_reachable_cover") "__information_unit"
  realizationName :=
    `Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.ReachableThresholdCover.reachabilityFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨reachabilityFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize positiveSetSignature (fun _ _ sign => posSet sign) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.GroupedRounding.ReachableThresholdCover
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

end Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.ReachableThresholdCover
