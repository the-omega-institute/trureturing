import D5.S3.Analytic.Asymptotics.SpectralClusterPenalty
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Absolute value is the pair-distance readout for the cluster penalty. -/

open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.SpectralClusterPenalty
open LeanInformationAudit
open scoped BigOperators

set_option autoImplicit false
set_option relaxedAutoImplicit false

universe u

namespace Reg.D5.S3.Analytic.Asymptotics.SpectralClusterPenalty

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ x => |x|) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private def clusterLaw (R : Realization signature) : Prop :=
  ∀ {ι : Type u} [Fintype ι] (w x : ι → ℝ) (s t : Finset ι) (h : ℝ),
    (∀ i, 0 ≤ w i) → (∀ i, 0 ≤ x i ∧ x i ≤ 1) → h ≤ 1 / 2 →
    (∀ i ∈ s, x i ≤ h) → (∀ i ∈ t, 1 - h ≤ x i) →
    let magnitude := fun z : ℝ => R.readout () () z
    let d := fun i j => magnitude (x i - x j)
    let M := fun k : ℕ => ∑ i ∈ s, ∑ j ∈ s, w i * w j * d i j ^ k
    let N := ∑ i ∈ s, w i
    let F := ∑ j ∈ t, w j
    let P := ∑ i, ∑ j, w i * w j * d i j ^ 4 * (1 - d i j)
    N * ((1 - h) * M 4) + (1 - 2 * h)^4 * F * M 1 ≤ N * P ∧
      (27 / 4) * (1 - h) * (1 - 2 * h)^8 * F^2 * M 2^3 ≤ N^2 * P^3

private abbrev arena : Arena := ⟨signature, clusterLaw.{u}⟩

private theorem erased_fails : ¬ (arena.{u}).Law erased := by
  intro law
  let w : ULift.{u} (Fin 1) → ℝ := fun _ => 1
  let x : ULift.{u} (Fin 1) → ℝ := fun _ => 0
  have h := (law w x Finset.univ ∅ 0 (fun _ => zero_le_one)
    (fun _ => ⟨le_rfl, zero_le_one⟩) (by norm_num)
    (fun _ _ => le_rfl) (by simp)).1
  norm_num [erased, realize, w, x] at h

def source : Registration arena.{u} (type_of% @spectral_cluster_penalty.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@spectral_cluster_penalty.{u}, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := by
    intro _
    refine ⟨(), 0, 1, ?_⟩
    change |(0 : ℝ)| ≠ |(1 : ℝ)|
    norm_num

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@spectral_cluster_penalty.{u}) (Realization signature) Unit Unit where
  unitName := `SpectralClusterPenalty.spectral_cluster_penalty.__information_unit
  realizationName := `Reg.D5.S3.Analytic.Asymptotics.SpectralClusterPenalty.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => |x|) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Asymptotics.SpectralClusterPenalty
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "value", "body"]
      stateBinder := 12
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Analytic.Asymptotics.SpectralClusterPenalty
