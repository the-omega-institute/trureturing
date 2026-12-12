import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Combinatorics.SpectralGraph.CommonAnchorSignAngleGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The spanning sine is the readout shared by both sides of the grid criterion. -/

namespace Reg.D5.S3.Combinatorics.SpectralGraph.CommonAnchorSignAngleGrid

open _root_.D5.S3.Combinatorics.SpectralGraph.CommonAnchorSignAngleGrid
open _root_.D5.S3.ConceptDynamics.InformationEscape
open LeanInformationAudit Set

universe u

noncomputable section

private abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℝ) (fun _ => ℝ)

private def actual : DependentFamily.Realization signature :=
  DependentFamily.realize signature (fun _ _ z => Real.sin z) (fun e => nomatch e)

private abbrev arena : DependentFamily.Arena where
  signature := signature
  Law F := ∀ {ι : Type u} {N : ℕ} (q : ι → ℕ) (_hq : ∀ j, q j ≤ N)
    (signFull : ℝ) (signReturn : ι → ℝ)
    {U : Set ℝ} (_hU : IsPreconnected U) (_hinside : U ⊆ Ioo (0 : ℝ) Real.pi)
    (_hgrid : Disjoint U (angleGrid N)) {x y : ℝ} (_hx : x ∈ U) (_hy : y ∈ U),
    let s (z : ℝ) := F.readout () () ((N : ℝ) * z)
    let c (z : ℝ) := signFull * Real.cos ((N : ℝ) * z)
    let b (z : ℝ) (j : ι) := signReturn j * Real.sin ((q j : ℝ) * z)
    let a (z : ℝ) (j : ι) := signFull * signReturn j * Real.cos ((q j : ℝ) * z)
    signedAngleCriterion (s x) (c x) (b x) (a x) ↔
      signedAngleCriterion (s y) (c y) (b y) (a y)

private def rejected : DependentFamily.Realization signature :=
  DependentFamily.realize signature (fun _ _ z => z - Real.pi / 4) (fun e => nomatch e)

private theorem rejected_law : ¬ (arena.{u}).Law rejected := by
  intro law
  have hpi := Real.pi_pos
  have hgrid : Disjoint (Ioo (0 : ℝ) Real.pi) (angleGrid 1) := by
    refine Set.disjoint_left.mpr ?_
    rintro z hz ⟨d, hd, hdN, k, hk, rfl⟩
    have hd1 : d = 1 := by omega
    subst d
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl
    · simpa using hz.1
    · simpa using hz.2
  have hx : Real.pi / 4 ∈ Ioo (0 : ℝ) Real.pi := ⟨by linarith, by linarith⟩
  have hy : Real.pi / 2 ∈ Ioo (0 : ℝ) Real.pi := ⟨by linarith, by linarith⟩
  have h := law (N := 1) (fun j : PEmpty.{u + 1} => j.elim) (fun j => j.elim)
    1 (fun j => j.elim) isPreconnected_Ioo Subset.rfl hgrid hx hy
  have hne : Real.pi / 2 - Real.pi / 4 ≠ 0 := by linarith
  simp [rejected, DependentFamily.realize, signedAngleCriterion, hne] at h

def family : DependentFamily.Registration (arena.{u})
    (type_of% (@signed_angle_criterion_iff_on_grid_cell.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@signed_angle_criterion_iff_on_grid_cell.{u}, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_law
  dependence := by
    intro role
    refine ⟨(), 0, Real.pi / 2, ?_⟩
    change Real.sin 0 ≠ Real.sin (Real.pi / 2)
    simp

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@signed_angle_criterion_iff_on_grid_cell.{u}) (DependentFamily.Realization signature)
      Unit Unit where
  unitName :=
    .str ``signed_angle_criterion_iff_on_grid_cell "__information_unit"
  realizationName :=
    `Reg.D5.S3.Combinatorics.SpectralGraph.CommonAnchorSignAngleGrid.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (DependentFamily.realize signature
    (fun _ _ z => Real.sin z) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SpectralGraph.CommonAnchorSignAngleGrid
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "value", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.SpectralGraph.CommonAnchorSignAngleGrid
