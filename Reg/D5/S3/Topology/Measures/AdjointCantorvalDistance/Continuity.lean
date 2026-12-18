import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Topology.Measures.AdjointCantorvalDistance.Continuity
import Mathlib.Tactic

/-! The observed family is the compact missing-sum set at each admissible ratio. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set TopologicalSpace
open D5.S3.Topology.Measures.AdjointCantorvalDistance
open D5.S3.Topology.Measures.AdjointCantorvalDistance.Continuity
open D5.S3.ConceptDynamics.InformationEscape

namespace Reg.D5.S3.Topology.Measures.AdjointCantorvalDistance.Continuity

private abbrev Ratio := Ioc (0 : ℝ) (1 / 3)

private abbrev signature : DependentFamily.Signature where
  Params := Unit
  State _ := Ratio
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := NonemptyCompacts ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private abbrev arena : DependentFamily.Arena where
  signature := signature
  Law R := LipschitzWith (9 / 4) (R.readout () ())

private def actual := DependentFamily.realize signature (fun _ _ q => missingCompact q)
  (fun e => nomatch e)

private noncomputable def quarter : Ratio := ⟨1 / 4, by norm_num, by norm_num⟩
private noncomputable def tenth : Ratio := ⟨1 / 10, by norm_num, by norm_num⟩

private noncomputable def erased := DependentFamily.realize signature
  (fun _ _ q => if (q : ℝ) = 1 / 4 then ({(1 : ℝ)} : NonemptyCompacts ℝ) else {0})
  (fun e => nomatch e)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have hd := h.dist_le_mul quarter tenth
  change dist (ite ((quarter : ℝ) = 1 / 4) ({(1 : ℝ)} : NonemptyCompacts ℝ) {0})
    (ite ((tenth : ℝ) = 1 / 4) ({(1 : ℝ)} : NonemptyCompacts ℝ) {0}) ≤
    ((9 / 4 : NNReal) : ℝ) * dist (quarter : ℝ) (tenth : ℝ) at hd
  have he : (tenth : ℝ) ≠ 1 / 4 := by norm_num [tenth]
  rw [if_pos (show (quarter : ℝ) = 1 / 4 from rfl), if_neg he,
    TopologicalSpace.NonemptyCompacts.dist_eq, NonemptyCompacts.coe_singleton,
    NonemptyCompacts.coe_singleton, Metric.hausdorffDist_singleton, Real.dist_eq,
    Real.dist_eq] at hd
  norm_num [quarter, tenth] at hd

private theorem actual_varies : missingCompact quarter ≠ missingCompact tenth := by
  intro h
  have hmem : (1 / 8 : ℝ) ∈ (missingCompact quarter : Set ℝ) := by
    change (1 / 8 : ℝ) ∈ missingSums (1 / 4)
    rw [(Intersection.compact_missing_sums (1 / 4) (by norm_num) (by norm_num)).2.2.1]
    exact Or.inl (Or.inr ⟨by norm_num, by norm_num⟩)
  rw [h] at hmem
  change (1 / 8 : ℝ) ∈ missingSums (1 / 10) at hmem
  obtain ⟨K, _, _, _, _, _, he, hg, _, _⟩ :=
    upper_band_formula (1 / 10) (by norm_num) (by norm_num)
  rw [← he] at hmem
  have hle := hg.2 hmem
  norm_num at hle

noncomputable def missingFamily :
    DependentFamily.Registration arena (type_of% @missingCompact_lipschitz) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨missingCompact_lipschitz, erased, erased_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨erased, ?_, rfl, erased_fails⟩
      intro j hj
      exact (hj (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := by
    rintro ⟨⟩
    exact ⟨(), quarter, tenth, actual_varies⟩

noncomputable def missingRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@missingCompact_lipschitz) (DependentFamily.Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Topology.Measures.AdjointCantorvalDistance.Continuity.missingCompact_lipschitz.__information_unit
  realizationName :=
    `Reg.D5.S3.Topology.Measures.AdjointCantorvalDistance.Continuity.missingFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨missingFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (DependentFamily.realize signature (fun _ _ q => missingCompact q)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Measures.AdjointCantorvalDistance.Continuity
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Topology.Measures.AdjointCantorvalDistance.Continuity
