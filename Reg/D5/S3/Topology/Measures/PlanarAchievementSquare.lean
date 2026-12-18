import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Topology.Measures.PlanarAchievementSquare
import Mathlib.Tactic

/-! The readout is the set of Boolean subseries values of the indexed planar terms. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace Reg.D5.S3.Topology.Measures.PlanarAchievementSquare

open _root_.D5.S3.Topology.Measures.PlanarAchievementSquare
open _root_.D5.S3.ConceptDynamics.InformationEscape

private abbrev signature : DependentFamily.Signature where
  Params := Unit
  State _ := Terms
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Set Plane
  Anchor := Empty
  finiteAnchor := inferInstance

private def observe (_ _ : Unit) (a : Terms) : Set Plane := achievement a

private def actual := DependentFamily.realize signature observe (fun e => nomatch e)

private def emptyReadout :=
  DependentFamily.realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev arena : DependentFamily.Arena where
  signature := signature
  Law R := ∀ (q δ : ℝ), 1 / 2 < q → q < 1 → 0 ≤ δ →
    (∀ a : Terms, NearCorners q δ a → Summable (fun i => ‖a i‖)) ∧
      ∀ r : ℝ, 0 ≤ r →
        ((∀ a : Terms, NearCorners q δ a →
          Metric.closedBall (center a) r ⊆ R.readout () () a) ↔
            δ ≤ 2 * q - 1 ∧ r ≤ (1 - δ) / (2 * (1 - q)))

private noncomputable def testTerms : Terms
  | (n, false) => ((3 / 4 : ℝ) ^ n, 0)
  | (n, true) => (0, (3 / 4 : ℝ) ^ n)

private theorem testTerms_near : NearCorners (3 / 4) 0 testTerms := by
  intro n b c
  have hp : (3 / 4 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hz : (((3 / 4 : ℝ) ^ n)⁻¹ • signedBlock testTerms n b c) = (sign b, sign c) := by
    ext <;> simp [testTerms, signedBlock] <;> field_simp
  simp [hz]

private theorem emptyReadout_fails : ¬ arena.Law emptyReadout := by
  intro h
  have hb := ((h (3 / 4) 0 (by norm_num) (by norm_num) (by norm_num)).2 0
    (by norm_num)).mpr (by norm_num)
  exact hb testTerms testTerms_near (Metric.mem_closedBall_self (le_refl 0))

private theorem observation_varies :
    achievement testTerms ≠ achievement (fun _ => 0) := by
  intro h
  have hpoint : ((1, 0) : Plane) ∈ achievement testTerms := by
    refine ⟨{(0, false)}, ?_⟩
    change HasSum (testTerms ∘ Subtype.val) ((1, 0) : Plane)
    apply hasSum_subtype_iff_indicator.mpr
    refine (hasSum_ite_eq (0, false) ((1, 0) : Plane)).congr_fun ?_
    intro i
    by_cases hi : i = (0, false)
    · subst i
      simp [testTerms]
    · simp [Set.indicator_of_notMem, hi]
  rw [h] at hpoint
  obtain ⟨_, hs⟩ := hpoint
  have hz : ((1, 0) : Plane) = 0 := hs.unique hasSum_zero
  exact one_ne_zero (congrArg Prod.fst hz)

noncomputable def family :
    DependentFamily.Registration arena (type_of% (@uniform_centered_square)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨uniform_centered_square, emptyReadout, emptyReadout_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨emptyReadout, ?_, rfl, emptyReadout_fails⟩
      intro j hj
      exact (hj (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := by
    rintro ⟨⟩
    exact ⟨(), testTerms, fun _ => 0, observation_varies⟩

noncomputable def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@uniform_centered_square) (DependentFamily.Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Topology.Measures.PlanarAchievementSquare.uniform_centered_square.__information_unit
  realizationName := `Reg.D5.S3.Topology.Measures.PlanarAchievementSquare.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (DependentFamily.realize signature observe (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Measures.PlanarAchievementSquare
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "body", "body",
        "fn", "arg", "body", "body", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Topology.Measures.PlanarAchievementSquare
