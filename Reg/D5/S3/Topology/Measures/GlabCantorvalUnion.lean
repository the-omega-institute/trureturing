import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Topology.Measures.GlabCantorvalUnion
import Mathlib.Data.Set.BoolIndicator
import Mathlib.Tactic

/-! The readout is the indexed achievement set of the first input to the union. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace Reg.D5.S3.Topology.Measures.GlabCantorvalUnion

open _root_.D5.S3.Topology.Measures.GlabCantorvalUnion
open _root_.D5.S3.ConceptDynamics.InformationEscape

private abbrev signature : DependentFamily.Signature where
  Params := Unit
  State _ := ℕ → ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Set ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private def observe (_ _ : Unit) (a : ℕ → ℝ) : Set ℝ := subsums a

private noncomputable def actual :=
  DependentFamily.realize signature observe (fun e => nomatch e)

private abbrev arena : DependentFamily.Arena where
  signature := signature
  Law R :=
    (∀ n, 0 < x n) ∧ (∀ n, 0 < y n) ∧ HasSum x (9 / 5) ∧ HasSum y (9 / 5) ∧
      IsCantorval (subsums x) ∧ IsCantorval (subsums y) ∧
      subsums x ≠ subsums y ∧ R.readout () () x ∪ subsums y = Icc 0 (9 / 5)

private def unrestricted :=
  DependentFamily.realize signature (fun _ _ _ => univ) (fun e => nomatch e)

private theorem unrestricted_fails : ¬ arena.Law unrestricted := by
  intro ha
  have he : univ ∪ subsums y = Icc 0 (9 / 5) := ha.2.2.2.2.2.2.2
  have hz : (-1 : ℝ) ∈ Icc 0 (9 / 5) := he ▸ Or.inl (mem_univ _)
  exact (by norm_num : ¬ (0 : ℝ) ≤ -1) hz.1

noncomputable def family : DependentFamily.Registration arena (type_of% (@result)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result, unrestricted, unrestricted_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨unrestricted, ?_, rfl, unrestricted_fails⟩
      intro j hj
      exact (hj (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    cases i
    refine ⟨(), x, fun _ => 0, ?_⟩
    change subsums x ≠ subsums (fun _ => 0)
    intro he
    have hmem : (9 / 5 : ℝ) ∈ subsums x := by
      refine ⟨univ, hasSum_subtype_iff_indicator.mpr ?_⟩
      rw [indicator_univ]
      exact result.2.2.1
    rw [he] at hmem
    obtain ⟨_, hs⟩ := hmem
    have hz := hs.unique hasSum_zero
    norm_num at hz

noncomputable def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@result) (DependentFamily.Realization signature) Unit Unit where
  unitName := `D5.S3.Topology.Measures.GlabCantorvalUnion.result.__information_unit
  realizationName := `Reg.D5.S3.Topology.Measures.GlabCantorvalUnion.family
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
    owner := `D5.S3.Topology.Measures.GlabCantorvalUnion
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "arg", "arg", "arg", "arg", "arg", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Topology.Measures.GlabCantorvalUnion
