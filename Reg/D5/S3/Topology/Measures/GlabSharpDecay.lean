import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Topology.Measures.GlabSharpDecay
import Mathlib.Tactic

/-! The self-sum volume is the observation on the full sequence space. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter MeasureTheory
open scoped BigOperators Topology

namespace Reg.D5.S3.Topology.Measures.GlabSharpDecay

open _root_.D5.S3.Topology.Measures.GlabSharpDecay
open _root_.D5.S3.ConceptDynamics.InformationEscape

private abbrev signature : DependentFamily.Signature where
  Params := Unit
  State _ := ℕ → ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ENNReal
  Anchor := Empty
  finiteAnchor := inferInstance

private noncomputable def observe (_ _ : Unit) (a : ℕ → ℝ) : ENNReal :=
  volume {x : ℝ | ∃ f : Fin 2 → ℝ,
    (∀ i, ∃ A : Set ℕ, HasSum (fun j : A => a j.val) (f i)) ∧ ∑ i, f i = x}

private noncomputable def actual :=
  DependentFamily.realize signature observe (fun e => nomatch e)

private abbrev arena : DependentFamily.Arena where
  signature := signature
  Law r := ∀ (c : ℝ), 0 < c →
    (3 ≤ c ↔ ∀ a : ℕ → ℝ, (∀ n, 0 < a n) → HasSum a 1 →
      (∀ n, (∑' j : ℕ, a (n + 1 + j)) < a n) →
      Tendsto (fun n : ℕ => c ^ n * (∑' j : ℕ, a (n + 1 + j))) atTop (𝓝 0) →
      r.readout () () a = 0)

private def erased :=
  DependentFamily.realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have hbase := (h 1 (by norm_num)).mpr (fun _ _ _ _ _ => rfl)
  norm_num at hbase

private theorem observe_zero : observe () () (fun _ => 0) = 0 := by
  apply le_antisymm _ bot_le
  refine (measure_mono (t := {(0 : ℝ)}) ?_).trans_eq Real.volume_singleton
  rintro x ⟨f, hf, rfl⟩
  have hzero (i) : f i = 0 := by
    obtain ⟨A, hA⟩ := hf i
    exact hA.unique hasSum_zero
  simp [hzero]

noncomputable def family : DependentFamily.Registration arena (type_of% (@nullity_threshold)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨nullity_threshold, erased, erased_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨erased, ?_, rfl, erased_fails⟩
      intro j hj
      exact (hj (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    cases i
    have hex := (not_congr (nullity_threshold 1 (by norm_num))).mp (by norm_num)
    push_neg at hex
    obtain ⟨a, _, _, _, _, hne⟩ := hex
    refine ⟨(), a, fun _ => 0, ?_⟩
    change observe () () a ≠ observe () () (fun _ => 0)
    rw [observe_zero]
    exact hne

noncomputable def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@nullity_threshold) (DependentFamily.Realization signature) Unit Unit where
  unitName := `D5.S3.Topology.Measures.GlabSharpDecay.nullity_threshold.__information_unit
  realizationName := `Reg.D5.S3.Topology.Measures.GlabSharpDecay.family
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
    owner := `D5.S3.Topology.Measures.GlabSharpDecay
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Topology.Measures.GlabSharpDecay
