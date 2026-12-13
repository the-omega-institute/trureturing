import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.Fourier.CauchyCornerFinitePart
import Reg.Support.SingleDependentReadout

/-! Source-bound registration of the symmetric Cauchy corner finite part. -/

set_option autoImplicit false

noncomputable section

open _root_.D5.S3.Analytic.Fourier.CauchyCornerFinitePart
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Filter Set
open scoped Topology

namespace Reg.D5.S3.Analytic.Fourier.CauchyCornerFinitePart

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ r => finitePart r) (fun e => nomatch e)

private def shifted : Realization signature :=
  realize signature (fun _ _ r => finitePart r + 3) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law V := finitePart 0 = 0 ∧
    (∀ r R : ℝ, 0 ≤ r → r ≤ R →
      (∫ x in r..R, incrementDensity x) ≤ finitePart R - finitePart r ∧
        (r < R → finitePart r < finitePart R)) ∧
    ∃ d ∈ Icc (0 : ℝ) (Real.sqrt 2), Tendsto (V.readout () ()) atTop (𝓝 d)

private theorem shifted_fails : ¬ arena.Law shifted := by
  rintro ⟨_, _, d, hd, ht⟩
  obtain ⟨e, he, hlim⟩ := cauchy_corner_finite_part.2.2
  change Tendsto (fun r => finitePart r + 3) atTop (𝓝 d) at ht
  have heq := tendsto_nhds_unique ht (hlim.add_const 3)
  have hs : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
  linarith only [heq, hd.2, he.1, hs]

def evidence : Registration arena (type_of% cauchy_corner_finite_part) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨cauchy_corner_finite_part, shifted, shifted_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual shifted shifted_fails
  dependence := by
    change ObservationalDependence signature actual
    intro _
    refine ⟨(), (0 : ℝ), (1 : ℝ), ?_⟩
    change finitePart 0 ≠ finitePart 1
    exact ((cauchy_corner_finite_part.2.1 0 1 le_rfl zero_le_one).2 zero_lt_one).ne

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    cauchy_corner_finite_part (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.Fourier.CauchyCornerFinitePart.cauchy_corner_finite_part.audit
  realizationName := `Reg.D5.S3.Analytic.Fourier.CauchyCornerFinitePart.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ r => finitePart r) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Fourier.CauchyCornerFinitePart
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "arg", "arg", "body", "arg", "fn", "fn", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

local notation "B₀" => (Real.sqrt 2 * (1 - Real.exp (-2) / 2))

def improvedArena : Arena where
  signature := signature
  Law V := ∃ d ∈ Icc (0 : ℝ) B₀, Tendsto (V.readout () ()) atTop (𝓝 d)

private theorem improved_shifted_fails : ¬ improvedArena.Law shifted := by
  rintro ⟨d, hd, ht⟩
  obtain ⟨e, he, hlim⟩ := cauchy_corner_finite_part_improved
  change Tendsto (fun r => finitePart r + 3) atTop (𝓝 d) at ht
  have heq := tendsto_nhds_unique ht (hlim.add_const 3)
  have hroot : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
  have hB : B₀ ≤ Real.sqrt 2 := mul_le_of_le_one_right (Real.sqrt_nonneg _)
    (by linarith [Real.exp_pos (-2)])
  exact (not_le_of_gt (by linarith only [heq, he.1] : 2 < d)) ((hd.2.trans hB).trans hroot)

def improvedEvidence : Registration improvedArena (type_of% cauchy_corner_finite_part_improved)
    where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨cauchy_corner_finite_part_improved, shifted, improved_shifted_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    improvedArena.Law actual shifted improved_shifted_fails
  dependence := evidence.dependence

def improvedAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    cauchy_corner_finite_part_improved (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.Fourier.CauchyCornerFinitePart.cauchy_corner_finite_part_improved.audit
  realizationName := `Reg.D5.S3.Analytic.Fourier.CauchyCornerFinitePart.improvedEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨improvedArena⟩
  objectArena := .source ⟨improvedArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source improvedArena ⟨improvedEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ r => finitePart r) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Fourier.CauchyCornerFinitePart
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "body", "arg", "fn", "fn", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.Fourier.CauchyCornerFinitePart
