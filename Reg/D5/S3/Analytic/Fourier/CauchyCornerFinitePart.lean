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

end Reg.D5.S3.Analytic.Fourier.CauchyCornerFinitePart
