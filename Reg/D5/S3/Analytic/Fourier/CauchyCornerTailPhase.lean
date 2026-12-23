import D5.S3.Analytic.Fourier.CauchyCornerTailPhase
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source-bound registration of the physical half-line Cauchy phase range. -/

set_option autoImplicit false

noncomputable section

open scoped BigOperators

namespace Reg.D5.S3.Analytic.Fourier.CauchyCornerTailPhase

open _root_.D5.S3.Analytic.Fourier.CauchyCornerTailPhase (cauchy_corner_tail_phase_range)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature
    (Σ _ : ℕ, ℝ) (fun q => (Fin q.1 → ℝ) × (Fin q.1 → ℝ)) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ q p =>
    ∑ i, (Real.arctan (q.2 / (p.2 i + p.1 i)) -
      Real.arctan (q.2 / (p.2 i + p.1 (finRotate q.1 i)))))
    (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law family := ∀ (m N : ℝ) (k : ℕ) (b : ℝ), 0 < m → 0 < N → 0 < b → 2 ≤ k → ∀ z : ℝ,
    (∃ p : (Fin k → ℝ) × (Fin k → ℝ),
      (∀ i, 0 < p.1 i ∧ p.1 i < m) ∧ (∀ i, N < p.2 i) ∧
        family.readout () ⟨k, b⟩ p = z) ↔
      -((k / 2 : ℕ) : ℝ) * (Real.arctan (b / N) - Real.arctan (b / (N + m))) < z ∧
      z < ((k / 2 : ℕ) : ℝ) * (Real.arctan (b / N) - Real.arctan (b / (N + m)))

private theorem source_equivalence :
    (type_of% cauchy_corner_tail_phase_range) ↔ arena.Law actual := Iff.rfl

private def radius : ℝ :=
  Real.arctan (1 / 1) - Real.arctan (1 / (1 + 1))

private theorem radius_pos : 0 < radius :=
  sub_pos.mpr (Real.arctan_strictMono (by norm_num))

private theorem interior (z : ℝ) (hlo : -radius < z) (hhi : z < radius) :
    -((2 / 2 : ℕ) : ℝ) * (Real.arctan (1 / 1) - Real.arctan (1 / (1 + 1))) < z ∧
      z < ((2 / 2 : ℕ) : ℝ) * (Real.arctan (1 / 1) - Real.arctan (1 / (1 + 1))) := by
  simpa [radius] using And.intro hlo hhi

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro law
  obtain ⟨p, _, _, hp⟩ := (law 1 1 2 1 zero_lt_one zero_lt_one zero_lt_one le_rfl
    (radius / 2)).mpr (interior _ (by linarith [radius_pos]) (by linarith [radius_pos]))
  change 0 = radius / 2 at hp
  linarith [radius_pos]

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  have law := source_equivalence.mp cauchy_corner_tail_phase_range 1 1 2 1
    zero_lt_one zero_lt_one zero_lt_one le_rfl
  obtain ⟨p₀, _, _, h₀⟩ := (law 0).mpr (interior _ (by linarith [radius_pos]) radius_pos)
  obtain ⟨p₁, _, _, h₁⟩ := (law (radius / 2)).mpr
    (interior _ (by linarith [radius_pos]) (by linarith [radius_pos]))
  refine ⟨⟨2, 1⟩, p₀, p₁, ?_⟩
  rw [h₀, h₁]
  linarith [radius_pos]

def family : Registration arena (type_of% cauchy_corner_tail_phase_range) where
  actual := actual
  bridge := source_equivalence
  variation :=
    ⟨source_equivalence.mp cauchy_corner_tail_phase_range, rejected, rejected_fails⟩
  sensitivity :=
    _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_fails
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    cauchy_corner_tail_phase_range (Realization signature) Unit Unit where
  unitName := .str
    `D5.S3.Analytic.Fourier.CauchyCornerTailPhase.cauchy_corner_tail_phase_range
    "__information_unit"
  realizationName := `Reg.D5.S3.Analytic.Fourier.CauchyCornerTailPhase.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Fourier.CauchyCornerTailPhase
    definition := none
    coordinates := #[2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "arg", "body", "arg", "arg", "fn", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.Fourier.CauchyCornerTailPhase
