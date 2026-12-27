import D5.S3.LatticeGauge.KleinGrid.TwistedModes
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observation of the dimension of the twisted functions on the Klein-bottle grid. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.LatticeGauge.KleinGrid.TwistedModes

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.D5.S3.LatticeGauge.KleinGrid.HoppingOperator
open _root_.D5.S3.LatticeGauge.KleinGrid.GaugeForm
open _root_.D5.S3.LatticeGauge.KleinGrid.TwistedModes

/-- With the factor `κ = 0` the second periodicity condition leaves only the function `0`. -/
private theorem kleinSpace_zero (n m : ℕ) (h : ℂ) : kleinSpace n m h 0 = ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  refine (Submodule.mem_bot ℂ).mpr (funext fun u => funext fun v => ?_)
  have h1 := hf.2 (-u) (v - m)
  rwa [neg_neg, sub_add_cancel, zero_mul] at h1

namespace KleinModeBasis

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ _ : ℕ, Σ _ : ℕ, ℂ) (fun _ => ℂ) (fun _ => ℕ)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ ⟨n, m, h⟩ κ =>
    Module.finrank ℂ (kleinSpace n m h κ)) (fun e => nomatch e)

/-- The dimension of the space of twisted functions is replaced by zero. -/
private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (n m : ℕ) [NeZero n] [NeZero m] {h κ : ℂ} (_ : h = 1 ∨ h = -1) {α : ℝ}
    (_ : κ = Complex.exp (α * Complex.I)),
    (∃ b : Module.Basis (Σ k : Fin (2 * m), theta n h k) ℂ (kleinSpace n m h κ),
      (∀ p, (b p : ℤ → ℤ → ℂ) = kleinMode m α p.1 p.2) ∧
      ∀ (hnm : Even (n * m)) (p), ((refWeight n m hnm).op h κ ^ 2) (b p) =
        ((4 * Real.cos p.2 ^ 2 + 4 * Real.cos (phi m α p.1) ^ 2 : ℝ) : ℂ) • b p) ∧
    R.readout () ⟨n, m, h⟩ κ = n * m

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro law
  have h := (law 1 1 (h := 1) (κ := 1) (Or.inl rfl) (α := 0) (by simp)).2
  norm_num [rejected, realize] at h

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨1, 1, 1⟩, (1 : ℂ), (0 : ℂ), ?_⟩
  change Module.finrank ℂ (kleinSpace 1 1 1 1) ≠ Module.finrank ℂ (kleinSpace 1 1 1 0)
  rw [(klein_mode_basis 1 1 (h := 1) (κ := 1) (Or.inl rfl) (α := 0) (by simp)).2,
    kleinSpace_zero, finrank_bot]
  norm_num

noncomputable def source : Registration arena (type_of% @klein_mode_basis) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@klein_mode_basis, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@klein_mode_basis)
    (Realization signature) Unit Unit where
  unitName := .str ``klein_mode_basis "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature (fun _ ⟨n, m, h⟩ κ =>
      Module.finrank ℂ (kleinSpace n m h κ)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LatticeGauge.KleinGrid.TwistedModes
    definition := none
    coordinates := #[0, 1, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "arg",
        "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end KleinModeBasis

end Reg.D5.S3.LatticeGauge.KleinGrid.TwistedModes
