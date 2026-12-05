import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Fourier.GoldenInclusion.TransverseWindow
import Mathlib.Analysis.Normed.Group.AddCircle
import Reg.Support.SingleDependentReadout

/-! The readout measures the attained transverse direction in the original seminorm. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Omega.Fourier.GoldenInclusion
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

namespace Reg.D5.S3.Fourier.GoldenInclusion.TransverseWindow

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature
    (Seminorm ℝ (ℝ × ℝ)) (fun _ => ℝ × ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ D z => D z) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (α : ℝ) {Ψ : ℝ × ℝ → ℝ} (D : Seminorm ℝ (ℝ × ℝ))
    (_ : Continuous Ψ) (_ : ∀ z, 0 ≤ Ψ z)
    (_ : ∀ (z : ℝ × ℝ) (n m : ℤ), Ψ (z + ((n : ℝ), (m : ℝ))) = Ψ z)
    (_ : ∀ z, Ψ z = 0 → ∃ n m : ℤ, z = (↑n, ↑m))
    {c C M r : ℝ} (_ : 0 < c) (_ : 0 ≤ M) (_ : 0 < r)
    (_ : ∀ z, c * ‖z‖ ≤ D z) (_ : ∀ z, D z ≤ C * ‖z‖)
    (_ : ∀ z, ‖z‖ ≤ r → |Ψ z - D z| ≤ M * ‖z‖ ^ 2),
    ∃ s₀ κ A B ε₀ : ℝ, κ = R.readout () D (s₀, α * s₀ + 1) ∧ 0 < κ ∧
      (∀ s : ℝ, κ ≤ D (s, α * s + 1)) ∧ 0 < A ∧ 0 < B ∧ 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        (∀ n : ℤ,
          let δ := α * (n : ℝ) - ↑(round (α * (n : ℝ)))
          let τ := (n : ℝ) + s₀ * δ
          |δ| ≤ ε / κ - B * ε ^ 2 →
            Ψ (τ, α * τ) ≤ ε ∧ |τ - (n : ℝ)| ≤ A * ε ∧ round τ = n) ∧
        (∀ τ : ℝ, Ψ (τ, α * τ) ≤ ε →
          let n := round τ
          |τ - (n : ℝ)| ≤ A * ε ∧
            |α * (n : ℝ) - ↑(round (α * (n : ℝ)))| ≤ ε / κ + B * ε ^ 2)

private def latticeDefect (z : ℝ × ℝ) : ℝ :=
  ‖((z.1 : AddCircle (1 : ℝ)), (z.2 : AddCircle (1 : ℝ)))‖

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  have hcont : Continuous latticeDefect :=
    (((AddCircle.continuous_mk' 1).comp continuous_fst).prodMk
      ((AddCircle.continuous_mk' 1).comp continuous_snd)).norm
  have hperiod (z : ℝ × ℝ) (n m : ℤ) :
      latticeDefect (z + ((n : ℝ), (m : ℝ))) = latticeDefect z := by
    simp [latticeDefect]
  have hzero (z : ℝ × ℝ) (hz : latticeDefect z = 0) :
      ∃ n m : ℤ, z = (↑n, ↑m) := by
    have hz := norm_eq_zero.mp hz
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff 1).1 (congrArg Prod.fst hz)
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff 1).1 (congrArg Prod.snd hz)
    exact ⟨n, m, Prod.ext (by simpa [zsmul_eq_mul] using hn.symm)
      (by simpa [zsmul_eq_mul] using hm.symm)⟩
  have hlocal (z : ℝ × ℝ) (hz : ‖z‖ ≤ 1 / 2) :
      latticeDefect z = ‖z‖ := by
    rw [Prod.norm_def] at hz
    obtain ⟨hx, hy⟩ := max_le_iff.mp hz
    rw [latticeDefect, Prod.norm_mk, Prod.norm_def,
      (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2
        (by simpa [Real.norm_eq_abs] using hx),
      (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2
        (by simpa [Real.norm_eq_abs] using hy)]
    simp only [Real.norm_eq_abs]
  obtain ⟨_, κ, _, _, _, heq, hpos, _⟩ :=
    h 0 (Ψ := latticeDefect) (normSeminorm ℝ (ℝ × ℝ)) hcont
      (fun _ => norm_nonneg _) hperiod hzero
      (c := 1) (C := 1) (M := 0) (r := 1 / 2)
      zero_lt_one le_rfl (by norm_num)
      (fun z => by simp) (fun z => by simp)
      (fun z hz => by simp [hlocal z hz])
  change κ = 0 at heq
  exact hpos.ne' heq

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨normSeminorm ℝ (ℝ × ℝ), 0, (1, 0), ?_⟩
  change ‖(0 : ℝ × ℝ)‖ ≠ ‖((1, 0) : ℝ × ℝ)‖
  simp

def family : Registration arena (type_of% @transverse_window_sandwich) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@transverse_window_sandwich, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@transverse_window_sandwich) (Realization signature) Unit Unit where
  unitName := `Omega.Fourier.GoldenInclusion.transverse_window_sandwich.__information_unit
  realizationName := `Reg.D5.S3.Fourier.GoldenInclusion.TransverseWindow.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ D z => D z) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Fourier.GoldenInclusion.TransverseWindow
    definition := none
    coordinates := #[2]
    readouts := #[{
      path := #[
        "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "body", "arg", "body", "arg", "body", "arg", "body",
        "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Fourier.GoldenInclusion.TransverseWindow
