import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Zeros.GRH.New.Curve.FormalParameterInertNormalForm
import D5.S3.Zeros.GRH.Lib.PadicHodge.PeriodRings.Ainf
import Reg.Support.SingleDependentReadout

/-! Observation of the Frobenius exponent in the inert formal-parameter equation. -/

namespace Reg.D5.S3.Zeros.GRH.New.Curve.FormalParameterInertNormalForm

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open PowerSeries Cardinal

set_option autoImplicit false
noncomputable section

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℕ (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ p e => p ^ e) (fun j => nomatch j)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun j => nomatch j)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {d} [PrimeSevenModEight d] (C : CMLattice d) {p : ℕ} [Fact p.Prime] [PadicPlace p],
    5 ≤ p → chiK d p = -1 →
    ∃ e ϖ, ∃ (π : valRingCp p) (S E : (valRingCp p)⟦X⟧),
    (e ≠ 0 ∧ ‖ϖ‖ = p ^ (-nonsplitWeight d p) ∧ (↑p)⁻¹ ≤ ‖π.1‖ ∧ ‖π.1‖ < 1 ∧
      (seriesToCp S).constantCoeff = 0 ∧
      S - S ^ (r.readout () p e) = X + π • E ∧
      ∃ T ∈ C.phiSeriesRing, rescale ϖ T = ϖ • seriesToCp S) ∧
    (∃ u₀ u₁ u₂ : valRingCp p, ∃ (R : (valRingCp p)⟦X⟧) (ψ : ℂ_[p]⟦X⟧), ‖π.1‖ = p ^ ((chiK d p - 1) / 2 : ℝ) ∧
      (e = 2 ∧ u₀ = 0 ∧ ‖u₁.1‖ = 1) ∧
      ψ = seriesToCp (u₀ • X ^ 2 + u₁ • S ^ (p + 1) + u₂ • S ^ (p + p ^ e) + π • R) ∧
      ψ.constantCoeff = 0 ∧ ∀ n, Nat.Coprime p n → ∃ N κ : ℂ_[p],
      (‖N‖ = 1 ∧ ‖κ‖ = p ^ ((1 - chiK d p) / 2 - 1 / (p - 1) : ℝ)) ∧
      ∀ y : ℂ, n * y ∈ C.Λ → ∃ V, rescale ϖ (taylorVia ιₚ (C.twistedTranslate 1 y C.θ)) =
      rescale N (expSubst (κ • ψ) * seriesToCp V))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let : PrimeSevenModEight 7 := ⟨by decide⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let iso : ℂ ≃+* PadicAlgCl 5 := (IsAlgClosed.ringEquiv_of_equiv_of_charZero
    (mk_complex ▸ cantor _) (Quotient.exact (@mk_complex_eq_mk_padicAlgCl 5 _))).some
  let : PadicPlace 5 := ⟨(algebraMap (PadicAlgCl 5) ℂ_[5]).comp iso.toRingHom⟩
  obtain ⟨C, _, _⟩ := QuadField.exists_latticeModule_eq_scaledIdeal (d := 7) 1
  have hinert : chiK 7 5 = -1 := by
    change chiK 7 (↑(5 : ℕ)) = -1
    rw [chiK_eq_legendreSym]
    decide
  obtain ⟨_, _, π, S, E, hS, _⟩ := h C (p := 5) (by decide) hinert
  obtain ⟨_, _, _, hπ, hzero, hEq, _⟩ := hS
  have hzero' : S.constantCoeff = 0 := by
    simpa [constantCoeff_eq] using hzero
  change S - S ^ 0 = X + π • E at hEq
  have hc := congrArg (fun T : (valRingCp 5)⟦X⟧ => T.constantCoeff) hEq
  simp [hzero'] at hc
  have hc' := congrArg (fun z : valRingCp 5 => ‖(z : ℂ_[5])‖) hc
  simp only [Subring.coe_neg, Subring.coe_one, norm_neg, norm_one, Subring.coe_mul, norm_mul] at hc'
  have hbound : ‖(π : ℂ_[5])‖ * ‖(E.constantCoeff : ℂ_[5])‖ < 1 := calc
    _ ≤ ‖(π : ℂ_[5])‖ * 1 := mul_le_mul_of_nonneg_left E.constantCoeff.2 (norm_nonneg _)
    _ = ‖(π : ℂ_[5])‖ := mul_one _
    _ < 1 := hπ
  exact hbound.ne hc'.symm

private theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  exact ⟨5, 1, 2, by decide⟩

def source_registration : Registration arena (type_of% @CMLattice.exists_formal_parameter_inert) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@CMLattice.exists_formal_parameter_inert, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@CMLattice.exists_formal_parameter_inert) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Zeros.GRH.New.Curve.FormalParameterInertNormalForm.unit
  realizationName := `Reg.D5.S3.Zeros.GRH.New.Curve.FormalParameterInertNormalForm.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p e => p ^ e) (fun j => nomatch j))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Zeros.GRH.New.Curve.FormalParameterInertNormalForm
    definition := none
    coordinates := #[3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "body", "arg", "body", "arg", "body", "arg", "body",
        "fn", "arg", "arg", "arg", "arg", "arg", "fn", "arg", "fn", "arg", "arg", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Zeros.GRH.New.Curve.FormalParameterInertNormalForm
