import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Zeros.GRH.New.Curve.InertThetaNormalForm
import D5.S3.Zeros.GRH.Lib.PadicHodge.PeriodRings.Ainf
import D5.S3.Zeros.GRH.Lib.CM.KroneckerLimit.LogTheta
import Reg.Support.SingleDependentReadout

/-! The local norm of the scalar used in the truncated theta quotient. -/

namespace Reg.D5.S3.Zeros.GRH.New.Curve.InertThetaNormalForm

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Cardinal ComplexConjugate Finset IsAlgClosed IsCyclotomicExtension IsLocalRing MvPowerSeries NumberField

set_option autoImplicit false

noncomputable section

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ p => (p : ℝ)⁻¹) (fun j => nomatch j)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun j => nomatch j)

open Classical in
abbrev arena : Arena where
  signature := signature
  Law r := ∀ {d N p : ℕ} [PrimeSevenModEight d] [NeZero N] [Fact p.Prime] [PadicPlace p]
    (curve : CMLattice d), 5 ≤ p → chiK d p = -1 → N.Coprime d → p.Coprime N →
    ∃ (ϖ : ℂ_[p]) (π : (valRingCp p)) (partner : ℕ → (CyclotomicField N (QuadField d) →ₐ[QuadField d] ℂ) → (CyclotomicField N (QuadField d) →ₐ[QuadField d] ℂ)),
      ‖ϖ‖ = p ^ (-nonsplitWeight d p) ∧ ‖π.1‖ = r.readout () () p ∧
      (∀ j, Odd j → ∃ σ : (CyclotomicField N (QuadField d)) ≃ₐ[(QuadField d)] (CyclotomicField N (QuadField d)), σ (zeta N (QuadField d) (CyclotomicField N (QuadField d))) = (zeta N (QuadField d) (CyclotomicField N (QuadField d))) ^ (-(p : ℤ) ^ j) ∧
        ∀ u, partner j u = u.comp σ.toAlgHom) ∧
      ∀ {J I : Type} [Fintype J] [Fintype I] (w : J → (CyclotomicField N (QuadField d))) (m : J → ℕ) (M n : ℕ)
        (b : ℂ) (y : J × I → ℂ),
        p.Coprime M → p.Coprime n → ‖ιₚ b‖ ≤ 1 →
        (∀ i, n * y i ∈ curve.Λ) →
        (∀ i, InertTightFrame.latticeInverse (d := d) (N := N) *
          algebraMap (CyclotomicField N (QuadField d)) (𝔸f (CyclotomicField N (QuadField d))) (w i) ∈ Ô (CyclotomicField N (QuadField d))) →
        (∀ u v : (CyclotomicField N (QuadField d) →ₐ[QuadField d] ℂ), ∑ i, (m i : ℂ) * (u (w i) * conj (v (w i))) =
          if u = v then (M : ℂ) else 0) →
        let Θ : MvPowerSeries ((CyclotomicField N (QuadField d) →ₐ[QuadField d] ℂ) × I) ℂ_[p] := ∏ i : J × I,
          ((taylorVia ιₚ (curve.twistedTranslate 1 (y i) curve.θ)).subst
            (linearSeries fun (u, k) ↦ if k = i.2 then ιₚ (b * conj (u (w i.1))) else 0)) ^ m i.1
        (∀ B, IsIntegralOnNullCone partner {j ≤ p.log B | Odd j} ϖ π B Θ) ∧
        (‖ιₚ b‖ = 1 → ∃ (κ : ℂ_[p]) (Ψ U : MvPowerSeries ((CyclotomicField N (QuadField d) →ₐ[QuadField d] ℂ) × I) (valRingCp p)),
          ‖κ‖ = p ^ (1 - 1 / (p - 1) : ℝ) ∧ constantCoeff Ψ = 0 ∧
          Θ.rescale (fun _ ↦ ϖ) = expSubst (κ • seriesToCp Ψ) * seriesToCp U ∧
          ∀ x a, (pderiv x (Ψ.map (residue _))).coeff a ≠ 0 ↔
            ∃ (j : ℕ) (v : (CyclotomicField N (QuadField d) →ₐ[QuadField d] ℂ) × I), Odd j ∧ (partner j v.1, v.2) = x ∧ a = .single v (p ^ j))

set_option maxHeartbeats 1800000 in
private theorem rejected_law : ¬ arena.Law rejected := by
  classical
  intro law
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let : PrimeSevenModEight 7 := ⟨by decide⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let iso : ℂ ≃+* PadicAlgCl 5 := (IsAlgClosed.ringEquiv_of_equiv_of_charZero
    (mk_complex ▸ cantor _) (Quotient.exact (@mk_complex_eq_mk_padicAlgCl 5 _))).some
  let : PadicPlace 5 := ⟨(algebraMap (PadicAlgCl 5) ℂ_[5]).comp iso.toRingHom⟩
  let curve := (@QuadField.exists_latticeModule_eq_scaledIdeal 7 _ 1).choose
  have hinert : chiK 7 (↑(5 : ℕ)) = -1 := by
    rw [chiK_eq_legendreSym]
    decide
  obtain ⟨_, π, _, _, hπ, _⟩ := law (N := 1) (p := 5) curve
    (by decide) hinert (by decide) (by decide)
  have hnegative : ‖π.1‖ = (-1 : ℝ) := hπ
  linarith only [norm_nonneg π.1, hnegative]

private theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  exact ⟨(), 1, 2, by norm_num [actual, signature, realize]⟩

def source_registration :
    Registration arena (type_of% @_root_.InertThetaNormalForm.translated_products) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.InertThetaNormalForm.translated_products, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence


def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@_root_.InertThetaNormalForm.translated_products)
      (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Zeros.GRH.New.Curve.InertThetaNormalForm.unit
  realizationName := `Reg.D5.S3.Zeros.GRH.New.Curve.InertThetaNormalForm.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ p => (p : ℝ)⁻¹) (fun j => nomatch j))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Zeros.GRH.New.Curve.InertThetaNormalForm
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "body", "arg", "body", "arg", "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end
end Reg.D5.S3.Zeros.GRH.New.Curve.InertThetaNormalForm
