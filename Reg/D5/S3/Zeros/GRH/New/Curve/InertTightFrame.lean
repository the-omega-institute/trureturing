import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Zeros.GRH.New.Curve.InertTightFrame
import D5.S3.Zeros.GRH.Lib.PadicHodge.PeriodRings.Ainf
import D5.S3.Zeros.GRH.Lib.CM.KroneckerLimit.LogTheta
import Reg.Support.SingleDependentReadout

/-! Source registration for the Frobenius exponent in the partner pairing. -/

namespace Reg.D5.S3.Zeros.GRH.New.Curve.InertTightFrame

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Cardinal ComplexConjugate Finset IsAlgClosed IsCyclotomicExtension IsLocalRing NumberField
open _root_.InertTightFrame

set_option autoImplicit false

noncomputable section

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℕ (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ p e => p ^ e) (fun j => nomatch j)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun j => nomatch j)

open Classical in
abbrev arena : Arena where
  signature := signature
  Law r := ∀ {d N p : ℕ} [PrimeSevenModEight d] [NeZero N] [Fact p.Prime] [PadicPlace p]
    {J : Type} [Fintype J] {w : J → (CyclotomicField N (QuadField d))} {m : J → ℕ} {M : ℕ},
    N.Coprime d → p.Coprime N → p ≠ 2 → chiK d p = -1 →
    (∀ i, latticeInverse (d := d) (N := N) *
      algebraMap (CyclotomicField N (QuadField d)) (𝔸f ((CyclotomicField N (QuadField d)))) (w i) ∈ Ô ((CyclotomicField N (QuadField d)))) →
    (∀ u v : (CyclotomicField N (QuadField d)) →ₐ[(QuadField d)] ℂ, ∑ i, (m i : ℂ) * (u (w i) * conj (v (w i))) =
      if u = v then (M : ℂ) else 0) → ∀ β : (valRingCp p),
    ∃ z : ((CyclotomicField N (QuadField d)) →ₐ[(QuadField d)] ℂ) → J → (valRingCp p),
      (∀ v i, (z v i : ℂ_[p]) = (β : ℂ_[p]) * ιₚ (conj (v (w i)))) ∧
      ∀ e : ℕ, Odd e → ∃ σ : (CyclotomicField N (QuadField d)) ≃ₐ[(QuadField d)] (CyclotomicField N (QuadField d)),
        σ (zeta N (QuadField d) (CyclotomicField N (QuadField d))) = (zeta N (QuadField d) (CyclotomicField N (QuadField d))) ^ (-(p : ℤ) ^ e) ∧
        ∀ (R : Type) [CommRing R] [CharP R p] (g : (valRingCp p) →+* R) (u v : (CyclotomicField N (QuadField d)) →ₐ[(QuadField d)] ℂ),
          ∑ i, (m i : R) * (g (z u i) ^ r.readout () p e * g (z v i)) =
          if u.comp σ.toAlgHom = v then g β ^ (p ^ e + 1) * (M : R) else 0

set_option maxHeartbeats 1800000 in
private theorem rejected_law : ¬ arena.Law rejected := by
  classical
  intro h
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let : PrimeSevenModEight 7 := ⟨by decide⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let iso : ℂ ≃+* PadicAlgCl 5 := (IsAlgClosed.ringEquiv_of_equiv_of_charZero
    (mk_complex ▸ cantor _) (Quotient.exact (@mk_complex_eq_mk_padicAlgCl 5 _))).some
  let : PadicPlace 5 := ⟨(algebraMap (PadicAlgCl 5) ℂ_[5]).comp iso.toRingHom⟩
  let E₁ := CyclotomicField 1 (QuadField 7)
  let v : E₁ →ₐ[QuadField 7] ℂ := IsAlgClosed.lift
  have hζ : zeta 1 (QuadField 7) E₁ = 1 := by
    simpa using (zeta_spec 1 (QuadField 7) E₁).pow_eq_one
  have hu (a b : E₁ →ₐ[QuadField 7] ℂ) : a = b := by
    apply ((zeta_spec 1 (QuadField 7) E₁).powerBasis (QuadField 7)).algHom_ext
    simp [hζ]
  have hw (i : Unit) : latticeInverse (d := 7) (N := 1) *
      algebraMap E₁ (𝔸f E₁) (1 : E₁) ∈ Ô E₁ := by
    simp only [map_one, mul_one, latticeInverse]
    exact add_mem (mul_mem (coe_mem_Ô _) (idem_mem_Ô _))
      (sub_mem (one_mem _) (idem_mem_Ô _))
  have hgram (a b : E₁ →ₐ[QuadField 7] ℂ) :
      ∑ i : Unit, ((1 : ℕ) : ℂ) * (a (1 : E₁) * conj (b 1)) =
        if a = b then ((1 : ℕ) : ℂ) else 0 := by
    simp [hu a b]
  have hinert : chiK 7 (↑(5 : ℕ)) = -1 := by
    rw [chiK_eq_legendreSym]
    decide
  obtain ⟨z, hz, he⟩ := h (d := 7) (N := 1) (p := 5) (m := fun _ => 1) (M := 1)
    (by decide) (by decide) (by decide) hinert hw hgram 2
  obtain ⟨σ, _, hσ⟩ := he 1 (by decide)
  have hz' : z v () = 2 := Subtype.ext (by simpa using hz v ())
  let k := ResidueField (valRingCp 5)
  have hbad := hσ k (residue _) v v
  have hbad' : (2 : k) = 2 ^ (5 ^ 1 + 1 : ℕ) := by
    simpa [hu (v.comp σ.toAlgHom) v, hz', rejected, signature, realize, map_ofNat] using hbad
  have h62 : (62 : k) = 0 := by linear_combination -hbad'
  have hdiv : 5 ∣ 62 := (CharP.cast_eq_zero_iff k 5 62).1 h62
  exact (by decide : ¬ 5 ∣ 62) hdiv

private theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  exact ⟨5, 1, 2, by decide⟩

def source_registration :
    Registration arena (type_of% @_root_.InertTightFrame.exists_rows_frobenius) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.InertTightFrame.exists_rows_frobenius, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@_root_.InertTightFrame.exists_rows_frobenius)
      (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Zeros.GRH.New.Curve.InertTightFrame.unit
  realizationName := `Reg.D5.S3.Zeros.GRH.New.Curve.InertTightFrame.source_registration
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
    owner := `D5.S3.Zeros.GRH.New.Curve.InertTightFrame
    definition := none
    coordinates := #[2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "arg", "body", "arg", "body", "body",
        "arg", "body", "arg", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg",
        "body", "arg", "fn", "arg", "arg"]
      stateBinder := 20
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


end
end Reg.D5.S3.Zeros.GRH.New.Curve.InertTightFrame
