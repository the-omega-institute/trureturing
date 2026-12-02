import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Zeros.GRH.New.Data.InertCyclotomicFrobenius
import Reg.Support.SingleDependentReadout

/-! Observation of the exponent in the inert Frobenius ring-map identity. -/

namespace Reg.D5.S3.Zeros.GRH.New.Data.InertCyclotomicFrobenius

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open NumberField IsCyclotomicExtension
open _root_.InertCyclotomicFrobenius

set_option autoImplicit false
universe u

noncomputable section

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℕ (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ p e => p ^ e) (fun j => nomatch j)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun j => nomatch j)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {d N : ℕ} [PrimeSevenModEight d] [NeZero N], N.Coprime d →
      ∀ {p e : ℕ} [Fact p.Prime], p.Coprime N → p ≠ 2 → chiK d p = -1 → Odd e →
      ∃ σ : CyclotomicField N (QuadField d) ≃ₐ[QuadField d] CyclotomicField N (QuadField d),
        σ (zeta N (QuadField d) (CyclotomicField N (QuadField d))) =
          (zeta N (QuadField d) (CyclotomicField N (QuadField d))) ^ (-(p : ℤ) ^ e) ∧
        ∀ (R : Type u) [CommRing R] [CharP R p]
          (f : 𝓞 (CyclotomicField N (QuadField d)) →+* R) (a : 𝓞 (CyclotomicField N (QuadField d))),
          f (RingOfIntegers.mapRingHom σ.toRingHom (conjugation a)) = f a ^ (r.readout () p e)

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let : PrimeSevenModEight 7 := ⟨by decide⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let E := CyclotomicField 1 (QuadField 7)
  have hinert : chiK 7 (↑(5 : ℕ)) = -1 := by rw [chiK_eq_legendreSym]; decide
  obtain ⟨σ, _, hσ⟩ := h (d := 7) (N := 1) (by decide) (p := 5) (e := 1)
    (by decide) (by decide) hinert (by decide)
  obtain ⟨w, hw⟩ := FinPlace.exists_natCast_mem (F := E) (p := 5)
  let : CharP (𝓞 E ⧸ w.1) 5 := w.charP_quotient hw
  let f : 𝓞 E →+* ULift.{u} (𝓞 E ⧸ w.1) :=
    ULift.ringEquiv.symm.toRingHom.comp (Ideal.Quotient.mk w.1)
  have hfalse := hσ (ULift.{u} (𝓞 E ⧸ w.1)) f 0
  simp only [map_zero] at hfalse
  change (0 : ULift.{u} (𝓞 E ⧸ w.1)) = 0 ^ (0 : ℕ) at hfalse
  simp at hfalse

private theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  exact ⟨5, 1, 2, by decide⟩

def source_registration :
    Registration arena.{u} (type_of% @InertCyclotomicFrobenius.exists_partner_frobenius.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@InertCyclotomicFrobenius.exists_partner_frobenius.{u}, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.{u}.Law actual rejected rejected_law
  dependence := dependence

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@InertCyclotomicFrobenius.exists_partner_frobenius.{u})
      (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Zeros.GRH.New.Data.InertCyclotomicFrobenius.unit
  realizationName := `Reg.D5.S3.Zeros.GRH.New.Data.InertCyclotomicFrobenius.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p e => p ^ e) (fun j => nomatch j))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Zeros.GRH.New.Data.InertCyclotomicFrobenius
    definition := none
    coordinates := #[5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "body", "body", "body", "body", "body", "arg", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Zeros.GRH.New.Data.InertCyclotomicFrobenius
