import D5.S1.Dynamics.Symbolic.BlockInflation.LinearRules
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Field.ZMod
import Reg.Support.UniverseSingleReadout

/-! Observation of the power, the monomials, the exponents and the coefficients of a linear rule. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S1.Dynamics.Symbolic.BlockInflation.LinearRules

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.D5.S1.Dynamics.Symbolic.BlockInflation.ScaleSets
open _root_.D5.S1.Dynamics.Symbolic.BlockInflation.LinearRules
open AddMonoidAlgebra

universe u v

private theorem scaleLaw_one_poly {ι : Type u} {R : Type v} [CommRing R] {b : ℕ}
    (hb : 1 ≤ b) : ScaleLaw (linearRule (1 : R[ι → ℤ])) b :=
  (scaleLaw_linearRule_iff hb 1).2 (by rw [one_pow, map_one])

namespace Power

set_option linter.checkUnivs false in
private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ _ : Type u, Σ R : Type v, Σ _ : CommRing R, ℕ)
    (fun p => letI := p.2.2.1; (p.2.1)[p.1 → ℤ]) (fun p => letI := p.2.2.1; (p.2.1)[p.1 → ℤ])

private noncomputable def actual : Realization signature.{u,v} :=
  realize signature
    (fun _ p x => letI := p.2.2.1; x ^ p.2.2.2)
    (fun e => nomatch e)

/-- Every power is replaced by zero. -/
private noncomputable def rejected : Realization signature.{u,v} :=
  realize signature (fun _ p _ => letI := p.2.2.1; 0) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := signature.{u,v}
  Law T := ∀ {ι : Type u} {R : Type v} [CommRing R] {b : ℕ} (_ : 1 ≤ b) (p : R[ι → ℤ]),
    ScaleLaw (linearRule p) b ↔
      (T.readout () ⟨ι, R, inferInstance, b⟩ p : R[ι → ℤ]) = dilate R (ι → ℤ) b p

private theorem rejected_fails : ¬ arena.{u,v}.Law rejected := by
  intro law
  have h : (0 : (ULift.{v} ℚ)[PUnit.{u + 1} → ℤ]) = dilate _ _ 1 1 :=
    (law le_rfl 1).1 (scaleLaw_one_poly le_rfl)
  rw [map_one] at h
  exact zero_ne_one h

private theorem dependence : ObservationalDependence signature.{u,v} actual := by
  intro _
  refine ⟨⟨PUnit.{u + 1}, ULift.{v} ℚ, inferInstance, 1⟩, (0 : (ULift ℚ)[PUnit.{u + 1} → ℤ]),
    (1 : (ULift ℚ)[PUnit.{u + 1} → ℤ]), fun h => ?_⟩
  have h1 : (0 : (ULift.{v} ℚ)[PUnit.{u + 1} → ℤ]) ^ 1 = 1 ^ 1 := h
  rw [pow_one, pow_one] at h1
  exact zero_ne_one h1

noncomputable def source : Registration arena.{u,v} (type_of% @scaleLaw_linearRule_iff.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@scaleLaw_linearRule_iff, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@scaleLaw_linearRule_iff.{u,v})
    (Realization signature.{u,v}) Unit Unit where
  unitName := .str ``scaleLaw_linearRule_iff "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨source.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature
      (fun _ p x => letI := p.2.2.1; x ^ p.2.2.2)
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Dynamics.Symbolic.BlockInflation.LinearRules
    definition := none
    coordinates := #[0, 1, 3]
    readouts := #[{
      path := #[
        "body", "body", "body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Power

namespace Monomials

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ ι : Type u, Σ R : Type v, Σ _ : CommRing R, (ι → ℤ))
    (fun p => p.2.1) (fun p => letI := p.2.2.1; (p.2.1)[p.1 → ℤ])

private noncomputable def actual : Realization signature.{u,v} :=
  realize signature
    (fun _ p c => letI := p.2.2.1; single p.2.2.2 c)
    (fun e => nomatch e)

/-- Every monomial is replaced by zero. -/
private noncomputable def rejected : Realization signature.{u,v} :=
  realize signature (fun _ p _ => letI := p.2.2.1; 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u,v}
  Law T := ∀ {ι : Type u} {R : Type v} [CommRing R] [IsDomain R] {b : ℕ} (_ : 2 ≤ b)
    (_ : ∀ e : ℕ, b ≠ ringChar R ^ e) (p : R[ι → ℤ]),
    ScaleLaw (linearRule p) b ↔ p = 0 ∨ ∃ (v : ι → ℤ) (c : R),
      c ^ (b - 1) = 1 ∧ p = (T.readout () ⟨ι, R, inferInstance, v⟩ c : R[ι → ℤ])

private theorem two_ne_pow (e : ℕ) : 2 ≠ ringChar (ULift.{v} ℚ) ^ e := by
  intro h
  rcases e with - | e
  · rw [pow_zero] at h
    omega
  · have h2 : ((2 : ℕ) : ULift.{v} ℚ) = 0 :=
      (ringChar.spec _ 2).2 ((dvd_pow_self _ e.succ_ne_zero).trans h.symm.dvd)
    exact absurd (congrArg ULift.down h2) (by simp)

private theorem rejected_fails : ¬ arena.{u,v}.Law rejected := by
  intro law
  rcases (law (ι := PUnit.{u + 1}) (R := ULift.{v} ℚ) le_rfl two_ne_pow 1).1
    (scaleLaw_one_poly one_le_two) with h | ⟨v, c, -, h⟩
  · exact one_ne_zero h
  · exact one_ne_zero h

private theorem dependence : ObservationalDependence signature.{u,v} actual := by
  intro _
  refine ⟨⟨PUnit.{u + 1}, ULift.{v} ℚ, inferInstance, 0⟩, (0 : ULift ℚ), (1 : ULift ℚ), fun h => ?_⟩
  have h1 : (single 0 0 : (ULift.{v} ℚ)[PUnit.{u + 1} → ℤ]) = 1 := h
  rw [single_zero] at h1
  exact zero_ne_one h1

noncomputable def source : Registration arena.{u,v}
    (type_of% @scaleLaw_linearRule_iff_monomial.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@scaleLaw_linearRule_iff_monomial, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@scaleLaw_linearRule_iff_monomial.{u,v})
    (Realization signature.{u,v}) Unit Unit where
  unitName := .str ``scaleLaw_linearRule_iff_monomial "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨source.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature
      (fun _ p c => letI := p.2.2.1; single p.2.2.2 c)
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Dynamics.Symbolic.BlockInflation.LinearRules
    definition := none
    coordinates := #[0, 1, 8]
    readouts := #[{
      path := #[
        "body", "body", "body", "body", "body", "body", "body", "body", "arg", "arg", "arg",
        "body", "arg", "body", "arg", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Monomials

namespace Coefficients

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ ι : Type u, Σ R : Type v, Σ _ : CommRing R, R[ι → ℤ])
    (fun p => p.1 → ℤ) (fun p => p.2.1)

private noncomputable def actual : Realization signature.{u,v} :=
  realize signature
    (fun _ p v => letI := p.2.2.1; p.2.2.2.coeff v)
    (fun e => nomatch e)

/-- Every coefficient is replaced by zero. -/
private def rejected : Realization signature.{u,v} :=
  realize signature (fun _ p _ => letI := p.2.2.1; 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u,v}
  Law T := ∀ {ι : Type u} {R : Type v} [CommRing R] (l : ℕ) [Fact l.Prime] [CharP R l]
    (e : ℕ) (p : R[ι → ℤ]), ScaleLaw (linearRule p) (l ^ e) ↔
      ∀ v, p.coeff v ^ l ^ e = (T.readout () ⟨ι, R, inferInstance, p⟩ v : R)

private theorem rejected_fails : ¬ arena.{u,v}.Law rejected := by
  intro law
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h : (1 : (ULift.{v} (ZMod 2))[PUnit.{u + 1} → ℤ]).coeff 0 ^ 2 ^ 0 = 0 :=
    (law 2 0 1).1 (scaleLaw_one_poly (by norm_num)) 0
  simp [one_def] at h

private theorem dependence : ObservationalDependence signature.{u,v} actual := by
  intro _
  refine ⟨⟨PUnit.{u + 1}, ULift.{v} ℚ, inferInstance, 1⟩, (0 : PUnit.{u + 1} → ℤ), (1 :
      PUnit.{u + 1} → ℤ), fun h => ?_⟩
  have h1 : (1 : (ULift.{v} ℚ)[PUnit.{u + 1} → ℤ]).coeff 0 =
    (1 : (ULift.{v} ℚ)[PUnit.{u + 1} → ℤ]).coeff 1 := h
  simp [one_def] at h1

noncomputable def source : Registration arena.{u,v}
    (type_of% @scaleLaw_linearRule_iff_coeff.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@scaleLaw_linearRule_iff_coeff, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@scaleLaw_linearRule_iff_coeff.{u,v})
    (Realization signature.{u,v}) Unit Unit where
  unitName := .str ``scaleLaw_linearRule_iff_coeff "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨source.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature
      (fun _ p v => letI := p.2.2.1; p.2.2.2.coeff v)
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Dynamics.Symbolic.BlockInflation.LinearRules
    definition := none
    coordinates := #[0, 1, 7]
    readouts := #[{
      path := #[
        "body", "body", "body", "body", "body", "body", "body", "body", "arg", "body", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Coefficients

namespace Terms

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ G : Type v, Σ _ : AddCommMonoid G, ℕ)
    (fun p => p.1) (fun p => p.1)

private noncomputable def actual : Realization signature.{v} :=
  realize signature
    (fun _ p x => letI := p.2.1; p.2.2 • x)
    (fun e => nomatch e)

/-- Every multiple of an exponent is replaced by zero. -/
private noncomputable def rejected : Realization signature.{v} :=
  realize signature (fun _ p _ => letI := p.2.1; 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{v}
  Law T := ∀ {R : Type u} {G : Type v} [CommRing R] [AddCommMonoid G] (b : ℕ) (x : G) (c : R),
    dilate R G b (single x c) = single (T.readout () ⟨G, inferInstance, b⟩ x : G) c

private theorem rejected_fails : ¬ arena.{u,v}.Law rejected := by
  intro law
  have h := congrArg (fun p : (ULift.{u} ℚ)[PUnit.{v + 1} → ℤ] => p.coeff 0)
    ((dilate_single 1 1 1).symm.trans (law (R := ULift.{u} ℚ) (G := PUnit.{v + 1} → ℤ) 1 1 1))
  simp [rejected, realize] at h

private theorem dependence : ObservationalDependence signature.{v} actual := by
  intro _
  refine ⟨⟨PUnit.{v + 1} → ℤ, inferInstance, 1⟩, (0 : PUnit.{v + 1} → ℤ), (1 : PUnit.{v + 1} → ℤ),
    fun h => ?_⟩
  have h1 : 1 • (0 : PUnit.{v + 1} → ℤ) = 1 • 1 := h
  rw [one_nsmul, one_nsmul] at h1
  exact zero_ne_one h1

noncomputable def source : Registration arena.{u,v} (type_of% @dilate_single.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@dilate_single, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@dilate_single.{u,v})
    (Realization signature.{v}) Unit Unit where
  unitName := .str ``dilate_single "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨source.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature
      (fun _ p x => letI := p.2.1; p.2.2 • x)
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Dynamics.Symbolic.BlockInflation.LinearRules
    definition := none
    coordinates := #[1, 4]
    readouts := #[{
      path := #[
        "body", "body", "body", "body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Terms

namespace DilatedCoefficients

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ R : Type u, Σ G : Type v, Σ _ : CommRing R, R[G])
    (fun p => p.2.1) (fun p => p.1)

private noncomputable def actual : Realization signature.{u,v} :=
  realize signature
    (fun _ p x => letI := p.2.2.1; p.2.2.2.coeff x)
    (fun e => nomatch e)

/-- Every coefficient is replaced by zero. -/
private noncomputable def rejected : Realization signature.{u,v} :=
  realize signature (fun _ p _ => letI := p.2.2.1; 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u,v}
  Law T := ∀ {R : Type u} {G : Type v} [CommRing R] [AddCommMonoid G] {b : ℕ}
    (_ : Function.Injective fun v : G => b • v) (p : R[G]) (x : G),
    (dilate R G b p).coeff (b • x) = (T.readout () ⟨R, G, inferInstance, p⟩ x : R)

private theorem rejected_fails : ¬ arena.{u,v}.Law rejected := by
  intro law
  have h : (dilate (ULift.{u} ℚ) (PUnit.{v + 1} → ℤ) 1 1).coeff (1 • 0) = 0 :=
    law (nsmul_right_injective one_ne_zero) 1 0
  rw [map_one, one_nsmul] at h
  simp [one_def] at h

private theorem dependence : ObservationalDependence signature.{u,v} actual := by
  intro _
  refine ⟨⟨ULift.{u} ℚ, PUnit.{v + 1} → ℤ, inferInstance, 1⟩, (0 : PUnit.{v + 1} → ℤ), (1 :
      PUnit.{v + 1} → ℤ), fun h => ?_⟩
  have h1 : (1 : (ULift.{u} ℚ)[PUnit.{v + 1} → ℤ]).coeff 0 =
    (1 : (ULift.{u} ℚ)[PUnit.{v + 1} → ℤ]).coeff 1 := h
  simp [one_def] at h1

noncomputable def source : Registration arena.{u,v} (type_of% @coeff_dilate_nsmul.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@coeff_dilate_nsmul, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@coeff_dilate_nsmul.{u,v})
    (Realization signature.{u,v}) Unit Unit where
  unitName := .str ``coeff_dilate_nsmul "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨source.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature
      (fun _ p x => letI := p.2.2.1; p.2.2.2.coeff x)
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Dynamics.Symbolic.BlockInflation.LinearRules
    definition := none
    coordinates := #[0, 1, 6]
    readouts := #[{
      path := #[
        "body", "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end DilatedCoefficients

namespace MonomialPowers

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ R : Type u, Σ G : Type v, Σ _ : CommRing R, Σ _ : AddCommMonoid G, ℕ)
    (fun p => letI := p.2.2.1; (p.1)[p.2.1]) (fun p => letI := p.2.2.1; (p.1)[p.2.1])

private noncomputable def actual : Realization signature.{u,v} :=
  realize signature
    (fun _ p x => letI := p.2.2.1; letI := p.2.2.2.1; x ^ p.2.2.2.2)
    (fun e => nomatch e)

/-- Every power is replaced by zero. -/
private noncomputable def rejected : Realization signature.{u,v} :=
  realize signature (fun _ p _ => letI := p.2.2.1; 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u,v}
  Law T := ∀ {R : Type u} {G : Type v} [CommRing R] [AddCommMonoid G] {b : ℕ} (_ : 1 ≤ b) {p : R[G]}
    (_ : p = 0 ∨ ∃ v c, c ^ (b - 1) = 1 ∧ p = single v c),
    (T.readout () ⟨R, G, inferInstance, inferInstance, b⟩ p : R[G]) = dilate R G b p

private theorem rejected_fails : ¬ arena.{u,v}.Law rejected := by
  intro law
  have h : (0 : (ULift.{u} ℚ)[PUnit.{v + 1} → ℤ]) = dilate _ _ 1 1 :=
    law le_rfl (Or.inr ⟨0, 1, one_pow _, one_def⟩)
  rw [map_one] at h
  exact zero_ne_one h

private theorem dependence : ObservationalDependence signature.{u,v} actual := by
  intro _
  refine ⟨⟨ULift.{u} ℚ, PUnit.{v + 1} → ℤ, inferInstance, inferInstance, 1⟩,
    (0 : (ULift ℚ)[PUnit.{v + 1} → ℤ]), (1 : (ULift ℚ)[PUnit.{v + 1} → ℤ]), fun h => ?_⟩
  have h1 : (0 : (ULift.{u} ℚ)[PUnit.{v + 1} → ℤ]) ^ 1 = 1 ^ 1 := h
  rw [pow_one, pow_one] at h1
  exact zero_ne_one h1

noncomputable def source : Registration arena.{u,v}
    (type_of% @pow_eq_dilate_of_monomial.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@pow_eq_dilate_of_monomial, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@pow_eq_dilate_of_monomial.{u,v})
    (Realization signature.{u,v}) Unit Unit where
  unitName := .str ``pow_eq_dilate_of_monomial "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨source.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature
      (fun _ p x => letI := p.2.2.1; letI := p.2.2.2.1; x ^ p.2.2.2.2)
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Dynamics.Symbolic.BlockInflation.LinearRules
    definition := none
    coordinates := #[0, 1, 4]
    readouts := #[{
      path := #[
        "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end MonomialPowers

end Reg.D5.S1.Dynamics.Symbolic.BlockInflation.LinearRules
