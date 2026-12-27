import D5.S1.Dynamics.Symbolic.BlockInflation.ResidueLinearRules
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observation of powers, monomials and reductions of linear rules over residue rings. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S1.Dynamics.Symbolic.BlockInflation.ResidueLinearRules

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.D5.S1.Dynamics.Symbolic.BlockInflation.ScaleSets
open _root_.D5.S1.Dynamics.Symbolic.BlockInflation.LinearRules
open _root_.D5.S1.Dynamics.Symbolic.BlockInflation.ResidueLinearRules
open AddMonoidAlgebra

universe u

private theorem scaleLaw_one_poly {ι : Type u} {n b : ℕ} (hb : 1 ≤ b) :
    ScaleLaw (linearRule (1 : (ZMod n)[ι → ℤ])) b :=
  (scaleLaw_linearRule_iff hb 1).2 (by rw [one_pow, map_one])

private theorem one_ne_zero_two : (1 : (ZMod (2 ^ 1))[PUnit.{u + 1} → ℤ]) ≠ 0 :=
  have : Nontrivial (ZMod (2 ^ 1)) := inferInstanceAs (Nontrivial (ZMod 2))
  one_ne_zero

namespace Powers

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ ι : Type u, Σ _ : ℕ, Σ _ : ℕ, (ι → ℤ))
    (fun p => (ZMod (p.2.1 ^ p.2.2.1))[p.1 → ℤ]) (fun p => (ZMod (p.2.1 ^ p.2.2.1))[p.1 → ℤ])

private noncomputable def actual : Realization signature.{u} :=
  realize signature
    (fun _ p g => single p.2.2.2 1 * g ^ p.2.1 ^ (p.2.2.1 - 1))
    (fun e => nomatch e)

/-- Every shifted power is replaced by zero. -/
private noncomputable def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law T := ∀ {ι : Type u} (l : ℕ) [Fact l.Prime] {k e : ℕ} (_ : e ≠ 0)
    (p : (ZMod (l ^ k))[ι → ℤ]), ScaleLaw (linearRule p) (l ^ e) ↔
      ∃ (a : ι → ℤ) (g : (ZMod (l ^ k))[ι → ℤ]), p = T.readout () ⟨ι, l, k, a⟩ g

private theorem rejected_fails : ¬ arena.{u}.Law rejected := by
  intro law
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨a, g, h⟩ := (law (ι := PUnit.{u + 1}) 2 (k := 1) one_ne_zero 1).1
    (scaleLaw_one_poly (by norm_num))
  exact one_ne_zero_two h

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨⟨PUnit.{u + 1}, 2, 1, 0⟩, (1 : (ZMod (2 ^ 1))[PUnit.{u + 1} → ℤ]), (0 :
      (ZMod (2 ^ 1))[PUnit.{u + 1} → ℤ]),
    fun h => ?_⟩
  have h1 : (single 0 1 * 1 ^ 2 ^ (1 - 1) : (ZMod (2 ^ 1))[PUnit.{u + 1} → ℤ]) =
    single 0 1 * 0 ^ 2 ^ (1 - 1) := h
  rw [← one_def, one_pow, one_mul, tsub_self, pow_zero, zero_pow one_ne_zero, mul_zero] at h1
  exact one_ne_zero_two h1

noncomputable def source : Registration arena.{u}
    (type_of% @scaleLaw_linearRule_zmod_iff_power.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@scaleLaw_linearRule_zmod_iff_power, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@scaleLaw_linearRule_zmod_iff_power.{u})
    (Realization signature.{u}) Unit Unit where
  unitName := .str ``scaleLaw_linearRule_zmod_iff_power "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature
      (fun _ p g => single p.2.2.2 1 * g ^ p.2.1 ^ (p.2.2.1 - 1))
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Dynamics.Symbolic.BlockInflation.ResidueLinearRules
    definition := none
    coordinates := #[0, 1, 3, 7]
    readouts := #[{
      path := #[
        "body", "body", "body", "body", "body", "body", "body", "arg", "arg", "body", "arg",
        "body", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Powers

namespace Monomials

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ ι : Type u, Σ _ : ℕ, Σ _ : ℕ, (ι → ℤ))
    (fun p => ZMod (p.2.1 ^ p.2.2.1)) (fun p => (ZMod (p.2.1 ^ p.2.2.1))[p.1 → ℤ])

private noncomputable def actual : Realization signature.{u} :=
  realize signature
    (fun _ p c => single p.2.2.2 c)
    (fun e => nomatch e)

/-- Every monomial is replaced by zero. -/
private noncomputable def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law T := ∀ {ι : Type u} (l : ℕ) [Fact l.Prime] (k : ℕ) {b : ℕ} (_ : 2 ≤ b)
    (_ : ∀ e, b ≠ l ^ e) (p : (ZMod (l ^ k))[ι → ℤ]), ScaleLaw (linearRule p) b ↔
      p = 0 ∨ ∃ (v : ι → ℤ) (c : ZMod (l ^ k)), c ^ (b - 1) = 1 ∧ p = T.readout () ⟨ι, l, k, v⟩ c

private theorem rejected_fails : ¬ arena.{u}.Law rejected := by
  intro law
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h3 : ∀ e, 3 ≠ 2 ^ e := fun e h => by
    rcases e with - | e
    · omega
    · rw [pow_succ] at h
      omega
  rcases (law (ι := PUnit.{u + 1}) 2 1 (by norm_num) h3 1).1 (scaleLaw_one_poly (by norm_num)) with
    h | ⟨v, c, -, h⟩
  · exact one_ne_zero_two h
  · exact one_ne_zero_two h

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨⟨PUnit.{u + 1}, 2, 1, 0⟩, (1 : ZMod (2 ^ 1)), (0 : ZMod (2 ^ 1)), fun h => ?_⟩
  have h1 : (1 : (ZMod (2 ^ 1))[PUnit.{u + 1} → ℤ]) = single 0 0 := h
  rw [single_zero] at h1
  exact one_ne_zero_two h1

noncomputable def source : Registration arena.{u}
    (type_of% @scaleLaw_linearRule_zmod_iff_monomial.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@scaleLaw_linearRule_zmod_iff_monomial, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@scaleLaw_linearRule_zmod_iff_monomial.{u})
    (Realization signature.{u}) Unit Unit where
  unitName := .str ``scaleLaw_linearRule_zmod_iff_monomial "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature
      (fun _ p c => single p.2.2.2 c)
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Dynamics.Symbolic.BlockInflation.ResidueLinearRules
    definition := none
    coordinates := #[0, 1, 3, 8]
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

namespace Components

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ _ : Type u, Σ _ : ℕ, ℕ)
    (fun p => (ZMod p.2.1)[p.1 → ℤ])
    (fun p => (ZMod (p.2.2 ^ p.2.1.factorization p.2.2))[p.1 → ℤ])

private noncomputable def actual : Realization signature.{u} :=
  realize signature
    (fun _ p x => mapRingHom (p.1 → ℤ) (ZMod.castHom (Nat.ordProj_dvd p.2.1 p.2.2)
        (ZMod (p.2.2 ^ p.2.1.factorization p.2.2))) x)
    (fun e => nomatch e)

/-- Every reduction modulo a prime power is replaced by zero. -/
private noncomputable def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law T := ∀ {ι : Type u} {n b : ℕ} (_ : n ≠ 0) (_ : 1 ≤ b) (p : (ZMod n)[ι → ℤ]),
    ScaleLaw (linearRule p) b ↔ ∀ l ∈ n.primeFactors, ScaleLaw (linearRule
      (T.readout () ⟨ι, n, l⟩ p : (ZMod (l ^ n.factorization l))[ι → ℤ])) b

private theorem rejected_fails : ¬ arena.{u}.Law rejected := by
  intro law
  have h := (law (ι := PUnit.{u + 1}) (n := 3) (b := 2) (by norm_num) one_le_two (single 0 2)).2
    fun l _ => (scaleLaw_linearRule_iff one_le_two _).2 (by simp [rejected, realize])
  have h1 := (scaleLaw_linearRule_iff one_le_two _).1 h
  rw [single_pow, dilate, mapDomainRingHom_apply, mapDomain_single, smul_zero, map_zero] at h1
  have h2 := congrArg (fun q : (ZMod 3)[PUnit.{u + 1} → ℤ] => q.coeff 0) h1
  simp only [coeff_single, Finsupp.single_eq_same] at h2
  exact absurd h2 (by decide)

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨⟨PUnit.{u + 1}, 2, 2⟩, (1 : (ZMod 2)[PUnit.{u + 1} → ℤ]), (0 : (ZMod 2)[PUnit.{u + 1} →
      ℤ]), fun h => ?_⟩
  have h1 : mapRingHom (PUnit.{u + 1} → ℤ) (ZMod.castHom (Nat.ordProj_dvd 2 2)
      (ZMod (2 ^ Nat.factorization 2 2))) 1 = mapRingHom _ (ZMod.castHom _ _) 0 := h
  rw [map_one, map_zero, Nat.prime_two.factorization_self] at h1
  exact one_ne_zero_two h1

noncomputable def source : Registration arena.{u}
    (type_of% @scaleLaw_linearRule_zmod_iff_primePow.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@scaleLaw_linearRule_zmod_iff_primePow, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@scaleLaw_linearRule_zmod_iff_primePow.{u})
    (Realization signature.{u}) Unit Unit where
  unitName := .str ``scaleLaw_linearRule_zmod_iff_primePow "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature
      (fun _ p x => mapRingHom (p.1 → ℤ) (ZMod.castHom (Nat.ordProj_dvd p.2.1 p.2.2)
        (ZMod (p.2.2 ^ p.2.1.factorization p.2.2))) x)
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Dynamics.Symbolic.BlockInflation.ResidueLinearRules
    definition := none
    coordinates := #[0, 1, 6]
    readouts := #[{
      path := #[
        "body", "body", "body", "body", "body", "body", "arg", "body", "body", "fn", "arg",
        "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Components

end Reg.D5.S1.Dynamics.Symbolic.BlockInflation.ResidueLinearRules
