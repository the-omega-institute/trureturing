import D5.S0.Computability.GuardedRules.FractionCommutation
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observation of one-fraction programs in the commutation criterion for fractions. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S0.Computability.GuardedRules.FractionCommutation

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open Omega.Fractran (advance)
open _root_.D5.S0.Computability.GuardedRules.FractionCommutation

namespace AdvanceCommuteIff

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    Unit (fun _ => Omega.Fractran.Rule) (fun _ => ℕ → ℕ)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ _ ρ => advance (.cons ρ .nil)) (fun e => nomatch e)

/-- The map of the first fraction is replaced by the identity, which commutes with everything. -/
private def rejected : Realization signature :=
  realize signature (fun _ _ _ N => N) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {ρ σ : Omega.Fractran.Rule}
    (_ : ρ.numerator.Coprime ρ.denominator) (_ : σ.numerator.Coprime σ.denominator),
      (Function.Commute (R.readout () () ρ) (advance (.cons σ .nil)) ↔
      ρ = σ ∨ (ρ.denominator.Coprime σ.denominator ∧ ρ.numerator.Coprime σ.denominator ∧
        σ.numerator.Coprime ρ.denominator)) ∧
    (ρ ≠ σ → ∀ p : ℕ, p.Prime →
      p ∣ ρ.denominator.gcd σ.denominator * ρ.numerator.gcd σ.denominator *
        σ.numerator.gcd ρ.denominator →
      advance (.cons ρ .nil) (advance (.cons σ .nil) (ρ.denominator * σ.denominator / p)) ≠
        advance (.cons σ .nil) (advance (.cons ρ .nil) (ρ.denominator * σ.denominator / p)))

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro law
  have h := (law (ρ := ⟨0, 1⟩) (σ := ⟨1, 0⟩) (by decide) (by decide)).1.1 fun _ => rfl
  rcases h with h | h
  · exact absurd (congrArg Omega.Fractran.Rule.numeratorPred h) (by decide)
  · exact absurd h.2.2 (by decide)

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), ⟨1, 0⟩, ⟨0, 0⟩, fun h => ?_⟩
  have h1 : advance (.cons ⟨1, 0⟩ .nil) 1 = advance (.cons ⟨0, 0⟩ .nil) 1 := congrFun h 1
  exact absurd h1 (by decide)

noncomputable def source :
    Registration arena (type_of% @advance_commute_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@advance_commute_iff, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

/-- The readout is the map of the first fraction. The law keeps the greatest common divisors of the
theorem. -/
noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@advance_commute_iff)
    (Realization signature) Unit Unit where
  unitName := .str ``advance_commute_iff "__information_unit"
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
    (realize signature (fun _ _ ρ => advance (.cons ρ .nil)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.GuardedRules.FractionCommutation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end AdvanceCommuteIff

end Reg.D5.S0.Computability.GuardedRules.FractionCommutation
