import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Combinatorics.BinomialBases.SchulteTypeBStirlingLogistic

/-! Dependent-family registration for Schulte's A198631 identity and reduced rational pair. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

namespace Reg.D5.S3.Combinatorics.BinomialBases.SchulteTypeBStirlingLogistic

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.BinomialBases.SchulteTypeBStirlingLogistic

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℂ)

def actual : Realization signature :=
  realize signature (fun _ _ n => weightedSum n) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R :=
    (∃! L : PowerSeries ℚ, IsSourceSeries L) ∧
    ∀ L : PowerSeries ℚ, IsSourceSeries L → ∀ n : ℕ,
      R.readout () () n =
        (((Nat.factorial n : ℚ) * PowerSeries.coeff n (2 * L) : ℚ) : ℂ) ∧
      (Nat.factorial n : ℚ) * PowerSeries.coeff n (2 * L) =
        ((((Nat.factorial n : ℚ) * PowerSeries.coeff n L).num : ℤ) : ℚ) /
          (sourceDenominator n : ℚ) ∧
      ((Nat.factorial n : ℚ) * PowerSeries.coeff n (2 * L)).num =
        ((Nat.factorial n : ℚ) * PowerSeries.coeff n L).num ∧
      ((Nat.factorial n : ℚ) * PowerSeries.coeff n (2 * L)).den = sourceDenominator n

def rejected : Realization signature :=
  realize signature (fun _ _ n => if n = 0 then weightedSum n + 1 else weightedSum n)
    (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨L, hL, _⟩ := result.1
  have bad := (h.2 L hL 0).1
  change (if (0 : ℕ) = 0 then weightedSum 0 + 1 else weightedSum 0) = _ at bad
  rw [ite_eq_left rfl, ← (result.2 L hL 0).1] at bad
  exact (one_ne_zero : (1 : ℂ) ≠ 0) (add_left_cancel (bad.trans (add_zero _).symm))

private theorem actual_outputs : weightedSum 0 = 1 ∧ weightedSum 1 = (1 / 2 : ℂ) := by
  obtain ⟨L, hL, _⟩ := result.1
  let A : PowerSeries ℚ := 1 + PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ)
  have hprod : A * L = 1 := hL
  have hA0 : PowerSeries.constantCoeff A = (2 : ℚ) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    change PowerSeries.coeff 0 (1 + PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ)) = 2
    rw [map_add, PowerSeries.coeff_zero_one, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
    norm_num [Algebra.algebraMap_self_apply]
  have hA1 : PowerSeries.coeff 1 A = (-1 : ℚ) := by
    change PowerSeries.coeff 1 (1 + PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ)) = -1
    rw [map_add, PowerSeries.coeff_one, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
    norm_num [Algebra.algebraMap_self_apply]
  have h0 : PowerSeries.constantCoeff L = (1 / 2 : ℚ) := by
    have h := congrArg (fun F : PowerSeries ℚ => PowerSeries.constantCoeff F) hprod
    rw [map_mul, hA0, map_one] at h
    linarith only [h]
  have h1 : PowerSeries.coeff 1 L = (1 / 4 : ℚ) := by
    have h := congrArg (fun F : PowerSeries ℚ => PowerSeries.coeff 1 F) hprod
    rw [PowerSeries.coeff_one_mul, hA1, h0, hA0, PowerSeries.coeff_one] at h
    norm_num at h
    linarith only [h]
  constructor
  · calc
      weightedSum 0 = (((Nat.factorial 0 : ℚ) * PowerSeries.coeff 0 (2 * L) : ℚ) : ℂ) :=
        (result.2 L hL 0).1
      _ = 1 := by
        norm_num [PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
          h0, Rat.cast_mul, Rat.cast_div]
  · calc
      weightedSum 1 = (((Nat.factorial 1 : ℚ) * PowerSeries.coeff 1 (2 * L) : ℚ) : ℂ) :=
        (result.2 L hL 1).1
      _ = (1 / 2 : ℂ) := by
        norm_num [PowerSeries.coeff_ofNat_mul, h1, Rat.cast_mul, Rat.cast_div]

def familyRegistration : Registration arena claim where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨(), 0, 1, ?_⟩
    change weightedSum 0 ≠ weightedSum 1
    rw [actual_outputs.1, actual_outputs.2]
    norm_num

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@result) (Realization signature) Type Unit where
  unitName := .str ``result "__information_unit"
  realizationName := ``familyRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨familyRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .evidence ⟨(show Nonempty (Realization signature) from ⟨actual⟩)⟩ trivial
  readout := some (realize signature (fun _ _ n => weightedSum n) (fun e => nomatch e))
  variation := .evidence ⟨familyRegistration.variation⟩ trivial
  sensitivity := .evidence ⟨familyRegistration.sensitivity⟩ trivial
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.BinomialBases.SchulteTypeBStirlingLogistic
    definition := some {
      owner := `D5.S3.Combinatorics.BinomialBases.SchulteTypeBStirlingLogistic
      name := `D5.S3.Combinatorics.BinomialBases.SchulteTypeBStirlingLogistic.claim
      path := #[] }
    coordinates := #[]
    readouts := #[{
      path := #["arg", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.BinomialBases.SchulteTypeBStirlingLogistic
end
