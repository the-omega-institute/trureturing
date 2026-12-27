import D5.S3.Geometry.Rotations.RationalAxisProducts.SmallGaussianIntegers
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Registration for the small Gaussian integers with prescribed quotient modulo a prime. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Geometry.Rotations.RationalAxisProducts.SmallGaussianIntegers

open _root_.D5.S3.Geometry.Rotations.RationalAxisProducts.SmallGaussianIntegers
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

namespace SmallQuotient

private abbrev sig : Signature :=
  signature ℤ (fun _ => ℤ) (fun _ => ℤ)

private def actual : Realization sig :=
  realize sig (fun _ A B => A ^ 2 + B ^ 2)
    (fun e => nomatch e)

/-- A norm that vanishes identically has every prime as a divisor. -/
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law r :=
    ∀ {p : ℕ} [Fact p.Prime] {i : ZMod p} (_ : i ^ 2 = -1)
        {t : ZMod p} (_ : t ≠ 0),
      ∃ A B : ℤ, (A : ZMod p) - B * i ≠ 0 ∧ ((A : ZMod p) + B * i) / (A - B * i) = t ∧
        ∀ l : ℕ, l.Prime → (l : ℤ) ∣ r.readout () A B → l < p ∧ l % 4 ≠ 3

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h2 : (2 : ZMod 5) ^ 2 = -1 := by decide
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  obtain ⟨A, B, -, -, h3⟩ := h (p := 5) (i := 2) h2 (t := 1) one_ne_zero
  exact (h3 3 (by norm_num) (dvd_zero _)).2 (by norm_num)

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨0, 0, 1, ?_⟩
  change (0 : ℤ) ^ 2 + 0 ^ 2 ≠ 0 ^ 2 + 1 ^ 2
  norm_num

def source : Registration arena (type_of% @exists_small_gaussian_quotient) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_small_gaussian_quotient, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_small_gaussian_quotient) (Realization sig) Unit Unit where
  unitName := .str ``exists_small_gaussian_quotient "__information_unit"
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
  readout := some (realize sig (fun _ A B => A ^ 2 + B ^ 2)
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Rotations.RationalAxisProducts.SmallGaussianIntegers
    definition := none
    coordinates := #[6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "body", "arg", "body",
        "arg", "arg", "body", "body", "domain", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SmallQuotient

end Reg.D5.S3.Geometry.Rotations.RationalAxisProducts.SmallGaussianIntegers
