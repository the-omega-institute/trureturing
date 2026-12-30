import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Thermal.ObservableLeakageOrder19Witness
import Reg.Support.SingleDependentReadout

/-! Source-bound four-slot registrations for the order-19 Hermitian optimality certificate. -/

set_option autoImplicit false

noncomputable section

open LeanInformationAudit Finset Matrix
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Thermal.ObservableLeakageOrder19Cutoff
open _root_.D5.S3.Quantum.Thermal.ObservableLeakageOrder19Witness
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)

namespace Reg.D5.S3.Quantum.Thermal.ObservableLeakageOrder19Witness

private abbrev scalarSignature : Signature :=
  signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

private def actualEq : Realization scalarSignature :=
  realize scalarSignature (fun _ _ x y => x = y) (fun e => nomatch e)

private def actualLt : Realization scalarSignature :=
  realize scalarSignature (fun _ _ x y => x < y) (fun e => nomatch e)

private def rejectedFalse : Realization scalarSignature :=
  realize scalarSignature (fun _ _ _ _ => False) (fun e => nomatch e)

private theorem dependenceEq : ObservationalDependence scalarSignature actualEq := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  intro h
  have h0 := congrFun h 0
  norm_num [actualEq, realize] at h0

private theorem dependenceLt : ObservationalDependence scalarSignature actualLt := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  intro h
  have h0 : (0 : ℝ) < 1 := zero_lt_one
  have h1 : (1 : ℝ) < 1 := Eq.mp (congrFun h 1) h0
  exact lt_irrefl _ h1

namespace WitnessCertificate

private def observedLaw (R : Realization scalarSignature) : Prop :=
  H_ord19ᴴ = H_ord19 ∧
  H_ord19.trace = 0 ∧
  (H_ord19 * H_ord19 * H_ord19 * H_ord19 -
    ((4400 : ℝ) : ℂ) • (H_ord19 * H_ord19) -
    ((5280 : ℝ) : ℂ) • H_ord19 +
    ((1522224 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) = 0) ∧
  SatisfiesCH4 (-4400) 5280 1522224 (fun n => (H_ord19 ^ n) 0 1) ∧
  (∀ n : ℕ, ((H_ord19 ^ n) 1 1).re = ord19Rec 1 11 396 4516 n) ∧
  (∀ n : ℕ, ((H_ord19 ^ n) 0 0).re = ord19Rec 1 (-13) 444 (-7772) n) ∧
  (∀ k ∈ ({1, 2, 3, 4, 5} : Finset ℕ),
    diagTaylorCoeff (ord19Rec 1 11 396 4516) (ord19Rec 1 (-13) 444 (-7772)) k = 0) ∧
  diagTaylorCoeff (ord19Rec 1 11 396 4516) (ord19Rec 1 (-13) 444 (-7772)) 6 =
    -12419686400 / 7 ∧
  (∀ m ∈ ({0, 1, 2} : Finset ℕ), zetaCoeff (fun n => (H_ord19 ^ n) 0 1) m = 0) ∧
  zetaCoeff (fun n => (H_ord19 ^ n) 0 1) 3 = -(2560 / 3 : ℝ) * Real.sqrt 7341026 ∧
  (∀ N : ℕ, 1 ≤ N → N ≤ 8 →
    matrixLeakageOddCoeff (fun n => (H_ord19 ^ n) 0 1)
      (ord19Rec 1 11 396 4516) (ord19Rec 1 (-13) 444 (-7772)) N = 0) ∧
  R.readout () ()
    (matrixLeakageOddCoeff (fun n => (H_ord19 ^ n) 0 1)
      (ord19Rec 1 11 396 4516) (ord19Rec 1 (-13) 444 (-7772)) 9)
    ((7948599296000 / 21 : ℝ) * Real.sqrt 7341026)

private abbrev arena : Arena := ⟨scalarSignature, observedLaw⟩

private def statement : Prop := type_of% @ord19_witness_certificate

private theorem rejectedLaw : ¬ arena.Law rejectedFalse :=
  fun h => h.2.2.2.2.2.2.2.2.2.2.2

def family : Registration arena statement where
  actual := actualEq
  bridge := Iff.rfl
  variation := ⟨@ord19_witness_certificate, rejectedFalse, rejectedLaw⟩
  sensitivity := sensitivity arena.Law actualEq rejectedFalse rejectedLaw
  dependence := dependenceEq

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@ord19_witness_certificate) (Realization scalarSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Thermal.ObservableLeakageOrder19Witness.ord19_witness_certificate.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Thermal.ObservableLeakageOrder19Witness.WitnessCertificate.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scalarSignature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Thermal.ObservableLeakageOrder19Witness
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "arg", "arg", "arg", "arg", "arg", "arg",
        "arg", "arg", "arg", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end WitnessCertificate

namespace Order7Sharpness

private def observedLaw (R : Realization scalarSignature) : Prop :=
  ∃ (e2 e3 e4 : ℝ) (a : ℕ → ℂ),
    SatisfiesCH4 e2 e3 e4 a ∧
    zetaCoeff a 0 = 0 ∧ zetaCoeff a 1 = 0 ∧ zetaCoeff a 2 = 0 ∧
    R.readout () () (zetaCoeff a 3) 0

private abbrev arena : Arena := ⟨scalarSignature, observedLaw⟩

private def statement : Prop := type_of% @exists_order7_ch4_sharpness

private theorem rejectedLaw : ¬ arena.Law rejectedFalse :=
  fun ⟨_, _, _, _, _, _, _, _, h⟩ => h

def family : Registration arena statement where
  actual := actualLt
  bridge := Iff.rfl
  variation := ⟨@exists_order7_ch4_sharpness, rejectedFalse, rejectedLaw⟩
  sensitivity := sensitivity arena.Law actualLt rejectedFalse rejectedLaw
  dependence := dependenceLt

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_order7_ch4_sharpness) (Realization scalarSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Thermal.ObservableLeakageOrder19Witness.exists_order7_ch4_sharpness.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Thermal.ObservableLeakageOrder19Witness.Order7Sharpness.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scalarSignature (fun _ _ x y => x < y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Thermal.ObservableLeakageOrder19Witness
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "body", "arg", "body", "arg", "body", "arg", "body",
        "arg", "arg", "arg", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Order7Sharpness

end Reg.D5.S3.Quantum.Thermal.ObservableLeakageOrder19Witness
