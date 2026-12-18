import D5.S3.Quantum.AURICOmega.Subdivision.MirrorOddRatio
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Tactic.NormNum

/-! Source-realized audit of the odd-ratio module. The registration reads the right side
`2 * P(lam⁻¹)` of the odd-ratio relation as a function of the multiplier `lam` and the polynomial
`P`; replacing the factor `2` by `1` is refuted at `lam = 1 / 2` with the start `2`, which reaches
`2` after zero steps: `k ≤ 0` forces the start `1`, and the degree bound `0` makes `P` and `Q`
constants `p`, `q` with `2 * q = p` against `p` odd. -/

set_option autoImplicit false
set_option linter.style.longLine false
noncomputable section

namespace Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorOddRatio
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorOddRatio
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Polynomial

/-! ### The factor `2` of the right side -/

/-- Parameter: the multiplier `lam`. State: the polynomial `P`. Observation: the right side
`2 * P(lam⁻¹)` of the odd-ratio relation. -/
abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature ℝ (fun _ => ℤ[X]) (fun _ => ℝ)

/-- The right side `2 * P(lam⁻¹)`. -/
def actual : Realization family :=
  realize family (fun _ lam P => 2 * aeval lam⁻¹ P) (fun e => nomatch e)

/-- The right side with the factor `2` replaced by `1`. -/
private def rejected : Realization family :=
  realize family (fun _ lam P => 1 * aeval lam⁻¹ P) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law R := ∀ (lam t : ℝ) (n : ℕ),
    ((mirrorStep lam)^[n] t = 1 ∨ (mirrorStep lam)^[n] t = 2) →
    (∃ k ≤ n, (k = 0 ∨ 0 < lam) ∧ t = (fun s : ℝ => lam⁻¹ * s + 2)^[k] 1) ∨
      ∃ (P Q : ℤ[X]) (m : ℕ), m ≤ n ∧ P.natDegree ≤ n ∧ Q.natDegree ≤ n ∧
        (0 < lam ∨ (P.natDegree = 0 ∧ Q.natDegree = 0)) ∧
        (∀ i, 0 ≤ P.coeff i) ∧ (∀ i, 0 ≤ Q.coeff i) ∧
        Odd (P.coeff 0) ∧ Odd (Q.coeff 0) ∧
        2 * (-2) ^ m * (2 * P.coeff 0 - Q.coeff 0) = P.coeff 0 + Q.coeff 0 ∧
        0 < aeval lam⁻¹ Q ∧ t * aeval lam⁻¹ Q = R.readout () lam P

/-- With the factor `1`, the start `2` at `lam = 1 / 2` reaches `2` after zero steps; `k ≤ 0`
gives the start `1`, and the degree bound `0` makes `P`, `Q` constants with `2 * q = p` even
against `p` odd. -/
theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  rcases h (1 / 2) 2 0 (Or.inr rfl) with ⟨k, hk, -, hk2⟩ |
      ⟨P, Q, m, -, hP, hQ, -, -, -, hPo, -, -, -, hPQ⟩
  · obtain rfl : k = 0 := Nat.le_zero.mp hk
    norm_num at hk2
  · simp only [rejected, realize] at hPQ
    rw [eq_C_of_natDegree_le_zero hP, eq_C_of_natDegree_le_zero hQ, aeval_C, aeval_C,
      algebraMap_int_eq, eq_intCast, eq_intCast] at hPQ
    have hz : 2 * Q.coeff 0 = 1 * P.coeff 0 := by exact_mod_cast hPQ
    obtain ⟨p, hp⟩ := hPo
    omega

/-- The zero polynomial and the polynomial `1` give the right sides `0` and `2`. -/
private theorem dependence : ObservationalDependence family actual := by
  intro _
  refine ⟨0, 0, 1, ?_⟩
  change 2 * aeval (0 : ℝ)⁻¹ (0 : ℤ[X]) ≠ 2 * aeval (0 : ℝ)⁻¹ (1 : ℤ[X])
  simp

def source : Registration arena (type_of% @mirrorStep_hits_imp_iterate_or_odd_ratio) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using
      @mirrorStep_hits_imp_iterate_or_odd_ratio,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mirrorStep_hits_imp_iterate_or_odd_ratio) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorOddRatio.mirrorStep_hits_imp_iterate_or_odd_ratio.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorOddRatio.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize family actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorOddRatio
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg", "body", "arg", "body", "arg", "body",
        "arg", "arg", "arg", "arg", "arg", "arg", "arg", "arg", "arg", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorOddRatio

end
