import D5.S0.Computability.SinglePrimeQuaternion.QuadraticTimes
import LeanInformationAuditInterface.Contract.Registration
import Reg.D5.S0.Computability.SinglePrimeQuaternion.CounterReduction
import Reg.D5.S0.Computability.SinglePrimeQuaternion.Machine
import Reg.Support.UniverseSingleReadout

/-! Observations of halting times of the quadratic programs. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S0.Computability.SinglePrimeQuaternion.QuadraticTimes

open scoped Quaternion
open Quaternion (normSq)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.D5.S0.Computability.SinglePrimeQuaternion.Machine
open _root_.D5.S0.Computability.SinglePrimeQuaternion.CounterReduction
open _root_.D5.S0.Computability.SinglePrimeQuaternion.QuadraticTimes
open _root_.Reg.D5.S0.Computability.SinglePrimeQuaternion.Machine (quarter haltingTime_ones_ne)
open _root_.Reg.D5.S0.Computability.SinglePrimeQuaternion.CounterReduction
  (splitElement splitUnit datum)

namespace HaltingTimeQuadratic

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℍ[ℚ], Σ _ : ℍ[ℚ], Σ _ : hurwitzˣ, ℕ) (fun _ => ℕ) (fun _ => ℕ∞)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ q w =>
    haltingTime
      (step [star q.2.2.1 ^ 2 / (q.1 : ℍ[ℚ]) ^ q.2.1,
        q.2.2.2.1 * star q.2.2.1 / (q.1 : ℍ[ℚ]) ^ q.2.1])
      (((q.2.2.2.2.1 : hurwitz) : ℍ[ℚ]) * q.2.2.1 ^ q.2.2.2.2.2 * star q.2.2.1 ^ w))
    (fun e => nomatch e)

/-- The program is declared to run forever. -/
private def rejected : Realization signature :=
  realize signature (fun _ _ _ => ⊤) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law F := ∀ {p r : ℕ} {π ν : ℍ[ℚ]} (_ : SplitDatum p r π ν) (_ : p.Prime) (ε : hurwitzˣ)
      (u w : ℕ),
    IsProgram p [star π ^ 2 / (p : ℍ[ℚ]) ^ r, ν * star π / (p : ℍ[ℚ]) ^ r] ∧
      normSq (star π ^ 2 / (p : ℍ[ℚ]) ^ r) = 1 ∧
      normSq (ν * star π / (p : ℍ[ℚ]) ^ r) = (p : ℚ) ^ (-(r : ℤ)) ∧
      height p (((ε : hurwitz) : ℍ[ℚ]) * π ^ u * star π ^ w) = r * (u + w) ∧
      F.readout () ⟨p, r, π, ν, ε, u⟩ w =
          ((u + (u + w) * (u + w + 1) / 2 : ℕ) : ℕ∞)

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro law
  exact ENat.natCast_ne_top _ (law datum (by norm_num) 1 0 0).2.2.2.2.symm

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨5, 1, splitElement, splitUnit, 1, 0⟩, 0, 1, fun h => ?_⟩
  have h0 := (haltingTime_quadratic datum (by norm_num) 1 0 0).2.2.2.2
  have h1 := (haltingTime_quadratic datum (by norm_num) 1 0 1).2.2.2.2
  exact absurd (Nat.cast_injective ((h0.symm.trans h).trans h1)) (by decide)

noncomputable def source : Registration arena (type_of% @haltingTime_quadratic) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@haltingTime_quadratic, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@haltingTime_quadratic)
    (Realization signature) Unit Unit where
  unitName := .str ``haltingTime_quadratic "__information_unit"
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
    (realize signature (fun _ q w =>
      haltingTime
      (step [star q.2.2.1 ^ 2 / (q.1 : ℍ[ℚ]) ^ q.2.1,
        q.2.2.2.1 * star q.2.2.1 / (q.1 : ℍ[ℚ]) ^ q.2.1])
      (((q.2.2.2.2.1 : hurwitz) : ℍ[ℚ]) * q.2.2.1 ^ q.2.2.2.2.2 * star q.2.2.1 ^ w))
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.SinglePrimeQuaternion.QuadraticTimes
    definition := none
    coordinates := #[0, 1, 2, 3, 6, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "arg",
        "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end HaltingTimeQuadratic

namespace ExistsProgramWithoutLinearBound

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ _ : ℍ[ℚ], ℍ[ℚ]) (fun _ => ℍ[ℚ]) (fun _ => ℕ∞)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ q Ψ => haltingTime (step [q.1, q.2]) Ψ) (fun e => nomatch e)

/-- Every program is declared to run forever. -/
private def rejected : Realization signature :=
  realize signature (fun _ _ _ => ⊤) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law F := ∀ {p : ℕ} (_ : p.Prime) (_ : p ≠ 2),
    ∃ (r : ℕ) (q₁ q₂ : ℍ[ℚ]), (r = 1 ∨ r = 2) ∧ IsProgram p [q₁, q₂] ∧ normSq q₁ = 1 ∧
      normSq q₂ = (p : ℚ) ^ (-(r : ℤ)) ∧
      (∀ n : ℕ, ∃ Ψ ∈ hurwitz, Ψ ≠ 0 ∧ height p Ψ = r * n ∧
        F.readout () ⟨q₁, q₂⟩ Ψ = ((n * (n + 3) / 2 : ℕ) : ℕ∞)) ∧
      ∀ C : ℝ, ∃ Ψ ∈ hurwitz, Ψ ≠ 0 ∧ ∃ T : ℕ, haltingTime (step [q₁, q₂]) Ψ = T ∧
        C * (1 + height p Ψ) < T

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro law
  obtain ⟨_, _, _, _, _, _, _, h, _⟩ := law (p := 3) (by norm_num) (by norm_num)
  obtain ⟨_, _, _, _, h⟩ := h 0
  exact ENat.natCast_ne_top _ h.symm

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  exact ⟨⟨1, 1⟩, 1, quarter, haltingTime_ones_ne [1] (by simp)⟩

noncomputable def source : Registration arena (type_of% @exists_program_without_linear_bound) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_program_without_linear_bound, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_program_without_linear_bound)
    (Realization signature) Unit Unit where
  unitName := .str ``exists_program_without_linear_bound "__information_unit"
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
    (realize signature (fun _ q Ψ => haltingTime (step [q.1, q.2]) Ψ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.SinglePrimeQuaternion.QuadraticTimes
    definition := none
    coordinates := #[4, 5]
    readouts := #[{
      path := #["body", "body", "body", "arg", "body", "arg", "body", "arg", "body", "arg",
        "arg", "arg", "arg", "fn", "arg", "body", "arg", "body", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ExistsProgramWithoutLinearBound

end Reg.D5.S0.Computability.SinglePrimeQuaternion.QuadraticTimes
