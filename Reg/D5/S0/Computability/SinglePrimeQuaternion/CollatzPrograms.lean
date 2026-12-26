import D5.S0.Computability.SinglePrimeQuaternion.CollatzPrograms
import LeanInformationAuditInterface.Contract.Registration
import Reg.D5.S0.Computability.SinglePrimeQuaternion.CounterReduction
import Reg.D5.S0.Computability.SinglePrimeQuaternion.Machine
import Reg.Support.UniverseSingleReadout

/-! Observations of halting times of the programs that run Collatz maps. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S0.Computability.SinglePrimeQuaternion.CollatzPrograms

open scoped Quaternion
open Quaternion (normSq)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.D5.S0.Computability.SinglePrimeQuaternion.Machine
open _root_.D5.S0.Computability.SinglePrimeQuaternion.CounterReduction
open _root_.D5.S0.Computability.SinglePrimeQuaternion.CollatzPrograms
open _root_.Reg.D5.S0.Computability.SinglePrimeQuaternion.Machine (quarter haltingTime_ones_ne)
open _root_.Reg.D5.S0.Computability.SinglePrimeQuaternion.CounterReduction
  (splitElement splitUnit datum)

namespace HaltingTimeCollatz

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ _ : ℍ[ℚ], Σ _ : ℍ[ℚ], Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ → ℕ, hurwitzˣ)
    (fun _ => ℕ) (fun _ => ℕ∞)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ q X =>
    haltingTime
      (step (collatzProgram q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1))
      (((q.2.2.2.2.2.2 : hurwitz) : ℍ[ℚ]) * q.1 ^ X))
    (fun e => nomatch e)

/-- The program is declared to run forever. -/
private def rejected : Realization signature :=
  realize signature (fun _ _ _ => ⊤) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law F := ∀ {p r : ℕ} {π ν : ℍ[ℚ]} (_ : SplitDatum p r π ν) (_ : p.Prime) {d : ℕ} (_ : 0 < d)
      (A ρ₀ : ℕ) (b : ℕ → ℕ) (ε : hurwitzˣ) (X : ℕ),
    IsProgram p (collatzProgram π ν d A ρ₀ b) ∧
      normSq (π ^ (-(d : ℤ)) * star π ^ A) = (p : ℚ) ^ ((r : ℤ) * (A - d)) ∧
      (∀ ρ : ℕ, normSq (ν * π ^ b ρ * star π ^ (-(ρ : ℤ))) = (p : ℚ) ^ ((r : ℤ) * (b ρ - ρ))) ∧
      (F.readout () ⟨π, ν, d, A, ρ₀, b, ε⟩ X ≠ ⊤ ↔
        ∃ n, (collatzMap d A b)^[n] X % d < ρ₀) ∧
      ∀ n, (∀ t < n, ρ₀ ≤ (collatzMap d A b)^[t] X % d) → (collatzMap d A b)^[n] X % d < ρ₀ →
        haltingTime (step (collatzProgram π ν d A ρ₀ b)) (((ε : hurwitz) : ℍ[ℚ]) * π ^ X) =
          ((∑ t ∈ Finset.range n, ((collatzMap d A b)^[t] X / d + 1) +
            (collatzMap d A b)^[n] X / d : ℕ) : ℕ∞)

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro law
  exact (law datum (by norm_num) one_pos 0 1 (fun _ => 0) 1 0).2.2.2.1.2
    ⟨0, Nat.mod_lt _ one_pos⟩ rfl

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨splitElement, splitUnit, 1, 0, 1, fun _ => 0, 1⟩, 0, 1, fun h => ?_⟩
  have e := fun X => (haltingTime_collatz datum (by norm_num) one_pos 0 1 (fun _ => 0) 1 X).2.2.2.2
    0 (fun _ h => absurd h (Nat.not_lt_zero _)) (Nat.mod_lt _ one_pos)
  exact absurd (Nat.cast_injective (((e 0).symm.trans h).trans (e 1))) (by simp)

noncomputable def source : Registration arena (type_of% @haltingTime_collatz) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@haltingTime_collatz, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@haltingTime_collatz)
    (Realization signature) Unit Unit where
  unitName := .str ``haltingTime_collatz "__information_unit"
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
    (realize signature (fun _ q X =>
      haltingTime
      (step (collatzProgram q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1))
      (((q.2.2.2.2.2.2 : hurwitz) : ℍ[ℚ]) * q.1 ^ X))
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.SinglePrimeQuaternion.CollatzPrograms
    definition := none
    coordinates := #[2, 3, 6, 8, 9, 10, 11]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "arg", "arg", "arg", "fn", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 12
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end HaltingTimeCollatz

namespace HaltingTimePower

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ _ : ℍ[ℚ], Σ _ : ℍ[ℚ], Σ _ : ℕ, hurwitzˣ) (fun _ => ℕ) (fun _ => ℕ∞)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ q n =>
    haltingTime
      (step [q.1 ^ (-2 : ℤ) * star q.1 ^ q.2.2.1,
        q.2.1 * q.1 ^ (q.2.2.1 - 1) * star q.1 ^ (-1 : ℤ)])
      (((q.2.2.2 : hurwitz) : ℍ[ℚ]) * q.1 ^ (2 ^ n - 1)))
    (fun e => nomatch e)

/-- The program is declared to run forever. -/
private def rejected : Realization signature :=
  realize signature (fun _ _ _ => ⊤) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law F := ∀ {p r : ℕ} {π ν : ℍ[ℚ]} (_ : SplitDatum p r π ν) (_ : p.Prime) {A : ℕ} (_ : Odd A)
      (ε : hurwitzˣ) (n : ℕ),
    IsProgram p [π ^ (-2 : ℤ) * star π ^ A, ν * π ^ (A - 1) * star π ^ (-1 : ℤ)] ∧
      normSq (π ^ (-2 : ℤ) * star π ^ A) = (p : ℚ) ^ ((r : ℤ) * (A - 2)) ∧
      normSq (ν * π ^ (A - 1) * star π ^ (-1 : ℤ)) = (p : ℚ) ^ ((r : ℤ) * (A - 2)) ∧
      height p (((ε : hurwitz) : ℍ[ℚ]) * π ^ (2 ^ n - 1)) = r * (2 ^ n - 1) ∧
      F.readout () ⟨π, ν, A, ε⟩ n =
          ((∑ j ∈ Finset.range n, A ^ j * 2 ^ (n - 1 - j) + (A ^ n - 1) / 2 : ℕ) : ℕ∞) ∧
      (3 ≤ A → ∑ j ∈ Finset.range n, A ^ j * 2 ^ (n - 1 - j) = (A ^ n - 2 ^ n) / (A - 2)) ∧
      ((1 + (height p (((ε : hurwitz) : ℍ[ℚ]) * π ^ (2 ^ n - 1)) : ℝ) / r) ^ Real.logb 2 A - 1) / 2
        ≤ ((∑ j ∈ Finset.range n, A ^ j * 2 ^ (n - 1 - j) + (A ^ n - 1) / 2 : ℕ) : ℝ)

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro law
  exact ENat.natCast_ne_top _ (law datum (by norm_num) odd_one 1 0).2.2.2.2.1.symm

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨splitElement, splitUnit, 1, 1⟩, 0, 1, fun h => ?_⟩
  have e := fun n => (haltingTime_power datum (by norm_num) odd_one 1 n).2.2.2.2.1
  exact absurd (Nat.cast_injective (((e 0).symm.trans h).trans (e 1))) (by simp)

noncomputable def source : Registration arena (type_of% @haltingTime_power) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@haltingTime_power, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@haltingTime_power)
    (Realization signature) Unit Unit where
  unitName := .str ``haltingTime_power "__information_unit"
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
    (realize signature (fun _ q n =>
      haltingTime
      (step [q.1 ^ (-2 : ℤ) * star q.1 ^ q.2.2.1,
        q.2.1 * q.1 ^ (q.2.2.1 - 1) * star q.1 ^ (-1 : ℤ)])
      (((q.2.2.2 : hurwitz) : ℍ[ℚ]) * q.1 ^ (2 ^ n - 1)))
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.SinglePrimeQuaternion.CollatzPrograms
    definition := none
    coordinates := #[2, 3, 6, 8]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "arg", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end HaltingTimePower

namespace ExistsProgramExceedingDegree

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
  Law F := ∀ {p : ℕ} (_ : p.Prime) (_ : p ≠ 2) (γ : ℝ),
    ∃ q₁ q₂ : ℍ[ℚ], IsProgram p [q₁, q₂] ∧ 0 < height p q₁ ∧ 0 < height p q₂ ∧
      ∀ C : ℝ, ∃ Ψ ∈ hurwitz, Ψ ≠ 0 ∧ ∃ T : ℕ, F.readout () ⟨q₁, q₂⟩ Ψ = T ∧
        C * (1 + height p Ψ) ^ γ < T

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro law
  obtain ⟨_, _, _, _, _, h⟩ := law (p := 3) (by norm_num) (by norm_num) 0
  obtain ⟨_, _, _, T, h, _⟩ := h 0
  exact ENat.natCast_ne_top T h.symm

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  exact ⟨⟨1, 1⟩, 1, quarter, haltingTime_ones_ne [1] (by simp)⟩

noncomputable def source : Registration arena (type_of% @exists_program_exceeding_degree) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_program_exceeding_degree, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_program_exceeding_degree)
    (Realization signature) Unit Unit where
  unitName := .str ``exists_program_exceeding_degree "__information_unit"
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
    owner := `D5.S0.Computability.SinglePrimeQuaternion.CollatzPrograms
    definition := none
    coordinates := #[4, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "arg", "body", "arg", "arg",
        "arg", "body", "arg", "body", "arg", "arg", "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ExistsProgramExceedingDegree

end Reg.D5.S0.Computability.SinglePrimeQuaternion.CollatzPrograms
