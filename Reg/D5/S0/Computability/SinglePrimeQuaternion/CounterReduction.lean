import D5.S0.Computability.SinglePrimeQuaternion.CounterReduction
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observations of split quaternions, of their monomials and of halting times. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S0.Computability.SinglePrimeQuaternion.CounterReduction

open scoped Quaternion
open Quaternion (normSq)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.D5.S0.Computability.SinglePrimeQuaternion.Machine
open _root_.D5.S0.Computability.SinglePrimeQuaternion.CounterReduction

/-- The quaternion `1 + 2 i` of norm `5`. -/
def splitElement : ℍ[ℚ] := ⟨((1 : ℤ) : ℚ), ((2 : ℤ) : ℚ), ((0 : ℤ) : ℚ), 0⟩

/-- The unit `k`, which exchanges `1 + 2 i` and its conjugate. -/
def splitUnit : ℍ[ℚ] := ⟨0, 0, 0, 1⟩

theorem datum : SplitDatum 5 1 splitElement splitUnit :=
  splitDatum_of_coords (by norm_num) (by norm_num) one_pos (by norm_num) (by norm_num)
    (Or.inr (Or.inr rfl))

namespace SplitDatumOfCoords

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ _ : ℤ, ℤ) (fun _ => ℤ) (fun _ => ℍ[ℚ])

private noncomputable def actual : Realization signature :=
  realize signature (fun _ p a₂ => ⟨p.1, p.2, a₂, 0⟩) (fun e => nomatch e)

/-- The split quaternion is replaced by zero. -/
private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law F := ∀ {p r : ℕ} (_ : p.Prime) (_ : p ≠ 2) (_ : 0 < r) {a₀ a₁ a₂ : ℤ}
      (_ : a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 = (p : ℤ) ^ r) (_ : ¬(p : ℤ) ∣ a₀) {ν : ℍ[ℚ]}
      (_ : ν = ⟨0, 1, 0, 0⟩ ∧ a₁ = 0 ∨ ν = ⟨0, 0, 1, 0⟩ ∧ a₂ = 0 ∨ ν = ⟨0, 0, 0, 1⟩),
    SplitDatum p r (F.readout () ⟨a₀, a₁⟩ a₂) ν

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro law
  have D := law (p := 5) (r := 1) (by norm_num) (by norm_num) one_pos (a₀ := 1) (a₁ := 2)
    (a₂ := 0) (by norm_num) (by norm_num) (Or.inr (Or.inr rfl))
  have h : normSq (0 : ℍ[ℚ]) = ((5 : ℕ) : ℚ) ^ 1 := D.normSq_eq
  norm_num at h

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨0, 0⟩, 0, 1, fun h => ?_⟩
  have h' := congrArg QuaternionAlgebra.imJ h
  simp [actual, realize] at h'

noncomputable def source : Registration arena (type_of% @splitDatum_of_coords) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@splitDatum_of_coords, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@splitDatum_of_coords)
    (Realization signature) Unit Unit where
  unitName := .str ``splitDatum_of_coords "__information_unit"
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
    (realize signature (fun _ p a₂ => ⟨p.1, p.2, a₂, 0⟩) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.SinglePrimeQuaternion.CounterReduction
    definition := none
    coordinates := #[5, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SplitDatumOfCoords

namespace ExistsSplitDatum

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ _ : ℤ, ℤ) (fun _ => ℤ) (fun _ => ℍ[ℚ])

private noncomputable def actual : Realization signature :=
  realize signature (fun _ p a₂ => ⟨p.1, p.2, a₂, 0⟩) (fun e => nomatch e)

/-- The split quaternion is replaced by zero. -/
private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law F := ∀ {p : ℕ} (_ : p.Prime) (_ : p ≠ 2),
    ∃ (a₀ a₁ a₂ : ℤ) (r : ℕ), (r = 1 ∨ r = 2) ∧ a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 = (p : ℤ) ^ r ∧
      ¬(p : ℤ) ∣ a₀ ∧ ¬(a₁ = 0 ∧ a₂ = 0) ∧ SplitDatum p r (F.readout () ⟨a₀, a₁⟩ a₂) ⟨0, 0, 0, 1⟩

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro law
  obtain ⟨_, _, _, r, _, _, _, _, D⟩ := law (p := 3) (by norm_num) (by norm_num)
  have h : normSq (0 : ℍ[ℚ]) = ((3 : ℕ) : ℚ) ^ r := D.normSq_eq
  rw [map_zero] at h
  exact pow_ne_zero r (by norm_num) h.symm

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨0, 0⟩, 0, 1, fun h => ?_⟩
  have h' := congrArg QuaternionAlgebra.imJ h
  simp [actual, realize] at h'

noncomputable def source : Registration arena (type_of% @exists_splitDatum) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_splitDatum, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_splitDatum)
    (Realization signature) Unit Unit where
  unitName := .str ``exists_splitDatum "__information_unit"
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
    (realize signature (fun _ p a₂ => ⟨p.1, p.2, a₂, 0⟩) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.SinglePrimeQuaternion.CounterReduction
    definition := none
    coordinates := #[3, 4]
    readouts := #[{
      path := #["body", "body", "body", "arg", "body", "arg", "body", "arg", "body", "arg",
        "body", "arg", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ExistsSplitDatum

namespace SplitDatumMemHurwitzIff

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ _ : ℍ[ℚ], ℤ) (fun _ => ℤ) (fun _ => ℍ[ℚ])

private noncomputable def actual : Realization signature :=
  realize signature (fun _ q t => q.1 ^ q.2 * star q.1 ^ t) (fun e => nomatch e)

/-- Every monomial is replaced by zero. -/
private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law F := ∀ {p r : ℕ} {π ν : ℍ[ℚ]} (_ : SplitDatum p r π ν) (_ : p.Prime) (s t : ℤ),
    F.readout () ⟨π, s⟩ t ∈ hurwitz ↔ 0 ≤ s ∧ 0 ≤ t

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro law
  have h := ((law datum (by norm_num) (-1) 0).1 hurwitz.zero_mem).1
  omega

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨0, 0⟩, 0, 1, fun h => ?_⟩
  have h' : (0 : ℍ[ℚ]) ^ (0 : ℤ) * star 0 ^ (0 : ℤ) = 0 ^ (0 : ℤ) * star 0 ^ (1 : ℤ) := h
  simp at h'

noncomputable def source : Registration arena (type_of% @splitDatum_mem_hurwitz_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@splitDatum_mem_hurwitz_iff, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@splitDatum_mem_hurwitz_iff)
    (Realization signature) Unit Unit where
  unitName := .str ``splitDatum_mem_hurwitz_iff "__information_unit"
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
    (realize signature (fun _ q t => q.1 ^ q.2 * star q.1 ^ t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.SinglePrimeQuaternion.CounterReduction
    definition := none
    coordinates := #[2, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg",
        "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SplitDatumMemHurwitzIff

namespace HaltingTimeEqCounter

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ _ : ℍ[ℚ], Σ _ : ℍ[ℚ], Σ _ : List (Bool × ℤ × ℤ), Σ _ : hurwitzˣ, ℕ)
    (fun _ => ℕ) (fun _ => ℕ∞)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ q w =>
    haltingTime (step (q.2.2.1.map (ruleOf q.1 q.2.1)))
      (((q.2.2.2.1 : hurwitz) : ℍ[ℚ]) * q.1 ^ q.2.2.2.2 * star q.1 ^ w))
    (fun e => nomatch e)

/-- Every program is declared to run forever. -/
private def rejected : Realization signature :=
  realize signature (fun _ _ _ => ⊤) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law F := ∀ {p r : ℕ} {π ν : ℍ[ℚ]} (_ : SplitDatum p r π ν) (_ : p.Prime)
      (L : List (Bool × ℤ × ℤ)) (ε : hurwitzˣ) (u w : ℕ),
    IsProgram p (L.map (ruleOf π ν)) ∧
      (∀ c, normSq (ruleOf π ν c) = (p : ℚ) ^ ((r : ℤ) * (c.2.1 + c.2.2))) ∧
      height p (((ε : hurwitz) : ℍ[ℚ]) * π ^ u * star π ^ w) = r * (u + w) ∧
      F.readout () ⟨π, ν, L, ε, u⟩ w =
        haltingTime (counterStep L) ((u : ℤ), (w : ℤ))

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro law
  have h := (law datum (by norm_num) [] 1 0 0).2.2.2
  rw [haltingTime_eq] at h
  exact (by simp : (⊤ : ℕ∞) ≠ 0) h

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨splitElement, splitUnit, [(false, 0, -1)], 1, 0⟩, 0, 1, fun h => ?_⟩
  have h0 := (haltingTime_eq_counter datum (by norm_num) [(false, 0, -1)] 1 0 0).2.2.2
  have h1 := (haltingTime_eq_counter datum (by norm_num) [(false, 0, -1)] 1 0 1).2.2.2
  have c0 : haltingTime (counterStep [(false, 0, -1)]) (((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ)) = 0 := by
    rw [haltingTime_eq, show counterStep [(false, 0, -1)] (((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ)) = none by
      decide]
    rfl
  have c1 : haltingTime (counterStep [(false, 0, -1)]) (((0 : ℕ) : ℤ), ((1 : ℕ) : ℤ)) = 1 := by
    rw [haltingTime_eq, show counterStep [(false, 0, -1)] (((0 : ℕ) : ℤ), ((1 : ℕ) : ℤ)) =
      some (((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ)) by decide, Option.elim_some, c0, zero_add]
  exact zero_ne_one (α := ℕ∞) (((h0.trans c0).symm.trans h).trans (h1.trans c1))

noncomputable def source : Registration arena (type_of% @haltingTime_eq_counter) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@haltingTime_eq_counter, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@haltingTime_eq_counter)
    (Realization signature) Unit Unit where
  unitName := .str ``haltingTime_eq_counter "__information_unit"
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
      haltingTime (step (q.2.2.1.map (ruleOf q.1 q.2.1)))
      (((q.2.2.2.1 : hurwitz) : ℍ[ℚ]) * q.1 ^ q.2.2.2.2 * star q.1 ^ w))
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.SinglePrimeQuaternion.CounterReduction
    definition := none
    coordinates := #[2, 3, 6, 7, 8]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end HaltingTimeEqCounter

end Reg.D5.S0.Computability.SinglePrimeQuaternion.CounterReduction
