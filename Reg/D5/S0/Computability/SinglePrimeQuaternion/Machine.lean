import D5.S0.Computability.SinglePrimeQuaternion.Machine
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observations of halting times, of lattice coordinates and of real parts. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S0.Computability.SinglePrimeQuaternion.Machine

open scoped Quaternion
open Quaternion (normSq)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.D5.S0.Computability.SinglePrimeQuaternion.Machine

universe u v

/-- The partial map on two states that halts at `false` and sends `true` to `false`. -/
private def drop (b : ULift.{u} Bool) : Option (ULift.{u} Bool) :=
  if b.down then some ⟨false⟩ else none

private theorem haltingTime_drop_ne :
    haltingTime drop.{u} ⟨false⟩ ≠ haltingTime drop.{u} ⟨true⟩ := by
  have h0 : haltingTime drop.{u} ⟨false⟩ = 0 := by
    rw [haltingTime_eq]
    rfl
  have h1 : haltingTime drop.{u} ⟨true⟩ = 1 := by
    rw [haltingTime_eq]
    change haltingTime drop.{u} ⟨false⟩ + 1 = 1
    rw [h0, zero_add]
  rw [h0, h1]
  exact zero_ne_one

/-- The quaternion `1 / 4`, which lies outside the Hurwitz order. -/
noncomputable def quarter : ℍ[ℚ] := ⟨1 / 4, 0, 0, 0⟩

theorem quarter_not_mem : quarter ∉ hurwitz := by
  intro h
  obtain ⟨n, hn⟩ := (hurwitz_integral h).2.1
  have h1 : (1 : ℚ) = 16 * n := by
    rw [← hn, Quaternion.normSq_def', quarter]
    norm_num
  have h2 : (1 : ℕ) = 16 * n := by exact_mod_cast h1
  omega

/-- A program all of whose rules are `1` runs forever from `1` and halts at once at `1 / 4`. -/
theorem haltingTime_ones_ne (Q : List ℍ[ℚ]) (hQ : ∀ q ∈ Q, q = 1) :
    haltingTime (step (1 :: Q)) 1 ≠ haltingTime (step (1 :: Q)) quarter := by
  have h1 : step (1 :: Q) 1 = some 1 := by simp [step, hurwitz.one_mem]
  have h2 : step (1 :: Q) quarter = none := by
    simp only [step, Option.map_eq_none_iff, List.find?_eq_none]
    intro q hq
    obtain rfl : q = 1 := (List.mem_cons.1 hq).elim id (hQ q)
    simpa using quarter_not_mem
  intro h
  have h3 : haltingTime (step (1 :: Q)) quarter = 0 := by
    rw [haltingTime_eq, h2]
    rfl
  have h4 := haltingTime_eq (step (1 :: Q)) 1
  rw [h1, Option.elim_some, h, h3] at h4
  simp at h4

namespace HaltingTimeEq

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ α : Type u, (α → Option α)) (fun p => p.1) (fun _ => ℕ∞)

private noncomputable def actual : Realization signature.{u} :=
  realize signature (fun _ p a => haltingTime p.2 a) (fun e => nomatch e)

/-- Every partial map is declared to run forever. -/
private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => ⊤) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law F := ∀ {α : Type u} (f : α → Option α) (a : α),
    F.readout () ⟨α, f⟩ a = (f a).elim 0 fun b => haltingTime f b + 1

private theorem rejected_fails : ¬ arena.{u}.Law rejected := by
  intro law
  have h := law (fun _ : PUnit.{u + 1} => none) PUnit.unit
  exact (by simp : (⊤ : ℕ∞) ≠ 0) h

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  exact ⟨⟨ULift.{u} Bool, drop⟩, ⟨false⟩, ⟨true⟩, haltingTime_drop_ne⟩

noncomputable def source : Registration arena.{u} (type_of% @haltingTime_eq.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@haltingTime_eq.{u}, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@haltingTime_eq.{u})
    (Realization signature.{u}) Unit Unit where
  unitName := .str ``haltingTime_eq "__information_unit"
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
    (realize signature (fun _ p a => haltingTime p.2 a) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.SinglePrimeQuaternion.Machine
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end HaltingTimeEq

namespace HaltingTimeCongr

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ α : Type u, (α → Option α)) (fun p => p.1) (fun _ => ℕ∞)

private noncomputable def actual : Realization signature.{u} :=
  realize signature (fun _ p a => haltingTime p.2 a) (fun e => nomatch e)

/-- The first of the two partial maps is declared to run forever. -/
private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => ⊤) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law F := ∀ {α : Type u} {β : Type v} {f : α → Option α} {g : β → Option β} {R : α → β → Prop}
      (_ : ∀ a b, R a b → Option.Rel R (f a) (g b)) {a : α} {b : β} (_ : R a b),
    (∀ n, Option.Rel R (run f n a) (run g n b)) ∧ F.readout () ⟨α, f⟩ a = haltingTime g b

private theorem rejected_fails : ¬ arena.{u, v}.Law rejected := by
  intro law
  have h := (law (f := fun _ : PUnit.{u + 1} => none) (g := fun _ : PUnit.{v + 1} => none)
    (R := fun _ _ => True) (fun _ _ _ => .none) (a := PUnit.unit) (b := PUnit.unit) trivial).2
  rw [haltingTime_eq] at h
  exact (by simp : (⊤ : ℕ∞) ≠ 0) h

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  exact ⟨⟨ULift.{u} Bool, drop⟩, ⟨false⟩, ⟨true⟩, haltingTime_drop_ne⟩

noncomputable def source : Registration arena.{u, v} (type_of% @haltingTime_congr.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@haltingTime_congr.{u, v}, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@haltingTime_congr.{u, v})
    (Realization signature.{u}) Unit Unit where
  unitName := .str ``haltingTime_congr "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨source.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature (fun _ p a => haltingTime p.2 a) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.SinglePrimeQuaternion.Machine
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "arg",
        "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end HaltingTimeCongr

namespace MemHurwitzIff

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ _ : ℤ, Σ _ : ℤ, ℤ) (fun _ => ℤ) (fun _ => ℍ[ℚ])

private noncomputable def actual : Realization signature :=
  realize signature (fun _ p c =>
    ⟨p.1 / 2, p.1 / 2 + p.2.1, p.1 / 2 + p.2.2, p.1 / 2 + c⟩)
    (fun e => nomatch e)

/-- The lattice is replaced by the zero quaternion alone. -/
private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law F := ∀ {x : ℍ[ℚ]},
    x ∈ hurwitz ↔
    ∃ n a b c : ℤ, x = F.readout () ⟨n, a, b⟩ c

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro law
  obtain ⟨_, _, _, _, h⟩ := (law (x := 1)).1 hurwitz.one_mem
  exact one_ne_zero (α := ℍ[ℚ]) h

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨0, 0, 0⟩, 0, 1, fun h => ?_⟩
  have h' := congrArg QuaternionAlgebra.imK h
  simp [actual, realize] at h'

noncomputable def source : Registration arena (type_of% @mem_hurwitz_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@mem_hurwitz_iff, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mem_hurwitz_iff)
    (Realization signature) Unit Unit where
  unitName := .str ``mem_hurwitz_iff "__information_unit"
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
    (realize signature (fun _ p c =>
      ⟨p.1 / 2, p.1 / 2 + p.2.1, p.1 / 2 + p.2.2, p.1 / 2 + c⟩)
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.SinglePrimeQuaternion.Machine
    definition := none
    coordinates := #[1, 2, 3]
    readouts := #[{
      path := #["body", "arg", "arg", "body", "arg", "body", "arg", "body", "arg", "body", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end MemHurwitzIff

namespace HurwitzIntegral

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Unit) (fun _ => ℍ[ℚ]) (fun _ => ℚ)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ _ x => 2 * x.re) (fun e => nomatch e)

/-- Every doubled real part is replaced by one half. -/
private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1 / 2) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law F := ∀ {x : ℍ[ℚ]} (_ : x ∈ hurwitz),
    star x ∈ hurwitz ∧ (∃ n : ℕ, normSq x = n) ∧ ∃ t : ℤ, F.readout () () x = t

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro law
  obtain ⟨t, ht⟩ := (law hurwitz.zero_mem).2.2
  have h : (1 : ℚ) = 2 * t := by
    have h' : (1 / 2 : ℚ) = t := ht
    linarith
  have h2 : (1 : ℤ) = 2 * t := by exact_mod_cast h
  omega

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  change 2 * (0 : ℍ[ℚ]).re ≠ 2 * (1 : ℍ[ℚ]).re
  simp

noncomputable def source : Registration arena (type_of% @hurwitz_integral) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@hurwitz_integral, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@hurwitz_integral)
    (Realization signature) Unit Unit where
  unitName := .str ``hurwitz_integral "__information_unit"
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
    (realize signature (fun _ _ x => 2 * x.re) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.SinglePrimeQuaternion.Machine
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "arg", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end HurwitzIntegral

end Reg.D5.S0.Computability.SinglePrimeQuaternion.Machine
