import D5.S0.Computability.SinglePrimeQuaternion.PrimeTwo
import LeanInformationAuditInterface.Contract.Registration
import Reg.D5.S0.Computability.SinglePrimeQuaternion.Machine
import Reg.Support.UniverseSingleReadout

/-! Observations of integral norms and of halting times at the prime two. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S0.Computability.SinglePrimeQuaternion.PrimeTwo

open scoped Quaternion
open Quaternion (normSq)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.D5.S0.Computability.SinglePrimeQuaternion.Machine
open _root_.D5.S0.Computability.SinglePrimeQuaternion.PrimeTwo
open _root_.Reg.D5.S0.Computability.SinglePrimeQuaternion.Machine
  (quarter haltingTime_ones_ne)

namespace MemHurwitzIffNormSq

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Unit) (fun _ => ℤ) (fun _ => ℚ)

/-- The values of the norm that are admitted: the integers inside the rational numbers. -/
private def actual : Realization signature :=
  realize signature (fun _ _ n => (n : ℚ)) (fun e => nomatch e)

/-- Only the norm zero is admitted. -/
private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law F := ∀ {x : ℍ[ℚ]} (_ : x ∈ hurwitzAway 2),
    x ∈ hurwitz ↔ ∃ n : ℤ, normSq x = F.readout () () n

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro law
  obtain ⟨_, h⟩ := (law (hurwitzAway 2).one_mem).1 hurwitz.one_mem
  have h1 : normSq (1 : ℍ[ℚ]) = 0 := h
  simp at h1

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  exact ⟨(), 0, 1, fun h => zero_ne_one (Int.cast_injective (α := ℚ) h)⟩

noncomputable def source : Registration arena (type_of% @mem_hurwitz_iff_normSq) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@mem_hurwitz_iff_normSq, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mem_hurwitz_iff_normSq)
    (Realization signature) Unit Unit where
  unitName := .str ``mem_hurwitz_iff_normSq "__information_unit"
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
    (realize signature (fun _ _ n => (n : ℚ)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.SinglePrimeQuaternion.PrimeTwo
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end MemHurwitzIffNormSq

namespace HaltingTimeTwo

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (List ℍ[ℚ]) (fun _ => ℍ[ℚ]) (fun _ => ℕ∞)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ Q Ψ => haltingTime (step Q) Ψ) (fun e => nomatch e)

/-- Every program is declared to run forever. -/
private def rejected : Realization signature :=
  realize signature (fun _ _ _ => ⊤) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law F := ∀ {Q : List ℍ[ℚ]} (_ : IsProgram 2 Q) {Ψ : ℍ[ℚ]} (_ : Ψ ∈ hurwitz) (_ : Ψ ≠ 0),
    (∀ q ∈ Q, Ψ * q ∈ hurwitz ↔ 0 ≤ height 2 Ψ + height 2 q) ∧
      (F.readout () Q Ψ ≠ ⊤ ↔ ∀ q ∈ Q, height 2 q < 0) ∧
      (haltingTime (step Q) Ψ ≠ ⊤ → haltingTime (step Q) Ψ ≤ ((height 2 Ψ).toNat : ℕ∞))

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro law
  exact (law (Q := []) (by simp [IsProgram]) hurwitz.one_mem one_ne_zero).2.1.2 (by simp) rfl

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  exact ⟨[1], 1, quarter, haltingTime_ones_ne [] (by simp)⟩

noncomputable def source : Registration arena (type_of% @haltingTime_two) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@haltingTime_two, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@haltingTime_two)
    (Realization signature) Unit Unit where
  unitName := .str ``haltingTime_two "__information_unit"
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
    (realize signature (fun _ Q Ψ => haltingTime (step Q) Ψ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.SinglePrimeQuaternion.PrimeTwo
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "fn", "arg", "fn", "arg", "fn",
        "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end HaltingTimeTwo

namespace ExistsComputableHaltingTwo

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (List ((ℤ × ℤ × ℤ × ℤ) × ℕ)) (fun _ => ℍ[ℚ]) (fun _ => ℕ∞)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ L Ψ => haltingTime (step (L.map dyadic)) Ψ) (fun e => nomatch e)

/-- Halting is made to depend on the reduced norm of the start. -/
private noncomputable def rejected : Realization signature :=
  realize signature (fun _ _ Ψ => if normSq Ψ = 1 then 0 else ⊤) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law F :=
    (∀ x ∈ hurwitzAway 2, ∃ d, dyadic d = x) ∧
    ∃ f : List ((ℤ × ℤ × ℤ × ℤ) × ℕ) → Bool, Computable f ∧
      ∀ L, IsProgram 2 (L.map dyadic) → ∀ Ψ ∈ hurwitz, Ψ ≠ 0 →
        (f L = true ↔ F.readout () L Ψ ≠ ⊤)

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro law
  obtain ⟨-, f, -, h⟩ := law
  have h1 := h [] (by simp [IsProgram]) 1 hurwitz.one_mem one_ne_zero
  have h2 := h [] (by simp [IsProgram]) ⟨2, 0, 0, 0⟩ (Or.inl ⟨2, 0, 0, 0, by ext <;> simp⟩)
    fun h => by simpa using congrArg QuaternionAlgebra.re h
  have h3 : f [] = true := h1.2 (by simp [rejected, realize])
  have h4 := h2.1 h3
  norm_num [rejected, realize, Quaternion.normSq_def'] at h4

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨[((1, 0, 0, 0), 0)], 1, quarter, ?_⟩
  have h : [((1, 0, 0, 0), 0)].map dyadic = [1] := by
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    ext <;> simp [dyadic]
  change haltingTime (step ([((1, 0, 0, 0), 0)].map dyadic)) 1 ≠
    haltingTime (step ([((1, 0, 0, 0), 0)].map dyadic)) quarter
  rw [h]
  exact haltingTime_ones_ne [] (by simp)

noncomputable def source : Registration arena (type_of% @exists_computable_halting_two) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_computable_halting_two, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_computable_halting_two)
    (Realization signature) Unit Unit where
  unitName := .str ``exists_computable_halting_two "__information_unit"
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
    (realize signature (fun _ L Ψ => haltingTime (step (L.map dyadic)) Ψ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.SinglePrimeQuaternion.PrimeTwo
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["arg", "arg", "body", "arg", "body", "body", "body", "body", "body", "arg", "fn",
        "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ExistsComputableHaltingTwo

end Reg.D5.S0.Computability.SinglePrimeQuaternion.PrimeTwo
