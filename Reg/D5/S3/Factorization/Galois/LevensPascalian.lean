import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Factorization.Galois.LevensPascalian
import Reg.Support.DependentFamily
import Mathlib.Algebra.Field.ULift

/-! # The sign readout of permutations of ordered root indices -/

namespace Reg.D5.S3.Factorization.Galois.LevensPascalian

open _root_.D5.S3.Factorization.Galois.LevensPascalian
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Matrix

universe u

noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

private abbrev signature : Signature where
  Params := ℕ
  State n := Equiv.Perm (Fin n)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℤˣ
  Anchor := Empty
  finiteAnchor := inferInstance

private def arena : Arena where
  signature := signature
  Law R :=
    ∀ {K : Type u} [Field K] [CharZero K] [Algebra ℚ K]
      {n : ℕ} (r : Fin n → K) (σ : K ≃ₐ[ℚ] K) (π : Equiv.Perm (Fin n)),
      Function.Injective r → (∀ i, σ (r i) = r (π i)) →
      ∀ a : ℚ, (vandermonde r).det ^ 2 = (algebraMap ℚ K a) ^ 2 →
      R.readout () n π = 1

private def intervention : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

private theorem intervention_rejected : ¬ arena.{u}.Law intervention := by
  intro h
  letI : CharZero (ULift.{u} ℚ) :=
    ⟨fun _ _ h => Nat.cast_injective (R := ℚ) (congrArg ULift.down h)⟩
  let r : Fin 0 → ULift.{u} ℚ := Fin.elim0
  have hsign := h r (AlgEquiv.refl : ULift.{u} ℚ ≃ₐ[ℚ] ULift.{u} ℚ) 1
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) 1 (by simp [det_fin_zero])
  change (-1 : ℤˣ) = 1 at hsign
  exact (by decide : (-1 : ℤˣ) ≠ 1) hsign

private def familyRegistration : Registration arena.{u}
    (type_of% (@sign_eq_one_of_vandermonde_sq.{u})) where
  actual := realize signature (fun _ _ π => Equiv.Perm.sign π) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@sign_eq_one_of_vandermonde_sq.{u}, intervention, intervention_rejected⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨intervention, ?_, rfl, intervention_rejected⟩
      intro j h
      change Unit at i j
      exact (h (Subsingleton.elim j i)).elim
    · intro i
      exact nomatch i
  dependence := by
    intro i
    refine ⟨(2 : ℕ), (1 : Equiv.Perm (Fin 2)), Equiv.swap (0 : Fin 2) 1, ?_⟩
    change Equiv.Perm.sign (1 : Equiv.Perm (Fin 2)) ≠ Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1)
    rw [map_one, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
    decide

def registration : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@sign_eq_one_of_vandermonde_sq.{u}) (Realization signature) Unit Unit := {
  unitName := Lean.Name.str
    `Reg.D5.S3.Factorization.Galois.LevensPascalian.sign_eq_one_of_vandermonde_sq "__information_unit"
  realizationName := ``familyRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := true
  realization := .source arena.{u} ⟨familyRegistration.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ π => Equiv.Perm.sign π) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Factorization.Galois.LevensPascalian
    definition := none
    coordinates := #[4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false },
    { name := `relaxedAutoImplicit, value := .bool false }] }

end
end Reg.D5.S3.Factorization.Galois.LevensPascalian
