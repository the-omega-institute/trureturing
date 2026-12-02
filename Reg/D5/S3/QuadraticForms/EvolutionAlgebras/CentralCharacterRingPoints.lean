import D5.S3.QuadraticForms.EvolutionAlgebras.CentralCharacterRingPoints
import Reg.D5.S3.QuadraticForms.EvolutionAlgebras.ConstantSchemeNecessity

/-! Source-bound observation of the central subgroup order in the universality criterion. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.QuadraticForms.EvolutionAlgebras.CentralCharacterRingPoints
open _root_.D5.S3.QuadraticForms.EvolutionAlgebras.ConstantSchemeNecessity (HasConstantPoints)
open _root_.D5.S3.QuadraticForms.EvolutionAlgebras.PairedDigraphRingPoints (Aut)

namespace Reg.D5.S3.QuadraticForms.EvolutionAlgebras.CentralCharacterRingPoints

open Reg.D5.S3.QuadraticForms.EvolutionAlgebras.ConstantSchemeNecessity (signature actual rejected)

universe u v

noncomputable section

abbrev arena : Arena where
  signature := signature
  Law A := ∀ {K : Type u} [Field K] {H : Type v} [Group H] [Fintype H]
    {n : ℕ} (_hn : n ≠ 0),
    (∃ (ι : Type v) (_ : Fintype ι) (_ : DecidableEq ι) (_ : Nonempty ι)
      (μ : MultilinearMap K (fun _ : Fin (n + 1) => ι → K) (ι → K))
      (ρ : H →* Aut μ), Function.Injective ρ ∧ HasConstantPoints μ ρ) ↔
    (∃ ζ : K, IsPrimitiveRoot ζ n ∧
      ∃ C : Subgroup H, C ≤ Subgroup.center H ∧ IsCyclic C ∧ Nat.card C = A.readout () () n)

private theorem rejectedLaw : ¬ arena.{u,v}.Law rejected := by
  intro h
  let K := ULift.{u} ℚ
  let H := PUnit.{v + 1}
  have hreal := (constant_points_iff (K := K) (H := H) one_ne_zero).mpr
    ⟨1, IsPrimitiveRoot.one, ⊥, bot_le, inferInstance, by simp⟩
  obtain ⟨_, _, C, _, _, hC⟩ := (h (K := K) (H := H) one_ne_zero).mp hreal
  exact (Nat.ne_of_gt (Nat.card_pos (α := C))) hC

def evidence : Registration arena.{u,v} (type_of% @constant_points_iff.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@constant_points_iff.{u,v}, rejected, rejectedLaw.{u,v}⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.{u,v}.Law
    actual rejected rejectedLaw.{u,v}
  dependence := fun _ => ⟨(), 0, 1, Nat.zero_ne_one⟩

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@constant_points_iff.{u,v}) (Realization signature) Type Unit where
  unitName :=
    `D5.S3.QuadraticForms.EvolutionAlgebras.CentralCharacterRingPoints.constant_points_iff |>.str
      "__information_unit"
  realizationName := ``evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨evidence.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuadraticForms.EvolutionAlgebras.CentralCharacterRingPoints
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "body", "arg", "arg", "body", "arg", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.QuadraticForms.EvolutionAlgebras.CentralCharacterRingPoints
