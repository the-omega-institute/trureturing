import D5.S3.Quantum.Dynamics.CompleteGraphProducts.PartialPrimeDivisor
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The return modulus as a function of real time in the partial-prime criterion. -/

namespace Reg.D5.S3.Quantum.Dynamics.CompleteGraphProducts.PartialPrimeDivisor

open _root_.D5.S3.Quantum.Dynamics.CompleteGraphProducts
open _root_.D5.S3.Quantum.Dynamics.CompleteGraphProducts.PartialPrimeDivisor
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false
noncomputable section

private abbrev Parameters := Σ c : ℕ, Σ l : List ℕ, productVertex c l

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Parameters (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ p t => ‖amplitude (productGraph p.1 p.2.1) p.2.2 t‖)
    (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {a p : ℕ} [Fact p.Prime] (bs : List ℕ), 2 ≤ a →
    (∀ b ∈ bs, 2 ≤ b) → (∀ b ∈ bs, p ∣ b) → (a : ZMod p) ^ 2 ≠ 1 →
    ∃ C : ℝ, 0 < C ∧ ∀ (c : ℕ) (l : List ℕ), (l ++ [c]).Perm (bs ++ [a]) →
      ∀ (u : productVertex c l) (t : ℝ), C ≤ R.readout () ⟨c, l, u⟩ t

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨C, hC, hfloor⟩ := h (a := 2) (p := 5) [] (by decide) (by simp) (by simp) (by decide)
  exact hC.not_ge (hfloor 2 [] (List.Perm.refl _) (0 : Fin 3) 0)

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨2, [], (0 : Fin 3)⟩, 0, Real.pi, ?_⟩
  change ‖amplitude (complete 2) 0 0‖ ≠ ‖amplitude (complete 2) 0 Real.pi‖
  have h₂ : phase Real.pi 2 = 1 := by
    unfold phase
    rw [show Complex.I * (Real.pi : ℂ) * 2 = 2 * (Real.pi : ℂ) * Complex.I by ring,
      Complex.exp_two_pi_mul_I]
  have h₁ : phase Real.pi (-1) = -1 := by
    unfold phase
    rw [show Complex.I * (Real.pi : ℂ) * (-1) = -((Real.pi : ℂ) * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  rw [complete_amplitude, complete_amplitude]
  norm_num [h₂, h₁, show ∀ z, phase 0 z = 1 by simp [phase], norm_div]

def returnModulusFamily : Registration arena (type_of% @productGraph_floor_of_perm_partial_prime) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨productGraph_floor_of_perm_partial_prime, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ erased_fails
  dependence := dependence

def returnModulusAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@productGraph_floor_of_perm_partial_prime) (Realization signature) Unit Unit where
  unitName := Lean.Name.str ``productGraph_floor_of_perm_partial_prime "__information_unit"
  realizationName := ``returnModulusFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨returnModulusFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p t => ‖amplitude (productGraph p.1 p.2.1) p.2.2 t‖) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.CompleteGraphProducts.PartialPrimeDivisor
    definition := none
    coordinates := #[9, 10, 12]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 13
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Dynamics.CompleteGraphProducts.PartialPrimeDivisor
