import D5.S3.Combinatorics.Graph.Polynomials.LevitMandrescuRollerCoaster
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.Polynomials.LevitMandrescuRollerCoaster

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.Graph.Polynomials.LevitMandrescuRollerCoaster (result)
open LeanInformationAudit SimpleGraph

private abbrev signature :=
  Reg.Support.UniverseSingleReadout.signature Type SimpleGraph (fun _ => ℕ)

local notation "independenceReadout" =>
  realize signature (fun _ _ G => SimpleGraph.indepNum G) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (q : ℕ), 0 < q → ∀ (σ : Equiv.Perm (Set.Icc ((2 * q + 2) / 3) q)),
    ∃ (A : Type) (_ : Fintype A) (G : SimpleGraph A),
      2 ≤ Fintype.card A ∧ R.readout () A G = q ∧
      WellCoveredPowerCliqueProduct.WellCovered G ∧
      (∀ v, (G.induce {w | w ≠ v}).indepNum = q ∧
        WellCoveredPowerCliqueProduct.WellCovered (G.induce {w | w ≠ v})) ∧
      (∀ v, ∃ w, G.Adj v w) ∧
      ∀ i j, i < j → Nat.card {S : Finset A // G.IsNIndepSet (σ i).val S} <
        Nat.card {S : Finset A // G.IsNIndepSet (σ j).val S}

private noncomputable def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨A, f, G, _, hzero, _⟩ := h 1 (by decide) (Equiv.refl _)
  exact Nat.zero_ne_one hzero

noncomputable def independenceFamily : Registration arena (type_of% @result) where
  actual := independenceReadout
  bridge := Iff.rfl
  variation := ⟨result, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law
    independenceReadout rejected rejected_law
  dependence := by
    intro _
    refine ⟨Fin 2, ⊥, ⊤, ?_⟩
    change (⊥ : SimpleGraph (Fin 2)).indepNum ≠ (⊤ : SimpleGraph (Fin 2)).indepNum
    rw [← cliqueNum_compl, ← cliqueNum_compl, compl_bot, compl_top,
      cliqueNum_top, cliqueNum_bot, Nat.card_fin]
    decide

noncomputable def independenceRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@result) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Graph.Polynomials.LevitMandrescuRollerCoaster.result.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Polynomials.LevitMandrescuRollerCoaster.independenceFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨independenceFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some independenceReadout
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Polynomials.LevitMandrescuRollerCoaster
    definition := none
    coordinates := #[3]
    readouts := #[{
      path := #["body", "body", "body", "arg", "body", "arg", "body", "arg", "body",
        "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.Polynomials.LevitMandrescuRollerCoaster
