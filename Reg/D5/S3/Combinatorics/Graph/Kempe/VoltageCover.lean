import D5.S3.Combinatorics.Graph.Kempe.VoltageCover
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The primality of the number of sheets controls the connectivity argument. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.Kempe.VoltageCover

open SimpleGraph LeanInformationAudit
open _root_.D5.S3.Combinatorics.Graph.Kempe
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.ConceptDynamics.GraphColoring.GraphCoverDomination (IsCover)
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)

universe u
noncomputable section

abbrev sig := signature Unit (fun _ => ℕ) (fun _ => Bool)

def actual : Realization sig :=
  realize sig (fun _ _ p => @decide p.Prime (Classical.propDecidable _))
    (fun e => nomatch e)

def rejected : Realization sig :=
  realize sig (fun _ _ _ => false) (fun e => nomatch e)

abbrev arena : Arena := ⟨sig, fun R =>
  ∀ {V : Type u} [Finite V] (G : SimpleGraph V),
    ∃ p : ℕ, R.readout () () p = true ∧ ∃ H : SimpleGraph (V × ZMod p),
      IsCover H G Prod.fst p ∧ HexFour.NoFourCycle H ∧
        ∀ (s : Set V), (G.induce s).Preconnected →
          (∃ (x : s) (r : (G.induce s).Walk x x), r.IsTrail ∧ r.length ≠ 0) →
          (H.induce (Prod.fst ⁻¹' s)).Preconnected⟩

private theorem bridge : (type_of% (@exists_prime_cover.{u})) ↔ arena.{u}.Law actual := by
  simp only [actual, realize, decide_eq_true_eq]

private theorem rejected_fails : ¬ arena.{u}.Law rejected := by
  intro h
  obtain ⟨_, hp, _⟩ := h (⊥ : SimpleGraph (PUnit.{u+1}))
  exact Bool.noConfusion hp

private theorem dependence : ObservationalDependence sig actual := by
  intro i
  refine ⟨(), 2, 0, ?_⟩
  change @decide (Nat.Prime 2) (Classical.propDecidable _) ≠
    @decide (Nat.Prime 0) (Classical.propDecidable _)
  intro e
  have he := @decide_eq_true _ (Classical.propDecidable _) Nat.prime_two
  rw [e] at he
  exact Nat.not_prime_zero (@of_decide_eq_true _ (Classical.propDecidable _) he)

def evidence : Registration arena.{u} (type_of% (@exists_prime_cover.{u})) where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp exists_prime_cover, rejected, rejected_fails⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_prime_cover.{u}) (Realization sig) Unit Unit where
  unitName := .str ``exists_prime_cover "__information_unit"
  realizationName := ``evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ p => @decide p.Prime (Classical.propDecidable _))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Kempe.VoltageCover
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Graph.Kempe.VoltageCover
