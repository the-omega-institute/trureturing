import D5.S3.Combinatorics.Graph.CliquePolynomial.FaalStability
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

namespace Reg.D5.S3.Combinatorics.Graph.CliquePolynomial.FaalStability

open Complex LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.Graph.CliquePolynomial.FaalNonStable
  (C_B RealStable)
open _root_.D5.S3.Combinatorics.Graph.CliquePolynomial.FaalStability (realStable_C_B_iff)
open scoped BigOperators

set_option autoImplicit false

noncomputable section

abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature
    (Σ V : Type, Σ _ : Fintype V, Σ _ : DecidableEq V, SimpleGraph V)
    (fun p => Finset p.1) (fun _ => ℂ → ℂ → ℂ)

def actual : Realization signature :=
  realize signature (fun _ p B => @C_B p.1 p.2.1 p.2.2.1 p.2.2.2 B) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {V : Type} [instF : Fintype V] [instD : DecidableEq V]
      (G : SimpleGraph V) (B : Finset V),
    RealStable (R.readout () ⟨V, instF, instD, G⟩ B) ↔
      B = ∅ ∧ ∀ x : ℂ, @C_B V instF instD G ∅ x 0 = 0 → x.im = 0

abbrev sourceStatement := type_of% (@realStable_C_B_iff)

private theorem bridge : sourceStatement ↔ arena.Law actual := Iff.rfl

private def isolatedCliques : Finset (Finset (Fin 2)) := {∅, {0}, {1}}

private theorem isolatedCliques_spec :
    ∀ K : Finset (Fin 2), (⊥ : SimpleGraph (Fin 2)).IsClique (K : Set (Fin 2)) ↔
      K ∈ isolatedCliques := by
  decide

open scoped Classical in
private theorem isolated_eval (B : Finset (Fin 2)) (x y : ℂ) :
    C_B (⊥ : SimpleGraph (Fin 2)) B x y =
      1 + (x * y ^ (({0} : Finset (Fin 2)) ∩ B).card +
        x * y ^ (({1} : Finset (Fin 2)) ∩ B).card) := by
  calc
    C_B (⊥ : SimpleGraph (Fin 2)) B x y =
        ∑ K ∈ isolatedCliques, x ^ K.card * y ^ (K ∩ B).card := by
      unfold C_B
      refine congrArg (fun S : Finset (Finset (Fin 2)) =>
        ∑ K ∈ S, x ^ K.card * y ^ (K ∩ B).card) ?_
      ext K
      simpa only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
        using isolatedCliques_spec K
    _ = _ := by
      unfold isolatedCliques
      repeat' rw [Finset.sum_insert (by decide)]
      simp

private theorem isolated_unmarked (x : ℂ) : C_B (⊥ : SimpleGraph (Fin 2)) ∅ x 0 = 1 + 2 * x := by
  simp only [isolated_eval, Finset.inter_empty, Finset.card_empty, pow_zero, mul_one]
  ring

private theorem isolated_unmarked_roots (x : ℂ)
    (hx : C_B (⊥ : SimpleGraph (Fin 2)) ∅ x 0 = 0) : x.im = 0 := by
  rw [isolated_unmarked] at hx
  have him : 2 * x.im = 0 := by
    simpa [Complex.add_im, Complex.mul_im] using congrArg Complex.im hx
  exact (mul_eq_zero.mp him).resolve_left (by norm_num)

private theorem zero_not_stable : ¬ RealStable (fun _ _ => 0) := by
  rintro ⟨⟨x, y, hne⟩, _⟩
  exact hne rfl

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact zero_not_stable ((h (⊥ : SimpleGraph (Fin 2)) ∅).mpr ⟨rfl, isolated_unmarked_roots⟩)

private theorem isolated_dependence :
    C_B (⊥ : SimpleGraph (Fin 2)) ∅ ≠ C_B (⊥ : SimpleGraph (Fin 2)) {0} := by
  intro h
  have hEval := congrFun (congrFun h (1 : ℂ)) (0 : ℂ)
  have h₀ : (({0} : Finset (Fin 2)) ∩ {0}).card = 1 := by decide
  have h₁ : (({1} : Finset (Fin 2)) ∩ {0}).card = 0 := by decide
  rw [isolated_unmarked, isolated_eval, h₀, h₁] at hEval
  norm_num at hEval

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨⟨Fin 2, inferInstance, inferInstance, (⊥ : SimpleGraph (Fin 2))⟩, ∅, {0}, ?_⟩
  exact isolated_dependence

def family : Registration arena sourceStatement where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp @realStable_C_B_iff, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, 0, 0, 0, 0, 0}
      (@realStable_C_B_iff) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Graph.CliquePolynomial.FaalStability.realStable_C_B_iff.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.CliquePolynomial.FaalStability.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p B => @C_B p.1 p.2.1 p.2.2.1 p.2.2.2 B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.CliquePolynomial.FaalStability
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms registration

end
end Reg.D5.S3.Combinatorics.Graph.CliquePolynomial.FaalStability
