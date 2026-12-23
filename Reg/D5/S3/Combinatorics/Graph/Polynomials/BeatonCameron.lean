import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.Polynomials.BeatonCameron
import Reg.Support.UniverseSingleReadout

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.Polynomials.BeatonCameron

open LeanInformationAudit Finset SimpleGraph
open scoped Classical
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.Graph.Polynomials.BeatonCameron (beaton_cameron)
open _root_.D5.S3.Combinatorics.Graph.Polynomials.IndependencePolynomialRoots
  (independenceEval independenceEval_zero independenceEval_singleton
    exists_greatest_independence_root)

noncomputable section
universe u

abbrev Parameters := Σ V : Type u, Σ _ : Fintype V, SimpleGraph V

abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature Parameters.{u} (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization signature.{u} :=
  realize signature (fun _ p x => independenceEval p.2.2 (@Finset.univ p.1 p.2.1) x)
    (fun e => nomatch e)

def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {V : Type u} [fv : Fintype V]
    (G : SimpleGraph V) (hG : G.Connected) (hTriangleFree : G.CliqueFree 3),
    let n := Fintype.card V
    let K := completeBipartiteGraph (Fin (n / 2)) (Fin ((n + 1) / 2))
    (∃ rG, IsGreatest {x : ℝ | independenceEval G univ x = 0} rG ∧
      ∀ x ∈ Set.Icc rG 0, independenceEval (pathGraph n) univ x ≥ independenceEval G univ x) ∧
    (∃ rK, IsGreatest {x : ℝ | independenceEval K univ x = 0} rK ∧
      ∀ x ∈ Set.Icc rK 0, R.readout () ⟨V, fv, G⟩ x ≥ independenceEval K univ x)

private theorem bridge : (type_of% (@beaton_cameron.{u})) ↔ arena.{u}.Law actual :=
  Iff.rfl

private abbrev witness : Parameters.{u} := ⟨ULift.{u} Unit, inferInstance, ⊥⟩

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let p := witness.{u}
  have hconn : p.2.2.Connected := connected_bot_iff.mpr ⟨inferInstance, inferInstance⟩
  have htri : p.2.2.CliqueFree 3 := cliqueFree_bot (by decide)
  obtain ⟨rK, hRootK, hUpper⟩ := (@h p.1 p.2.1 p.2.2 hconn htri).2
  let n := @Fintype.card p.1 p.2.1
  let K := completeBipartiteGraph (Fin (n / 2)) (Fin ((n + 1) / 2))
  have hn : n = 1 := by
    change Fintype.card (ULift.{u} Unit) = 1
    simp only [Fintype.card_ulift, Fintype.card_unit]
  have hK : (univ : Finset (Fin (n / 2) ⊕ Fin ((n + 1) / 2))).Nonempty :=
    ⟨Sum.inr ⟨0, by omega⟩, mem_univ _⟩
  obtain ⟨s, hsRange, hsRoot, _⟩ := exists_greatest_independence_root K univ hK
  have hrK : rK ≤ 0 := by
    rw [← hsRoot.unique hRootK]
    exact hsRange.2.le
  have hzero := hUpper 0 ⟨hrK, le_rfl⟩
  change independenceEval K univ 0 ≤ (-1 : ℝ) at hzero
  rw [independenceEval_zero] at hzero
  norm_num at hzero

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro i
  let p := witness.{u}
  let v : p.1 := ULift.up ()
  have huniv : @Finset.univ p.1 p.2.1 = {v} := by
    apply Finset.ext
    intro x
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Subsingleton.elim x v
  refine ⟨p, 0, -1, ?_⟩
  change independenceEval p.2.2 (@Finset.univ p.1 p.2.1) 0 ≠
    independenceEval p.2.2 (@Finset.univ p.1 p.2.1) (-1)
  rw [independenceEval_zero, huniv, independenceEval_singleton]
  norm_num

def family : Registration arena.{u} (type_of% (@beaton_cameron.{u})) where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp (@beaton_cameron.{u}), rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@beaton_cameron.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.Polynomials.BeatonCameron.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Polynomials.BeatonCameron.family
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
    (fun _ p x => independenceEval p.2.2 (@Finset.univ p.1 p.2.1) x)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Polynomials.BeatonCameron
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      -- The outer telescope and both lets precede the right existential branch.
      -- The final two edges select the first explicit operand of GE.ge.
      path := #["body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "body", "arg", "body", "body", "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


end
end Reg.D5.S3.Combinatorics.Graph.Polynomials.BeatonCameron
