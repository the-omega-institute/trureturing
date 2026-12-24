import Batteries.Tactic.OpenPrivate
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import D5.S3.Combinatorics.Graph.Domination.GarridoRomanDomination

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.Domination.GarridoRomanDomination

open LeanInformationAudit SimpleGraph
open _root_.GarridoRomanDomination
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open scoped BigOperators

open private singleton_parameters exists_optimal_roman Roman roman_all_one from
  D5.S3.Combinatorics.Graph.Domination.GarridoRomanDomination

universe u

private abbrev TreeParameter := Σ V : Type u, Fintype V

private abbrev treeSig : Signature.{u + 1,u,0,0,0} :=
  signature TreeParameter.{u} (fun p => SimpleGraph p.1) (fun _ => ℕ)

private noncomputable def treeActual : Realization treeSig.{u} :=
  realize treeSig (fun _ p G => @romanNumber p.1 p.2 G) (fun e => nomatch e)

private def treeBad : Realization treeSig.{u} :=
  realize treeSig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev treeArena : Arena.{u + 1,u,0,0,0} where
  signature := treeSig
  Law R := ∀ {V : Type u} {G : SimpleGraph V} [i : Fintype V], G.IsTree →
    upColorWeight G ≤ R.readout () ⟨V, i⟩ G

private theorem treeBadFails : ¬ treeArena.{u}.Law treeBad := by
  intro h
  let G : SimpleGraph (ULift.{u} Unit) := ⊥
  have htree : G.IsTree := IsTree.of_subsingleton
  have hz : upColorWeight G ≤ 0 := h htree
  have h₁ := (singleton_parameters (G := G)).1
  omega

private noncomputable def treeEvidence :
    Registration treeArena.{u} (type_of% (@problem_5_6.{u})) where
  actual := treeActual
  bridge := Iff.rfl
  variation := ⟨@problem_5_6.{u}, treeBad, treeBadFails⟩
  sensitivity := sensitivity treeArena.Law treeActual treeBad treeBadFails
  dependence := by
    intro _
    let e := Equiv.ulift.{u} (α := Fin 3)
    let i := Fintype.ofEquiv (Fin 3) e.symm
    -- The two graphs use the same finite carrier and Fintype dictionary.
    let G : SimpleGraph (ULift.{u} (Fin 3)) := ⊥
    let H : SimpleGraph (ULift.{u} (Fin 3)) := ⊤
    refine ⟨⟨_, i⟩, G, H, ?_⟩
    change @romanNumber _ i G ≠ @romanNumber _ i H
    have hG : @romanNumber _ i G = 3 := by
      let _ := i
      obtain ⟨f, hf, hmin⟩ := exists_optimal_roman (G := G)
      have lower (v : ULift.{u} (Fin 3)) : 1 ≤ f v := by
        by_contra! h
        obtain ⟨w, hw, _⟩ := hf.2 v (by omega)
        exact hw
      have hc : Fintype.card (ULift.{u} (Fin 3)) = 3 := Fintype.card_congr e
      have hlow : Fintype.card (ULift.{u} (Fin 3)) ≤ ∑ v, f v := by
        change Finset.univ.card ≤ ∑ v, f v
        rw [Finset.card_eq_sum_ones (Finset.univ : Finset (ULift.{u} (Fin 3)))]
        exact Finset.sum_le_sum fun v _ => lower v
      have hu : romanNumber G ≤ Fintype.card (ULift.{u} (Fin 3)) :=
        Nat.sInf_le (show Fintype.card (ULift.{u} (Fin 3)) ∈
          {w | ∃ f : ULift.{u} (Fin 3) → ℕ, Roman G f ∧
            w = ∑ v, f v} from
          ⟨fun _ => 1, roman_all_one,
            Finset.card_eq_sum_ones Finset.univ⟩)
      omega
    have hH : @romanNumber _ i H ≤ 2 := by
      let _ := i
      classical
      let q : ULift.{u} (Fin 3) := ULift.up 0
      let f (v : ULift.{u} (Fin 3)) : ℕ := if v = q then 2 else 0
      have hf : Roman H f := by
        refine ⟨fun v => ?_, fun v hv => ?_⟩
        · by_cases h : v = q <;> simp [f, h]
        · have hn : v ≠ q := by simpa [f] using hv
          exact ⟨q, (top_adj _ _).mpr hn, by simp [f]⟩
      have hw : ∑ v, f v = 2 := by simp [f]
      exact Nat.sInf_le ⟨f, hf, hw.symm⟩
    omega

private abbrev pairSig : Signature := signature Unit (fun _ => ℕ) (fun _ => ℕ)

private def pairActual : Realization pairSig :=
  realize pairSig (fun _ _ a => 2 * a) (fun e => nomatch e)

private def pairBad : Realization pairSig :=
  realize pairSig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev pairArena : Arena where
  signature := pairSig
  Law R := ∀ (a b : ℕ), 2 ≤ a → 2 ≤ b →
    ((∃ (V : Type) (inst : Fintype V) (G : SimpleGraph V),
      @upColorWeight V inst G = a ∧ @romanNumber V inst G = b) ↔
    b ≤ R.readout () () a)

private theorem pairBadFails : ¬ pairArena.Law pairBad := by
  intro h
  have hbad : (2 : ℕ) ≤ 0 :=
    (h 2 2 (by decide) (by decide)).mp ((graph_pairs_iff 2 2 (by decide) (by decide)).mpr (by decide))
  omega

private def pairEvidence : Registration pairArena (type_of% (@graph_pairs_iff)) where
  actual := pairActual
  bridge := Iff.rfl
  variation := ⟨graph_pairs_iff, pairBad, pairBadFails⟩
  sensitivity := sensitivity pairArena.Law pairActual pairBad pairBadFails
  dependence := by
    intro _
    refine ⟨(), 2, 3, ?_⟩
    change (2 : ℕ) * 2 ≠ 2 * 3
    decide

noncomputable def treeRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@problem_5_6.{u}) (Realization treeSig.{u}) Unit Unit where
  unitName := Lean.Name.str ``problem_5_6 "__information_unit"
  realizationName := ``treeEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨treeArena⟩
  objectArena := .source ⟨treeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source treeArena ⟨treeEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize treeSig (fun _ p G => @romanNumber p.1 p.2 G) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Domination.GarridoRomanDomination
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `Elab.async, value := .bool true },
    { name := `internal.cmdlineSnapshots, value := .bool true },
    { name := `linter.mathlibStandardSet, value := .bool true },
    { name := `maxSynthPendingDepth, value := .nat 3 },
    { name := `relaxedAutoImplicit, value := .bool false }]

noncomputable def pairRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@graph_pairs_iff) (Realization pairSig) Unit Unit where
  unitName := Lean.Name.str ``graph_pairs_iff "__information_unit"
  realizationName := ``pairEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨pairArena⟩
  objectArena := .source ⟨pairArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source pairArena ⟨pairEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize pairSig (fun _ _ a => 2 * a) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Domination.GarridoRomanDomination
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `Elab.async, value := .bool true },
    { name := `internal.cmdlineSnapshots, value := .bool true },
    { name := `linter.mathlibStandardSet, value := .bool true },
    { name := `maxSynthPendingDepth, value := .nat 3 },
    { name := `relaxedAutoImplicit, value := .bool false }]

end Reg.D5.S3.Combinatorics.Graph.Domination.GarridoRomanDomination
