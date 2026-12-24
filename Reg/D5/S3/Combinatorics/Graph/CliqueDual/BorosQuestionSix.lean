import D5.S3.Combinatorics.Graph.CliqueDual.BorosQuestionSix
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Combinatorics.Graph.CliqueDual.BorosQuestionSix

open _root_.BorosQuestionSix
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Finset LeanInformationAudit

set_option autoImplicit false

noncomputable section

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℕ
    (fun n => SimpleGraph (Fin (n + 1))) (fun n => SimpleGraph (Fin (n + 1)))

def actual : Realization signature :=
  realize signature (fun _ _ H => cliqueDual (cliqueDual H)) (fun e => nomatch e)

def identity : Realization signature :=
  realize signature (fun _ _ H => H) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∃ (n : ℕ) (H : SimpleGraph (Fin (n + 1))),
    let dualTwice := R.readout () n H
    Nonempty (H ≃g dualTwice) ∧ dualTwice ≠ H

abbrev sourceStatement := type_of% (@result)

private theorem identity_rejected : ¬ arena.Law identity := by
  rintro ⟨_, H, _, h⟩
  exact h rfl

private abbrev W := Fin 2

private abbrev MaxClique (H : SimpleGraph W) :=
  Maximal (fun c : Finset W => H.IsClique (c : Set W))

private abbrev Transversal (H : SimpleGraph W) (s : Finset W) : Prop :=
  ∀ c : Finset W, MaxClique H c → ∃ v ∈ s, v ∈ c

private theorem bot_singleton_maximal (v : W) : MaxClique ⊥ {v} := by
  refine ⟨?_, ?_⟩
  · simp
  · intro c hc hvc w hw
    have hv : v ∈ c := hvc (mem_singleton_self v)
    have heq : w = v := (SimpleGraph.isClique_bot_iff.mp hc) hw hv
    exact mem_singleton.mpr heq

private theorem dual_bot : cliqueDual (⊥ : SimpleGraph W) = ⊤ := by
  ext u v
  constructor
  · intro h
    exact h.1
  · intro h
    refine ⟨h, univ, ?_, mem_univ _, mem_univ _⟩
    change Minimal (Transversal ⊥) univ
    refine ⟨?_, ?_⟩
    · intro c hc
      have hne : c.Nonempty := by
        by_contra hn
        have he : c = ∅ := not_nonempty_iff_eq_empty.mp hn
        have hsub : c ⊆ ({0} : Finset W) := by
          rw [he]
          exact empty_subset _
        have hback := hc.2 (bot_singleton_maximal 0).1 hsub
        have hzero : (0 : W) ∈ c := hback (mem_singleton_self 0)
        exact notMem_empty 0 (he ▸ hzero)
      obtain ⟨w, hw⟩ := hne
      exact ⟨w, mem_univ _, hw⟩
    · intro s hs _ w _
      obtain ⟨x, hxs, hxw⟩ := hs {w} (bot_singleton_maximal w)
      exact (mem_singleton.mp hxw) ▸ hxs

private theorem top_isClique (c : Finset W) : (⊤ : SimpleGraph W).IsClique (c : Set W) := by
  intro u hu v hv hne
  exact hne

private theorem dual_top : cliqueDual (⊤ : SimpleGraph W) = ⊥ := by
  ext u v
  constructor
  · rintro ⟨hne, s, hs, hu, hv⟩
    change Minimal (Transversal ⊤) s at hs
    have hu_hits : Transversal ⊤ {u} := by
      intro c hc
      exact ⟨u, mem_singleton_self _, hc.2 (top_isClique univ) (subset_univ _) (mem_univ _)⟩
    exact hne (mem_singleton.mp (hs.2 hu_hits (singleton_subset_iff.mpr hu) hv)).symm
  · intro h
    exact h.elim

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨1, ⊥, ⊤, ?_⟩
  change cliqueDual (cliqueDual (⊥ : SimpleGraph W)) ≠ cliqueDual (cliqueDual ⊤)
  simp only [dual_bot, dual_top]
  intro h
  have hadj : (⊤ : SimpleGraph W).Adj 0 1 := (SimpleGraph.top_adj 0 1).2 (by decide)
  exact (h.symm ▸ hadj : (⊥ : SimpleGraph W).Adj 0 1)

def family : Registration arena sourceStatement where
  actual := realize signature (fun _ _ H => cliqueDual (cliqueDual H)) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨result, identity, identity_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ identity_rejected
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, 0, 0, 0, 0, 0}
      (@result) (Realization signature) Unit Unit where
  unitName := `BorosQuestionSix.result.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.CliqueDual.BorosQuestionSix.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ H => cliqueDual (cliqueDual H)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.CliqueDual.BorosQuestionSix
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["arg", "body", "arg", "body", "value"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Graph.CliqueDual.BorosQuestionSix
