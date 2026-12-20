import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import D5.S3.Combinatorics.Graph.Distances.YanResolution

/-! The finite-set labelling law reads the ambient graph's distance function. -/

namespace Reg.D5.S3.Combinatorics.Graph.Distances.YanResolution

open LeanInformationAudit SimpleGraph
open _root_.D5.S3.Combinatorics.Graph.Distances.MedicoConvexSubgraph (Medico)
open _root_.D5.S3.Combinatorics.Graph.Distances.YanHypercubeBridge
  (exists_finset_labelling_of_medico)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open scoped symmDiff

set_option autoImplicit false
set_option relaxedAutoImplicit false

universe u

private abbrev signature : Signature.{u + 1,u,0,u,0} :=
  Reg.Support.UniverseSingleReadout.signature (Type u) SimpleGraph (fun V => V → V → ℕ)

noncomputable def actual : Realization signature.{u} :=
  realize signature (fun _ _ G => G.dist) (fun e => nomatch e)

def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ _ _ => 1) (fun e => nomatch e)

def arena : Arena.{u + 1,u,0,u,0} where
  signature := signature
  Law R := ∀ {V : Type u} {G : SimpleGraph V} [Finite V], G.Connected →
    ∀ {μ : V}, Medico G μ →
      ¬ (completeBipartiteGraph (Fin 2) (Fin 3)).IsIndContained G →
        ∃ n : ℕ, ∃ label : V ↪ Finset (Fin n), ∀ x y,
          R.readout () V G x y = (label x ∆ label y).card

private abbrev Singleton := ULift.{u} Unit

private theorem singleton_medico {G : SimpleGraph Singleton.{u}} (v : Singleton.{u}) :
    Medico G v :=
  fun _ _ h _ _ => (h (Subsingleton.elim _ _)).elim

private theorem singleton_noK23 (G : SimpleGraph Singleton.{u}) :
    ¬ (completeBipartiteGraph (Fin 2) (Fin 3)).IsIndContained G := by
  rintro ⟨copy⟩
  have h := copy.injective (Subsingleton.elim (copy (Sum.inl 0)) (copy (Sum.inr 0)))
  cases h

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let v : Singleton.{u} := ULift.up ()
  obtain ⟨_, label, hdist⟩ :=
    @h Singleton ⊤ inferInstance connected_top v (singleton_medico v) (singleton_noK23 ⊤)
  have hv := hdist v v
  change 1 = (label v ∆ label v).card at hv
  exact Nat.one_ne_zero (by
    simpa only [symmDiff_self, Finset.bot_eq_empty, Finset.card_empty] using hv)

private abbrev Two := ULift.{u} (Fin 2)

noncomputable def evidence : Registration arena.{u}
    (type_of% (@exists_finset_labelling_of_medico.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_finset_labelling_of_medico.{u}, rejected, rejected_law⟩
  sensitivity :=
    Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro role
    refine ⟨Two.{u}, (⊥ : SimpleGraph Two.{u}), (⊤ : SimpleGraph Two.{u}), ?_⟩
    let x : Two.{u} := ULift.up 0
    let y : Two.{u} := ULift.up 1
    have hxy : x ≠ y := by decide
    have htop : (⊤ : SimpleGraph Two).dist x y = 1 :=
      dist_eq_one_iff_adj.mpr (by simpa using hxy)
    intro heq
    have hdist := congrFun (congrFun heq x) y
    change (⊥ : SimpleGraph Two).dist x y = (⊤ : SimpleGraph Two).dist x y at hdist
    simp only [dist_bot, htop, Nat.zero_ne_one] at hdist

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, u, 0, 0}
    (@exists_finset_labelling_of_medico.{u}) (Realization signature.{u}) Unit Unit := {
  unitName := .str (.str `D5.S3.Combinatorics.Graph.Distances.YanHypercubeBridge
    "exists_finset_labelling_of_medico") "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Distances.YanResolution.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ G => G.dist) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Distances.YanResolution
    definition := none
    coordinates := #[0]
    readouts := #[{
      -- Select the partial application `@SimpleGraph.dist V G` on the left of `Eq`.
      path := #["body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "body", "body", "body", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Reg.D5.S3.Combinatorics.Graph.Distances.YanResolution
