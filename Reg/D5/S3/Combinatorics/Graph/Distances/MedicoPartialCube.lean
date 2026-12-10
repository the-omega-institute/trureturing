import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import D5.S3.Combinatorics.Graph.Distances.MedicoPartialCube

/-! The ambient graph distance is the single readout in the medico hypercube embedding law. -/

namespace Reg.D5.S3.Combinatorics.Graph.Distances.MedicoPartialCube

open LeanInformationAudit SimpleGraph
open _root_.D5.S3.Combinatorics.Graph.Distances.MedicoConvexSubgraph (Medico)
open _root_.D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open _root_.D5.S3.Combinatorics.Graph.Distances.MedicoPartialCube
  (exists_isometric_hypercube_embedding_of_medico)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

set_option autoImplicit false
set_option relaxedAutoImplicit false

universe u

private abbrev signature : Signature.{u + 1,u,0,u,0} :=
  Reg.Support.UniverseSingleReadout.signature (Type u) SimpleGraph (fun V => V → V → ℕ)

noncomputable def actual : Realization signature.{u} :=
  realize signature (fun _ _ K => K.dist) (fun e => nomatch e)

def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ _ _ => 1) (fun e => nomatch e)

def arena : Arena.{u + 1,u,0,u,0} where
  signature := signature
  Law R := ∀ {V : Type u} [Finite V] {G : SimpleGraph V}, G.Connected →
    ∀ {μ : V}, Medico G μ →
      ¬ (completeBipartiteGraph (Fin 2) (Fin 3)).IsIndContained G →
        ∃ n : ℕ, ∃ encode : V ↪ (Fin n → Bool), ∀ x y,
          (hypercube n).dist (encode x) (encode y) = R.readout () V G x y

private abbrev Tiny := ULift.{u} Unit

private theorem tiny_medico {G : SimpleGraph Tiny.{u}} (v : Tiny.{u}) : Medico G v :=
  fun _ _ h _ _ => (h (Subsingleton.elim _ _)).elim

private theorem tiny_noK23 (G : SimpleGraph Tiny.{u}) :
    ¬ (completeBipartiteGraph (Fin 2) (Fin 3)).IsIndContained G := by
  rintro ⟨copy⟩
  have h := copy.injective (Subsingleton.elim (copy (Sum.inl 0)) (copy (Sum.inr 0)))
  cases h

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let v : Tiny.{u} := ULift.up ()
  obtain ⟨_, _, hdist⟩ :=
    @h Tiny inferInstance ⊤ connected_top v (tiny_medico v) (tiny_noK23 ⊤)
  simpa [rejected, realize] using hdist v v

private abbrev Two := ULift.{u} (Fin 2)

noncomputable def evidence : Registration arena.{u}
    (type_of% (@exists_isometric_hypercube_embedding_of_medico.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_isometric_hypercube_embedding_of_medico.{u},
    rejected, rejected_law⟩
  sensitivity :=
    Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro i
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
    (@exists_isometric_hypercube_embedding_of_medico.{u})
    (Realization signature.{u}) Unit Unit := {
  unitName := .str (.str `D5.S3.Combinatorics.Graph.Distances.MedicoPartialCube
    "exists_isometric_hypercube_embedding_of_medico") "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Distances.MedicoPartialCube.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ K => K.dist) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Distances.MedicoPartialCube
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "body", "body", "body", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Reg.D5.S3.Combinatorics.Graph.Distances.MedicoPartialCube
