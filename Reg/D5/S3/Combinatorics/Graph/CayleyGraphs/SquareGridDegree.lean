import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Combinatorics.Graph.CayleyGraphs.SquareGridDegree

/-! Source readouts for the selected dart and boundary counts. -/

namespace Reg.D5.S3.Combinatorics.Graph.CayleyGraphs.SquareGridDegree

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit SimpleGraph Finset CayleyGridDegree

universe u v p s

noncomputable section

private abbrev countSignature (P : Type p) (X : P → Type s) : Signature where
  Params := P
  State := X
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def zeroCount (P : Type p) (X : P → Type s) :
    Realization (countSignature P X) :=
  realize (countSignature P X) (fun _ _ _ => 0) (fun e => nomatch e)

private theorem countSensitivity {P : Type p} {X : P → Type s}
    (law : Realization (countSignature P X) → Prop)
    (actual : Realization (countSignature P X)) (hbad : ¬ law (zeroCount P X)) :
    Sensitivity ⟨countSignature P X, law⟩ actual := by
  constructor
  · intro i
    refine ⟨zeroCount P X, ?_, ?_, hbad⟩
    · intro j h
      exact (h (Subsingleton.elim _ _)).elim
    · funext e
      exact nomatch e
  · intro e
    exact nomatch e

private abbrev dartSignature.{w} : Signature :=
  countSignature (Type w) Finset

open scoped Classical in
private abbrev dartArena.{w} : Arena where
  signature := dartSignature.{w}
  Law r := ∀ {V : Type w} [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj] {d : ℕ},
    H.IsRegularOfDegree d → ∀ s : Finset V,
      (univ.filter fun e : H.Dart => e.fst ∈ s).card = r.readout () V s * d

private def dartActual : Realization dartSignature.{u} :=
  realize dartSignature (fun _ _ s => s.card) (fun e => nomatch e)

private def edge : SimpleGraph (ULift.{u} Bool) where
  Adj a b := a.down ≠ b.down
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ => by simp⟩

private instance edgeDecidable : DecidableRel edge.{u}.Adj :=
  fun a b => inferInstanceAs (Decidable (a.down ≠ b.down))

private theorem edge_regular : edge.{u}.IsRegularOfDegree 1 := by
  change ∀ a : ULift.{u} Bool, edge.degree a = 1
  decide

private theorem dart_rejects : ¬ dartArena.{u}.Law (zeroCount _ _) := by
  intro h
  have hc := h edge_regular.{u} {⟨false⟩}
  have ha := card_darts_fst_mem edge_regular.{u} {⟨false⟩}
  exact Nat.one_ne_zero (ha.symm.trans hc)

def dartSource : Registration dartArena.{u} (type_of% (@card_darts_fst_mem.{u})) where
  actual := dartActual
  bridge := Iff.rfl
  variation := ⟨@card_darts_fst_mem.{u}, zeroCount _ _, dart_rejects⟩
  sensitivity := countSensitivity dartArena.Law dartActual dart_rejects
  dependence := by
    rintro ⟨⟩
    exact ⟨ULift.{u} Bool, ∅, {⟨false⟩}, by decide⟩

def dartRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@card_darts_fst_mem.{u}) (Realization dartSignature.{u}) Unit Unit where
  unitName := `CayleyGridDegree.card_darts_fst_mem.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.CayleyGraphs.SquareGridDegree.dartSource
  realizationSource := none
  generated := false
  arena := .source ⟨dartArena⟩
  objectArena := .source ⟨dartArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source dartArena ⟨dartSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize dartSignature.{u} (fun _ _ s => s.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.CayleyGraphs.SquareGridDegree
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev ExteriorParams.{w,z} := Σ U : Type w, Σ V : Type z, Σ _ : Fintype U, Fintype V

private abbrev exteriorSignature.{w,z} : Signature :=
  countSignature ExteriorParams.{w,z} (fun _ => ℕ)

private def exteriorActual : Realization exteriorSignature.{u,v} :=
  realize exteriorSignature (fun _ p n => @Fintype.card p.2.1 p.2.2.2 - n)
    (fun e => nomatch e)

private abbrev exteriorArena.{w,z} : Arena where
  signature := exteriorSignature.{w,z}
  Law r := ∀ {U : Type w} {V : Type z} [iU : Fintype U] [iV : Fintype V]
    {G : SimpleGraph U} {H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (f : G ↪g H) {d : ℕ}, H.IsRegularOfDegree d →
    let s := (univ : Finset U).map f.toEmbedding
    (boundaryDarts H s).card + Fintype.card G.Dart = Fintype.card U * d ∧
      (boundaryDarts H s).card ≤ r.readout () ⟨U, V, iU, iV⟩ (Fintype.card U) * d

private def singleVertex : (⊥ : SimpleGraph (ULift.{u} Unit)) ↪g edge.{v} where
  toFun _ := ⟨false⟩
  inj' _ _ _ := Subsingleton.elim _ _
  map_rel_iff' := by intro a b; simp [edge, Subsingleton.elim a b]

private theorem exterior_rejects : ¬ exteriorArena.{u,v}.Law (zeroCount _ _) := by
  intro h
  let G : SimpleGraph (ULift.{u} Unit) := ⊥
  letI : IsEmpty G.Dart := ⟨fun e => e.adj⟩
  have hd : Fintype.card G.Dart = 0 := Fintype.card_eq_zero
  obtain ⟨he, hle⟩ := h singleVertex.{u,v} edge_regular.{v}
  dsimp only at he hle
  change (boundaryDarts edge (univ.map singleVertex.toEmbedding)).card +
    Fintype.card G.Dart = Fintype.card (ULift.{u} Unit) * 1 at he
  change (boundaryDarts edge (univ.map singleVertex.toEmbedding)).card ≤ 0 * 1 at hle
  have hb : (boundaryDarts edge (univ.map singleVertex.toEmbedding)).card = 1 := by
    simpa [hd] using he
  rw [hb] at hle
  exact (by decide : ¬ 1 ≤ 0 * 1) hle

def exteriorSource : Registration exteriorArena.{u,v} (type_of% (@regular_boundary_count.{u,v}))
    where
  actual := exteriorActual
  bridge := Iff.rfl
  variation := ⟨@regular_boundary_count.{u,v}, zeroCount _ _, exterior_rejects⟩
  sensitivity := countSensitivity exteriorArena.Law exteriorActual exterior_rejects
  dependence := by
    rintro ⟨⟩
    exact ⟨⟨ULift.{u} Unit, ULift.{v} Bool, inferInstance, inferInstance⟩, 0, 2, by decide⟩

def exteriorRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@regular_boundary_count.{u,v}) (Realization exteriorSignature.{u,v}) Unit Unit where
  unitName := `CayleyGridDegree.regular_boundary_count.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.CayleyGraphs.SquareGridDegree.exteriorSource
  realizationSource := none
  generated := false
  arena := .source ⟨exteriorArena⟩
  objectArena := .source ⟨exteriorArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source exteriorArena ⟨exteriorSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize exteriorSignature.{u,v} (fun _ p n => @Fintype.card p.2.1 p.2.2.2 - n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.CayleyGraphs.SquareGridDegree
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.CayleyGraphs.SquareGridDegree
