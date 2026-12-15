import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLDegreeEight
import Reg.Support.DependentFamily
import Mathlib.Data.Fintype.Perm
import Batteries.Tactic.OpenPrivate

/-! Source-bound audits of vertex connectivity in the universal bound and the sharp instance. -/

namespace Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLDegreeEight

open _root_.D5.S3.Combinatorics.Graph.VertexConnectivity
open _root_.D5.S3.Combinatorics.Graph.MutualVisibility
  (connectivity_le_cut connectivity_le_minDegree vertexConnectivity)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open SimpleGraph LeanInformationAudit

set_option autoImplicit false
universe u

noncomputable section

private abbrev WitnessVertex := (ULift.{u} (Fin 2) × Fin 4) ⊕ Fin 5

private theorem emptyGraphConnectivity :
    vertexConnectivity (⊥ : SimpleGraph WitnessVertex.{u}) = 0 := by
  apply Nat.eq_zero_of_le_zero
  simpa only [SimpleGraph.minDegree_bot_eq_zero] using
    connectivity_le_minDegree (⊥ : SimpleGraph WitnessVertex.{u})

private theorem unitSensitivity {A : Arena} (actual erased : Realization A.signature)
    (h : ¬ A.Law erased) [Subsingleton A.signature.Role] [IsEmpty A.signature.Anchor]
    (ha : actual.anchor = erased.anchor) : Sensitivity A actual :=
  ⟨fun i => ⟨erased, fun j hj => (hj (Subsingleton.elim j i)).elim, ha, h⟩, isEmptyElim⟩

private abbrev boundSignature : Signature where
  Params := Σ V : Type u, Σ _ : Fintype V, DecidableEq V
  State p := SimpleGraph p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def boundActual : Realization boundSignature.{u} :=
  realize boundSignature (fun _ p G => @vertexConnectivity p.1 p.2.1 p.2.2 G)
    (fun e => nomatch e)

private def boundErased : Realization boundSignature.{u} :=
  realize boundSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev boundArena : Arena where
  signature := boundSignature.{u}
  Law R := ∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {U : Finset V} [DecidableRel G.Adj], G.Connected → (∀ v, G.degree v = 8) → ShapeL G U →
    5 ≤ R.readout () ⟨V, inferInstance, inferInstance⟩ G

private theorem boundErasedFails : ¬ boundArena.{u}.Law boundErased := by
  intro h
  obtain ⟨G, U, adj, hL, hconn, hreg, _⟩ := exists_degree_eight_shapeL.{u}
  let := adj
  exact (by decide : ¬ (5 : ℕ) ≤ 0) (h (G := G) (U := U) hconn hreg hL)

def boundFamily : Registration boundArena.{u}
    (type_of% @five_le_vertexConnectivity_of_degree_eight.{u}) where
  actual := boundActual
  bridge := Iff.rfl
  variation := ⟨@five_le_vertexConnectivity_of_degree_eight.{u}, boundErased, boundErasedFails⟩
  sensitivity := unitSensitivity _ _ boundErasedFails rfl
  dependence := by
    intro _
    obtain ⟨G, _, _, _, _, _, h⟩ := exists_degree_eight_shapeL.{u}
    refine ⟨⟨WitnessVertex.{u}, inferInstance, inferInstance⟩, G, ⊥, ?_⟩
    change vertexConnectivity G ≠ vertexConnectivity (⊥ : SimpleGraph WitnessVertex.{u})
    rw [h, emptyGraphConnectivity]
    decide

def degreeEightBoundAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@five_le_vertexConnectivity_of_degree_eight.{u})
      (Realization boundSignature.{u}) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLDegreeEight.boundUnit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLDegreeEight.boundFamily
  realizationSource := none
  generated := false
  arena := .source ⟨boundArena.{u}⟩
  objectArena := .source ⟨boundArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source boundArena.{u} ⟨boundFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize boundSignature
    (fun _ p G => @vertexConnectivity p.1 p.2.1 p.2.2 G) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLDegreeEight
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev witnessSignature : Signature where
  Params := Unit
  State _ := SimpleGraph WitnessVertex.{u}
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def witnessActual : Realization witnessSignature.{u} :=
  realize witnessSignature (fun _ _ G => vertexConnectivity G) (fun e => nomatch e)

private def witnessErased : Realization witnessSignature.{u} :=
  realize witnessSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev witnessArena : Arena where
  signature := witnessSignature.{u}
  Law R := ∃ (G : SimpleGraph WitnessVertex.{u}) (U : Finset WitnessVertex.{u})
      (adj : DecidableRel G.Adj),
      letI := adj
      ShapeL G U ∧ G.Connected ∧ (∀ v, G.degree v = 8) ∧ R.readout () () G = 5

private theorem witnessErasedFails : ¬ witnessArena.{u}.Law witnessErased := by
  rintro ⟨_, _, _, _, _, _, h⟩
  exact (by decide : (0 : ℕ) ≠ 5) h

def witnessFamily : Registration witnessArena.{u}
    (type_of% @exists_degree_eight_shapeL.{u}) where
  actual := witnessActual
  bridge := Iff.rfl
  variation := ⟨exists_degree_eight_shapeL.{u}, witnessErased, witnessErasedFails⟩
  sensitivity := unitSensitivity _ _ witnessErasedFails rfl
  dependence := by
    intro _
    obtain ⟨G, _, _, _, _, _, h⟩ := exists_degree_eight_shapeL.{u}
    refine ⟨(), G, ⊥, ?_⟩
    change vertexConnectivity G ≠ vertexConnectivity (⊥ : SimpleGraph WitnessVertex.{u})
    rw [h, emptyGraphConnectivity]
    decide

def degreeEightWitnessAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@exists_degree_eight_shapeL.{u}) (Realization witnessSignature.{u}) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLDegreeEight.witnessUnit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLDegreeEight.witnessFamily
  realizationSource := none
  generated := false
  arena := .source ⟨witnessArena.{u}⟩
  objectArena := .source ⟨witnessArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source witnessArena.{u} ⟨witnessFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize witnessSignature
    (fun _ _ G => vertexConnectivity G) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLDegreeEight
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "body", "arg", "body", "arg", "body",
        "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


section AtomCounts

open Finset

private abbrev internalDegreeSignature : Signature where
  Params := ℕ
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def internalDegreeActual : Realization internalDegreeSignature :=
  realize internalDegreeSignature (fun _ d r => d - r) (fun e => nomatch e)

private def internalDegreeErased : Realization internalDegreeSignature :=
  realize internalDegreeSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev internalDegreeArena : Arena where
  signature := internalDegreeSignature
  Law R := ∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {U A : Finset V} [DecidableRel G.Adj] {d : ℕ}
    (_hreg : ∀ v, G.degree v = d) (_hsub : A ⊆ U)
    (_hboundary : ∀ z ∈ boundary G A, z ∉ U) {r : ℕ}
    (_hr : ∀ v ∈ A, ((univ \ U).bipartiteAbove G.Adj v).card = r),
    ∀ v ∈ A, (A.bipartiteAbove G.Adj v).card = R.readout () d r

private theorem internalDegreeErasedFails : ¬ internalDegreeArena.{u}.Law internalDegreeErased := by
  intro h
  let V := ULift.{u} (Fin 2)
  let G := completeGraph V
  let v : V := ⟨0⟩
  have hregular : ∀ v, G.degree v = 1 := by decide
  have hz : ∀ z ∈ boundary G (univ : Finset V), z ∉ (univ : Finset V) :=
    fun _ hz => (mem_boundary.mp hz).1
  have hr : ∀ v ∈ (univ : Finset V),
      ((univ \ (univ : Finset V)).bipartiteAbove G.Adj v).card = 0 := by
    simp [Finset.bipartiteAbove]
  exact (by decide : (1 : ℕ) ≠ 0) (h hregular Subset.rfl hz hr v (mem_univ v))

def atomInternalDegreeFamily : Registration internalDegreeArena.{u}
    (type_of% @atom_internal_degree_of_crossing.{u}) where
  actual := internalDegreeActual
  bridge := Iff.rfl
  variation := ⟨@atom_internal_degree_of_crossing.{u}, internalDegreeErased,
    internalDegreeErasedFails⟩
  sensitivity := unitSensitivity _ _ internalDegreeErasedFails rfl
  dependence := by
    intro _
    refine ⟨1, 0, 1, ?_⟩
    change (1 : ℕ) ≠ 0
    decide

def atomInternalDegreeAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@atom_internal_degree_of_crossing.{u}) (Realization internalDegreeSignature) Unit Unit
    where
  unitName := `Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLDegreeEight.atomDegreeUnit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLDegreeEight.atomInternalDegreeFamily
  realizationSource := none
  generated := false
  arena := .source ⟨internalDegreeArena.{u}⟩
  objectArena := .source ⟨internalDegreeArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source internalDegreeArena.{u} ⟨atomInternalDegreeFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize internalDegreeSignature (fun _ d r => d - r) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLDegreeEight
    definition := none
    coordinates := #[7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 11
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


private abbrev arcSignature : Signature where
  Params := Type u
  State V := Finset V
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ V := V → Prop
  Anchor := Empty
  finiteAnchor := inferInstance

private def arcActual : Realization arcSignature.{u} :=
  realize arcSignature (fun _ _ A v => v ∈ A) (fun e => nomatch e)

private def arcErased : Realization arcSignature.{u} :=
  realize arcSignature (fun _ _ _ _ => True) (fun e => nomatch e)

private abbrev arcArena : Arena where
  signature := arcSignature.{u}
  Law R := ∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {U A : Finset V} [DecidableRel G.Adj] {n : ℕ},
    Odd n → ShapeL G U → IsAtom G A → A ⊆ U →
    (∀ v ∈ A, (A.bipartiteAbove G.Adj v).card = n) →
    ∀ {x y v w : V}, x ∈ A → y ∈ A → R.readout () V A v → w ∈ A →
    G.Adj x y → G.Adj v w → ∃ f : G ≃g G, f x = v ∧ f y = w

open private degreeEightGraph degreeEightDecidableAdj firstClique degreeEight_shape
  degreeEight_connected degreeEight_regular degreeEight_cut cliqueVertices from
  D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLDegreeEight

private theorem arcErasureFails : ¬ arcArena.{u}.Law arcErased := by
  intro h
  let G := degreeEightGraph.{u}
  let A := firstClique.{u}
  let x : WitnessVertex.{u} := .inl (⟨0⟩, 0)
  let y : WitnessVertex.{u} := .inl (⟨0⟩, 1)
  let : DecidableRel G.Adj := degreeEightDecidableAdj
  obtain ⟨hboundary, hsize, hcut⟩ := degreeEight_cut.{u}
  have hc : vertexConnectivity G = 5 := by
    apply le_antisymm _ (five_le_vertexConnectivity_of_degree_eight
      degreeEight_connected degreeEight_regular degreeEight_shape)
    exact (connectivity_le_cut _ hcut).trans_eq hsize
  have hA : IsAtom G A := by
    have hnb : (opposite G A).Nonempty := ⟨.inl (⟨1⟩, 0), by decide⟩
    refine ⟨⟨⟨x, by decide⟩, hnb, (congrArg Finset.card hboundary).trans ?_⟩, ?_⟩
    · rw [hsize, hc]
    · intro B hB
      obtain ⟨b, hb⟩ := hB.1
      have hbound := degree_le_card_erase_add_boundary (G := G) hb
      have hdeg : G.degree b = 8 := degreeEight_regular b
      rw [hdeg, hB.2.2, hc] at hbound
      have : A.card = 4 := by decide
      omega
  have hsub : A ⊆ cliqueVertices.{u} := by decide
  have hdegree : ∀ v ∈ A, (A.bipartiteAbove G.Adj v).card = 3 := by decide
  have hx : x ∈ A := by decide
  have hy : y ∈ A := by decide
  have hxy : G.Adj x y := by decide
  let v : WitnessVertex.{u} := .inr 0
  have hv : v ∉ cliqueVertices.{u} := by decide
  have hvx : G.Adj v x := by decide
  obtain ⟨f, hf, _⟩ := h (by decide) degreeEight_shape hA hsub hdegree hx hy trivial hx hxy hvx
  exact hv (hf ▸ (degreeEight_shape.preserves f x).mpr (hsub hx))

def atomArcFamily : Registration arcArena.{u} (type_of% @atom_internal_arc_trans_of_odd.{u}) where
  actual := arcActual
  bridge := Iff.rfl
  variation := ⟨@atom_internal_arc_trans_of_odd.{u}, arcErased, arcErasureFails⟩
  sensitivity := unitSensitivity _ _ arcErasureFails rfl
  dependence := by
    intro _
    let V := ULift.{u} (Fin 2)
    let v : V := ⟨0⟩
    refine ⟨V, ∅, {v}, ?_⟩
    intro h
    have he := congrFun h v
    change (v ∈ (∅ : Finset V)) = (v ∈ ({v} : Finset V)) at he
    simp at he

def atomArcAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@atom_internal_arc_trans_of_odd.{u}) (Realization arcSignature.{u}) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLDegreeEight.atomArcUnit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLDegreeEight.atomArcFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arcArena.{u}⟩
  objectArena := .source ⟨arcArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arcArena.{u} ⟨atomArcFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize arcSignature (fun _ _ A v => v ∈ A) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLDegreeEight
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "domain", "fn"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end AtomCounts

open Finset

section PairLabels

private abbrev Label := ULift.{u} (Fin 4)
private abbrev LabelPair := {s : Finset Label.{u} // s.card = 2}
private abbrev PairVertex := LabelPair.{u} ⊕ Label.{u}

private def pairAdj : PairVertex.{u} → PairVertex.{u} → Prop
  | .inl x, .inl y => x ≠ y ∧ (x.val ∩ y.val).Nonempty
  | .inl x, .inr y => y ∈ x.val
  | .inr x, .inl y => x ∈ y.val
  | .inr _, .inr _ => False

private def pairGraph : SimpleGraph PairVertex.{u} where
  Adj := pairAdj
  symm := ⟨by
    rintro (a | a) (b | b) h
    · exact ⟨h.1.symm, inter_comm a.val b.val ▸ h.2⟩
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by rintro (a | a) h; exacts [h.1 rfl, h]⟩

private instance pairAdjDecidable : DecidableRel pairGraph.{u}.Adj
  | .inl a, .inl b => inferInstanceAs (Decidable (a ≠ b ∧ (a.val ∩ b.val).Nonempty))
  | .inl a, .inr b => inferInstanceAs (Decidable (b ∈ a.val))
  | .inr a, .inl b => inferInstanceAs (Decidable (a ∈ b.val))
  | .inr _, .inr _ => isFalse id

private def pairSide : Finset PairVertex.{u} := univ.disjSum ∅

private theorem pairSide_iff_degree (v : PairVertex.{u}) :
    v ∈ pairSide ↔ pairGraph.degree v = 6 := by
  revert v
  decide

private def mapLabelPair (e : Equiv.Perm Label.{u}) : Equiv.Perm LabelPair.{u} where
  toFun s := ⟨s.val.map e.toEmbedding, by simp [s.prop]⟩
  invFun s := ⟨s.val.map e.symm.toEmbedding, by simp [s.prop]⟩
  left_inv s := Subtype.ext (by ext a; simp [mem_map_equiv])
  right_inv s := Subtype.ext (by ext a; simp [mem_map_equiv])

private def pairIso (e : Equiv.Perm Label.{u}) : pairGraph.{u} ≃g pairGraph.{u} where
  toEquiv := Equiv.sumCongr (mapLabelPair e) e
  map_rel_iff' := by
    rintro (a | a) (b | b)
    · change (mapLabelPair e a ≠ mapLabelPair e b ∧
        ((a.val.map e.toEmbedding) ∩ (b.val.map e.toEmbedding)).Nonempty) ↔
        a ≠ b ∧ (a.val ∩ b.val).Nonempty
      rw [← map_inter, map_nonempty, (mapLabelPair e).injective.ne_iff]
    · change e b ∈ a.val.map e.toEmbedding ↔ b ∈ a.val
      simp
    · change e a ∈ b.val.map e.toEmbedding ↔ a ∈ b.val
      simp
    · rfl

private theorem pairVertexTrans : ∀ a b : LabelPair.{u},
    ∃ e : Equiv.Perm Label.{u}, mapLabelPair e a = b := by
  decide

private theorem pairInternalTrans : ∀ a b c d : LabelPair.{u},
    pairGraph.Adj (.inl a) (.inl b) → pairGraph.Adj (.inl c) (.inl d) →
    ∃ e : Equiv.Perm Label.{u}, mapLabelPair e a = c ∧ mapLabelPair e b = d := by
  decide

private theorem pair_eq_insert {a : LabelPair.{u}} {i : Label.{u}} (hi : i ∈ a.val) :
    ∃ k, i ≠ k ∧ a.val = {i, k} := by
  have hc : (a.val.erase i).card = 1 := by rw [card_erase_of_mem hi, a.prop]
  obtain ⟨k, hk⟩ := card_eq_one.mp hc
  have hik : i ≠ k := fun he => notMem_erase i a.val (by
    rw [hk, mem_singleton]
    exact he)
  exact ⟨k, hik, by rw [← hk, insert_erase hi]⟩

private theorem pairCrossTrans (a b : LabelPair.{u}) (i j : Label.{u})
    (hi : i ∈ a.val) (hj : j ∈ b.val) :
    ∃ e : Equiv.Perm Label.{u}, mapLabelPair e a = b ∧ e i = j := by
  obtain ⟨k, hik, ha⟩ := pair_eq_insert hi
  obtain ⟨l, hjl, hb⟩ := pair_eq_insert hj
  let p := Equiv.swap i j
  have hp : p i = j := Equiv.swap_apply_left _ _
  have hpk : j ≠ p k := fun he => hik (p.injective (hp.trans he))
  let q := Equiv.swap (p k) l
  have hfix : q j = j := Equiv.swap_apply_of_ne_of_ne hpk hjl
  refine ⟨p.trans q, Subtype.ext ?_, by simp [hp, hfix]⟩
  change a.val.map (p.trans q).toEmbedding = b.val
  rw [ha, hb, map_insert, map_singleton]
  simp [hp, hfix, show q (p k) = l from Equiv.swap_apply_left _ _]

private theorem pairShape : ShapeL pairGraph.{u} pairSide where
  preserves f v := by
    have hdegree : pairGraph.degree v = pairGraph.degree (f v) := by
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
      apply card_equiv f.toEquiv
      intro w
      simp only [mem_neighborFinset]
      change pairGraph.Adj v w ↔ pairGraph.Adj (f v) (f w)
      exact f.map_adj_iff.symm
    rw [pairSide_iff_degree, pairSide_iff_degree, hdegree]
  vertex_trans := by
    rintro (a | a) (b | b) hab
    · obtain ⟨e, he⟩ := pairVertexTrans a b
      exact ⟨pairIso e, congrArg Sum.inl he⟩
    · simp [pairSide] at hab
    · simp [pairSide] at hab
    · exact ⟨pairIso (Equiv.swap a b), congrArg Sum.inr (Equiv.swap_apply_left a b)⟩
  no_adj_outside := by
    rintro (a | a) (b | b) ha hb hab <;> simp_all [pairSide, pairGraph, pairAdj]
  internal_nonempty := by
    let a : LabelPair.{u} := ⟨{⟨0⟩, ⟨1⟩}, by decide⟩
    let b : LabelPair.{u} := ⟨{⟨0⟩, ⟨2⟩}, by decide⟩
    exact ⟨.inl a, by simp [pairSide], .inl b, by simp [pairSide], by decide⟩
  cross_nonempty := by
    let a : LabelPair.{u} := ⟨{⟨0⟩, ⟨1⟩}, by decide⟩
    exact ⟨.inl a, by simp [pairSide], .inr ⟨0⟩, by simp [pairSide], by decide⟩
  internal_trans := by
    rintro (a | a) (b | b) (c | c) (d | d) ha hb hc hd hab hcd <;>
      simp only [pairSide, inr_mem_disjSum, notMem_empty] at ha hb hc hd
    obtain ⟨e, h₁, h₂⟩ := pairInternalTrans a b c d hab hcd
    exact ⟨pairIso e, Or.inl ⟨congrArg Sum.inl h₁, congrArg Sum.inl h₂⟩⟩
  cross_trans := by
    rintro (a | a) (i | i) (b | b) (j | j) ha hi hb hj hai hbj <;>
      simp only [pairSide, inr_mem_disjSum, inl_mem_disjSum, mem_univ, notMem_empty,
        not_true_eq_false] at ha hi hb hj
    obtain ⟨e, h₁, h₂⟩ := pairCrossTrans a b i j hai hbj
    exact ⟨pairIso e, congrArg Sum.inl h₁, congrArg Sum.inr h₂⟩

private abbrev labelCountSignature : Signature where
  Params := Type u
  State V := Finset V
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def labelCountActual : Realization labelCountSignature.{u} :=
  realize labelCountSignature (fun _ _ A => A.card) (fun e => nomatch e)

private def labelCountErased : Realization labelCountSignature.{u} :=
  realize labelCountSignature (fun _ _ _ => 7) (fun e => nomatch e)

private abbrev labelCountArena : Arena where
  signature := labelCountSignature.{u}
  Law R := ∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {U A : Finset V} [DecidableRel G.Adj] {n t : ℕ},
    ShapeL G U → A ⊆ U → A.card = n + 2 → 2 < n →
    Nat.choose (boundary G A).card 2 < R.readout () V A → 2 * (t - 1) = n →
    (∀ z ∈ boundary G A, (A.bipartiteBelow G.Adj z).card = t) →
    (∀ v ∈ A, ((univ \ U).bipartiteAbove G.Adj v).card = 2) →
    (∀ v ∈ A, (A.bipartiteAbove G.Adj v).card = n) → False

private theorem labelCountErasedFails : ¬ labelCountArena.{u}.Law labelCountErased := by
  intro h
  exact h (A := pairSide) (n := 4) (t := 3) pairShape Subset.rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

def atomLabelCountFamily : Registration labelCountArena.{u}
    (type_of% @atom_two_label_obstruction_of_counts.{u}) where
  actual := labelCountActual
  bridge := Iff.rfl
  variation := ⟨@atom_two_label_obstruction_of_counts.{u}, labelCountErased,
    labelCountErasedFails⟩
  sensitivity := unitSensitivity _ _ labelCountErasedFails rfl
  dependence := by
    intro _
    refine ⟨ULift.{u} (Fin 2), ∅, {⟨0⟩}, ?_⟩
    change (∅ : Finset (ULift.{u} (Fin 2))).card ≠ ({⟨0⟩} : Finset (ULift.{u} (Fin 2))).card
    decide

def atomLabelCountAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@atom_two_label_obstruction_of_counts.{u}) (Realization labelCountSignature.{u})
    Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLDegreeEight.atomLabelsUnit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLDegreeEight.atomLabelCountFamily
  realizationSource := none
  generated := false
  arena := .source ⟨labelCountArena.{u}⟩
  objectArena := .source ⟨labelCountArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source labelCountArena.{u} ⟨atomLabelCountFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize labelCountSignature (fun _ _ A => A.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLDegreeEight
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "domain", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PairLabels

end

end Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLDegreeEight
