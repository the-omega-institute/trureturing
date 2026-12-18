import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Combinatorics.Graph.ModularEdgeColoring.Coloring
import Mathlib.Combinatorics.SimpleGraph.Star
import D5.S3.Combinatorics.Graph.ModularEdgeColoring.GuoWuProblem52
set_option autoImplicit false

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open scoped BigOperators

namespace Reg.GuoWu52.Coloring

open _root_.GuoWu
open scoped Classical Sym2

noncomputable section

namespace ColorClass

private abbrev signature.{u} : Signature where
  Params := Σ V : Type u, Σ G : SimpleGraph V, Σ q : ℕ, G.edgeSet → Fin q
  State := fun p => Fin p.2.2.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ := fun p => SimpleGraph p.1
  Anchor := Empty
  finiteAnchor := inferInstance

private abbrev arena.{u} : Arena where
  signature := signature.{u}
  Law R := ∀ {V : Type u} {G : SimpleGraph V} {q : ℕ} (φ : G.edgeSet → Fin q) (c : Fin q),
    R.readout () ⟨V, G, q, φ⟩ c ≤ G

private def actual.{u} : Realization signature.{u} :=
  realize signature.{u} (fun _ p c => colorClass p.2.2.2 c) (fun a => nomatch a)

private def rejected.{u} : Realization signature.{u} :=
  realize signature.{u} (fun _ _ _ => ⊤) (fun a => nomatch a)

private theorem rejects.{u} : ¬ arena.{u}.Law rejected.{u} := by
  intro h
  let V := ULift.{u} (Fin 2)
  have bad := h (G := (⊥ : SimpleGraph V)) (q := 1) (fun _ => 0) 0
  exact (show ¬ (⊥ : SimpleGraph V).Adj ⟨0⟩ ⟨1⟩ by simp)
    (bad (show (⊤ : SimpleGraph V).Adj ⟨0⟩ ⟨1⟩ by decide))

def evidence.{u} : Registration arena.{u} (type_of% @GuoWu.colorClass_le.{u}) where
  actual := actual.{u}
  bridge := Iff.rfl
  variation := ⟨@GuoWu.colorClass_le.{u}, rejected.{u}, rejects.{u}⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected.{u}, ?_, rfl, rejects.{u}⟩
      intro j h
      exact (h (Subsingleton.elim _ _)).elim
    · intro a
      exact nomatch a
  dependence := by
    intro i
    cases i
    let V := ULift.{u} (Fin 2)
    let G : SimpleGraph V := ⊤
    let φ : G.edgeSet → Fin 2 := fun _ => 0
    have edge : G.Adj ⟨0⟩ ⟨1⟩ := by decide
    refine ⟨⟨V, G, 2, φ⟩, 0, 1, ?_⟩
    change colorClass φ 0 ≠ colorClass φ 1
    intro eq
    have yes : (colorClass φ 0).Adj ⟨0⟩ ⟨1⟩ := ⟨edge, rfl⟩
    obtain ⟨_, no⟩ : (colorClass φ 1).Adj ⟨0⟩ ⟨1⟩ := eq ▸ yes
    exact (by decide : (0 : Fin 2) ≠ 1) no

def registration.{u} :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@GuoWu.colorClass_le.{u}) (Realization signature.{u}) Unit Unit where
  unitName := Lean.Name.str ``GuoWu.colorClass_le "__information_unit"
  realizationName := ``evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨evidence.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} (fun _ p c => colorClass p.2.2.2 c) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.ModularEdgeColoring.Coloring
    definition := none
    coordinates := #[0, 1, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ColorClass

namespace DegreeSum

private abbrev signature.{u} : Signature where
  Params := Σ V : Type u, Σ G : SimpleGraph V, Σ _ : Fintype V, DecidableRel G.Adj
  State := fun p => p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ := fun _ => ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private abbrev arena.{u} : Arena where
  signature := signature.{u}
  Law R := ∀ {V : Type u} {G : SimpleGraph V} {q : ℕ} [fv : Fintype V] [dg : DecidableRel G.Adj]
      (φ : G.edgeSet → Fin q) (v : V),
    ∑ c, (colorClass φ c).degree v = R.readout () ⟨V, G, fv, dg⟩ v

private def actual.{u} : Realization signature.{u} :=
  realize signature.{u} (fun _ p v => letI : Fintype p.1 := p.2.2.1; letI : DecidableRel p.2.1.Adj := p.2.2.2; p.2.1.degree v) (fun a => nomatch a)

private def rejected.{u} : Realization signature.{u} :=
  realize signature.{u} (fun _ _ _ => 1) (fun a => nomatch a)

private theorem rejects.{u} : ¬ arena.{u}.Law rejected.{u} := by
  intro h
  let V := ULift.{u} (Fin 3)
  let φ : (⊥ : SimpleGraph V).edgeSet → Fin 1 := fun _ => 0
  have bad := h φ ⟨0⟩
  rw [sum_color_degrees] at bad
  change (⊥ : SimpleGraph V).degree ⟨0⟩ = 1 at bad
  simp at bad

def evidence.{u} : Registration arena.{u} (type_of% @GuoWu.sum_color_degrees.{u}) where
  actual := actual.{u}
  bridge := Iff.rfl
  variation := ⟨@GuoWu.sum_color_degrees.{u}, rejected.{u}, rejects.{u}⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected.{u}, ?_, rfl, rejects.{u}⟩
      intro j h
      exact (h (Subsingleton.elim _ _)).elim
    · intro a
      exact nomatch a
  dependence := by
    intro i
    cases i
    let V := ULift.{u} (Fin 3)
    let r : V := ⟨0⟩
    let w : V := ⟨1⟩
    let G := SimpleGraph.starGraph r
    refine ⟨⟨V, G, inferInstance, inferInstance⟩, r, w, ?_⟩
    change G.degree r ≠ G.degree w
    rw [SimpleGraph.degree_starGraph_center, SimpleGraph.degree_starGraph_of_ne_center (by decide : w ≠ r)]
    decide

def registration.{u} :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@GuoWu.sum_color_degrees.{u}) (Realization signature.{u}) Unit Unit where
  unitName := Lean.Name.str ``GuoWu.sum_color_degrees "__information_unit"
  realizationName := ``evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨evidence.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} (fun _ p v => letI : Fintype p.1 := p.2.2.1; letI : DecidableRel p.2.1.Adj := p.2.2.2; p.2.1.degree v) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.ModularEdgeColoring.Coloring
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end DegreeSum

namespace LowerBound

private abbrev signature : Signature where
  Params := ℕ
  State := fun _ => ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ := fun _ => ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private abbrev arena.{u} : Arena where
  signature := signature
  Law R := ∀ {V : Type u} {G : SimpleGraph V} {q : ℕ} [Fintype V] [DecidableRel G.Adj] [DecidableEq V]
      {k t : ℕ} (φ : G.edgeSet → Fin q) (X Y A : Finset V),
    2 ≤ k → t < k → X.card = 2 * k - t → Y.card = 2 * k → A.card = t → A ⊆ X →
    G.IsBipartiteWith (X : Set V) (Y : Set V) →
    (∀ v ∈ X, G.degree v = if v ∈ A then 2 * k else k) →
    (∀ v ∈ Y, G.degree v = k) → IsModularEdgeColoring k φ →
    k + (R.readout () k t ⌈/⌉ (2 * k - t)) ≤ q

private def actual : Realization signature :=
  realize signature (fun _ k t => t * (k - t)) (fun a => nomatch a)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 12) (fun a => nomatch a)

private theorem rejects.{u} : ¬ arena.{u}.Law rejected := by
  intro h
  obtain ⟨G, _, hbip, _, hX, hY, hA, hAX, hdeg, _, hleast⟩ :=
    _root_.GuoWu52.problem52_sharp_bipartite 2 1 (by decide) (by decide)
  obtain ⟨φ, hφ⟩ := hleast.1
  let V := ULift.{u} (_root_.GuoWu52.Vertices 2 1)
  let e : V ≃ _root_.GuoWu52.Vertices 2 1 := Equiv.ulift
  let H := G.comap e
  let f : H ≃g G := SimpleGraph.Iso.comap e G
  let color := φ ∘ f.mapEdgeSet
  let X' := (_root_.GuoWu52.X 2 1).map e.symm.toEmbedding
  let Y' := (_root_.GuoWu52.Y 2 1).map e.symm.toEmbedding
  let A' := (_root_.GuoWu52.A 2 1).map e.symm.toEmbedding
  have mem_map (s : Finset (_root_.GuoWu52.Vertices 2 1)) (v : V) :
      v ∈ s.map e.symm.toEmbedding ↔ e v ∈ s := by
    simp [Finset.mem_map_equiv]
  have bip : H.IsBipartiteWith (X' : Set V) (Y' : Set V) := by
    constructor
    · rw [Set.disjoint_left]
      exact fun v hv hw => Set.disjoint_left.mp hbip.disjoint ((mem_map _ v).mp hv)
        ((mem_map _ v).mp hw)
    · intro v w adj
      simpa only [X', Y', Finset.mem_coe, mem_map] using (hbip.mem_of_adj (f.map_adj_iff.mp adj))
  have degree_eq {J : SimpleGraph V} {K : SimpleGraph (_root_.GuoWu52.Vertices 2 1)}
      (g : J ≃g K) (v : V) : J.degree v = K.degree (g v) := by
    simpa only [SimpleGraph.card_neighborSet_eq_degree] using Fintype.card_congr (g.mapNeighborSet v)
  have degree (v : V) : H.degree v = if v ∈ A' then (2 * 2 : ℕ) else 2 := by
    have hd : H.degree v =
        if e v ∈ _root_.GuoWu52.A 2 1 then (2 * 2 : ℕ) else 2 :=
      (degree_eq f v).trans (hdeg (e v))
    by_cases hv : v ∈ A'
    · have he := (mem_map (_root_.GuoWu52.A 2 1) v).mp hv
      simpa [hv, he] using hd
    · have he : e v ∉ _root_.GuoWu52.A 2 1 :=
        fun h => hv ((mem_map (_root_.GuoWu52.A 2 1) v).mpr h)
      rw [ite_eq_right he] at hd
      simpa only [ite_eq_right hv] using hd
  have colorDegree (v : V) (c : Fin (_root_.GuoWu52.ceilingPalette 2 1)) :
      (colorClass color c).degree v = (colorClass φ c).degree (e v) := by
    let g : colorClass color c ≃g colorClass φ c :=
      { toEquiv := e
        map_rel_iff' := by
          intro a b
          constructor
          · rintro ⟨adj, col⟩
            exact ⟨f.map_adj_iff.mpr adj, col⟩
          · rintro ⟨adj, col⟩
            exact ⟨f.map_adj_iff.mp adj, col⟩ }
    exact degree_eq g v
  have hcolor : IsModularEdgeColoring 2 color := by
    intro v c
    rw [colorDegree]
    exact hφ (e v) c
  have AX : A' ⊆ X' := fun {v} hv => (mem_map _ v).mpr (hAX ((mem_map _ v).mp hv))
  have dY (v : V) (hv : v ∈ Y') : H.degree v = 2 := by
    rw [degree, ite_eq_right]
    intro hvA
    exact Set.disjoint_left.mp bip.disjoint (AX hvA) hv
  have bad := h (k := 2) (t := 1) color X' Y' A' (by decide) (by decide)
    (by simpa [X'] using hX) (by simpa [Y'] using hY) (by simpa [A'] using hA)
    AX bip (fun v _ => degree v) dY hcolor
  exact (by decide : ¬ 6 ≤ _root_.GuoWu52.ceilingPalette 2 1) bad

def evidence.{u} : Registration arena.{u} (type_of% @GuoWu.bipartite_lower_bound.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@GuoWu.bipartite_lower_bound.{u}, rejected, rejects.{u}⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejects.{u}⟩
      intro j h
      exact (h (Subsingleton.elim _ _)).elim
    · intro a
      exact nomatch a
  dependence := by
    intro i
    cases i
    exact ⟨2, 0, 1, by decide⟩

def registration.{u} :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@GuoWu.bipartite_lower_bound.{u}) (Realization signature) Unit Unit where
  unitName := Lean.Name.str ``GuoWu.bipartite_lower_bound "__information_unit"
  realizationName := ``evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨evidence.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ k t => t * (k - t)) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.ModularEdgeColoring.Coloring
    definition := none
    coordinates := #[6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg", "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end LowerBound

end

end Reg.GuoWu52.Coloring
