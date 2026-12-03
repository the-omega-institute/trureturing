/- GID: D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/EdgeOrbits
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/EdgeOrbits
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The Burnside graph count is a sum of powers of two indexed by edge orbits. -/

module

public import D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.GraphClasses
public import Mathlib.Data.Sym.Card
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Perm.DomMulAct

/-!
# Burnside enumeration of simple graph classes

Graphs fixed by a vertex permutation are equivalent to Boolean colorings
of its orbits on unordered distinct vertex pairs. Burnside’s lemma gives
the enumeration of the same unlabeled graph classes used in the cloning bound.
-/

@[expose] public section

namespace LinPiersonClone

section Burnside

local instance relabelAction (α : Type*) : MulAction (Equiv.Perm α) (SimpleGraph α) where
  smul p G := G.comap p.symm
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

private def graphClassEquivOrbits (n : ℕ) :
    GraphClass n ≃ MulAction.orbitRel.Quotient (Equiv.Perm (Fin n)) (SimpleGraph (Fin n)) :=
  Quotient.congrRight (by
    intro G H
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    change Nonempty (G ≃g H) ↔ ∃ p : Equiv.Perm (Fin n), H.comap p.symm = G
    constructor
    · rintro ⟨e⟩
      refine ⟨e.toEquiv.symm, ?_⟩
      ext x y
      exact e.map_adj_iff
    · rintro ⟨p, hp⟩
      exact ⟨hp ▸ SimpleGraph.Iso.comap p.symm H⟩)

private theorem fixedBy_iff_adj {α : Type*} (p : Equiv.Perm α) (G : SimpleGraph α) :
    G ∈ MulAction.fixedBy (SimpleGraph α) p ↔ ∀ x y, G.Adj (p x) (p y) ↔ G.Adj x y := by
  change G.comap p.symm = G ↔ _
  constructor
  · intro h x y
    have hxy := congrArg (fun H : SimpleGraph α ↦ H.Adj (p x) (p y)) h
    simpa only [SimpleGraph.comap_adj, Equiv.symm_apply_apply] using Iff.of_eq hxy.symm
  · intro h
    ext x y
    simpa only [SimpleGraph.comap_adj, Equiv.apply_symm_apply] using (h (p.symm x) (p.symm y)).symm

abbrev PossibleEdge (α : Type*) := {e : Sym2 α // ¬ e.IsDiag}

def permuteEdge {α : Type*} (p : Equiv.Perm α) (e : PossibleEdge α) :
    PossibleEdge α :=
  ⟨e.val.map p, fun h ↦ e.property ((Sym2.isDiag_map p.injective).mp h)⟩

/-- The quotient identifies an unordered pair with its image under the permutation. -/
abbrev EdgeOrbit {α : Type*} (p : Equiv.Perm α) :=
  Quot (fun e e' : PossibleEdge α ↦ permuteEdge p e = e')

private def edgeOrbit {α : Type*} (p : Equiv.Perm α) (e : PossibleEdge α) : EdgeOrbit p :=
  Quot.mk _ e

private theorem edgeOrbit_permute {α : Type*} (p : Equiv.Perm α) (e : PossibleEdge α) :
    edgeOrbit p (permuteEdge p e) = edgeOrbit p e :=
  (Quot.sound (r := fun e e' ↦ permuteEdge p e = e') rfl).symm

private theorem fixedBy_edge {α : Type*} {p : Equiv.Perm α} {G : SimpleGraph α}
    (h : G ∈ MulAction.fixedBy (SimpleGraph α) p) (e : PossibleEdge α) :
    (permuteEdge p e).val ∈ G.edgeSet ↔ e.val ∈ G.edgeSet := by
  change e.val.map p ∈ G.edgeSet ↔ e.val ∈ G.edgeSet
  induction e.val using Sym2.inductionOn with
  | _ x y =>
    exact (fixedBy_iff_adj p G).mp h x y

private def graphOfEdgeColors {α : Type*} {p : Equiv.Perm α}
    (f : EdgeOrbit p → Bool) : SimpleGraph α :=
  SimpleGraph.fromEdgeSet {e | ∃ he : ¬ e.IsDiag, f (edgeOrbit p ⟨e, he⟩) = true}

private theorem graphOfEdgeColors_mem {α : Type*} {p : Equiv.Perm α}
    (f : EdgeOrbit p → Bool) (e : PossibleEdge α) :
    e.val ∈ (graphOfEdgeColors f).edgeSet ↔ f (edgeOrbit p e) = true := by
  simp [graphOfEdgeColors, SimpleGraph.edgeSet_fromEdgeSet, Sym2.mem_diagSet, e.property]

private theorem graphOfEdgeColors_fixed {α : Type*} {p : Equiv.Perm α}
    (f : EdgeOrbit p → Bool) : graphOfEdgeColors f ∈ MulAction.fixedBy (SimpleGraph α) p := by
  apply (fixedBy_iff_adj p _).mpr
  intro x y
  by_cases hxy : x = y
  · subst y
    simp
  · let e : PossibleEdge α := ⟨s(x, y), fun h ↦ hxy (Sym2.mk_isDiag_iff.mp h)⟩
    change (permuteEdge p e).val ∈ (graphOfEdgeColors f).edgeSet ↔
      e.val ∈ (graphOfEdgeColors f).edgeSet
    rw [graphOfEdgeColors_mem, graphOfEdgeColors_mem, edgeOrbit_permute]

private noncomputable def colorsOfFixedGraph {α : Type*} {p : Equiv.Perm α}
    (G : MulAction.fixedBy (SimpleGraph α) p) : EdgeOrbit p → Bool := by
  classical
  exact Quot.lift (fun e : PossibleEdge α ↦ decide (e.val ∈ G.val.edgeSet))
    (by
      rintro e _ rfl
      exact Bool.eq_iff_iff.mpr (by simpa using (fixedBy_edge G.property e).symm))

private theorem colorsOfFixedGraph_spec {α : Type*} {p : Equiv.Perm α}
    (G : MulAction.fixedBy (SimpleGraph α) p) (e : PossibleEdge α) :
    colorsOfFixedGraph G (edgeOrbit p e) = true ↔ e.val ∈ G.val.edgeSet := by
  classical
  simp [colorsOfFixedGraph, edgeOrbit]

private noncomputable def fixedGraphEquivEdgeColors {α : Type*} (p : Equiv.Perm α) :
    MulAction.fixedBy (SimpleGraph α) p ≃ (EdgeOrbit p → Bool) where
  toFun := colorsOfFixedGraph
  invFun f := ⟨graphOfEdgeColors f, graphOfEdgeColors_fixed f⟩
  left_inv G := by
    apply Subtype.ext
    apply SimpleGraph.edgeSet_injective
    apply Set.ext
    intro e
    by_cases he : e.IsDiag
    · exact iff_of_false (he.notMem_edgeSet _) (he.notMem_edgeSet _)
    · exact (graphOfEdgeColors_mem (colorsOfFixedGraph G) ⟨e, he⟩).trans
        (colorsOfFixedGraph_spec G ⟨e, he⟩)
  right_inv f := by
    funext q
    induction q using Quot.ind with
    | _ e =>
      exact Bool.eq_iff_iff.mpr ((colorsOfFixedGraph_spec _ e).trans (graphOfEdgeColors_mem f e))

noncomputable def edgeOrbitCount {n : ℕ} (p : Equiv.Perm (Fin n)) : ℕ :=
  Nat.card (EdgeOrbit p)

/-- Burnside's count for the same quotient used by the cloning map. -/
theorem graphCount_burnside (n : ℕ) :
    graphCount n * n.factorial = ∑ p : Equiv.Perm (Fin n), 2 ^ edgeOrbitCount p := by
  classical
  let : Fintype (MulAction.orbitRel.Quotient (Equiv.Perm (Fin n)) (SimpleGraph (Fin n))) :=
    Fintype.ofFinite _
  let : ∀ p : Equiv.Perm (Fin n), Fintype (MulAction.fixedBy (SimpleGraph (Fin n)) p) :=
    fun _ ↦ Fintype.ofFinite _
  have h := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
    (Equiv.Perm (Fin n)) (SimpleGraph (Fin n))
  rw [Fintype.card_perm, Fintype.card_fin, ← Nat.card_eq_fintype_card,
    ← Nat.card_congr (graphClassEquivOrbits n)] at h
  rw [graphCount, ← h]
  apply Finset.sum_congr rfl
  intro p _
  let : Fintype (EdgeOrbit p) := Fintype.ofFinite _
  rw [Fintype.card_congr (fixedGraphEquivEdgeColors p), Fintype.card_fun, Fintype.card_bool,
    edgeOrbitCount, Nat.card_eq_fintype_card]


theorem edgeOrbitCount_one (n : ℕ) :
    edgeOrbitCount (1 : Equiv.Perm (Fin n)) = n.choose 2 := by
  have h (e : PossibleEdge (Fin n)) : permuteEdge 1 e = e := by
    apply Subtype.ext
    change Sym2.map id e.val = e.val
    rw [Sym2.map_id, id_eq]
  let e : EdgeOrbit (1 : Equiv.Perm (Fin n)) ≃ PossibleEdge (Fin n) :=
    { toFun := Quot.lift id (fun x y hxy ↦ (h x).symm.trans hxy)
      invFun := edgeOrbit 1
      left_inv := by
        intro q
        induction q using Quot.ind with
        | _ x => rfl
      right_inv := fun _ ↦ rfl }
  change Nat.card (EdgeOrbit (1 : Equiv.Perm (Fin n))) = n.choose 2
  rw [Nat.card_congr e]
  change Nat.card (Sym2.diagSetᶜ : Set (Sym2 (Fin n))) = n.choose 2
  rw [Nat.card_eq_fintype_card, Sym2.card_diagSet_compl, Fintype.card_fin]

end Burnside

end LinPiersonClone
