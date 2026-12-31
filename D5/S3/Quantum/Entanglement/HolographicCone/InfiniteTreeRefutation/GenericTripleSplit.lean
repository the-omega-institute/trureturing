/- GID: D5/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeRefutation/GenericTripleSplit
   generality: G
   mirror-B: D5/B/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeRefutation/GenericTripleSplit
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: none
   digest: Splitting an arbitrary boundary color -/

module

public import D5.S3.Quantum.Entanglement.HolographicCone.TreeRefutation.GraphModel
public import D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeRefutation.FiniteGraphRealization
import all D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeRefutation.FiniteGraphRealization
public import D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeRefutation.ColorProfiles
import all D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeRefutation.TripleGraphLift
public import D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeRefutation.TripleGraphLift
import all D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeRefutation.ColorProfiles
import all D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeRefutation.Coarsening
import Mathlib.Logic.Equiv.Fin.Basic

/-! Splitting an arbitrary boundary color -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeTopologyRefutation
open D5.S3.Quantum.Entanglement.HolographicCone.TreeTopologyConjectureRefutation

/-- Explicitly enumerate all colors except the distinguished color. -/
public def otherColorsEquiv {N : ℕ} (p : Fin (N + 1)) :
    {q : Fin (N + 1) // q ≠ p} ≃ Fin N :=
  (Equiv.subtypeEquiv (Equiv.swap p (Fin.last N))
    (by intro q; simp [Equiv.swap_apply_eq_iff])).trans
      (finSuccAboveEquiv (Fin.last N)).symm

/-- The retained old colors and three new colors, in the exact graph indexing. -/
@[expose] public def splitColorEquiv {N : ℕ} (p : Fin (N + 1)) :
    {q : Fin (N + 1) // q ≠ p} ⊕ Fin 3 ≃ Fin (N + 3) :=
  (Equiv.sumCongr (otherColorsEquiv p) (Equiv.refl (Fin 3))).trans finSumFinEquiv

@[simp] public theorem splitColorEquiv_third {N : ℕ} (p : Fin (N + 1)) :
    splitColorEquiv p (Sum.inr (2 : Fin 3)) = Fin.last (N + 2) := rfl

public noncomputable abbrev distinguishGraph {N : ℕ} (G : GraphModel N)
    (p : Fin (N + 1)) : GraphModel N where
  numVerts := G.numVerts
  w := G.w
  nonneg := G.nonneg
  symm := G.symm
  diag := G.diag
  label v := (G.label v).map (Equiv.swap p (Fin.last N))
  appears q := by
    obtain ⟨r, hr⟩ := (Equiv.swap p (Fin.last N)).surjective q
    obtain ⟨v, hv⟩ := G.appears r
    exact ⟨v, by simp [hv, hr]⟩

private theorem distinguishGraph_eq_recolor {N : ℕ} (G : GraphModel N) (p : Fin (N + 1)) :
    distinguishGraph G p = recolor G (Equiv.swap p (Fin.last N))
      (Equiv.swap p (Fin.last N)).surjective := rfl

public theorem distinguishGraph_label {N : ℕ} (G : GraphModel N) (p : Fin (N + 1))
    (v : Fin G.numVerts) :
    (distinguishGraph G p).label v = some (Fin.last N) ↔ G.label v = some p := by
  cases hv : G.label v with
  | none => simp [hv]
  | some q => simp [hv, Equiv.swap_apply_eq_iff]

@[simp] theorem pullback_swap_single {N : ℕ} (p : Fin (N + 1)) :
    pullbackCoalition (Equiv.swap p (Fin.last N)) {Fin.last N} = {p} := by
  ext q
  simp [pullbackCoalition, Equiv.swap_apply_eq_iff]

public theorem distinguishGraph_single_entropy {N : ℕ} (G : GraphModel N) (p : Fin (N + 1)) :
    entropy (distinguishGraph G p) {Fin.last N} = entropy G {p} := by
  rw [distinguishGraph_eq_recolor, entropy_recolor, pullback_swap_single]

public theorem distinguishGraph_unique {N : ℕ} (G : GraphModel N) (p : Fin (N + 1))
    (vp : Fin G.numVerts) (hu : ∀ v, G.label v = some p ↔ v = vp) :
    ∀ v, (distinguishGraph G p).label v = some (Fin.last N) ↔ v = vp := by
  intro v
  exact (distinguishGraph_label G p v).trans (hu v)

public theorem distinguishGraph_positive {N : ℕ} (G : GraphModel N) (p : Fin (N + 1))
    (hw : 0 < entropy G {p}) : 0 < entropy (distinguishGraph G p) {Fin.last N} := by
  rwa [distinguishGraph_single_entropy]

/-- Three-leaf splitting at an arbitrary uniquely realized boundary color. -/
@[expose] public noncomputable def tripleSplitAt {N : ℕ} (G : GraphModel N) (p : Fin (N + 1))
    (vp : Fin G.numVerts) (hu : ∀ v, G.label v = some p ↔ v = vp)
    (hw : 0 < entropy G {p}) : GraphModel (N + 2) :=
  tripleSplitGraph (distinguishGraph G p) vp
    (distinguishGraph_unique G p vp hu) (distinguishGraph_positive G p hw)

public theorem tripleSplitAt_port_bulk {N : ℕ} (G : GraphModel N) (p : Fin (N + 1))
    (vp : Fin G.numVerts) (hu : ∀ v, G.label v = some p ↔ v = vp)
    (hw : 0 < entropy G {p}) :
    (tripleSplitAt G p vp hu hw).label (Fin.castAdd 3 vp) = none := by
  have hp := (hu vp).mpr rfl
  simp [tripleSplitAt, tripleSplitGraph, distinguishGraph, hp]

public theorem tripleSplitAt_leaf_label {N : ℕ} (G : GraphModel N) (p : Fin (N + 1))
    (vp : Fin G.numVerts) (hu : ∀ v, G.label v = some p ↔ v = vp)
    (hw : 0 < entropy G {p}) (j : Fin 3) :
    (tripleSplitAt G p vp hu hw).label (Fin.natAdd G.numVerts j) =
      some (splitColorEquiv p (Sum.inr j)) := by
  simp [tripleSplitAt, tripleSplitGraph, splitColorEquiv]

/-- Old coalitions in the original, unpermuted boundary colors. -/
public def originalCoalition {N : ℕ} (p : Fin (N + 1)) (A : Finset (Fin N)) (b : Bool) :
    Finset (Fin (N + 1)) :=
  pullbackCoalition (Equiv.swap p (Fin.last N)) (oldCoalition N A b)

@[simp] theorem mem_original_distinguished {N : ℕ} (p : Fin (N + 1))
    (A : Finset (Fin N)) (b : Bool) : p ∈ originalCoalition p A b ↔ b = true := by
  simp [originalCoalition, pullbackCoalition]

theorem originalCoalition_true {N : ℕ} (p : Fin (N + 1)) (A : Finset (Fin N)) :
    originalCoalition p A true = originalCoalition p A false ∪ {p} := by
  ext q
  simp only [originalCoalition, pullbackCoalition, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_singleton]
  have ht := oldCoalition_union N A ∅ false true
  rw [Finset.union_empty, Bool.false_or, oldCoalition_single] at ht
  rw [ht]
  simp [Equiv.swap_apply_eq_iff, or_comm]

/-- Exact cut optimization, for every old coalition and every set of new leaves. -/
theorem entropy_tripleSplitAt {N : ℕ} (G : GraphModel N) (p : Fin (N + 1))
    (vp : Fin G.numVerts) (hu : ∀ v, G.label v = some p ↔ v = vp)
    (hw : 0 < entropy G {p}) (A : Finset (Fin N)) (B : Finset (Fin 3)) :
    entropy (tripleSplitAt G p vp hu hw) (newCoalition N A B) =
      min (entropy G (originalCoalition p A false) + B.card * entropy G {p})
        (entropy G (originalCoalition p A true) + (3 - B.card : ℕ) * entropy G {p}) := by
  unfold tripleSplitAt
  rw [entropy_tripleSplitGraph]
  simp only [distinguishGraph_eq_recolor, entropy_recolor, originalCoalition,
    pullback_swap_single]

public def splitOldPart {N : ℕ} (X : Finset (Fin (N + 3))) : Finset (Fin N) :=
  Finset.univ.filter (fun i => Fin.castAdd 3 i ∈ X)

public def splitLeafPart {N : ℕ} (X : Finset (Fin (N + 3))) : Finset (Fin 3) :=
  Finset.univ.filter (fun i => Fin.natAdd N i ∈ X)

theorem splitCoalition_reconstruct {N : ℕ} (X : Finset (Fin (N + 3))) :
    newCoalition N (splitOldPart X) (splitLeafPart X) = X := by
  apply colorJoin_ext (m := N) (n := 3) <;> intro i
  all_goals simp [newCoalition, splitOldPart, splitLeafPart]

theorem splitLeafPart_card_le {N : ℕ} (X : Finset (Fin (N + 3))) :
    (splitLeafPart X).card ≤ 3 := by
  simpa using Finset.card_le_univ (splitLeafPart X)

/-- The exact minimum identity for an arbitrary new boundary coalition. -/
public theorem entropy_tripleSplitAt_all {N : ℕ} (G : GraphModel N) (p : Fin (N + 1))
    (vp : Fin G.numVerts) (hu : ∀ v, G.label v = some p ↔ v = vp)
    (hw : 0 < entropy G {p}) (X : Finset (Fin (N + 3))) :
    entropy (tripleSplitAt G p vp hu hw) X =
      min (entropy G (originalCoalition p (splitOldPart X) false) +
          (splitLeafPart X).card * entropy G {p})
        (entropy G (originalCoalition p (splitOldPart X) false ∪ {p}) +
          (3 - (splitLeafPart X).card : ℕ) * entropy G {p}) := by
  have h := entropy_tripleSplitAt G p vp hu hw (splitOldPart X) (splitLeafPart X)
  rw [splitCoalition_reconstruct, originalCoalition_true] at h
  exact h

public theorem tripleSplitAt_old_weight {N : ℕ} (G : GraphModel N) (p : Fin (N + 1))
    (vp u v : Fin G.numVerts) (hu : ∀ v, G.label v = some p ↔ v = vp)
    (hw : 0 < entropy G {p}) :
    (tripleSplitAt G p vp hu hw).w (Fin.castAdd 3 u) (Fin.castAdd 3 v) = G.w u v :=
  tripleSplitGraph_old_weight _ _ _ _ _ _

public theorem tripleSplitAt_unique_last {N : ℕ} (G : GraphModel N) (p : Fin (N + 1))
    (vp : Fin G.numVerts) (hu : ∀ v, G.label v = some p ↔ v = vp)
    (hw : 0 < entropy G {p}) (v : Fin (G.numVerts + 3)) :
    (tripleSplitAt G p vp hu hw).label v = some (Fin.last (N + 2)) ↔
      v = Fin.natAdd G.numVerts (2 : Fin 3) :=
  tripleSplitGraph_unique_last _ _ _ _ _

public theorem tripleSplitAt_leaf_weight {N : ℕ} (G : GraphModel N) (p : Fin (N + 1))
    (vp : Fin G.numVerts) (hu : ∀ v, G.label v = some p ↔ v = vp)
    (hw : 0 < entropy G {p}) (j : Fin 3) (v : Fin (G.numVerts + 3)) :
    (tripleSplitAt G p vp hu hw).w (Fin.natAdd G.numVerts j) v =
      if v = Fin.castAdd 3 vp then entropy G {p} else 0 := by
  unfold tripleSplitAt
  rw [split_leaf_weight, distinguishGraph_single_entropy]

public theorem tripleSplitAt_old_positive {N : ℕ} (G : GraphModel N) (p : Fin (N + 1))
    (vp u v : Fin G.numVerts) (hu : ∀ v, G.label v = some p ↔ v = vp)
    (hw : 0 < entropy G {p}) (h : 0 < G.w u v) :
    0 < (tripleSplitAt G p vp hu hw).w (Fin.castAdd 3 u) (Fin.castAdd 3 v) := by
  rwa [tripleSplitAt_old_weight]

/-- Every new boundary vertex has exactly one positive-weight neighbor. -/
public theorem tripleSplitAt_leaf_adj {N : ℕ} (G : GraphModel N) (p : Fin (N + 1))
    (vp : Fin G.numVerts) (hu : ∀ v, G.label v = some p ↔ v = vp)
    (hw : 0 < entropy G {p}) (j : Fin 3) (v : Fin (G.numVerts + 3)) :
    0 < (tripleSplitAt G p vp hu hw).w (Fin.natAdd G.numVerts j) v ↔
      v = Fin.castAdd 3 vp := by
  rw [tripleSplitAt_leaf_weight]
  split_ifs with h <;> simp [h, hw]

public theorem tripleSplitAt_last_entropy {N : ℕ} (G : GraphModel N) (p : Fin (N + 1))
    (vp : Fin G.numVerts) (hu : ∀ v, G.label v = some p ↔ v = vp)
    (hw : 0 < entropy G {p}) :
    entropy (tripleSplitAt G p vp hu hw) {Fin.last (N + 2)} = entropy G {p} := by
  unfold tripleSplitAt
  rw [tripleSplitGraph_last_entropy, distinguishGraph_single_entropy]

/-- The quotient sends each new leaf to the original distinguished color. -/
public def splitAtQuotient {N : ℕ} (p : Fin (N + 1)) : Fin (N + 3) → Fin (N + 1) :=
  (Equiv.swap p (Fin.last N)) ∘ tripleColorQuotient N

theorem splitAtQuotient_surjective {N : ℕ} (p : Fin (N + 1)) :
    Function.Surjective (splitAtQuotient p) :=
  (Equiv.swap p (Fin.last N)).surjective.comp (tripleColorQuotient_surjective N)

theorem tripleSplitAt_coarsening {N : ℕ} (G : GraphModel N) (p : Fin (N + 1))
    (vp : Fin G.numVerts) (hu : ∀ v, G.label v = some p ↔ v = vp)
    (hw : 0 < entropy G {p}) (X : Finset (Fin (N + 1))) :
    entropy (tripleSplitAt G p vp hu hw) (pullbackCoalition (splitAtQuotient p) X) =
      entropy G X := by
  have hp : pullbackCoalition (splitAtQuotient p) X =
      pullbackCoalition (tripleColorQuotient N)
        (pullbackCoalition (Equiv.swap p (Fin.last N)) X) := by
    ext q
    constructor
    · intro h
      have hq := (Finset.mem_filter.mp h).2
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩
    · intro h
      have hq := (Finset.mem_filter.mp (Finset.mem_filter.mp h).2).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩
  unfold tripleSplitAt
  rw [hp, tripleSplitGraph_coarsening, distinguishGraph_eq_recolor, entropy_recolor]
  congr 1
  ext q
  simp [pullbackCoalition]

public theorem tripleSplitAt_no_tree {N : ℕ} (G : GraphModel N) (p : Fin (N + 1))
    (vp : Fin G.numVerts) (hu : ∀ v, G.label v = some p ↔ v = vp)
    (hw : 0 < entropy G {p})
    (hn : ¬ ∃ T : GraphModel N, IsTreeModel T ∧ ∀ X, entropy T X = entropy G X) :
    ¬ ∃ T : GraphModel (N + 2), IsTreeModel T ∧
      ∀ X, entropy T X = entropy (tripleSplitAt G p vp hu hw) X :=
  no_tree_of_coarsening (splitAtQuotient p) (splitAtQuotient_surjective p)
    _ _ (tripleSplitAt_coarsening G p vp hu hw) hn

public theorem tripleSplitAt_no_forest {N : ℕ} (G : GraphModel N) (p : Fin (N + 1))
    (vp : Fin G.numVerts) (hu : ∀ v, G.label v = some p ↔ v = vp)
    (hw : 0 < entropy G {p})
    (hn : ¬ HasFiniteForestRealization N (entropy G)) :
    ¬ HasFiniteForestRealization (N + 2) (entropy (tripleSplitAt G p vp hu hw)) := by
  intro hf
  have ht := (finiteForest_iff_finiteTree _).mp hf
  exact tripleSplitAt_no_tree G p vp hu hw
    (fun h => hn ((finiteForest_iff_finiteTree _).mpr h)) ht

public theorem finitePort_unique {N : ℕ} {V : Type} [Fintype V]
    (G : HolographicGraph N V) (p : Fin (N + 1)) (vp : V)
    (hu : ∀ v, G.boundaryLabel v = some p ↔ v = vp) :
    ∀ v, G.model.label v = some p ↔ v = G.index vp := by
  intro v
  constructor
  · intro h
    have hh : G.boundaryLabel (G.index.symm v) = some p := by
      simpa [HolographicGraph.boundaryLabel] using h
    have he := congrArg G.index ((hu _).mp hh)
    simpa using he
  · rintro rfl
    exact (hu vp).mpr rfl

/-- The same construction on any finite vertex type, retaining its old vertices. -/
@[expose] public noncomputable def tripleSplitFiniteGraph {N : ℕ} {V : Type} [Fintype V]
    (G : HolographicGraph N V) (p : Fin (N + 1)) (vp : V)
    (hu : ∀ v, G.boundaryLabel v = some p ↔ v = vp)
    (hw : 0 < entropy G.model {p}) : HolographicGraph (N + 2) (V ⊕ Fin 3) where
  model := tripleSplitAt G.model p (G.index vp) (finitePort_unique G p vp hu) hw
  index := (Equiv.sumCongr G.index (Equiv.refl (Fin 3))).trans finSumFinEquiv

end D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeTopologyRefutation
