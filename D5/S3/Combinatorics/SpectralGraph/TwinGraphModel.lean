/- GID: D5/S3/Combinatorics/SpectralGraph/TwinGraphModel
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/TwinGraphModel
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Rooted pair doubling, the cone construction, and the action on pair differences. -/

module

public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel

/-!
# The doubled graph with a root apex

In the doubled graph, each base vertex has two
copies. The extra apex sees both copies of the root. An optional internal
edge is permitted in each pair except the root pair.

Aguilar's twin criterion is equality of the two neighborhoods after
removing the other member of the pair (arXiv:1911.06398v1, Section III).
-/

@[expose] public section

open Matrix SimpleGraph

namespace D5.S3.Combinatorics.SpectralGraph.Aguilar

variable {V : Type*}

abbrev OddVertex (V : Type*) := Option (Fin 2 × V)

def copy (i : Fin 2) (v : V) : OddVertex V := some (i, v)

/-- The switch for the edge within a pair. The root pair has no internal edge. -/
def internalEdge (r : V) (extra : V → Prop) (v : V) : Prop :=
  v ≠ r ∧ extra v

instance [DecidableEq V] (r : V) (extra : V → Prop) [DecidablePred extra] :
    DecidablePred (internalEdge r extra) := fun v => by
  unfold internalEdge
  infer_instance

def oddGraph (H : SimpleGraph V) (r : V) (extra : V → Prop) :
    SimpleGraph (OddVertex V) where
  Adj
    | none, none => False
    | none, some (_, v) => v = r
    | some (_, v), none => v = r
    | some (i, v), some (j, w) => H.Adj v w ∨ (v = w ∧ i ≠ j ∧ internalEdge r extra v)
  symm.symm := by
    intro x y h
    cases x with
    | none => cases y <;> exact h
    | some x =>
      cases y with
      | none => exact h
      | some y =>
        rcases x with ⟨i, v⟩
        rcases y with ⟨j, w⟩
        change H.Adj v w ∨ (v = w ∧ i ≠ j ∧ internalEdge r extra v) at h
        rcases h with h | ⟨rfl, hij, hEdge⟩
        · exact Or.inl h.symm
        · exact Or.inr ⟨rfl, hij.symm, hEdge⟩
  loopless.irrefl := by
    rintro (_ | ⟨i, v⟩)
    · exact id
    · intro h
      exact h.elim H.irrefl fun h => h.2.1 rfl

variable (H : SimpleGraph V) (r : V) (extra : V → Prop)

@[simp] theorem oddGraph_adj_none_copy (i : Fin 2) (v : V) :
    (oddGraph H r extra).Adj none (copy i v) ↔ v = r := Iff.rfl

@[simp] theorem oddGraph_adj_copy_none (i : Fin 2) (v : V) :
    (oddGraph H r extra).Adj (copy i v) none ↔ v = r := Iff.rfl

theorem oddGraph_adj_copies (i j : Fin 2) (v w : V) :
    (oddGraph H r extra).Adj (copy i v) (copy j w) ↔
      H.Adj v w ∨ (v = w ∧ i ≠ j ∧ internalEdge r extra v) := Iff.rfl

instance [DecidableEq V] [DecidableRel H.Adj] [DecidablePred extra] :
    DecidableRel (oddGraph H r extra).Adj
  | none, none => isFalse id
  | none, some (_, _) => inferInstanceAs (Decidable (_ = _))
  | some (_, _), none => inferInstanceAs (Decidable (_ = _))
  | some (i, v), some (j, w) =>
      inferInstanceAs (Decidable (H.Adj v w ∨
        (v = w ∧ i ≠ j ∧ internalEdge r extra v)))

theorem copy_zero_ne_one (v : V) : copy 0 v ≠ copy 1 v := by
  simp [copy]

private theorem finTwo_cases : ∀ i : Fin 2, i = 0 ∨ i = 1 :=
  Fin.forall_fin_two.mpr ⟨Or.inl rfl, Or.inr rfl⟩

/-- The prescribed pair of vertices above a base vertex. -/
def twinPair (v : V) : Set (OddVertex V) := {copy 0 v, copy 1 v}

theorem twinPair_disjoint : Pairwise (fun v w : V => Disjoint (twinPair v) (twinPair w)) := by
  intro v w hvw
  rw [Set.disjoint_left]
  rintro x hx hy
  have base_of_mem {u : V} (h : x ∈ twinPair u) : x.map Prod.snd = some u := by
    simp only [twinPair, Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with rfl | rfl <;> rfl
  exact hvw (Option.some.inj ((base_of_mem hx).symm.trans (base_of_mem hy)))

private theorem oddGraph_adj_iff_of_outside (v : V) {x : OddVertex V}
    (h0 : x ≠ copy 0 v) (h1 : x ≠ copy 1 v) :
    (oddGraph H r extra).Adj (copy 0 v) x ↔ (oddGraph H r extra).Adj (copy 1 v) x := by
  rcases x with _ | ⟨i, w⟩
  · rfl
  change (oddGraph H r extra).Adj (copy 0 v) (copy i w) ↔
    (oddGraph H r extra).Adj (copy 1 v) (copy i w)
  have hvw : v ≠ w := by
    rintro rfl
    rcases finTwo_cases i with rfl | rfl
    · exact h0 rfl
    · exact h1 rfl
  simp [oddGraph_adj_copies, hvw]

theorem oddGraph_twin_neighborhoods (v : V) :
    (oddGraph H r extra).neighborSet (copy 0 v) \ {copy 1 v} =
      (oddGraph H r extra).neighborSet (copy 1 v) \ {copy 0 v} := by
  ext x
  simp only [Set.mem_sdiff, Set.mem_singleton_iff, SimpleGraph.mem_neighborSet]
  by_cases h0 : x = copy 0 v
  · subst x
    simp
  by_cases h1 : x = copy 1 v
  · subst x
    simp
  simpa only [h0, h1, not_false_eq_true, and_true] using
    oddGraph_adj_iff_of_outside H r extra v h0 h1

theorem oddGraph_connected (hH : H.Connected) : (oddGraph H r extra).Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨none, ?_⟩
  rintro (_ | ⟨i, v⟩)
  · exact .rfl
  let lift : H →g oddGraph H r extra :=
    ⟨copy i, fun h => Or.inl h⟩
  have apex_edge : (oddGraph H r extra).Adj none (copy i r) := rfl
  exact apex_edge.reachable.trans ((hH r v).map lift)

/-- A distinct nonneighbor of the root connects both root copies to the
apex in the complement. Every nonroot copy is adjacent to the apex there. -/
theorem oddGraph_compl_connected (s : V) (hs : s ≠ r) (hrs : ¬ H.Adj r s) :
    (oddGraph H r extra)ᶜ.Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨none, ?_⟩
  have apex_edge (i : Fin 2) (v : V) (hv : v ≠ r) :
      (oddGraph H r extra)ᶜ.Adj none (copy i v) :=
    (SimpleGraph.compl_adj _ _ _).mpr ⟨by simp [copy], hv⟩
  rintro (_ | ⟨i, v⟩)
  · exact .rfl
  by_cases hv : v = r
  · subst v
    have edge : (oddGraph H r extra)ᶜ.Adj (copy i r) (copy i s) := by
      rw [SimpleGraph.compl_adj, oddGraph_adj_copies]
      simp [copy, hs.symm, hrs]
    exact (apex_edge i s hs).reachable.trans edge.symm.reachable
  · exact (apex_edge i v hv).reachable

/-- Add a universal vertex, represented by the left summand. -/
def cone (G : SimpleGraph V) : SimpleGraph (Fin 1 ⊕ V) :=
  ((⊥ : SimpleGraph (Fin 1)) ⊕g Gᶜ)ᶜ

@[simp] theorem cone_adj_inr_inr (G : SimpleGraph V) (x y : V) :
    (cone G).Adj (.inr x) (.inr y) ↔ G.Adj x y := by
  rw [cone, SimpleGraph.compl_adj]
  simp only [SimpleGraph.sum_adj_inr, SimpleGraph.compl_adj, not_and, not_not]
  exact ⟨fun h => h.2 (fun e => h.1 (congrArg Sum.inr e)),
    fun h => ⟨fun e => h.ne (Sum.inr.inj e), fun _ => h⟩⟩

@[simp] theorem cone_adj_inl_inr (G : SimpleGraph V) (i : Fin 1) (x : V) :
    (cone G).Adj (.inl i) (.inr x) := by
  simp [cone, SimpleGraph.compl_adj]

theorem cone_connected (G : SimpleGraph V) : (cone G).Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨.inl 0, ?_⟩
  rintro (i | v)
  · rw [Subsingleton.elim i 0]
  · exact (cone_adj_inl_inr G 0 v).reachable

/-- Coning preserves equality of neighborhoods outside a prescribed pair. -/
private theorem cone_twin_neighborhoods (G : SimpleGraph V) {u v : V}
    (h : G.neighborSet u \ {v} = G.neighborSet v \ {u}) :
    (cone G).neighborSet (.inr u) \ {Sum.inr v} =
      (cone G).neighborSet (.inr v) \ {Sum.inr u} := by
  ext (i | x)
  · simp [SimpleGraph.adj_comm (cone G) (Sum.inr u) (Sum.inl i),
      SimpleGraph.adj_comm (cone G) (Sum.inr v) (Sum.inl i)]
  · have hx := Set.ext_iff.mp h x
    simpa only [Set.mem_sdiff, Set.mem_singleton_iff, SimpleGraph.mem_neighborSet,
      Sum.inr.injEq, cone_adj_inr_inr] using hx

theorem even_twin_neighborhoods (v : V) :
    (cone (oddGraph H r extra)).neighborSet (.inr (copy 0 v)) \ {Sum.inr (copy 1 v)} =
      (cone (oddGraph H r extra)).neighborSet (.inr (copy 1 v)) \ {Sum.inr (copy 0 v)} :=
  cone_twin_neighborhoods _ (oddGraph_twin_neighborhoods H r extra v)

theorem even_twinPair_disjoint :
    Pairwise (fun v w : V => Disjoint (Sum.inr '' twinPair v : Set (Fin 1 ⊕ OddVertex V))
      (Sum.inr '' twinPair w)) := by
  intro v w hvw
  exact Set.disjoint_image_of_injective Sum.inr_injective (twinPair_disjoint hvw)

theorem oddGraph_order [Fintype V] : Fintype.card (OddVertex V) = 2 * Fintype.card V + 1 := by
  simp

theorem evenGraph_order [Fintype V] :
    Fintype.card (Fin 1 ⊕ OddVertex V) = 2 * Fintype.card V + 2 := by
  rw [Fintype.card_sum, oddGraph_order]
  simp
  omega

private theorem oddGraph_adj_pair (v : V) :
    (oddGraph H r extra).Adj (copy 0 v) (copy 1 v) ↔ internalEdge r extra v := by
  simp [oddGraph_adj_copies]

section Laplacian

open scoped BigOperators

variable [Fintype V] [DecidableEq V] [DecidableRel H.Adj] [DecidablePred extra]

private theorem degree_sum {W : Type*} [Fintype W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (x : W) :
    G.degree x = ∑ y, if G.Adj x y then 1 else 0 := by
  simpa only [Nat.cast_id] using G.degree_eq_sum_if_adj (R := ℕ) x

/-- The apex has exactly the two root copies as neighbors. -/
theorem oddGraph_degree_apex : (oddGraph H r extra).degree none = 2 := by
  rw [degree_sum (oddGraph H r extra)]
  simp only [Fintype.sum_option, Fintype.sum_prod_type_right, Fin.sum_univ_two]
  change (if False then 1 else 0) + (∑ w : V, ((if w = r then 1 else 0) +
    (if w = r then 1 else 0))) = 2
  simp [Finset.sum_add_distrib]

/-- Each base neighbor gives two incident edges. The root gains one edge
to the apex, and an enabled internal edge adds one to the pair's degree. -/
theorem oddGraph_degree_copy (i : Fin 2) (v : V) :
    (oddGraph H r extra).degree (copy i v) =
      2 * H.degree v + (if v = r then 1 else 0) + (if internalEdge r extra v then 1 else 0) := by
  have fiber (w : V) :
      (∑ j : Fin 2, if (oddGraph H r extra).Adj (copy i v) (copy j w) then (1 : ℕ) else 0) =
        2 * (if H.Adj v w then 1 else 0) +
          (if w = v then (if internalEdge r extra v then 1 else 0) else 0) := by
    rw [Fin.sum_univ_two]
    by_cases hw : w = v
    · subst w
      rcases finTwo_cases i with rfl | rfl <;> simp [oddGraph_adj_copies]
    · by_cases hAdj : H.Adj v w <;> simp [oddGraph_adj_copies, hw, Ne.symm hw, hAdj]
  rw [degree_sum (oddGraph H r extra)]
  simp only [Fintype.sum_option, Fintype.sum_prod_type_right]
  change (if (oddGraph H r extra).Adj (copy i v) none then 1 else 0) +
    (∑ w : V, ∑ j : Fin 2,
      if (oddGraph H r extra).Adj (copy i v) (copy j w) then (1 : ℕ) else 0) = _
  simp only [oddGraph_adj_copy_none, fiber, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← degree_sum H]
  omega

/-- The Laplacian coefficient on the difference of the two copies. -/
def pairEigenvalue (v : V) : ℕ :=
  2 * H.degree v + (if v = r then 1 else 0) + 2 * (if internalEdge r extra v then 1 else 0)

variable {R : Type*}

omit [Fintype V] [DecidableRel H.Adj] [DecidablePred extra] in
/-- The difference of the coordinate vectors at the two copies of a vertex. -/
def pairDifference [Ring R] (v : V) : OddVertex V → R :=
  Pi.single (copy 0 v) 1 - Pi.single (copy 1 v) 1

/-- The Laplacian acts by the pair coefficient on the difference of the
coordinate vectors. Adjacency cancels at every vertex outside the pair. -/
theorem lapMatrix_mulVec_pairDifference [Ring R] (v : V) :
    (oddGraph H r extra).lapMatrix R *ᵥ pairDifference (R := R) v =
      (pairEigenvalue H r extra v : R) • pairDifference (R := R) v := by
  let G := oddGraph H r extra
  funext x
  change (G.lapMatrix R *ᵥ pairDifference (R := R) v) x =
    (pairEigenvalue H r extra v : R) * pairDifference (R := R) v x
  simp only [lapMatrix, Matrix.sub_mulVec, Pi.sub_apply, degMatrix_mulVec_apply]
  have adj_action :
      (G.adjMatrix R *ᵥ pairDifference (R := R) v) x =
        (if G.Adj x (copy 0 v) then 1 else 0) - (if G.Adj x (copy 1 v) then 1 else 0) := by
    simp only [pairDifference, Matrix.mulVec_sub, Pi.sub_apply, Matrix.mulVec_single_one,
      Matrix.col_apply, adjMatrix_apply]
  rw [adj_action]
  have hinternal :
      G.Adj (copy 0 v) (copy 1 v) ↔ internalEdge r extra v := oddGraph_adj_pair H r extra v
  have hinternal' :
      G.Adj (copy 1 v) (copy 0 v) ↔ internalEdge r extra v :=
    (G.adj_comm _ _).trans hinternal
  have degree (i : Fin 2) :
      G.degree (copy i v) = 2 * H.degree v + (if v = r then 1 else 0) +
        (if internalEdge r extra v then 1 else 0) := oddGraph_degree_copy H r extra i v
  by_cases hx0 : x = copy 0 v
  · subst x
    rw [degree]
    by_cases he : internalEdge r extra v <;>
      simp [pairEigenvalue, pairDifference, copy_zero_ne_one v,
        hinternal, he, Nat.cast_add, add_assoc, one_add_one_eq_two]
  by_cases hx1 : x = copy 1 v
  · subst x
    rw [degree]
    by_cases he : internalEdge r extra v
    · simp [pairEigenvalue, pairDifference, (copy_zero_ne_one v).symm, hinternal', he, Nat.cast_add]
      rw [← one_add_one_eq_two]
      abel
    · simp [pairEigenvalue, pairDifference, (copy_zero_ne_one v).symm, hinternal', he, Nat.cast_add]
  have hout : G.Adj x (copy 0 v) ↔ G.Adj x (copy 1 v) :=
    (G.adj_comm _ _).trans <|
      (oddGraph_adj_iff_of_outside H r extra v hx0 hx1).trans (G.adj_comm _ _)
  simp [pairDifference, hx0, hx1, hout]

end Laplacian

end D5.S3.Combinatorics.SpectralGraph.Aguilar
