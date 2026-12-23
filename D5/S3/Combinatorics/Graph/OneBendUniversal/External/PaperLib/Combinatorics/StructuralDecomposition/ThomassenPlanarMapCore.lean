/- GID: D5/S3/Combinatorics/Graph/OneBendUniversal/External/PaperLib/Combinatorics/StructuralDecomposition/ThomassenPlanarMapCore
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/OneBendUniversal/External/PaperLib/Combinatorics/StructuralDecomposition/ThomassenPlanarMapCore
   mirror-E: none(waiver:external-source-adaptation)
   anchors: []
   utility: none
   digest: Planar-map and permutation machinery for canonical graph layouts. -/

/- Adapted source: https://raw.githubusercontent.com/google-deepmind/formal-papers/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Combinatorics/StructuralDecomposition/ThomassenPlanarMap.lean.
License: docs/reports/licenses/OneBendPaperLib-LICENSE.txt; upstream copyright and attribution retained.
Changes: selected proof declarations and their source imports, aligned Lean and Mathlib APIs
with the pinned versions, split independent sections and changed D5 import paths.
Retire transplanted declarations when the actual pinned Mathlib supplies equivalent results
and replace their consumers by direct applications of that source. No independent
mathematical novelty or escape credit is claimed for the borrowed proof.
-/

module

public import D5.S3.Combinatorics.Graph.OneBendUniversal.External.PaperLib.Combinatorics.RibbonGraph.Contraction
public import Mathlib.Combinatorics.SimpleGraph.Dart
import Mathlib.GroupTheory.Perm.Cycle.Basic
import D5.S3.Combinatorics.Graph.OneBendUniversal.External.TauCeti.GroupTheory.Perm.SwapFactors
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.Quiver.Path.Vertices
public import Mathlib.Combinatorics.Quiver.Path.Decomposition
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.WellFounded
public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.Nodup
public import Mathlib.Combinatorics.Quiver.Basic
public import Mathlib.Tactic.TypeStar
public import Mathlib.Combinatorics.Quiver.Cast
public import Mathlib.Combinatorics.Quiver.Subquiver
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Combinatorics.Graph.Delete
public import Mathlib.Combinatorics.Graph.Simple
public import Mathlib.Order.Minimal
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.Graph.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.Graph.Lattice
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Mathlib.Combinatorics.Graph.Basic
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Set.Card
public import Mathlib.Basic.Finite.Sum
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Finset.Sum
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Group.Submonoid.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Abel
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.Hom.Lattice
public import Mathlib.Order.SupClosed
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Order.Sublattice
public import Mathlib.Algebra.Order.Group.Nat
public import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.Order.Pi
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Algebra.Order.Group.PosPart
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Tactic.Positivity
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Combinatorial Planar Maps, Facial Simplicity, and Vertex Deletion

Develops combinatorial genus-zero maps (`SimpleGraph.PlanarMap`) on simple graphs via vertex
rotations and Euler's dart formula `V - E + F = 2`, together with:

1. **Permutation and Euler-characteristic algebra**: `SimpleGraph.dartSymmPerm`, orbit-count and
   `dartEulerChar` additivity over `Equiv.Perm.sumCongr` and invariant subtype partitions, and
   pretransitivity of subgroup restrictions onto orbits.
2. **Combinatorial planar maps (`SimpleGraph.PlanarMap`)**: rotation permutation `rot`, forward
   face-walk permutation `facePerm := rot * dartSymmPerm`, isomorphism transport `PlanarMap.ofIso`,
   and the concrete base case `SimpleGraph.planarMap_completeGraph_fin4` on $K_4$.
3. **Vertex-connectivity bridges and facial cycle simplicity**: finite characterizations of
   `IsVertexConnected 2` and `IsVertexConnected 3`, and the pure-algebraic proof that in any
   $2$-connected planar map every face visits each vertex at most once
   (`SimpleGraph.PlanarMap.eq_of_sameFace_of_fst_eq`).
4. **Vertex deletion (`SimpleGraph.PlanarMap.deleteVertex`)**: deleting a vertex from a
   $2$-connected planar map merges its incident faces into a single boundary face while preserving
   all non-incident faces identically and keeping `dartEulerChar = 2`.

## Main declarations

* `SimpleGraph.dartSymmPerm`, `SimpleGraph.orbitCount_sumCongr`,
  `SimpleGraph.dartEulerChar_sumCongr`, `SimpleGraph.dartEulerChar_subtypePerm_add`
* `SimpleGraph.PlanarMap`, `SimpleGraph.PlanarMap.facePerm`, `SimpleGraph.PlanarMap.SameFace`,
  `SimpleGraph.PlanarMap.ofIso`, `SimpleGraph.planarMap_completeGraph_fin4`
* `SimpleGraph.PlanarMap.eq_of_sameFace_of_fst_eq`
* `SimpleGraph.PlanarMap.deleteVertex`,
  `SimpleGraph.PlanarMap.deleteVertex_sameFace_of_not_incident`,
  `SimpleGraph.PlanarMap.deleteVertex_mem_merged_iff`
-/

/- Adapted source: https://raw.githubusercontent.com/TauCetiProject/TauCeti/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Combinatorics/SimpleGraph/Connectivity/ArrowWalk.lean.
License: docs/reports/licenses/TauCeti-LICENSE.txt; upstream copyright and attribution retained.
Changes: selected proof declarations and their source imports, aligned Lean and Mathlib APIs
with the pinned versions, split independent sections and changed D5 import paths.
Retire transplanted declarations when the actual pinned Mathlib supplies equivalent results
and replace their consumers by direct applications of that source. No independent
mathematical novelty or escape credit is claimed for the borrowed proof.
-/

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

public section

universe u

namespace SimpleGraph

variable {V : Type u} (G : SimpleGraph V)

variable {G}

namespace Walk

variable {u v w : V}

end Walk

end SimpleGraph

namespace TauCeti.ArrowWalk

open SimpleGraph

variable {V : Type u} {G : SimpleGraph V}

variable {u v w : V}

end TauCeti.ArrowWalk

namespace SimpleGraph

variable {V : Type u} {G : SimpleGraph V}

namespace Walk

variable {u v : V}

end Walk

/-! ### Reachability -/

variable {s t : V}

/-- Two vertices of a set `S` are reachable in the subgraph induced on `S` exactly when some walk
of `G` between them visits only vertices of `S`. -/
theorem reachable_induce_iff {S : Set V} {s t : S} :
    (G.induce S).Reachable s t ↔ ∃ p : G.Walk s t, ∀ v ∈ p.support, v ∈ S := by
  refine ⟨fun ⟨q⟩ ↦ ⟨q.map (Embedding.induce S).toHom, fun v hv ↦ ?_⟩,
    fun ⟨p, hp⟩ ↦ ⟨p.induce S hp⟩⟩
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 (q.support_map (Embedding.induce S).toHom ▸ hv)
  exact x.2

end SimpleGraph
end


/- Adapted source: https://raw.githubusercontent.com/TauCetiProject/TauCeti/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Combinatorics/SimpleGraph/Connectivity/VertexConnectivity.lean.
License: docs/reports/licenses/TauCeti-LICENSE.txt; upstream copyright and attribution retained.
Changes: selected proof declarations and their source imports, aligned Lean and Mathlib APIs
with the pinned versions, split independent sections and changed D5 import paths.
Retire transplanted declarations when the actual pinned Mathlib supplies equivalent results
and replace their consumers by direct applications of that source. No independent
mathematical novelty or escape credit is claimed for the borrowed proof.
-/

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

public section

open Finset

universe u

namespace SimpleGraph

variable {V : Type u} {G H : SimpleGraph V} {k l : ℕ∞} {u v w : V}

/-! ### Vertex reachability -/

variable (G k u v) in
/-- Two vertices are `k`-vertex-reachable if they remain reachable after deleting any set of fewer
than `k` vertices other than themselves. -/
def IsVertexReachable : Prop :=
  ∀ ⦃s : Set V⦄, s.encard < k → (hu : u ∉ s) → (hv : v ∉ s) →
    (G.induce sᶜ).Reachable ⟨u, hu⟩ ⟨v, hv⟩

theorem isVertexReachable_def : G.IsVertexReachable k u v ↔
    ∀ ⦃s : Set V⦄, s.encard < k → (hu : u ∉ s) → (hv : v ∉ s) →
      (G.induce sᶜ).Reachable ⟨u, hu⟩ ⟨v, hv⟩ :=
  Iff.rfl

/-- Vertex reachability through walks: after deleting fewer than `k` vertices other than `u` and
`v`, some walk from `u` to `v` avoids the deleted vertices. -/
theorem isVertexReachable_iff_exists_walk : G.IsVertexReachable k u v ↔
    ∀ ⦃s : Set V⦄, s.encard < k → u ∉ s → v ∉ s → ∃ p : G.Walk u v, ∀ x ∈ p.support, x ∉ s := by
  simp only [isVertexReachable_def, reachable_induce_iff, Set.mem_compl_iff]

/-- Vertex reachability at a smaller threshold follows from vertex reachability at a larger
one. -/
@[gcongr]
theorem IsVertexReachable.anti (hkl : k ≤ l) (h : G.IsVertexReachable l u v) :
    G.IsVertexReachable k u v :=
  fun _ hs ↦ h (hs.trans_le hkl)

/-- Reachability is `1`-vertex-reachability. -/
@[simp]
theorem isVertexReachable_one : G.IsVertexReachable 1 u v ↔ G.Reachable u v := by
  simp [isVertexReachable_iff_exists_walk, Reachable]

theorem IsVertexReachable.reachable (hk : k ≠ 0) (h : G.IsVertexReachable k u v) :
    G.Reachable u v :=
  isVertexReachable_one.mp (h.anti (Order.one_le_iff_ne_zero.mpr hk))

namespace Iso

end Iso

/-! ### Vertex connectivity -/

variable (G k) in
/-- A graph is `k`-vertex-connected if it has at least `k + 1` vertices and any two vertices are
`k`-vertex-reachable. For finite `k` this asks for more than `k` vertices; for `k = ⊤` it asks for
infinitely many. -/
def IsVertexConnected : Prop :=
  k + 1 ≤ ENat.card V ∧ ∀ u v, G.IsVertexReachable k u v

/-- A graph is `k`-vertex-connected exactly when it has at least `k + 1` vertices and stays
preconnected after deleting any set of fewer than `k` vertices. -/
theorem isVertexConnected_iff : G.IsVertexConnected k ↔
    k + 1 ≤ ENat.card V ∧ ∀ ⦃s : Set V⦄, s.encard < k → (G.induce sᶜ).Preconnected :=
  and_congr_right fun _ ↦ ⟨fun h _ hs ⟨u, hu⟩ ⟨v, hv⟩ ↦ h u v hs hu hv,
    fun h u v _ hs hu hv ↦ h hs ⟨u, hu⟩ ⟨v, hv⟩⟩

theorem IsVertexConnected.add_one_le_card (h : G.IsVertexConnected k) : k + 1 ≤ ENat.card V :=
  h.1

/-- A vertex-connected graph on a finite vertex type has more vertices than its finite
connectivity threshold. -/
theorem IsVertexConnected.add_one_le_natCard [Finite V] {n : ℕ}
    (h : G.IsVertexConnected n) : n + 1 ≤ Nat.card V := by
  have hcard := h.add_one_le_card
  rw [ENat.card_eq_coe_natCard] at hcard
  exact_mod_cast hcard

namespace Iso

end Iso

theorem IsVertexConnected.nonempty (h : G.IsVertexConnected k) : Nonempty V :=
  (ENat.one_le_card_iff_nonempty V).1 (le_add_self.trans h.1)

theorem IsVertexConnected.preconnected (hk : k ≠ 0) (h : G.IsVertexConnected k) :
    G.Preconnected :=
  fun u v ↦ (h.2 u v).reachable hk

theorem IsVertexConnected.connected (hk : k ≠ 0) (h : G.IsVertexConnected k) : G.Connected :=
  (connected_iff G).2 ⟨h.preconnected hk, h.nonempty⟩

/-! ### Subgraph walks and cycle connectivity -/

/-! ### The numerical invariant -/

/-! ### Menger's theorem -/

/-! ### Whitney's inequality -/

end SimpleGraph
end


@[expose] public section

open Equiv Equiv.Perm

namespace SimpleGraph

section PermEulerHelpers

variable {A B X : Type*}

/-- The dart-reversal involution `d ↦ d.symm` on `G.Dart`. -/
def dartSymmPerm {V : Type*} (G : SimpleGraph V) : Perm G.Dart where
  toFun := Dart.symm
  invFun := Dart.symm
  left_inv := Dart.symm_symm
  right_inv := Dart.symm_symm

@[simp]
theorem dartSymmPerm_apply {V : Type*} (G : SimpleGraph V) (d : G.Dart) :
    G.dartSymmPerm d = d.symm := rfl

theorem oneBendFiniteDart {V : Type*} [Finite V] (G : SimpleGraph V) : Finite G.Dart :=
  Finite.of_injective (fun d : G.Dart ↦ d.toProd) (fun _ _ h ↦ by apply Dart.ext; exact h)

theorem involutive_dartSymmPerm {V : Type*} (G : SimpleGraph V) :
    Function.Involutive G.dartSymmPerm :=
  Dart.symm_symm

theorem dartSymmPerm_ne_self {V : Type*} (G : SimpleGraph V) (d : G.Dart) :
    G.dartSymmPerm d ≠ d := by
  intro h
  have hfst : d.snd = d.fst := congrArg (fun x : G.Dart ↦ x.fst) h
  exact d.adj.ne hfst.symm

theorem isPerfectMatching_dartSymmPerm {V : Type*} (G : SimpleGraph V) :
    TauCeti.IsPerfectMatching G.dartSymmPerm :=
  TauCeti.isPerfectMatching_iff.mpr ⟨G.involutive_dartSymmPerm, G.dartSymmPerm_ne_self⟩

theorem sumCongr_zpow (σ₁ : Perm A) (σ₂ : Perm B) (k : ℤ) :
    (σ₁.sumCongr σ₂) ^ k = (σ₁ ^ k).sumCongr (σ₂ ^ k) := by
  let f : Perm A × Perm B →* Perm (A ⊕ B) :=
    { toFun := fun p ↦ p.1.sumCongr p.2
      map_one' := Equiv.ext fun x ↦ by cases x <;> rfl
      map_mul' := fun _ _ ↦ Equiv.ext fun x ↦ by cases x <;> rfl }
  have h := map_zpow f (σ₁, σ₂) k
  simpa [f] using h.symm

theorem sameCycle_sumCongr_inl {σ₁ : Perm A} {σ₂ : Perm B} {a₁ a₂ : A} :
    (σ₁.sumCongr σ₂).SameCycle (Sum.inl a₁) (Sum.inl a₂) ↔ σ₁.SameCycle a₁ a₂ := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [sumCongr_zpow] at hk
    exact Sum.inl.inj hk
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [sumCongr_zpow]
    exact congrArg Sum.inl hk

theorem sameCycle_sumCongr_inr {σ₁ : Perm A} {σ₂ : Perm B} {b₁ b₂ : B} :
    (σ₁.sumCongr σ₂).SameCycle (Sum.inr b₁) (Sum.inr b₂) ↔ σ₂.SameCycle b₁ b₂ := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [sumCongr_zpow] at hk
    exact Sum.inr.inj hk
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [sumCongr_zpow]
    exact congrArg Sum.inr hk

theorem not_sameCycle_sumCongr_inl_inr (σ₁ : Perm A) (σ₂ : Perm B) (a : A) (b : B) :
    ¬ (σ₁.sumCongr σ₂).SameCycle (Sum.inl a) (Sum.inr b) := by
  rintro ⟨k, hk⟩
  rw [sumCongr_zpow] at hk
  exact Sum.inl_ne_inr hk

/-- Orbit count is additive under disjoint sums of permutations `Equiv.Perm.sumCongr`. -/
theorem orbitCount_sumCongr [Finite A] [Finite B] (σ₁ : Perm A) (σ₂ : Perm B) :
    TauCeti.orbitCount (σ₁.sumCongr σ₂) = TauCeti.orbitCount σ₁ + TauCeti.orbitCount σ₂ := by
  let φ : Quotient (SameCycle.setoid σ₁) ⊕ Quotient (SameCycle.setoid σ₂) →
      Quotient (SameCycle.setoid (σ₁.sumCongr σ₂)) :=
    Sum.elim
      (Quotient.map Sum.inl fun _ _ h ↦ sameCycle_sumCongr_inl.mpr h)
      (Quotient.map Sum.inr fun _ _ h ↦ sameCycle_sumCongr_inr.mpr h)
  have hinj : Function.Injective φ := by
    rintro (q₁ | q₁) (q₂ | q₂) h
    · induction q₁ using Quotient.inductionOn with | _ a₁ =>
      induction q₂ using Quotient.inductionOn with | _ a₂ =>
      exact congrArg Sum.inl (Quotient.sound (sameCycle_sumCongr_inl.mp (Quotient.exact h)))
    · induction q₁ using Quotient.inductionOn with | _ a₁ =>
      induction q₂ using Quotient.inductionOn with | _ b₂ =>
      exact (not_sameCycle_sumCongr_inl_inr σ₁ σ₂ a₁ b₂ (Quotient.exact h)).elim
    · induction q₁ using Quotient.inductionOn with | _ b₁ =>
      induction q₂ using Quotient.inductionOn with | _ a₂ =>
      exact (not_sameCycle_sumCongr_inl_inr σ₁ σ₂ a₂ b₁ (Quotient.exact h).symm).elim
    · induction q₁ using Quotient.inductionOn with | _ b₁ =>
      induction q₂ using Quotient.inductionOn with | _ b₂ =>
      exact congrArg Sum.inr (Quotient.sound (sameCycle_sumCongr_inr.mp (Quotient.exact h)))
  have hsurj : Function.Surjective φ := by
    intro q
    induction q using Quotient.inductionOn with | _ x =>
    rcases x with a | b
    · exact ⟨Sum.inl (Quotient.mk _ a), rfl⟩
    · exact ⟨Sum.inr (Quotient.mk _ b), rfl⟩
  have hcard := Nat.card_congr (Equiv.ofBijective φ ⟨hinj, hsurj⟩)
  rw [Nat.card_sum] at hcard
  rw [TauCeti.orbitCount_def, TauCeti.orbitCount_def, TauCeti.orbitCount_def]
  exact hcard.symm

/-- `dartEulerChar` is additive under `Equiv.Perm.sumCongr`. -/
theorem dartEulerChar_sumCongr [Fintype A] [Fintype B] (ρ₁ α₁ : Perm A) (ρ₂ α₂ : Perm B) :
    TauCeti.dartEulerChar (ρ₁.sumCongr ρ₂) (α₁.sumCongr α₂) =
      TauCeti.dartEulerChar ρ₁ α₁ + TauCeti.dartEulerChar ρ₂ α₂ := by
  have hmul : (α₁.sumCongr α₂) * (ρ₁.sumCongr ρ₂) = (α₁ * ρ₁).sumCongr (α₂ * ρ₂) :=
    Equiv.ext fun x ↦ by cases x <;> rfl
  rw [TauCeti.dartEulerChar_eq_sum_sub_card, TauCeti.dartEulerChar_eq_sum_sub_card,
    TauCeti.dartEulerChar_eq_sum_sub_card, hmul, orbitCount_sumCongr, orbitCount_sumCongr,
    orbitCount_sumCongr, Fintype.card_sum]
  omega

/-- `dartEulerChar` splits additively across any `(ρ, α)`-invariant predicate `P`. -/
theorem dartEulerChar_subtypePerm_add [Fintype X] (ρ α : Perm X) (P : X → Prop) [DecidablePred P]
    (hρ : ∀ x, P (ρ x) ↔ P x) (hα : ∀ x, P (α x) ↔ P x) :
    TauCeti.dartEulerChar (ρ.subtypePerm hρ) (α.subtypePerm hα) +
        TauCeti.dartEulerChar (ρ.subtypePerm (p := fun x ↦ ¬ P x) fun x ↦ not_congr (hρ x))
          (α.subtypePerm (p := fun x ↦ ¬ P x) fun x ↦ not_congr (hα x)) =
      TauCeti.dartEulerChar ρ α := by
  let e : {x // P x} ⊕ {x // ¬ P x} ≃ X := Equiv.sumCompl P
  have hρ_eq : e.permCongr ((ρ.subtypePerm hρ).sumCongr
      (ρ.subtypePerm (p := fun x ↦ ¬ P x) fun x ↦ not_congr (hρ x))) = ρ := by
    apply Equiv.ext; intro x
    by_cases hx : P x
    · simp [e, Equiv.sumCompl_symm_apply_of_pos hx]
    · simp [e, Equiv.sumCompl_symm_apply_of_neg hx]
  have hα_eq : e.permCongr ((α.subtypePerm hα).sumCongr
      (α.subtypePerm (p := fun x ↦ ¬ P x) fun x ↦ not_congr (hα x))) = α := by
    apply Equiv.ext; intro x
    by_cases hx : P x
    · simp [e, Equiv.sumCompl_symm_apply_of_pos hx]
    · simp [e, Equiv.sumCompl_symm_apply_of_neg hx]
  rw [← dartEulerChar_sumCongr, ← TauCeti.dartEulerChar_permCongr e, hρ_eq, hα_eq]

/-- Equivalent three-orbit `dartEulerChar` formula using `ρ * α`. -/
theorem dartEulerChar_eq_sum_sub_card_mul_right [Fintype X] (ρ α : Perm X) :
    TauCeti.dartEulerChar ρ α =
      (TauCeti.orbitCount ρ : ℤ) + TauCeti.orbitCount α + TauCeti.orbitCount (ρ * α) -
        Fintype.card X := by
  rw [TauCeti.dartEulerChar_eq_sum_sub_card, TauCeti.orbitCount_mul_comm α ρ]

/-- Restricting `(ρ, α)` to a single orbit of `Subgroup.closure {ρ, α}` yields a pretransitive
action of the restricted closure. -/
theorem isPretransitive_closure_subtypePerm_orbit (ρ α : Perm X) (x₀ : X) :
    let H := Subgroup.closure ({ρ, α} : Set (Perm X))
    let P : X → Prop := fun x ↦ x ∈ MulAction.orbit H x₀
    have hρ : ∀ x, P (ρ x) ↔ P x := fun x ↦ by
      change ρ x ∈ MulAction.orbit H x₀ ↔ x ∈ MulAction.orbit H x₀
      constructor
      · rintro ⟨⟨g, hg⟩, hgx⟩
        have hgx' : g x₀ = ρ x := hgx
        refine ⟨⟨ρ⁻¹ * g, mul_mem (inv_mem (Subgroup.subset_closure (by simp))) hg⟩, ?_⟩
        change (ρ⁻¹ * g) x₀ = x
        rw [Perm.mul_apply, hgx']; simp
      · rintro ⟨⟨g, hg⟩, hgx⟩
        have hgx' : g x₀ = x := hgx
        refine ⟨⟨ρ * g, mul_mem (Subgroup.subset_closure (by simp)) hg⟩, ?_⟩
        change (ρ * g) x₀ = ρ x
        rw [Perm.mul_apply, hgx']
    have hα : ∀ x, P (α x) ↔ P x := fun x ↦ by
      change α x ∈ MulAction.orbit H x₀ ↔ x ∈ MulAction.orbit H x₀
      constructor
      · rintro ⟨⟨g, hg⟩, hgx⟩
        have hgx' : g x₀ = α x := hgx
        refine ⟨⟨α⁻¹ * g, mul_mem (inv_mem (Subgroup.subset_closure (by simp))) hg⟩, ?_⟩
        change (α⁻¹ * g) x₀ = x
        rw [Perm.mul_apply, hgx']; simp
      · rintro ⟨⟨g, hg⟩, hgx⟩
        have hgx' : g x₀ = x := hgx
        refine ⟨⟨α * g, mul_mem (Subgroup.subset_closure (by simp)) hg⟩, ?_⟩
        change (α * g) x₀ = α x
        rw [Perm.mul_apply, hgx']
    MulAction.IsPretransitive
      (Subgroup.closure ({ρ.subtypePerm hρ, α.subtypePerm hα} : Set (Perm {x // P x})))
      {x // P x} := by
  intro H P hρ hα
  let K := Subgroup.closure ({ρ.subtypePerm hρ, α.subtypePerm hα} : Set (Perm {x // P x}))
  have hmem_inv : ∀ g ∈ H, ∀ x, P (g x) ↔ P x := fun g hg x ↦ by
    constructor
    · rintro ⟨⟨k, hk⟩, hkx⟩
      have hkx' : k x₀ = g x := hkx
      refine ⟨⟨g⁻¹ * k, mul_mem (inv_mem hg) hk⟩, ?_⟩
      change (g⁻¹ * k) x₀ = x
      rw [Perm.mul_apply, hkx']; simp
    · rintro ⟨⟨k, hk⟩, hkx⟩
      have hkx' : k x₀ = x := hkx
      refine ⟨⟨g * k, mul_mem hg hk⟩, ?_⟩
      change (g * k) x₀ = g x
      rw [Perm.mul_apply, hkx']
  have hlift : ∀ g (hg : g ∈ H), g.subtypePerm (hmem_inv g hg) ∈ K := by
    intro g hg
    refine Subgroup.closure_induction (p := fun g hg ↦ g.subtypePerm (hmem_inv g hg) ∈ K)
      ?_ ?_ ?_ ?_ hg
    · intro g hgen
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hgen
      rcases hgen with rfl | rfl
      · exact Subgroup.subset_closure (by simp)
      · exact Subgroup.subset_closure (by simp)
    · convert K.one_mem; apply Equiv.ext; intro y; rfl
    · intro g₁ g₂ hg₁ hg₂ ih₁ ih₂
      convert K.mul_mem ih₁ ih₂; apply Equiv.ext; intro y; rfl
    · intro g hg ih
      convert K.inv_mem ih; apply Equiv.ext; intro y; rfl
  refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_⟩
  rcases ha with ⟨⟨g₁, hg₁⟩, rfl⟩
  rcases hb with ⟨⟨g₂, hg₂⟩, rfl⟩
  have hg : g₂ * g₁⁻¹ ∈ H := mul_mem hg₂ (inv_mem hg₁)
  refine ⟨⟨(g₂ * g₁⁻¹).subtypePerm (hmem_inv _ hg), hlift _ hg⟩, ?_⟩
  apply Subtype.ext
  change (g₂ * g₁⁻¹) (g₁ x₀) = g₂ x₀
  simp

end PermEulerHelpers

section PlanarMapCore

variable {V W : Type*}

/-- A combinatorial genus-zero (spherical/planar) map on a simple graph `G`: a vertex-rotation
permutation `rot` of `G.Dart` preserving dart tails, transitive on each vertex's outgoing darts,
and satisfying Euler's dart formula `V - E + F = 2`. -/
structure PlanarMap (G : SimpleGraph V) where
  /-- Cyclic vertex-rotation permutation on `G.Dart`. -/
  rot : Perm G.Dart
  rot_fst : ∀ d : G.Dart, (rot d).fst = d.fst
  sameCycle_of_fst_eq : ∀ d₁ d₂ : G.Dart, d₁.fst = d₂.fst → rot.SameCycle d₁ d₂
  euler_eq_two :
    (TauCeti.orbitCount rot : ℤ) + TauCeti.orbitCount G.dartSymmPerm +
      TauCeti.orbitCount (G.dartSymmPerm * rot) = (Nat.card G.Dart : ℤ) + 2

namespace PlanarMap

/-- The forward face-walk permutation `rot * dartSymmPerm`: maps a dart `(u → v)` to the next
dart `(v → w)` along the same face boundary. -/
def facePerm {G : SimpleGraph V} (M : PlanarMap G) : Perm G.Dart :=
  M.rot * G.dartSymmPerm

theorem facePerm_def {G : SimpleGraph V} (M : PlanarMap G) :
    M.facePerm = M.rot * G.dartSymmPerm := rfl

theorem finite_dart [Finite V] {G : SimpleGraph V} (_ : PlanarMap G) : Finite G.Dart :=
  SimpleGraph.oneBendFiniteDart G

/-- Two darts belong to the same face of `M` when they lie in the same cycle of `M.facePerm`. -/
def SameFace {G : SimpleGraph V} (M : PlanarMap G) (d₁ d₂ : G.Dart) : Prop :=
  M.facePerm.SameCycle d₁ d₂

@[simp]
theorem facePerm_apply {G : SimpleGraph V} (M : PlanarMap G) (d : G.Dart) :
    M.facePerm d = M.rot d.symm := rfl

theorem facePerm_fst {G : SimpleGraph V} (M : PlanarMap G) (d : G.Dart) :
    (M.facePerm d).fst = d.snd := by
  rw [facePerm_apply, M.rot_fst]
  rfl

theorem sameFace_refl {G : SimpleGraph V} (M : PlanarMap G) (d : G.Dart) :
    M.SameFace d d :=
  SameCycle.refl M.facePerm d

theorem sameFace_symm {G : SimpleGraph V} (M : PlanarMap G) {d₁ d₂ : G.Dart}
    (h : M.SameFace d₁ d₂) : M.SameFace d₂ d₁ :=
  h.symm

theorem dartEulerChar_eq_two {G : SimpleGraph V} [Fintype G.Dart] (M : PlanarMap G) :
    TauCeti.dartEulerChar M.rot G.dartSymmPerm = 2 := by
  rw [TauCeti.dartEulerChar_eq_sum_sub_card, ← Nat.card_eq_fintype_card]
  have h := M.euler_eq_two
  omega

/-- Construct a `PlanarMap G` from `TauCeti.dartEulerChar rot G.dartSymmPerm = 2`. -/
def ofDartEulerChar {G : SimpleGraph V} [Fintype G.Dart]
    (rot : Perm G.Dart)
    (rot_fst : ∀ d : G.Dart, (rot d).fst = d.fst)
    (sameCycle_of_fst_eq : ∀ d₁ d₂ : G.Dart, d₁.fst = d₂.fst → rot.SameCycle d₁ d₂)
    (heuler : TauCeti.dartEulerChar rot G.dartSymmPerm = 2) : PlanarMap G where
  rot := rot
  rot_fst := rot_fst
  sameCycle_of_fst_eq := sameCycle_of_fst_eq
  euler_eq_two := by
    rw [TauCeti.dartEulerChar_eq_sum_sub_card, ← Nat.card_eq_fintype_card] at heuler
    omega

/-- In a planar map on a graph without isolated vertices, the number of `rot`-orbits equals the
number of vertices. -/
theorem orbitCount_rot_eq_card {G : SimpleGraph V} [Fintype V]
    (M : PlanarMap G) (hnoiso : ∀ v : V, ∃ w : V, G.Adj v w) :
    TauCeti.orbitCount M.rot = Fintype.card V := by
  have hfst_zpow : ∀ (k : ℤ) (d : G.Dart), ((M.rot ^ k) d).fst = d.fst := by
    intro k
    refine Int.induction_on k (fun d ↦ by simp) ?_ ?_
    · intro n ih d
      rw [zpow_add_one, Perm.mul_apply, ih, M.rot_fst]
    · intro n ih d
      rw [zpow_sub_one, Perm.mul_apply, ih]
      simpa using (M.rot_fst (M.rot⁻¹ d)).symm
  let φ : Quotient (SameCycle.setoid M.rot) → V :=
    Quotient.lift (fun d : G.Dart ↦ d.fst) fun d₁ d₂ ⟨k, hk⟩ ↦ by
      rw [← hk, hfst_zpow]
  have hinj : Function.Injective φ := by
    intro q₁ q₂ h
    induction q₁ using Quotient.inductionOn with | _ d₁ =>
    induction q₂ using Quotient.inductionOn with | _ d₂ =>
    exact Quotient.sound (M.sameCycle_of_fst_eq d₁ d₂ h)
  have hsurj : Function.Surjective φ := by
    intro v
    obtain ⟨w, hvw⟩ := hnoiso v
    exact ⟨Quotient.mk _ ⟨(v, w), hvw⟩, rfl⟩
  rw [TauCeti.orbitCount_def, Nat.card_congr (Equiv.ofBijective φ ⟨hinj, hsurj⟩),
    Nat.card_eq_fintype_card]

end PlanarMap

/-! ### Explicit Planar Map on $K_4$ -/

end PlanarMapCore

/-! ### Finite Vertex-Connectivity Bridges -/

section ConnectivityBridges

variable {V : Type*}

/-- Finite characterization of `2`-vertex-connectivity: at least `3` vertices and every single
vertex deletion leaves a connected graph. -/
theorem isVertexConnected_two_iff_card [Fintype V] (G : SimpleGraph V) :
    G.IsVertexConnected 2 ↔
      3 ≤ Fintype.card V ∧ ∀ v : V, (G.induce ({v}ᶜ : Set V)).Connected := by
  classical
  rw [isVertexConnected_iff]
  have hcard : (2 : ℕ∞) + 1 ≤ ENat.card V ↔ 3 ≤ Fintype.card V := by
    rw [ENat.card_eq_coe_fintype_card]
    norm_cast
  rw [hcard]
  refine and_congr_right fun h3 ↦ ⟨fun h v ↦ ?_, fun h s hs ↦ ?_⟩
  · have hlt : ({v} : Set V).encard < (2 : ℕ∞) := by simp
    have hne : Nonempty (({v} : Set V)ᶜ : Set V) := by
      obtain ⟨w, hne⟩ := Fintype.exists_ne_of_one_lt_card (by omega) v
      exact ⟨⟨w, hne⟩⟩
    exact (connected_iff _).mpr ⟨h hlt, hne⟩
  · have hsub : s.Subsingleton := Set.encard_le_one_iff_subsingleton.mp (ENat.lt_two_iff.mp hs)
    rcases s.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · intro ⟨a, _⟩ ⟨b, _⟩
      obtain ⟨z, hza, hzb⟩ : ∃ z : V, z ≠ a ∧ z ≠ b := by
        have hlt : ({a, b} : Finset V).card < (Finset.univ : Finset V).card := by
          have h2 : ({a, b} : Finset V).card ≤ 2 := Finset.card_le_two
          rw [Finset.card_univ]; omega
        obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
        exact ⟨z, hz.1, hz.2⟩
      obtain ⟨p⟩ := (h z).preconnected ⟨a, Ne.symm hza⟩ ⟨b, Ne.symm hzb⟩
      let φ : G.induce ({z}ᶜ : Set V) →g G.induce (∅ᶜ : Set V) :=
        ⟨fun x ↦ ⟨x.1, by simp⟩, fun hadj ↦ hadj⟩
      exact ⟨p.map φ⟩
    · have hseq : s = {v} :=
        Set.Subset.antisymm (fun x hx ↦ hsub hx hv) (Set.singleton_subset_iff.mpr hv)
      subst hseq
      exact (h v).preconnected

/-- Every vertex in a finite `2`-vertex-connected graph has degree at least `2`. -/
theorem IsVertexConnected.two_le_degree_of_two [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsVertexConnected 2) (v : V) : 2 ≤ G.degree v := by
  classical
  have h3 : 3 ≤ Fintype.card V := by
    simpa [Nat.card_eq_fintype_card] using hG.add_one_le_natCard (n := 2)
  have hconn := hG.connected (by decide)
  obtain ⟨u, hvu⟩ : ∃ u : V, G.Adj v u := by
    obtain ⟨w, hwv⟩ := Fintype.exists_ne_of_one_lt_card (by omega) v
    obtain ⟨p⟩ := hconn.preconnected v w
    cases p with
    | nil => exact (hwv rfl).elim
    | cons hadj _ => exact ⟨_, hadj⟩
  have hconn_u := ((isVertexConnected_two_iff_card G).mp hG).2 u
  obtain ⟨w, hwv, hwu⟩ : ∃ w : V, w ≠ v ∧ w ≠ u := by
    have hlt : ({v, u} : Finset V).card < (Finset.univ : Finset V).card := by
      have h2 : ({v, u} : Finset V).card ≤ 2 := Finset.card_le_two
      rw [Finset.card_univ]; omega
    obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    exact ⟨w, hw.1, hw.2⟩
  obtain ⟨p⟩ := hconn_u.preconnected ⟨v, hvu.ne⟩ ⟨w, hwu⟩
  cases p with
  | nil => exact (hwv rfl).elim
  | @cons _ z _ hadj _ =>
    have hzu : z.1 ≠ u := z.2
    have hsub : ({u, z.1} : Finset V) ⊆ G.neighborFinset v := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [mem_neighborFinset]
      rcases hx with rfl | rfl
      · exact hvu
      · exact hadj
    calc
      2 = ({u, z.1} : Finset V).card := (Finset.card_pair (Ne.symm hzu)).symm
      _ ≤ (G.neighborFinset v).card := Finset.card_le_card hsub
      _ = G.degree v := rfl

/-- In a finite `2`-vertex-connected graph, deleting one vertex leaves no isolated vertices. -/
theorem IsVertexConnected.exists_adj_compl_of_two [Finite V] {G : SimpleGraph V}
    (hG : G.IsVertexConnected 2) (v w : V) :
    ∃ u : V, u ≠ v ∧ G.Adj w u := by
  let _ := Fintype.ofFinite V
  classical
  have hdeg := hG.two_le_degree_of_two w
  have hlt : ({v} : Finset V).card < (G.neighborFinset w).card := by
    simp only [Finset.card_singleton, card_neighborFinset_eq_degree]; omega
  obtain ⟨u, hu, huv⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨u, by simpa using huv, (mem_neighborFinset G w u).mp hu⟩

end ConnectivityBridges

/-! ### Facial Cycle Simplicity in 2-Connected Planar Maps -/

section FacialSimplicity

variable {V : Type*}

/-- **Facial Cycle Simplicity**: in a combinatorial planar map on a finite `2`-vertex-connected
graph, no face visits the same vertex twice; equivalently, two darts in the same face with equal
tails must be equal. -/
theorem PlanarMap.eq_of_sameFace_of_fst_eq [Finite V] {G : SimpleGraph V}
    (hG : G.IsVertexConnected 2) (M : PlanarMap G) {d₁ d₂ : G.Dart}
    (hface : M.SameFace d₁ d₂) (hfst : d₁.fst = d₂.fst) : d₁ = d₂ := by
  let _ := Fintype.ofFinite V
  classical
  by_contra hne
  let w : V := d₁.fst
  let α : Perm G.Dart := G.dartSymmPerm
  let ρ' : Perm G.Dart := Equiv.swap d₁ d₂ * M.rot
  have hrot_sc : M.rot.SameCycle d₁ d₂ := M.sameCycle_of_fst_eq d₁ d₂ hfst
  have horb_rot : TauCeti.orbitCount ρ' = TauCeti.orbitCount M.rot + 1 :=
    TauCeti.orbitCount_swap_mul_of_sameCycle hne hrot_sc
  have horb_face : TauCeti.orbitCount (ρ' * G.dartSymmPerm) =
      TauCeti.orbitCount (M.rot * G.dartSymmPerm) + 1 := by
    rw [show ρ' * G.dartSymmPerm = Equiv.swap d₁ d₂ * M.facePerm by
      dsimp only [ρ', PlanarMap.facePerm]; rw [mul_assoc]]
    exact TauCeti.orbitCount_swap_mul_of_sameCycle hne hface
  have heuler' : TauCeti.dartEulerChar ρ' α = 4 := by
    have h2 := M.dartEulerChar_eq_two
    dsimp only [α]
    rw [dartEulerChar_eq_sum_sub_card_mul_right] at h2 ⊢
    rw [horb_rot, horb_face]
    omega
  let H' := Subgroup.closure ({ρ', α} : Set (Perm G.Dart))
  have hbound := TauCeti.dartEulerChar_le_two_mul_orbits ρ' α
  have hnot_pre : ¬ MulAction.IsPretransitive H' G.Dart := by
    intro hpre
    have h1 : Nat.card (MulAction.orbitRel.Quotient H' G.Dart) = 1 := by
      let _ : Subsingleton (MulAction.orbitRel.Quotient H' G.Dart) := ⟨fun q₁ q₂ ↦ by
        induction q₁ using Quotient.inductionOn with | _ a =>
        induction q₂ using Quotient.inductionOn with | _ b =>
        obtain ⟨g, hg⟩ := hpre.exists_smul_eq b a
        exact Quotient.sound ⟨g, hg⟩⟩
      let _ : Nonempty (MulAction.orbitRel.Quotient H' G.Dart) := ⟨Quotient.mk _ d₁⟩
      exact Nat.card_unique
    rw [heuler', h1] at hbound
    omega
  obtain ⟨x₀, y₀, hxy₀⟩ : ∃ x₀ y₀ : G.Dart, ¬ ∃ g : H', g • x₀ = y₀ := by
    by_contra! hall
    exact hnot_pre ⟨fun x y ↦ hall x y⟩
  have hα_orbit : ∀ d : G.Dart, ∃ g : H', g • d = α d := fun d ↦
    ⟨⟨α, Subgroup.subset_closure (by simp)⟩, rfl⟩
  let pickNe : G.Dart → G.Dart := fun d ↦ if d.fst ≠ w then d else α d
  have hpick_fst : ∀ d : G.Dart, (pickNe d).fst ≠ w := by
    intro d
    by_cases h : d.fst ≠ w
    · simp [pickNe, h]
    · push Not at h
      simp only [pickNe, h, ne_eq, not_true_eq_false, ↓reduceIte, α, dartSymmPerm_apply]
      exact fun hsnd ↦ d.adj.ne (h.trans hsnd.symm)
  have hpick_rel : ∀ d : G.Dart, ∃ g : H', g • d = pickNe d := by
    intro d
    by_cases h : d.fst ≠ w
    · exact ⟨1, by simp [pickNe, h]⟩
    · simp only [pickNe, h, ↓reduceIte]; exact hα_orbit d
  let x := pickNe x₀
  let y := pickNe y₀
  have hxy : ¬ ∃ g : H', g • x = y := by
    rintro ⟨g, hg⟩
    obtain ⟨gx, hgx⟩ := hpick_rel x₀
    obtain ⟨gy, hgy⟩ := hpick_rel y₀
    refine hxy₀ ⟨gy⁻¹ * g * gx, ?_⟩
    have h1 : (g * gx) • x₀ = y := by rw [mul_smul, hgx]; exact hg
    rw [mul_assoc, mul_smul, h1, show y = pickNe y₀ from rfl, ← hgy, inv_smul_smul]
  -- Away from `w`, `ρ'` coincides with `M.rot` and thus preserves vertex transitivity.
  have hrot'_eq : ∀ d : G.Dart, d.fst ≠ w → ρ' d = M.rot d := by
    intro d hd
    have h1 : M.rot d ≠ d₁ := fun h ↦ hd (by rw [← M.rot_fst d, h])
    have h2 : M.rot d ≠ d₂ := fun h ↦ hd (by rw [← M.rot_fst d, h, ← hfst])
    change Equiv.swap d₁ d₂ (M.rot d) = M.rot d
    exact Equiv.swap_apply_of_ne_of_ne h1 h2
  have hrot'_pow : ∀ (n : ℕ) (d : G.Dart), d.fst ≠ w → (ρ' ^ n) d = (M.rot ^ n) d := by
    intro n
    induction n with
    | zero => intro d _; simp
    | succ n ih =>
      intro d hd
      rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih d hd]
      have hfst_n : ((M.rot ^ n) d).fst ≠ w := by
        have hstep : ∀ (m : ℕ) (e : G.Dart), ((M.rot ^ m) e).fst = e.fst := fun m ↦ by
          induction m with
          | zero => intro e; simp
          | succ m ihm => intro e; rw [pow_succ', Perm.mul_apply, M.rot_fst, ihm]
        rw [hstep]; exact hd
      exact hrot'_eq _ hfst_n
  have hsame_away : ∀ a b : G.Dart, a.fst ≠ w → a.fst = b.fst → ∃ g : H', g • a = b := by
    intro a b ha hab
    obtain ⟨n, hn⟩ := (M.sameCycle_of_fst_eq a b hab).exists_nat_pow_eq
    refine ⟨⟨ρ' ^ n, pow_mem (Subgroup.subset_closure (by simp)) n⟩, ?_⟩
    change (ρ' ^ n) a = b
    rw [hrot'_pow n a ha]
    exact hn
  -- Lift a walk in `G - w` from `x.fst` to `y.fst` into an `H'`-orbit connection from `x` to `y`.
  have hwalk_orbit : ∀ {u v : ({w}ᶜ : Set V)} (p : (G.induce ({w}ᶜ : Set V)).Walk u v)
      (dx dy : G.Dart), dx.fst = u.1 → dy.fst = v.1 → ∃ g : H', g • dx = dy := by
    intro u v p
    induction p with
    | @nil u =>
      intro dx dy hdx hdy
      exact hsame_away dx dy (hdx.symm ▸ u.2) (hdx.trans hdy.symm)
    | @cons u c v hadj q ih =>
      intro dx dy hdx hdy
      let e : G.Dart := ⟨(u.1, c.1), hadj⟩
      obtain ⟨g₁, hg₁⟩ := hsame_away dx e (hdx.symm ▸ u.2) hdx
      obtain ⟨g₂, hg₂⟩ := hα_orbit e
      obtain ⟨g₃, hg₃⟩ := ih (α e) dy rfl hdy
      refine ⟨g₃ * g₂ * g₁, ?_⟩
      rw [mul_smul, mul_smul, hg₁, hg₂, hg₃]
  have hconn_w := ((isVertexConnected_two_iff_card G).mp hG).2 w
  obtain ⟨p⟩ := hconn_w.preconnected ⟨x.fst, hpick_fst x₀⟩ ⟨y.fst, hpick_fst y₀⟩
  exact hxy (hwalk_orbit p x y rfl rfl)

end FacialSimplicity

/-! ### Vertex Deletion in 2-Connected Planar Maps -/

end SimpleGraph
