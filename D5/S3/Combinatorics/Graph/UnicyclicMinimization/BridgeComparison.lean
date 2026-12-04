/- GID: D5/S3/Combinatorics/Graph/UnicyclicMinimization/BridgeComparison
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Compares connected-set counts when a bridge attachment is moved. -/

import D5.S3.Combinatorics.Graph.UnicyclicMinimization.GluingCounts
import D5.S3.Combinatorics.Graph.UnicyclicMinimization.WeightedLeaf
import Mathlib.Tactic.Ring

open SimpleGraph

namespace D5.S3.Combinatorics.Graph.UnicyclicMinimization

private theorem rootedCount_eq_weighted {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : V) :
    rootedCount G r = D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score.rooted G 1 r := by
  unfold D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score.rooted
  simp only [Pi.one_apply, Finset.prod_const_one, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  let e : {S : Finset V // S ∈ (D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score.supports G).filter (fun S => r ∈ S)} ≃
      ConnectedSets G (fun S => r ∈ S) := Equiv.subtypeEquiv Fintype.finsetEquivSet (by
    intro S
    change S ∈ (D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score.supports G).filter _ ↔
      (G.induce (S : Set V)).Connected ∧ r ∈ (S : Set V)
    simp [Finset.mem_filter])
  exact e.symm

private theorem rootedCount_addLeaf {V : Type*} [Finite V] (G : SimpleGraph V) (r : V) :
    rootedCount (D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score.addLeaf G r) none = 1 + rootedCount G r := by
  classical
  let := Fintype.ofFinite V
  rw [rootedCount_eq_weighted (D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score.addLeaf G r) none,
    rootedCount_eq_weighted G r]
  have h := D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score.rooted_addLeaf G r 1 1
  have he : D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score.extend (1 : V → ℕ) 1 = 1 := by
    funext v
    cases v <;> rfl
  simpa only [he, one_mul] using h

/-- A partition with exactly one cross edge between its two endpoints. -/
structure BridgeSplit {V : Type*} (G : SimpleGraph V) (u v : V) where
  side : Set V
  source : u ∈ side
  target : v ∉ side
  cross : ∀ ⦃x y⦄, x ∈ side → y ∉ side → (G.Adj x y ↔ x = u ∧ y = v)

namespace BridgeSplit

variable {V : Type*} {G : SimpleGraph V} {u v : V}

def ofBridge (he : G.Adj u v) (hb : G.IsBridge s(u, v)) : BridgeSplit G u v where
  side := {x | (G.deleteEdges {s(u, v)}).Reachable u x}
  source := Reachable.rfl
  target := isBridge_iff.mp hb
  cross := by
    intro x y hx hy
    refine ⟨fun h => ?_, fun ⟨rfl, rfl⟩ => he⟩
    have hh : s(x, y) = s(u, v) := by
      by_contra hn
      exact hy (hx.trans (deleteEdges_adj.mpr ⟨h, hn⟩).reachable)
    rcases Sym2.eq_iff.mp hh with h | h
    · exact h
    · exact (hy (h.2.symm ▸ Reachable.rfl)).elim

variable (p : BridgeSplit G u v)

def swap : BridgeSplit G v u where
  side := p.sideᶜ
  source := p.target
  target := not_not.mpr p.source
  cross := by
    intro x y hx hy
    rw [adj_comm, p.cross (not_not.mp hy) hx, and_comm]

abbrev leftGraph := G.induce p.side
abbrev src : p.side := ⟨u, p.source⟩
abbrev dst : (p.sideᶜ : Set V) := ⟨v, p.target⟩

def onePoint : OnePoint p.side (Option (p.sideᶜ : Set V)) V where
  left := ⟨Subtype.val, Subtype.val_injective⟩
  right :=
    ⟨fun o => o.elim u Subtype.val, by
      rintro (_ | x) (_ | y) h
      · rfl
      · change u = y.val at h
        exact (y.property (h ▸ p.source)).elim
      · change x.val = u at h
        exact (x.property (h.symm ▸ p.source)).elim
      · exact congrArg some (Subtype.ext h)⟩
  a := p.src
  b := none
  identify x y := by
    cases y with
    | none =>
      change x.val = u ↔ x = p.src ∧ none = none
      simp only [and_true]
      exact ⟨fun h => Subtype.ext h, congrArg Subtype.val⟩
    | some y =>
      change x.val = y.val ↔ x = p.src ∧ some y = none
      exact ⟨fun h => (y.property (h ▸ x.property)).elim, fun h => by simp at h⟩
  cover x := by
    by_cases h : x ∈ p.side
    · exact Or.inl ⟨⟨x, h⟩, rfl⟩
    · exact Or.inr ⟨some ⟨x, h⟩, rfl⟩

theorem graph_eq :
    p.onePoint.graph p.leftGraph (D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score.addLeaf (G.induce p.sideᶜ) p.dst) = G := by
  ext x y
  rw [OnePoint.graph, sup_adj, map_adj, map_adj]
  change (∃ a b : p.side, G.Adj a.val b.val ∧ a.val = x ∧ b.val = y) ∨
      (∃ a b : Option (p.sideᶜ : Set V), (D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score.addLeaf (G.induce p.sideᶜ) p.dst).Adj a b ∧
        a.elim u Subtype.val = x ∧ b.elim u Subtype.val = y) ↔ G.Adj x y
  constructor
  · rintro (⟨a, b, h, rfl, rfl⟩ | ⟨a, b, h, rfl, rfl⟩)
    · exact h
    · cases a with
      | none =>
        cases b with
        | none => exact h.elim
        | some b =>
          change b = p.dst at h
          exact (p.cross p.source b.property).2 ⟨rfl, congrArg Subtype.val h⟩
      | some a =>
        cases b with
        | none =>
          change a = p.dst at h
          exact ((p.cross p.source a.property).2 ⟨rfl, congrArg Subtype.val h⟩).symm
        | some b => exact h
  · intro h
    by_cases hx : x ∈ p.side <;> by_cases hy : y ∈ p.side
    · exact Or.inl ⟨⟨x, hx⟩, ⟨y, hy⟩, h, rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := (p.cross hx hy).mp h
      exact Or.inr ⟨none, some p.dst, rfl, rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := (p.cross hy hx).mp h.symm
      exact Or.inr ⟨some p.dst, none, rfl, rfl, rfl⟩
    · exact Or.inr ⟨some ⟨x, hx⟩, some ⟨y, hy⟩, h, rfl, rfl⟩

theorem rooted_left [Finite V] {x : V} (hx : x ∈ p.side) :
    rootedCount G x =
      connectedSetsCard p.leftGraph (fun S => ⟨x, hx⟩ ∈ S ∧ p.src ∈ S) *
        (1 + rootedCount (G.induce p.sideᶜ) p.dst) +
      connectedSetsCard p.leftGraph (fun S => ⟨x, hx⟩ ∈ S ∧ p.src ∉ S) := by
  have h := p.onePoint.rootedCount_left p.leftGraph (D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score.addLeaf (G.induce p.sideᶜ) p.dst)
    ⟨x, hx⟩
  change rootedCount _ x = _ at h
  rw [p.graph_eq] at h
  have hleaf := rootedCount_addLeaf (G.induce p.sideᶜ) p.dst
  exact (hleaf ▸ h)

theorem rooted_src [Finite V] :
    rootedCount G u = rootedCount p.leftGraph p.src *
      (1 + rootedCount (G.induce p.sideᶜ) p.dst) := by
  have h := p.onePoint.rootedCount_root p.leftGraph (D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score.addLeaf (G.induce p.sideᶜ) p.dst)
  change rootedCount _ u = rootedCount _ _ * rootedCount _ none at h
  rw [p.graph_eq, rootedCount_addLeaf] at h
  exact h

private theorem rooted_leaf_avoiding_neighbor {W : Type*} (F : SimpleGraph W) (w : W) :
    connectedSetsCard (D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score.addLeaf F w) (fun S => none ∈ S ∧ some w ∉ S) = 1 := by
  have singleton_connected :
      ((D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score.addLeaf F w).induce ({none} : Set (Option W))).Connected := by
    apply (connected_iff_exists_forall_reachable (G := _)).mpr
    refine ⟨⟨none, rfl⟩, fun ⟨v, hv⟩ => ?_⟩
    obtain rfl : v = none := hv
    exact Reachable.rfl
  let single : ConnectedSets (D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score.addLeaf F w)
      (fun S => none ∈ S ∧ some w ∉ S) :=
    ⟨{none}, singleton_connected, rfl, by simp⟩
  have hs (S : ConnectedSets (D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score.addLeaf F w)
      (fun S => none ∈ S ∧ some w ∉ S)) : S = single := by
    apply Subtype.ext
    ext o
    cases o with
    | none => exact iff_of_true S.property.2.1 rfl
    | some x =>
      refine iff_of_false (fun hx => ?_) (by simp [single])
      obtain ⟨path⟩ := S.property.1 ⟨none, S.property.2.1⟩ ⟨some x, hx⟩
      have hn : (⟨none, S.property.2.1⟩ : S.val) ≠ ⟨some x, hx⟩ := by simp [Subtype.ext_iff]
      have hadj := path.adj_snd (Walk.not_nil_of_ne hn)
      generalize path.snd = q at hadj
      obtain ⟨_ | y, hy⟩ := q
      · exact hadj.elim
      · have he : y = w := hadj
        exact S.property.2.2 (he ▸ hy)
  let e : ConnectedSets (D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score.addLeaf F w)
      (fun S => none ∈ S ∧ some w ∉ S) ≃ Unit :=
    ⟨fun _ => (), fun _ => single, fun S => (hs S).symm, fun _ => rfl⟩
  exact (Nat.card_congr e).trans (by simp [Nat.card_eq_fintype_card])

private theorem rooted_leaf_with_neighbor {W : Type*} [Finite W]
    (F : SimpleGraph W) (w : W) :
    connectedSetsCard (D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score.addLeaf F w) (fun S => none ∈ S ∧ some w ∈ S) =
      rootedCount F w := by
  have h := connectedSetsCard_partition (D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score.addLeaf F w)
    (fun S => none ∈ S) (fun S => some w ∈ S)
  change rootedCount _ none = _ at h
  rw [rootedCount_addLeaf, rooted_leaf_avoiding_neighbor] at h
  omega

/-- A set containing both bridge endpoints is specified by an independent
rooted connected set on each side. -/
theorem rooted_both [Finite V] :
    connectedSetsCard G (fun S => v ∈ S ∧ u ∈ S) =
      rootedCount p.leftGraph p.src * rootedCount (G.induce p.sideᶜ) p.dst := by
  let K := D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score.addLeaf (G.induce p.sideᶜ) p.dst
  have hh := p.onePoint.swap.card_with_left K p.leftGraph
    (fun S => none ∈ S ∧ some p.dst ∈ S) (fun _ h => ⟨none, h.1⟩)
  rw [OnePoint.swap_graph, p.graph_eq] at hh
  change connectedSetsCard G (fun S => u ∈ S ∧ v ∈ S) =
    connectedSetsCard K (fun S => (none ∈ S ∧ some p.dst ∈ S) ∧ none ∈ S) *
      rootedCount p.leftGraph p.src +
    connectedSetsCard K (fun S => (none ∈ S ∧ some p.dst ∈ S) ∧ none ∉ S) at hh
  have h0 : connectedSetsCard K (fun S => (none ∈ S ∧ some p.dst ∈ S) ∧ none ∉ S) = 0 :=
    connectedSetsCard_empty (fun _ h => h.2 h.1.1)
  have h1 : (connectedSetsCard K (fun S => (none ∈ S ∧ some p.dst ∈ S) ∧ none ∈ S)) =
      rootedCount (G.induce p.sideᶜ) p.dst := by
    refine (connectedSetsCard_congr (fun _ => ?_)).trans
      (rooted_leaf_with_neighbor (G.induce p.sideᶜ) p.dst)
    exact ⟨And.left, fun h => ⟨h, h.1⟩⟩
  rw [h0, h1, add_zero, mul_comm] at hh
  exact (connectedSetsCard_congr (fun _ => and_comm)).trans hh

end BridgeSplit

theorem bridge_induce {V : Type*} {G : SimpleGraph V} {S : Set V} {u v : S}
    (h : G.IsBridge s(u.val, v.val)) : (G.induce S).IsBridge s(u, v) := by
  rw [isBridge_iff] at h ⊢
  let f : (G.induce S).deleteEdges {s(u, v)} →g G.deleteEdges {s(u.val, v.val)} :=
    ⟨Subtype.val, fun {x y} e => by
      obtain ⟨ha, hn⟩ := deleteEdges_adj.mp e
      exact deleteEdges_adj.mpr ⟨ha, fun he => hn (Sym2.map.injective Subtype.val_injective he)⟩⟩
  exact fun h' => h (h'.map f)

private theorem rootedCount_induce_congr {V : Type*} (G : SimpleGraph V) {S T : Set V}
    (h : S = T) {x : V} (hx : x ∈ S) (hy : x ∈ T) :
    rootedCount (G.induce S) ⟨x, hx⟩ = rootedCount (G.induce T) ⟨x, hy⟩ := by
  subst T
  rfl

/-- For two distinct bridges incident to the same vertex, at least one
neighbor belongs to strictly fewer connected induced sets than that vertex. -/
theorem rootedCount_lt_of_incident_bridges {V : Type*} [Finite V] {G : SimpleGraph V}
    {x u y : V} (hxy : x ≠ y) (hxu : G.Adj x u) (huy : G.Adj u y)
    (bx : G.IsBridge s(x, u)) (by' : G.IsBridge s(u, y)) :
    rootedCount G x < rootedCount G u ∨ rootedCount G y < rootedCount G u := by
  let p := BridgeSplit.ofBridge hxu bx
  have hy : y ∉ p.side := by
    intro h
    exact p.target (h.trans (deleteEdges_adj.mpr ⟨huy.symm, fun he => by
      rcases Sym2.eq_iff.mp he with h | h
      · exact hxy h.1.symm
      · exact hxu.ne h.2.symm⟩).reachable)
  let T := G.induce p.sideᶜ
  let uy : (p.sideᶜ : Set V) := ⟨y, hy⟩
  let q := BridgeSplit.ofBridge (G := T) (u := p.dst) (v := uy) huy (bridge_induce by')
  let A := rootedCount p.leftGraph p.src
  let B := rootedCount q.leftGraph q.src
  let C := rootedCount (T.induce q.sideᶜ) q.dst
  have hB : 0 < B := rootedCount_pos _ _
  have htu : rootedCount T p.dst = B * (1 + C) := q.rooted_src
  have hqcomp : rootedCount (T.induce q.swap.sideᶜ) q.swap.dst = B :=
    rootedCount_induce_congr T (compl_compl q.side) _ _
  have hpcomp : rootedCount (G.induce p.swap.sideᶜ) p.swap.dst = A :=
    rootedCount_induce_congr G (compl_compl p.side) _ _
  have hty : rootedCount T uy = C * (1 + B) := by
    rw [← hqcomp]
    exact q.swap.rooted_src
  have htyu : connectedSetsCard T (fun S => uy ∈ S ∧ p.dst ∈ S) = B * C :=
    q.rooted_both
  have htynu := connectedSetsCard_partition T (fun S => uy ∈ S) (fun S => p.dst ∈ S)
  change rootedCount T uy = _ at htynu
  rw [hty, htyu] at htynu
  have htynu' : connectedSetsCard T (fun S => uy ∈ S ∧ p.dst ∉ S) = C := by
    rw [mul_add, mul_one, mul_comm C B] at htynu
    omega
  have h₁ : rootedCount G x = A * (1 + B * (1 + C)) := by
    rw [← htu]
    exact p.rooted_src
  have h₂ : rootedCount G u = B * (1 + C) * (1 + A) := by
    have hs : rootedCount G u = rootedCount T p.dst * (1 + A) := by
      rw [← hpcomp]
      exact p.swap.rooted_src
    rw [hs, htu]
  have h₃ : rootedCount G y = B * C * (1 + A) + C := by
    have hs : rootedCount G y =
        connectedSetsCard T (fun S => uy ∈ S ∧ p.dst ∈ S) * (1 + A) +
        connectedSetsCard T (fun S => uy ∈ S ∧ p.dst ∉ S) :=
      by
        rw [← hpcomp]
        exact p.swap.rooted_left (x := y) hy
    rw [hs, htyu, htynu']
  by_contra h
  push Not at h
  rw [h₁, h₂, h₃] at h
  have hBA := Nat.mul_le_mul_right (A + C) (show 1 ≤ B by omega)
  have hidentity :
      (B * (1 + C) * (1 + A)) * 2 + (A + C) =
        A * (1 + B * (1 + C)) + (B * C * (1 + A) + C) + (2 * B + B * (A + C)) := by
    ring
  simp only [one_mul] at hBA
  omega

end D5.S3.Combinatorics.Graph.UnicyclicMinimization
