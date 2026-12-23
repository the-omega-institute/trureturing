/- GID: D5/S3/Combinatorics/Graph/UnicyclicMinimization/ConstructionCount
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Counts connected induced sets in a concrete cycle-and-path graph. -/

import D5.S3.Combinatorics.Graph.UnicyclicMinimization.GraphBasics
import D5.S3.Combinatorics.Graph.UnicyclicMinimization.WeightedLeaf
import D5.S3.Combinatorics.Graph.UnicyclicMinimization.FiveNoncutScore
import Mathlib.Data.Multiset.Replicate
import Mathlib.Algebra.BigOperators.Fin

open Finset SimpleGraph

namespace D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score

section FiniteGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

theorem weighted_mul_at (w : V → ℕ) (r : V) (b : ℕ) :
    weighted G (fun v => w v * (if v = r then 1 + b else 1)) =
      weighted G w + b * rooted G w r := by
  classical
  let wt (s : Finset V) := ∏ i ∈ s, w i
  have hpart := sum_filter_add_sum_filter_not (s := supports G) (p := fun s => r ∈ s)
    (f := wt)
  unfold weighted rooted
  rw [← hpart, mul_sum, add_right_comm,
    ← sum_add_distrib, ← sum_filter_add_sum_filter_not (p := fun s => r ∈ s)
      (s := supports G)]
  congr 1
  · apply sum_congr rfl
    intro s hs
    have hr := (mem_filter.mp hs).2
    rw [prod_mul_distrib]
    have hprod : (∏ v ∈ s.erase r, if v = r then 1 + b else 1) = 1 := by
      apply prod_eq_one
      intro v hv
      simp [(mem_erase.mp hv).1]
    rw [← prod_erase_mul _ (fun v => if v = r then 1 + b else 1) hr, hprod]
    simp only [ite_true, one_mul, wt]
    ring
  · apply sum_congr rfl
    intro s hs
    have hr := (mem_filter.mp hs).2
    apply prod_congr rfl
    intro v hv
    have hne : v ≠ r := fun e => hr (e ▸ hv)
    simp [hne]

theorem weighted_one : weighted G 1 = connectedSetCount G := by
  classical
  let equiv : {s // s ∈ supports G} ≃ {S : Set V // (G.induce S).Connected} :=
    Equiv.subtypeEquiv Fintype.finsetEquivSet (fun _ => mem_supports G)
  unfold weighted connectedSetCount
  rw [← Nat.card_congr equiv, Nat.card_eq_fintype_card]
  simpa only [Pi.one_apply, prod_const_one, sum_const, smul_eq_mul, mul_one] using
    (Fintype.card_coe (supports G)).symm

end FiniteGraph

/-- A vertex type with `n` successively adjoined fresh vertices. -/
abbrev Layer (V : Type*) : ℕ → Type _
  | 0 => V
  | n + 1 => Option (Layer V n)

instance layerFintype {V : Type*} [Fintype V] : (n : ℕ) → Fintype (Layer V n)
  | 0 => ‹Fintype V›
  | n + 1 => by
    letI := layerFintype (V := V) n
    exact inferInstanceAs (Fintype (Option (Layer V n)))

instance layerDecidableEq {V : Type*} [DecidableEq V] : (n : ℕ) → DecidableEq (Layer V n)
  | 0 => ‹DecidableEq V›
  | n + 1 => by
    letI := layerDecidableEq (V := V) n
    exact inferInstanceAs (DecidableEq (Option (Layer V n)))

def old {V : Type*} : (n : ℕ) → V → Layer V n
  | 0, v => v
  | n + 1, v => some (old n v)

theorem old_injective {V : Type*} (n : ℕ) : Function.Injective (old (V := V) n) := by
  induction n with
  | zero => exact fun _ _ h => h
  | succ n ih => exact fun _ _ h => ih (Option.some.inj h)

def tip {V : Type*} (r : V) : (x : ℕ) → Layer V x
  | 0 => r
  | _ + 1 => none

/-- A path with `x` new vertices whose first edge starts at `r`. -/
def extendPath {V : Type*} (G : SimpleGraph V) (r : V) : (x : ℕ) → SimpleGraph (Layer V x)
  | 0 => G
  | x + 1 => addLeaf (extendPath G r x) (tip r x)

def layerWeights {V : Type*} (w : V → ℕ) : (n : ℕ) → Layer V n → ℕ
  | 0 => w
  | n + 1 => extend (layerWeights w n) 1

@[simp] private theorem layerWeights_old {V : Type*} (w : V → ℕ) (n : ℕ) (v : V) :
    layerWeights w n (old n v) = w v := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

private theorem layerWeights_mul_at {V : Type*} [DecidableEq V]
    (w : V → ℕ) (r : V) (b n : ℕ) :
    layerWeights (fun v => w v * (if v = r then 1 + b else 1)) n =
      fun v => layerWeights w n v * (if v = old n r then 1 + b else 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext v
    change Option (Layer V n) at v
    cases v with
    | none => simp [layerWeights, extend, old]
    | some v =>
      change layerWeights (fun v => w v * (if v = r then 1 + b else 1)) n v = _
      rw [ih]
      by_cases h : v = old n r <;> simp [h, old, layerWeights, extend]

/-- Attach one fresh leaf at each successive entry of a list of original vertices. -/
def attachLeaves {V : Type*} (G : SimpleGraph V) :
    (rs : List V) → SimpleGraph (Layer V rs.length)
  | [] => G
  | r :: rs => addLeaf (attachLeaves G rs) (old rs.length r)

theorem weighted_attachLeaves {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V → ℕ) (rs : List V) :
    weighted (attachLeaves G rs) (layerWeights w rs.length) =
      rs.length + weighted G (fun v => w v * 2 ^ rs.count v) := by
  induction rs generalizing w with
  | nil => simp [attachLeaves, layerWeights]
  | cons r rs ih =>
    change weighted (addLeaf (attachLeaves G rs) (old rs.length r))
        (extend (layerWeights w rs.length) 1) = _
    rw [weighted_addLeaf, one_mul]
    rw [show weighted (attachLeaves G rs) (layerWeights w rs.length) +
        (1 + rooted (attachLeaves G rs) (layerWeights w rs.length) (old rs.length r)) =
        1 + weighted (attachLeaves G rs)
          (layerWeights (fun v => w v * (if v = r then 1 + 1 else 1)) rs.length) by
      rw [layerWeights_mul_at, weighted_mul_at, one_mul]
      ac_rfl]
    rw [ih]
    have hfun : (fun v => w v * (if v = r then 1 + 1 else 1) * 2 ^ rs.count v) =
        fun v => w v * 2 ^ (r :: rs).count v := by
      funext v
      by_cases h : v = r
      · subst v
        simp [pow_succ, mul_assoc, mul_comm (2 : ℕ)]
      · simp [h, Ne.symm h]
    rw [hfun, List.length_cons]
    ac_rfl

theorem rooted_extendPath {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : V) (w : V → ℕ) (x : ℕ) :
    rooted (extendPath G r x) (layerWeights w x) (tip r x) = rooted G w r + x := by
  induction x with
  | zero => simp [extendPath, layerWeights, tip]
  | succ x ih =>
    change rooted (addLeaf (extendPath G r x) (tip r x)) (extend (layerWeights w x) 1) none = _
    rw [rooted_addLeaf, one_mul, ih]
    omega

theorem weighted_extendPath {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : V) (w : V → ℕ) (x : ℕ) :
    weighted (extendPath G r x) (layerWeights w x) =
      weighted G w + x * (1 + rooted G w r) + ∑ i ∈ range x, i := by
  induction x with
  | zero => simp [extendPath, layerWeights]
  | succ x ih =>
    change weighted (addLeaf (extendPath G r x) (tip r x)) (extend (layerWeights w x) 1) = _
    rw [weighted_addLeaf, one_mul, rooted_extendPath, ih, sum_range_succ]
    ring

section PathAndLeaves

variable {V : Type*} [Fintype V]

/-- The list of attachment sites, with one occurrence for each leaf. -/
noncomputable def leafSites (r : V) (x : ℕ) (a : V → ℕ) (q : ℕ) : List (Layer V x) :=
  ((∑ i : V, Multiset.replicate (a i) (old x i)) +
    Multiset.replicate q (tip r x)).toList

theorem leafSites_length (r : V) (x : ℕ) (a : V → ℕ) (q : ℕ) :
    (leafSites r x a q).length = (∑ i, a i) + q := by
  simp [leafSites, Multiset.card_sum]

/-- Start with G, add an x-vertex path at r, and attach the prescribed numbers
of leaves to the original vertices and to the path tip. At x = 0 the tip is r. -/
noncomputable def pathAndLeaves (G : SimpleGraph V) (r : V) (x : ℕ) (a : V → ℕ) (q : ℕ) :
    SimpleGraph (Layer (Layer V x) (leafSites r x a q).length) :=
  attachLeaves (extendPath G r x) (leafSites r x a q)

theorem leafSites_count [DecidableEq V] (r : V) (x : ℕ) (a : V → ℕ) (q : ℕ)
    (v : Layer V x) :
    (leafSites r x a q).count v =
      (∑ i : V, if old x i = v then a i else 0) +
        (if tip r x = v then q else 0) := by
  rw [leafSites, ← Multiset.coe_count, Multiset.coe_toList, Multiset.count_add,
    Multiset.count_sum']
  simp only [Multiset.count_replicate]

theorem pow_leafSites_count [DecidableEq V] (r : V) (x : ℕ) (a : V → ℕ) (q : ℕ)
    (v : Layer V x) :
    2 ^ (leafSites r x a q).count v =
      layerWeights (fun i => 2 ^ a i) x v *
        (if v = tip r x then 2 ^ q else 1) := by
  rw [leafSites_count, pow_add]
  congr 1
  · by_cases hv : ∃ i, old x i = v
    · obtain ⟨i, rfl⟩ := hv
      simp only [(old_injective x).eq_iff, Finset.sum_ite_eq', mem_univ, ite_true, layerWeights_old]
    · have hn (i : V) : old x i ≠ v := fun he => hv ⟨i, he⟩
      simp [hn]
      clear hv
      induction x with
      | zero => exact False.elim (hn v rfl)
      | succ n ih =>
        change Option (Layer V n) at v
        cases v with
        | none => rfl
        | some v =>
          exact ih v (fun i he => hn i (congrArg some he))
  · by_cases hv : v = tip r x <;> simp [hv, eq_comm]

/-- A closed count for a finite graph with a pendant path and leaf bundles.
The original core contributes with vertex weights 2 to the power of its leaf
multiplicities. The rooted term uses exactly the core sets containing r. -/
theorem connectedSetCount_pathAndLeaves [DecidableEq V] (G : SimpleGraph V) (r : V)
    (x : ℕ) (a : V → ℕ) (q : ℕ) :
    let w : V → ℕ := fun i => 2 ^ a i
    (connectedSetCount (pathAndLeaves G r x a q)) =
      (∑ i, a i) + q + weighted G w + x.choose 2 +
        x * (rooted G w r + 2 ^ q) + (2 ^ q - 1) * rooted G w r := by
  classical
  dsimp
  rw [← weighted_one, pathAndLeaves,
    show (1 : Layer (Layer V x) (leafSites r x a q).length → ℕ) =
      layerWeights (1 : Layer V x → ℕ) (leafSites r x a q).length by
        generalize (leafSites r x a q).length = n
        induction n with
        | zero => rfl
        | succ n ih =>
          change _ = extend (layerWeights _ n) 1
          rw [← ih]
          funext v
          cases v <;> rfl,
    weighted_attachLeaves, leafSites_length]
  simp only [Pi.one_apply, one_mul, pow_leafSites_count]
  have hb : 1 + (2 ^ q - 1 : ℕ) = 2 ^ q := by
    have hp : 0 < (2 : ℕ) ^ q := pow_pos (by decide) _
    omega
  rw [show (fun v => layerWeights (fun i : V => 2 ^ a i) x v *
      (if v = tip r x then 2 ^ q else 1)) = fun v =>
      layerWeights (fun i : V => 2 ^ a i) x v *
        (if v = tip r x then 1 + (2 ^ q - 1) else 1) by simp only [hb]]
  rw [weighted_mul_at, weighted_extendPath, rooted_extendPath,
    Finset.sum_range_id, ← Nat.choose_two_right]
  generalize rooted G (fun i => 2 ^ a i) r = R
  generalize weighted G (fun i => 2 ^ a i) = W
  generalize ∑ i, a i = L
  generalize x.choose 2 = T
  generalize (2 ^ q - 1 : ℕ) = B at hb ⊢
  rw [← hb]
  ring

end PathAndLeaves

section Cycle

theorem cycle_supports (m : ℕ) : supports (cycleGraph (m + 3)) = connectedSupports m := by
  ext s
  simp

private theorem rooted_cycle {m : ℕ} (p : Pattern m) :
    rooted (cycleGraph (m + 3)) (fun i => 2 ^ p.atRoot i) 0 = p.factorA := by
  unfold rooted Pattern.factorA Pattern.containing
  rw [cycle_supports, mul_sum]
  apply sum_congr rfl
  intro s hs
  have hm := (mem_filter.mp hs).2
  rw [← prod_erase_mul _ (fun i => 2 ^ p.atRoot i) hm, mul_comm]
  rfl

/-- The vertices of the constructed cycle, path, and leaf bundles. -/
abbrev Pattern.Vertex {m : ℕ} (p : Pattern m) (c : ℕ) : Type :=
  Layer (Layer (Fin (m + 3)) (c - p.activeCount))
    (leafSites 0 (c - p.activeCount) p.atRoot p.endLeaves).length

/-- The actual cycle with the prescribed path and bundles at cut-count parameter c. -/
noncomputable def Pattern.graph {m : ℕ} (p : Pattern m) (c : ℕ) : SimpleGraph (p.Vertex c) :=
  pathAndLeaves (cycleGraph (m + 3)) 0 (c - p.activeCount) p.atRoot p.endLeaves

/-- The typed score computes the nonempty connected induced vertex sets of
the concrete cycle-plus-path graph, also when the path has length zero. -/
theorem Pattern.connectedSetCount_graph {m : ℕ} (p : Pattern m) (c : ℕ) :
    connectedSetCount (p.graph c) = p.score c := by
  have hw : weighted (cycleGraph (m + 3)) (fun i => 2 ^ p.atRoot i) =
      p.factorA + p.avoiding := by
    rw [← rooted_cycle p]
    simp only [weighted, rooted, Pattern.avoiding, cycle_supports]
    exact (sum_filter_add_sum_filter_not _ _ _).symm
  have ha : (∑ i, p.atRoot i) + p.endLeaves = p.leafCount := by
    rw [Fin.sum_univ_succ]
    simp [Pattern.atRoot, Pattern.leafCount]
    ac_rfl
  unfold Pattern.graph
  rw [connectedSetCount_pathAndLeaves, ha, hw, rooted_cycle]
  unfold Pattern.score Pattern.factorB
  dsimp
  have hb : 1 + (2 ^ p.endLeaves - 1 : ℕ) = 2 ^ p.endLeaves := by
    have hp : 0 < (2 : ℕ) ^ p.endLeaves := pow_pos (by decide) _
    omega
  generalize (2 ^ p.endLeaves - 1 : ℕ) = B at hb ⊢
  rw [← hb]
  ring

/-- The exact minimum and equality criterion within the explicit construction family. -/
theorem Pattern.connectedSetCount_five_noncut {m c : ℕ} (p : Pattern m)
    (hd : p.Fits 5) (hc : 5 ≤ c) :
    c.choose 2 + 10 * c + 26 ≤ connectedSetCount (p.graph c) ∧
      (connectedSetCount (p.graph c) = c.choose 2 + 10 * c + 26 ↔ p.IsSquare) := by
  rw [p.connectedSetCount_graph]
  exact score_five_noncut p hd hc

end Cycle

end D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score
