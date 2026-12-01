/- GID: D5/S3/Combinatorics/Graph/Domination/PaletaRepairSpread
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Domination/PaletaRepairSpread
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact repair extrema and unbounded spread for cyclic quartic graphs. -/

import D5.S3.Combinatorics.CayleySumCodes.PerfectCodeTransversal
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.Fintype.Sum
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.SymmDiff

/-! # Unbounded repair spread of perfect codes in cyclic quartic graphs -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.Domination.Paleta

open D5.S3.Combinatorics.CayleySumCodes.PerfectCodeTransversal (IsPerfectCode)
open Finset
open scoped BigOperators symmDiff

/-- The triangle vertices and the two types of bridge vertices. -/
abbrev Vertex (k : ℕ) := (Fin k × Fin 3) ⊕ (Fin k ⊕ Fin k)

variable {k : ℕ}

private abbrev a (i : Fin k) (t : Fin 3) : Vertex k := .inl (i, t)
private abbrev b (i : Fin k) : Vertex k := .inr (.inl i)
private abbrev c (i : Fin k) : Vertex k := .inr (.inr i)

/-- The graph joins each triangle to the next by the bridge edge b_i c_i. -/
def cyclic (k : ℕ) : SimpleGraph (Vertex k) where
  Adj u v := match u, v with
    | .inl (i, s), .inl (j, t) => i = j ∧ s ≠ t
    | .inl (i, _), .inr (.inl j) => i = j
    | .inr (.inl i), .inl (j, _) => i = j
    | .inl (i, _), .inr (.inr j) => i = finRotate k j
    | .inr (.inr i), .inl (j, _) => finRotate k i = j
    | .inr (.inl i), .inr (.inr j) => i = j
    | .inr (.inr i), .inr (.inl j) => i = j
    | .inr (.inl _), .inr (.inl _) | .inr (.inr _), .inr (.inr _) => False
  symm := ⟨by
    rintro (⟨i, s⟩ | (i | i)) (⟨j, t⟩ | (j | j)) <;> simp [eq_comm]⟩
  loopless := ⟨by rintro (⟨i, s⟩ | (i | i)) <;> simp⟩

instance cyclicDecidableAdj : DecidableRel (cyclic k).Adj := fun u v => by
  rcases u with ⟨i, s⟩ | (i | i) <;> rcases v with ⟨j, t⟩ | (j | j) <;>
    unfold cyclic <;> dsimp <;> infer_instance

/-- The three vertices of a triangle as a finset. -/
private def triangle (i : Fin k) : Finset (Vertex k) :=
  univ.map ⟨a i, fun _ _ h => (Prod.mk.inj (Sum.inl.inj h)).2⟩

/-- The closed neighborhoods in the cyclic graph. -/
private def hood : Vertex k → Finset (Vertex k)
  | .inl (i, _) => insert (b i) (insert (c ((finRotate k).symm i)) (triangle i))
  | .inr (.inl i) => insert (b i) (insert (c i) (triangle i))
  | .inr (.inr i) => insert (b i) (insert (c i) (triangle (finRotate k i)))

private theorem mem_triangle (i : Fin k) (v : Vertex k) :
    v ∈ triangle i ↔ ∃ t, a i t = v := by
  rw [triangle, mem_map]
  change (∃ t : Fin 3, t ∈ univ ∧ a i t = v) ↔ _
  simp

@[simp] private theorem mem_triangle_a (i j : Fin k) (t : Fin 3) :
    a j t ∈ triangle i ↔ j = i := by simp [mem_triangle, a, eq_comm]

@[simp] private theorem b_notMem_triangle (i j : Fin k) : b j ∉ triangle i := by
  simp [mem_triangle, a, b]

@[simp] private theorem c_notMem_triangle (i j : Fin k) : c j ∉ triangle i := by
  simp [mem_triangle, a, c]

private theorem mem_hood (v u : Vertex k) : u ∈ hood v ↔ v = u ∨ (cyclic k).Adj v u := by
  rcases v with ⟨i, s⟩ | (i | i) <;> rcases u with ⟨j, t⟩ | (j | j)
  all_goals simp [hood, mem_triangle, cyclic, a, b, c,
    -finRotate_apply, -finRotate_symm_apply]
  all_goals first | exact eq_comm | grind

private theorem card_hood (v : Vertex k) : (hood v).card = 5 := by
  rcases v with ⟨i, s⟩ | (i | i) <;>
    simp [hood, card_insert_of_notMem, triangle]

private theorem cyclic_degree (v : Vertex k) : (cyclic k).degree v = 4 := by
  have h : insert v ((cyclic k).neighborFinset v) = hood v := by
    ext u
    simp [mem_hood, eq_comm]
  have hc := card_hood v
  rw [← h, card_insert_of_notMem (by simp)] at hc
  unfold SimpleGraph.degree
  omega

private theorem cycle_induction {P : Fin (k + 1) → Prop}
    (start : P 0) (step : ∀ i, P i → P (finRotate (k + 1) i)) :
    ∀ i, P i := by
  refine Fin.induction start ?_
  intro i hi
  convert step i.castSucc hi using 1
  exact (finRotate_of_lt i.isLt).symm

private theorem triangle_step (i : Fin k) :
    (cyclic k).Reachable (a i 0) (a (finRotate k i) 0) :=
  (SimpleGraph.Adj.reachable (show (cyclic k).Adj (a i 0) (b i) from rfl)).trans
    ((SimpleGraph.Adj.reachable (show (cyclic k).Adj (b i) (c i) from rfl)).trans
      (SimpleGraph.Adj.reachable (show (cyclic k).Adj (c i) (a (finRotate k i) 0) from rfl)))

private theorem cyclic_connected (hk : 0 < k) : (cyclic k).Connected := by
  cases k with
  | zero => omega
  | succ n =>
    have htri : ∀ i : Fin (n + 1), (cyclic (n + 1)).Reachable (a 0 0) (a i 0) :=
      cycle_induction (SimpleGraph.Reachable.refl _) fun i hi => hi.trans (triangle_step i)
    have hall : ∀ v : Vertex (n + 1), (cyclic (n + 1)).Reachable (a 0 0) v := by
      rintro (⟨i, t⟩ | (i | i))
      · by_cases ht : t = 0
        · simpa [ht] using htri i
        · exact (htri i).trans (SimpleGraph.Adj.reachable
            (show (cyclic (n + 1)).Adj (a i 0) (a i t) from ⟨rfl, Ne.symm ht⟩))
      · exact (htri i).trans (SimpleGraph.Adj.reachable
          (show (cyclic (n + 1)).Adj (a i 0) (b i) from rfl))
      · exact ((htri i).trans (SimpleGraph.Adj.reachable
          (show (cyclic (n + 1)).Adj (a i 0) (b i) from rfl))).trans
            (SimpleGraph.Adj.reachable (show (cyclic (n + 1)).Adj (b i) (c i) from rfl))
    exact (SimpleGraph.connected_iff_exists_forall_reachable (cyclic (n + 1))).mpr ⟨a 0 0, hall⟩

/-- Select one vertex from each triangle. -/
def transversal (f : Fin k → Fin 3) : Finset (Vertex k) :=
  univ.map ⟨fun i => a i (f i), fun _ _ h => (Prod.mk.inj (Sum.inl.inj h)).1⟩

/-- The code formed by all first bridge endpoints. -/
def bCode (k : ℕ) : Finset (Vertex k) :=
  univ.map ⟨b, fun _ _ h => Sum.inl.inj (Sum.inr.inj h)⟩

/-- The code formed by all second bridge endpoints. -/
def cCode (k : ℕ) : Finset (Vertex k) :=
  univ.map ⟨c, fun _ _ h => Sum.inr.inj (Sum.inr.inj h)⟩

private theorem card_filter_insert (D S : Finset (Vertex k)) (v : Vertex k) (h : v ∉ S) :
    ((insert v S).filter (· ∈ D)).card = (S.filter (· ∈ D)).card +
      (if v ∈ D then 1 else 0) := by
  by_cases hv : v ∈ D <;> simp [filter_insert, hv, card_insert_of_notMem, h]

private theorem code_equations (D : Finset (Vertex k)) :
    IsPerfectCode (cyclic k) (D : Set (Vertex k)) ↔
      let x := fun i => ((triangle i).filter (· ∈ D)).card
      let y := fun i => if b i ∈ D then 1 else 0
      let z := fun i => if c i ∈ D then 1 else 0
      ∀ i, (x i + z ((finRotate k).symm i) + y i = 1) ∧
        (x i + z i + y i = 1) ∧ (x (finRotate k i) + z i + y i = 1) := by
  dsimp only
  have heq (v : Vertex k) :
      ((hood v).filter (· ∈ D)).card = 1 ↔
        ∃! u, u ∈ (D : Set (Vertex k)) ∧ (v = u ∨ (cyclic k).Adj v u) := by
    simp only [card_eq_one_iff_existsUnique, mem_filter, mem_hood, mem_coe, and_comm]
  have hcount (i j l : Fin k) :
      ((insert (b j) (insert (c l) (triangle i))).filter (· ∈ D)).card =
        ((triangle i).filter (· ∈ D)).card + (if c l ∈ D then 1 else 0) +
          (if b j ∈ D then 1 else 0) := by
    rw [card_filter_insert _ _ _ (by simp), card_filter_insert _ _ _ (by simp)]
  constructor
  · intro h i
    exact ⟨(hcount i i _).symm.trans ((heq (a i 0)).2 (h _)),
      (hcount i i i).symm.trans ((heq (b i)).2 (h _)),
      (hcount _ i i).symm.trans ((heq (c i)).2 (h _))⟩
  · intro h
    rintro (⟨i, t⟩ | (i | i))
    · exact (heq (a i t)).1 ((hcount i i _).trans (h i).1)
    · exact (heq (b i)).1 ((hcount i i i).trans (h i).2.1)
    · exact (heq (c i)).1 ((hcount _ i i).trans (h i).2.2)

private theorem mem_transversal (f : Fin k → Fin 3) (v : Vertex k) :
    v ∈ transversal f ↔ ∃ i, a i (f i) = v := by
  rw [transversal, mem_map]
  change (∃ i : Fin k, i ∈ univ ∧ a i (f i) = v) ↔ _
  simp

private theorem mem_bCode (v : Vertex k) : v ∈ bCode k ↔ ∃ i, b i = v := by
  rw [bCode, mem_map]
  change (∃ i : Fin k, i ∈ univ ∧ b i = v) ↔ _
  simp

private theorem mem_cCode (v : Vertex k) : v ∈ cCode k ↔ ∃ i, c i = v := by
  rw [cCode, mem_map]
  change (∃ i : Fin k, i ∈ univ ∧ c i = v) ↔ _
  simp

@[simp] private theorem mem_transversal_a (f : Fin k → Fin 3) (i : Fin k) (t : Fin 3) :
    a i t ∈ transversal f ↔ f i = t := by simp [mem_transversal, a]

@[simp] private theorem b_notMem_transversal (f : Fin k → Fin 3) (i : Fin k) :
    b i ∉ transversal f := by simp [mem_transversal, a, b]

@[simp] private theorem c_notMem_transversal (f : Fin k → Fin 3) (i : Fin k) :
    c i ∉ transversal f := by simp [mem_transversal, a, c]

private theorem perfect_code_classification (hk : 0 < k) (D : Finset (Vertex k)) :
    IsPerfectCode (cyclic k) (D : Set (Vertex k)) ↔
      D = bCode k ∨ D = cCode k ∨ ∃ f, D = transversal f := by
  cases k with
  | zero => omega
  | succ n =>
    let x := fun i : Fin (n + 1) => ((triangle i).filter (· ∈ D)).card
    let y := fun i : Fin (n + 1) => if b i ∈ D then 1 else 0
    let z := fun i : Fin (n + 1) => if c i ∈ D then 1 else 0
    constructor
    · intro hD
      have h := (code_equations D).mp hD
      change ∀ i, (x i + z ((finRotate _).symm i) + y i = 1) ∧
        (x i + z i + y i = 1) ∧ (x (finRotate _ i) + z i + y i = 1) at h
      have hx : ∀ i, x i = x 0 :=
        cycle_induction rfl fun i hi => by have := h i; omega
      have hz : ∀ i, z i = z 0 := cycle_induction rfl fun i hi => by
        have hstep := h (finRotate _ i)
        rw [Equiv.symm_apply_apply] at hstep
        omega
      have hy : ∀ i, y i = y 0 := fun i => by
        have := (h i).2.1
        have := (h 0).2.1
        rw [hx i, hz i] at *
        omega
      have hnone (i : Fin (n + 1)) (t : Fin 3) (hi : x i = 0) : a i t ∉ D := by
        intro ht
        have hp := card_pos.mpr ⟨a i t, mem_filter.mpr ⟨(mem_triangle_a ..).2 rfl, ht⟩⟩
        exact (Nat.ne_of_gt hp) hi
      have hzero := (h 0).2.1
      by_cases hb : y 0 = 1
      · left
        ext v
        rcases v with ⟨i, t⟩ | (i | i)
        · simpa [bCode] using hnone i t (by rw [hx]; omega)
        · have hbi : y i = 1 := (hy i).trans hb
          simpa [y, mem_bCode, b] using hbi
        · have hci : z i = 0 := by rw [hz]; omega
          simpa [z, mem_bCode, b] using hci
      · by_cases hc : z 0 = 1
        · right
          left
          ext v
          rcases v with ⟨i, t⟩ | (i | i)
          · simpa [cCode] using hnone i t (by rw [hx]; omega)
          · have hbi : y i = 0 := by rw [hy]; omega
            simpa [y, mem_cCode, c] using hbi
          · have hci : z i = 1 := (hz i).trans hc
            simpa [z, mem_cCode, c] using hci
        · right
          right
          have hf (i : Fin (n + 1)) : ∃ t : Fin 3,
              (triangle i).filter (· ∈ D) = {a i t} := by
            have hi : x i = 1 := by rw [hx]; omega
            obtain ⟨v, hv⟩ := card_eq_one.mp hi
            have hm : v ∈ triangle i := (mem_filter.mp (hv.symm ▸ mem_singleton_self v)).1
            obtain ⟨t, _, rfl⟩ := mem_map.mp hm
            exact ⟨t, hv⟩
          choose f hf using hf
          refine ⟨f, ?_⟩
          ext v
          rcases v with ⟨i, t⟩ | (i | i)
          · change a i t ∈ D ↔ a i t ∈ transversal f
            calc
              a i t ∈ D ↔ a i t ∈ (triangle i).filter (· ∈ D) := by simp
              _ ↔ a i t ∈ transversal f := by rw [hf i]; simp [a, eq_comm]
          · have hbi : y i = 0 := by rw [hy]; omega
            simpa [y, transversal] using hbi
          · have hci : z i = 0 := by rw [hz]; omega
            simpa [z, transversal] using hci
    · rintro (rfl | rfl | ⟨f, rfl⟩)
      all_goals apply (code_equations _).mpr
      all_goals dsimp only
      · intro i
        simp [mem_bCode, b]
      · intro i
        simp [mem_cCode, c]
      · intro i
        have hf (j : Fin (n + 1)) : (triangle j).filter (· ∈ transversal f) = {a j (f j)} := by
          ext v
          rcases v with ⟨l, t⟩ | (l | l) <;> simp [mem_triangle, mem_transversal, a, eq_comm]
          rintro rfl
          rfl
        simp [hf]

variable {V : Type} [DecidableEq V]

/-- Delete a single undirected edge while retaining the vertex set. -/
def deleteEdge {V : Type} (G : SimpleGraph V) (u v : V) : SimpleGraph V :=
  G.deleteEdges {s(u, v)}

/-- Every single-edge deletion admits a perfect code. -/
def FullyRepairable {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ u v, G.Adj u v → ∃ D : Finset V, IsPerfectCode (deleteEdge G u v) (D : Set V)

/-- The minimum symmetric difference over all surviving codes, when finite. -/
def RepairCost (G : SimpleGraph V) (D : Finset V) (u v : V) (r : ℕ) : Prop :=
  IsLeast {n | ∃ E : Finset V, IsPerfectCode (deleteEdge G u v) (E : Set V) ∧
    (D ∆ E).card = n} r

/-- The maximum repair cost of one initial code, over all edges. -/
def CodeWorst (G : SimpleGraph V) (D : Finset V) (r : ℕ) : Prop :=
  IsGreatest {n | ∃ u v, G.Adj u v ∧ RepairCost G D u v n} r

/-- The minimum and maximum of the worst costs of the initial perfect codes. -/
def RepairExtrema (G : SimpleGraph V) (lo hi : ℕ) : Prop :=
  let costs := {n | ∃ D : Finset V, IsPerfectCode G (D : Set V) ∧ CodeWorst G D n}
  IsLeast costs lo ∧ IsGreatest costs hi

omit [DecidableEq V] in
private theorem adj_delete {G : SimpleGraph V} {u v x y : V} :
    (deleteEdge G u v).Adj x y ↔
      G.Adj x y ∧ ¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) := by
  simp [deleteEdge]

open scoped Classical in
private theorem closed_count [Fintype V] (H : SimpleGraph V) (D : Finset V)
    (hD : IsPerfectCode H (D : Set V)) :
    (∑ x ∈ D, (univ.filter fun y => x = y ∨ H.Adj x y).card) = Fintype.card V := by
  classical
  have hrow (y : V) : (D.filter fun x => y = x ∨ H.Adj y x).card = 1 := by
    simpa only [card_eq_one_iff_existsUnique, mem_filter, mem_coe] using hD y
  calc
    _ = ∑ x ∈ D, ∑ y : V, if y = x ∨ H.Adj y x then 1 else 0 := by
      apply sum_congr rfl
      intro x _
      rw [Finset.sum_boole]
      apply congrArg Finset.card
      ext y
      simp [eq_comm, H.adj_comm]
    _ = ∑ y : V, ∑ x ∈ D, if y = x ∨ H.Adj y x then 1 else 0 := sum_comm
    _ = Fintype.card V := by simp [Finset.sum_boole, hrow]

open scoped Classical in
private theorem deleted_hood_card {u v : Vertex k} (he : (cyclic k).Adj u v)
    (x : Vertex k) :
    (univ.filter fun y => x = y ∨ (deleteEdge (cyclic k) u v).Adj x y).card =
      5 - (if x = u ∨ x = v then 1 else 0) := by
  classical
  have huv := he.ne
  have hcard {x y : Vertex k} (hm : y ∈ hood x) : ((hood x).erase y).card = 4 := by
    rw [card_erase_of_mem hm, card_hood]
  by_cases hx : x = u
  · subst x
    have hh : (univ.filter fun y => u = y ∨ (deleteEdge (cyclic k) u v).Adj u y) =
        (hood u).erase v := by
      ext y
      simp [mem_hood, adj_delete, huv, eq_comm (a := y) (b := v)]
      grind
    rw [hh, hcard ((mem_hood ..).2 (Or.inr he))]
    simp
  · by_cases hy : x = v
    · subst x
      have hh : (univ.filter fun y => v = y ∨ (deleteEdge (cyclic k) u v).Adj v y) =
          (hood v).erase u := by
        ext y
        simp [mem_hood, adj_delete, hx, eq_comm (a := y) (b := u)]
        grind
      rw [hh, hcard ((mem_hood ..).2 (Or.inr he.symm))]
      simp
    · have hh : (univ.filter fun y => x = y ∨ (deleteEdge (cyclic k) u v).Adj x y) =
          hood x := by
        ext y
        simp [mem_hood, adj_delete, hx, hy]
      simp [hh, card_hood, hx, hy]

/-- The quartic instance of Paleta's Theorem 42, by counting closed neighborhoods. -/
private theorem perfect_code_delete_iff {u v : Vertex k} (he : (cyclic k).Adj u v)
    (D : Finset (Vertex k)) :
    IsPerfectCode (deleteEdge (cyclic k) u v) (D : Set (Vertex k)) ↔
      IsPerfectCode (cyclic k) (D : Set (Vertex k)) ∧ u ∉ D ∧ v ∉ D := by
  classical
  have hsame (hu : u ∉ D) (hv : v ∉ D) (x y : Vertex k) (hy : y ∈ D) :
      (x = y ∨ (deleteEdge (cyclic k) u v).Adj x y) ↔ x = y ∨ (cyclic k).Adj x y := by
    simp [adj_delete, show y ≠ u from fun h => hu (h ▸ hy),
      show y ≠ v from fun h => hv (h ▸ hy)]
  have hpres (hu : u ∉ D) (hv : v ∉ D) :
      IsPerfectCode (deleteEdge (cyclic k) u v) (D : Set (Vertex k)) ↔
        IsPerfectCode (cyclic k) (D : Set (Vertex k)) := by
    unfold IsPerfectCode
    apply forall_congr'
    intro x
    apply existsUnique_congr
    intro y
    exact and_congr_right fun hy => hsame hu hv x y hy
  constructor
  · intro hD
    have hn : Fintype.card (Vertex k) = 5 * k := by simp [Vertex]; omega
    have hc := closed_count _ D hD
    simp_rw [deleted_hood_card he] at hc
    let loss := fun x : Vertex k => if x = u ∨ x = v then 1 else 0
    change (∑ x ∈ D, (5 - loss x)) = _ at hc
    have hsum : (∑ x ∈ D, (5 - loss x)) + (∑ x ∈ D, loss x) = 5 * D.card := by
      rw [← sum_add_distrib]
      calc
        _ = ∑ _x ∈ D, 5 := sum_congr rfl fun x _ => by unfold loss; split <;> decide
        _ = _ := by simp [Nat.mul_comm]
    have hfilter : (∑ x ∈ D, loss x) = (D.filter (fun x => x = u ∨ x = v)).card :=
      Finset.sum_boole _ _
    have hsub : D.filter (fun x => x = u ∨ x = v) ⊆ {u, v} := by
      intro x hx
      simpa using (mem_filter.mp hx).2
    have hbound : (∑ x ∈ D, loss x) ≤ 2 :=
      hfilter.symm ▸ (card_mono hsub).trans card_le_two
    have hzero : (D.filter (fun x => x = u ∨ x = v)).card = 0 := by omega
    have hempty := card_eq_zero.mp hzero
    have hu : u ∉ D := fun hm => by simpa [hempty] using (mem_filter.mpr ⟨hm, Or.inl rfl⟩ :
      u ∈ D.filter (fun x => x = u ∨ x = v))
    have hv : v ∉ D := fun hm => by simpa [hempty] using (mem_filter.mpr ⟨hm, Or.inr rfl⟩ :
      v ∈ D.filter (fun x => x = u ∨ x = v))
    exact ⟨(hpres hu hv).1 hD, hu, hv⟩
  · rintro ⟨hD, hu, hv⟩
    exact (hpres hu hv).2 hD

private theorem card_code {D : Finset (Vertex k)} (hk : 0 < k)
    (h : IsPerfectCode (cyclic k) (D : Set (Vertex k))) : D.card = k := by
  rcases (perfect_code_classification hk D).1 h with rfl | rfl | ⟨f, rfl⟩ <;>
    simp [bCode, cCode, transversal]

private theorem diff_card {D E : Finset (Vertex k)} (hD : D.card = k) (hE : E.card = k) :
    (D ∆ E).card = 2 * (k - (D ∩ E).card) := by
  rw [Finset.symmDiff_def, card_union_of_disjoint]
  · rw [Finset.card_sdiff, Finset.card_sdiff, inter_comm E D, hD, hE]
    omega
  · rw [disjoint_left]
    intro x hx hy
    exact (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1

private theorem diff_card_lower {D E : Finset (Vertex k)} (hD : D.card = k)
    (hE : E.card = k) (hne : D ≠ E) : 2 ≤ (D ∆ E).card := by
  have hl : (D ∩ E).card < k := by
    have hs : D ∩ E ⊆ D := inter_subset_left
    have hle := card_mono hs
    by_contra hn
    have hi : D ∩ E = D := eq_of_subset_of_card_le hs (by omega)
    have hsub : D ⊆ E := hi ▸ inter_subset_right
    exact hne (eq_of_subset_of_card_le hsub (by omega))
  rw [diff_card hD hE]
  omega

/-- A symbolic replacement at one triangle, or the original transversal if the edge avoids it. -/
private theorem repair_transversal_exists (f : Fin k → Fin 3)
    {u v : Vertex k} (he : (cyclic k).Adj u v) :
    ∃ g, u ∉ transversal g ∧ v ∉ transversal g ∧
      ((transversal f) ∆ (transversal g)).card ≤ 2 := by
  classical
  have single (i : Fin k) (t : Fin 3) :
      ((transversal f) ∆ (transversal (Function.update f i t))).card ≤ 2 := by
    have hs : (transversal f) ∆ (transversal (Function.update f i t)) ⊆
        {a i (f i), a i t} := by
      intro x hx
      rcases x with ⟨j, s⟩ | (j | j)
      · by_cases hji : j = i
        · subst j
          simpa [mem_symmDiff, eq_comm] using
            (show s = f i ∨ s = t from by
              simp only [mem_symmDiff, mem_transversal_a, Function.update_self] at hx
              exact hx.elim (fun h => Or.inl h.1.symm) (fun h => Or.inr h.1.symm))
        · simp [mem_symmDiff, Function.update_of_ne hji] at hx
      · simp [mem_symmDiff] at hx
      · simp [mem_symmDiff] at hx
    exact (card_mono hs).trans card_le_two
  have choose_one (i : Fin k) (s : Fin 3) : ∃ g,
      a i s ∉ transversal g ∧ ((transversal f) ∆ (transversal g)).card ≤ 2 := by
    have ht : ∃ t : Fin 3, t ≠ s := exists_ne s
    obtain ⟨t, ht⟩ := ht
    exact ⟨Function.update f i t, by simpa using ht, single i t⟩
  rcases u with ⟨i, s⟩ | (i | i) <;> rcases v with ⟨j, t⟩ | (j | j)
  · obtain ⟨rfl, hst⟩ : i = j ∧ s ≠ t := he
    have ht : ∃ r : Fin 3, r ≠ s ∧ r ≠ t := by
      by_contra hn
      push Not at hn
      have h0 := hn 0
      have h1 := hn 1
      have h2 := hn 2
      have hs := s.isLt
      have ht := t.isLt
      simp only [← Fin.val_inj] at h0 h1 h2
      omega
    obtain ⟨r, hrs, hrt⟩ := ht
    exact ⟨Function.update f i r, by simpa using hrs, by simpa using hrt, single i r⟩
  · simpa using choose_one i s
  · simpa using choose_one i s
  · simpa using choose_one j t
  · exact False.elim he
  · exact ⟨f, by simp, by simp, by simp⟩
  · simpa using choose_one j t
  · exact ⟨f, by simp, by simp, by simp⟩
  · exact False.elim he

private theorem cyclic_fully_repairable (hk : 0 < k) : FullyRepairable (cyclic k) := by
  intro u v he
  obtain ⟨g, hu, hv, _⟩ := repair_transversal_exists (fun _ => 0) he
  exact ⟨transversal g, (perfect_code_delete_iff he _).2
    ⟨(perfect_code_classification hk _).2 (Or.inr (Or.inr ⟨g, rfl⟩)), hu, hv⟩⟩

private theorem cost_zero {D : Finset (Vertex k)} {u v : Vertex k}
    (he : (cyclic k).Adj u v) (hD : IsPerfectCode (cyclic k) (D : Set (Vertex k)))
    (hu : u ∉ D) (hv : v ∉ D) : RepairCost (cyclic k) D u v 0 :=
  ⟨⟨D, (perfect_code_delete_iff he D).2 ⟨hD, hu, hv⟩, by simp⟩,
    fun _ _ => Nat.zero_le _⟩

private theorem transversal_repair_cost (hk : 0 < k) (f : Fin k → Fin 3) {u v : Vertex k}
    (he : (cyclic k).Adj u v) :
    RepairCost (cyclic k) (transversal f) u v
      (if u ∈ transversal f ∨ v ∈ transversal f then 2 else 0) := by
  have hcode (g : Fin k → Fin 3) :
      IsPerfectCode (cyclic k) (transversal g : Set (Vertex k)) :=
    (perfect_code_classification hk _).2 (Or.inr (Or.inr ⟨g, rfl⟩))
  by_cases hhit : u ∈ transversal f ∨ v ∈ transversal f
  · rw [ite_eq_left hhit]
    have lb (E : Finset (Vertex k))
        (hE : IsPerfectCode (deleteEdge (cyclic k) u v) (E : Set (Vertex k))) :
        2 ≤ (transversal f ∆ E).card := by
      obtain ⟨hE', hu, hv⟩ := (perfect_code_delete_iff he E).1 hE
      apply diff_card_lower (card_code hk (hcode f)) (card_code hk hE')
      rintro rfl
      exact hhit.elim hu hv
    obtain ⟨g, hu, hv, hg⟩ := repair_transversal_exists f he
    have hG := (perfect_code_delete_iff he _).2 ⟨hcode g, hu, hv⟩
    exact ⟨⟨transversal g, hG, le_antisymm hg (lb _ hG)⟩, fun _ ⟨E, hE, hcost⟩ =>
      hcost ▸ lb E hE⟩
  · rw [ite_eq_right hhit]
    exact cost_zero he (hcode f) (fun h => hhit (Or.inl h)) (fun h => hhit (Or.inr h))

private theorem bridge_repair_cost (hk : 0 < k) {D : Finset (Vertex k)}
    (hbridge : D = bCode k ∨ D = cCode k) {u v : Vertex k} (he : (cyclic k).Adj u v) :
    RepairCost (cyclic k) D u v (if u ∈ D ∨ v ∈ D then 2 * k else 0) := by
  have hD := (perfect_code_classification hk D).2
    (hbridge.imp id (fun h => Or.inl h))
  by_cases hhit : u ∈ D ∨ v ∈ D
  · rw [ite_eq_left hhit]
    have hd (E : Finset (Vertex k))
        (hE : IsPerfectCode (deleteEdge (cyclic k) u v) (E : Set (Vertex k))) :
        (D ∆ E).card = 2 * k := by
      obtain ⟨hE', hu, hv⟩ := (perfect_code_delete_iff he E).1 hE
      have hne : E ≠ D := fun h => hhit.elim (fun hh => hu (h ▸ hh)) (fun hh => hv (h ▸ hh))
      have hdis : Disjoint D E := by
        rcases (perfect_code_classification hk E).1 hE' with rfl | rfl | ⟨f, rfl⟩
        all_goals rcases hbridge with rfl | rfl
        all_goals try exact (hne rfl).elim
        all_goals rw [disjoint_left]
        all_goals rintro (⟨i, t⟩ | (i | i)) <;> simp [mem_bCode, mem_cCode, mem_transversal, a, b, c]
      rw [Finset.symmDiff_eq_union hdis, card_union_of_disjoint hdis,
        card_code hk hD, card_code hk hE']
      omega
    obtain ⟨E, hE⟩ := cyclic_fully_repairable hk u v he
    exact ⟨⟨E, hE, hd E hE⟩, fun _ ⟨F, hF, hcost⟩ => hcost ▸ (hd F hF).ge⟩
  · rw [ite_eq_right hhit]
    exact cost_zero he hD (fun h => hhit (Or.inl h)) (fun h => hhit (Or.inr h))

private theorem bridge_codes_repair_cost (hk : 0 < k) {u v : Vertex k}
    (he : (cyclic k).Adj u v) :
    RepairCost (cyclic k) (bCode k) u v (if u ∈ bCode k ∨ v ∈ bCode k then 2 * k else 0) ∧
    RepairCost (cyclic k) (cCode k) u v (if u ∈ cCode k ∨ v ∈ cCode k then 2 * k else 0) :=
  ⟨bridge_repair_cost hk (Or.inl rfl) he, bridge_repair_cost hk (Or.inr rfl) he⟩

private theorem worst_of_costs {D : Finset (Vertex k)} {m : ℕ}
    (hc : ∀ u v, (cyclic k).Adj u v →
      RepairCost (cyclic k) D u v (if u ∈ D ∨ v ∈ D then m else 0))
    {u v : Vertex k} (he : (cyclic k).Adj u v) (hh : u ∈ D ∨ v ∈ D) :
    CodeWorst (cyclic k) D m := by
  refine ⟨⟨u, v, he, by simpa [hh] using hc u v he⟩, ?_⟩
  rintro n ⟨u', v', he', hn⟩
  have heq := hn.unique (hc u' v' he')
  rw [heq]
  split <;> omega

/-- The two types of initial codes attain the two endpoints of Corollary 43. -/
private theorem cyclic_repair_extrema (hk : 0 < k) : RepairExtrema (cyclic k) 2 (2 * k) := by
  let i : Fin k := ⟨0, hk⟩
  have hbridge : (cyclic k).Adj (b i) (c i) := rfl
  have hb : CodeWorst (cyclic k) (bCode k) (2 * k) :=
    worst_of_costs (fun _ _ he => (bridge_codes_repair_cost hk he).1) hbridge
      (Or.inl (by simp [mem_bCode, b]))
  have hc : CodeWorst (cyclic k) (cCode k) (2 * k) :=
    worst_of_costs (fun _ _ he => (bridge_codes_repair_cost hk he).2) hbridge
      (Or.inr (by simp [mem_cCode, c]))
  have ht (f : Fin k → Fin 3) : CodeWorst (cyclic k) (transversal f) 2 :=
    worst_of_costs (fun _ _ he => transversal_repair_cost hk f he)
      (show (cyclic k).Adj (a i (f i)) (b i) from rfl) (Or.inl (by simp))
  have bounds (r : ℕ) (hr : ∃ D : Finset (Vertex k),
      IsPerfectCode (cyclic k) (D : Set (Vertex k)) ∧ CodeWorst (cyclic k) D r) :
      2 ≤ r ∧ r ≤ 2 * k := by
    obtain ⟨D, hD, hr⟩ := hr
    rcases (perfect_code_classification hk D).1 hD with rfl | rfl | ⟨f, rfl⟩
    · have := hr.unique hb
      omega
    · have := hr.unique hc
      omega
    · have := hr.unique (ht f)
      omega
  have hT := (perfect_code_classification hk (transversal fun _ => 0)).2
    (Or.inr (Or.inr ⟨_, rfl⟩))
  have hB := (perfect_code_classification hk (bCode k)).2 (Or.inl rfl)
  exact ⟨⟨⟨_, hT, ht _⟩, fun r hr => (bounds r hr).1⟩,
    ⟨⟨_, hB, hb⟩, fun r hr => (bounds r hr).2⟩⟩

/-- The order, degree, code classification and repair extrema of the cyclic family. -/
theorem cyclic_family (hk : 0 < k) :
    Fintype.card (Vertex k) = 5 * k ∧ (cyclic k).Connected ∧
      (∀ v, (cyclic k).degree v = 4) ∧
      (∀ D : Finset (Vertex k), IsPerfectCode (cyclic k) (D : Set (Vertex k)) ↔
        D = bCode k ∨ D = cCode k ∨ ∃ f, D = transversal f) ∧
      FullyRepairable (cyclic k) ∧ RepairExtrema (cyclic k) 2 (2 * k) := by
  refine ⟨?_, cyclic_connected hk, cyclic_degree, perfect_code_classification hk,
    cyclic_fully_repairable hk, cyclic_repair_extrema hk⟩
  simp [Vertex]
  omega

/-- Paleta's Problem 57, unboundedness clause. The two extrema are finite by full repairability. -/
theorem repair_spread_unbounded (M : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (lo hi : ℕ),
      G.Connected ∧ (∃ u v, G.Adj u v) ∧
      (∃ D : Finset V, IsPerfectCode G (D : Set V)) ∧
      FullyRepairable G ∧ RepairExtrema G lo hi ∧ M < hi - lo := by
  let k := M + 2
  have hk : 0 < k := by omega
  let i : Fin k := ⟨0, hk⟩
  obtain ⟨_, hconn, _, hcode, hrepair, hextrema⟩ := cyclic_family hk
  refine ⟨Vertex k, inferInstance, inferInstance, cyclic k, 2, 2 * k, hconn,
    ⟨b i, c i, rfl⟩, ⟨bCode k, (hcode _).2 (Or.inl rfl)⟩, hrepair, hextrema, ?_⟩
  omega

end D5.S3.Combinatorics.Graph.Domination.Paleta
