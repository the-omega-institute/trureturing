/- GID: D5/S3/Combinatorics/Graph/CubicGraphs/EvenPrism
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/CubicGraphs/EvenPrism
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: The indexed even prism and its cut and vertex-deletion bounds. -/

import D5.S3.Combinatorics.Graph.CubicGraphs.PetersenReplacement
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
import Mathlib.Data.Fin.Parity

namespace D5.S3.Combinatorics.Graph.CubicGraphs.ThreeMatching.Prism

open SimpleGraph

abbrev Vertex (t : ℕ) := Fin t × Bool

/-- The two physical rails of the circular ladder, with a rung at each column. -/
def physical (t : ℕ) : SimpleGraph (Vertex t) :=
  cycleGraph t □ (⊤ : SimpleGraph Bool)

/-- Undirected edges across a vertex partition. -/
def cutEdges {V : Type*} (G : SimpleGraph V) (side : Set V) : Set (Sym2 V) :=
  {e | ∃ u ∈ side, ∃ v ∉ side, G.Adj u v ∧ e = s(u, v)}

private theorem cutEdge_mem {V : Type*} {G : SimpleGraph V} {side : Set V} {u v : V}
    (h : G.Adj u v) (hs : ¬ (u ∈ side ↔ v ∈ side)) :
    s(u,v) ∈ cutEdges G side := by
  classical
  by_cases hu : u ∈ side
  · exact ⟨u, hu, v, fun hv => hs ⟨fun _ => hv, fun _ => hu⟩, h, rfl⟩
  · have hv : v ∈ side := by tauto
    exact ⟨v, hv, u, hu, h.symm, Sym2.eq_swap⟩

private theorem three_le_of_mem {V : Type*} {S : Set V} {a b c : V}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (3 : ℕ∞) ≤ S.encard := by
  have hsub : ({a, b, c} : Set V) ⊆ S := by
    simpa [Set.insert_subset_iff] using And.intro ha (And.intro hb hc)
  have hcard : ({a, b, c} : Set V).encard = 3 := by
    rw [Set.encard_insert_of_notMem (by simp [hab, hac]), Set.encard_pair hbc]
    rfl
  exact hcard ▸ Set.encard_mono hsub


variable {t : ℕ}

private theorem rail_adj (b : Bool) {i j : Fin t} (h : (cycleGraph t).Adj i j) :
    (physical t).Adj (i, b) (j, b) :=
  boxProd_adj_left.mpr h

private theorem rung_adj (i : Fin t) {b c : Bool} (h : b ≠ c) :
    (physical t).Adj (i, b) (i, c) :=
  boxProd_adj_right.mpr h

/-- After deletion of one vertex, the opposite rail is intact. Every surviving
vertex lies on that rail or can reach it along its own rung. -/
private theorem physical_connected_delete_vertex (z : Vertex t) :
    ((physical t).induce {v | v ≠ z}).Connected := by
  let lift (i : Fin t) : {v : Vertex t // v ≠ z} :=
    ⟨(i, !z.2), fun h => by
      have he := congrArg Prod.snd h
      change (!z.2) = z.2 at he
      cases z.2 <;> simp_all⟩
  let rail : cycleGraph t →g (physical t).induce {v | v ≠ z} :=
    ⟨lift, fun h => rail_adj _ h⟩
  have reachesRail (v : {v : Vertex t // v ≠ z}) :
      ((physical t).induce {v | v ≠ z}).Reachable v (lift v.val.1) := by
    by_cases hb : v.val.2 = !z.2
    · have hv : v = lift v.val.1 := Subtype.ext (Prod.ext rfl hb)
      rw [← hv]
    · exact (show ((physical t).induce {v | v ≠ z}).Adj v (lift v.val.1) from
        rung_adj v.val.1 hb).reachable
  rw [connected_iff]
  refine ⟨fun u v => (reachesRail u).trans
    (((preconnected_cycleGraph u.val.1 v.val.1).map rail).trans (reachesRail v).symm),
    ⟨lift z.1⟩⟩

section CyclicColumns

variable [NeZero t]

private theorem next_adj (ht : 4 ≤ t) (i : Fin t) : (cycleGraph t).Adj i (i+1) := by
  rw [cycleGraph_adj']
  right
  simp [Nat.mod_eq_of_lt (show 1 < t by omega)]

private theorem successor_closed (ht : 4 ≤ t) {P : Fin t → Prop} (h : ∀ i, P i → P (i+1))
    {i : Fin t} (hi : P i) (j : Fin t) : P j := by
  have step (k : ℕ) : P (i + Fin.ofNat t k) := by
    induction k with
    | zero => simpa using hi
    | succ k ih =>
      have he : Fin.ofNat t k + 1 = Fin.ofNat t (k+1) := by
        rw [Fin.ofNat_add]
        simp [Nat.mod_eq_of_lt (show 1 < t by omega)]
      simpa only [add_assoc, he] using h _ ih
  simpa using step (j - i).val

/-- A split rail has a directed transition out of each side. -/
private theorem two_transitions (ht : 4 ≤ t) (side : Set (Vertex t)) (b : Bool)
    {u v : Fin t} (hu : (u,b) ∈ side) (hv : (v,b) ∉ side) :
    (∃ i : Fin t, (i,b) ∈ side ∧ (i+1,b) ∉ side) ∧
    (∃ j : Fin t, (j,b) ∉ side ∧ (j+1,b) ∈ side) := by
  classical
  constructor
  · by_contra! h
    exact hv (successor_closed ht (P := fun i => (i,b) ∈ side) h hu v)
  · by_contra! h
    exact (successor_closed ht (P := fun i => (i,b) ∉ side)
      (h) hv u) hu

private def railEdge (b : Bool) (i : Fin t) : Sym2 (Vertex t) := s((i,b),(i+1,b))
private def rungEdge (i : Fin t) : Sym2 (Vertex t) := s((i,false),(i,true))

private theorem railEdge_mem (ht : 4 ≤ t) {side : Set (Vertex t)} {b : Bool} {i : Fin t}
    (h : ¬ ((i,b) ∈ side ↔ (i+1,b) ∈ side)) :
    railEdge b i ∈ cutEdges (physical t) side :=
  cutEdge_mem (rail_adj b (next_adj ht i)) h

private theorem railEdge_injective (ht : 4 ≤ t) (b : Bool) :
    Function.Injective (railEdge (t := t) b) := by
  intro i j hij
  rcases Sym2.eq_iff.mp hij with h | h
  · exact congrArg Prod.fst h.1
  · have h₁ : i = j + 1 := congrArg Prod.fst h.1
    have h₂ : i + 1 = j := congrArg Prod.fst h.2
    have h₃ : j + (1 + 1) = j := by rw [← add_assoc, ← h₁, h₂]
    have h₄ : (1 + 1 : Fin t) = 0 := (add_right_inj j).mp (h₃.trans (add_zero j).symm)
    have hval := congrArg Fin.val h₄
    simp [Fin.val_add, Nat.mod_eq_of_lt (show 1 < t by omega),
      Nat.mod_eq_of_lt (show 2 < t by omega)] at hval

private theorem railEdge_ne_rung (b : Bool) (i j : Fin t) :
    railEdge b i ≠ rungEdge j := by
  intro h
  rcases Sym2.eq_iff.mp h with h | h <;>
    have h₁ := congrArg Prod.snd h.1 <;>
    have h₂ := congrArg Prod.snd h.2 <;> simp_all

private theorem railEdge_ne_other {b c : Bool} (hbc : b ≠ c) (i j : Fin t) :
    railEdge b i ≠ railEdge c j := by
  intro h
  rcases Sym2.eq_iff.mp h with h | h <;> exact hbc (congrArg Prod.snd h.1)

omit [NeZero t] in
private theorem rungEdge_injective : Function.Injective (rungEdge (t := t)) := by
  intro i j h
  rcases Sym2.eq_iff.mp h with h | h <;> exact congrArg Prod.fst h.1

omit [NeZero t] in
private theorem rungEdge_mem {side : Set (Vertex t)} {i : Fin t}
    (h : ¬ ((i,false) ∈ side ↔ (i,true) ∈ side)) :
    rungEdge i ∈ cutEdges (physical t) side :=
  cutEdge_mem (rung_adj i (by decide)) h

private theorem three_le_cut_of_split (ht : 4 ≤ t) (side : Set (Vertex t)) (b : Bool)
    {u v : Fin t} (hu : (u,b) ∈ side) (hv : (v,b) ∉ side) :
    3 ≤ (cutEdges (physical t) side).encard := by
  classical
  obtain ⟨⟨i, hi, hi'⟩, ⟨j, hj, hj'⟩⟩ := two_transitions ht side b hu hv
  have hei := railEdge_mem ht (fun h => hi' (h.mp hi))
  have hej := railEdge_mem ht (fun h => hj (h.mpr hj'))
  have hij : railEdge b i ≠ railEdge b j :=
    fun h => hj ((railEdge_injective ht b h) ▸ hi)
  by_cases hr : ∃ k : Fin t, ¬ ((k,false) ∈ side ↔ (k,true) ∈ side)
  · obtain ⟨k, hk⟩ := hr
    exact three_le_of_mem hei hej (rungEdge_mem hk) hij
      (railEdge_ne_rung b i k) (railEdge_ne_rung b j k)
  · have hr' (k : Fin t) : (k,b) ∈ side ↔ (k,!b) ∈ side := by
      push Not at hr
      cases b
      · exact hr k
      · exact (hr k).symm
    have hek := railEdge_mem ht (i := i) (b := !b) (side := side)
      (fun h => hi' ((hr' (i+1)).mpr (h.mp ((hr' i).mp hi))))
    have hflip : b ≠ !b := by cases b <;> decide
    exact three_le_of_mem hei hej hek hij
      (railEdge_ne_other hflip i i) (railEdge_ne_other hflip j i)

private theorem physical_three_le_cut_aux (ht : 4 ≤ t) (side : Set (Vertex t))
    {u v : Vertex t} (hu : u ∈ side) (hv : v ∉ side) :
    3 ≤ (cutEdges (physical t) side).encard := by
  classical
  by_cases h : ∃ (b : Bool) (i j : Fin t), (i,b) ∈ side ∧ (j,b) ∉ side
  · obtain ⟨b, i, j, hi, hj⟩ := h
    exact three_le_cut_of_split ht side b hi hj
  · push Not at h
    have sides (k : Fin t) : ¬ ((k,false) ∈ side ↔ (k,true) ∈ side) := by
      intro hk
      have hku : (k,u.2) ∈ side := h u.2 u.1 k hu
      have hkv : (k,v.2) ∈ side := by
        cases eu : u.2 <;> cases v.2 <;> simp only [eu] at hku <;> tauto
      exact hv (h v.2 k v.1 hkv)
    let a : Fin t := ⟨0, by omega⟩
    let b : Fin t := ⟨1, by omega⟩
    let c : Fin t := ⟨2, by omega⟩
    exact three_le_of_mem (rungEdge_mem (sides a)) (rungEdge_mem (sides b))
      (rungEdge_mem (sides c))
      (fun e => by have he := congrArg Fin.val (rungEdge_injective e); simp [a, b] at he)
      (fun e => by have he := congrArg Fin.val (rungEdge_injective e); simp [a, c] at he)
      (fun e => by have he := congrArg Fin.val (rungEdge_injective e); simp [b, c] at he)

end CyclicColumns

private theorem physical_three_le_cut (ht : 4 ≤ t) (side : Set (Vertex t))
    {u v : Vertex t} (hu : u ∈ side) (hv : v ∉ side) :
    3 ≤ (cutEdges (physical t) side).encard := by
  let : NeZero t := ⟨by omega⟩
  exact physical_three_le_cut_aux ht side hu hv

end D5.S3.Combinatorics.Graph.CubicGraphs.ThreeMatching.Prism

namespace D5.S3.Combinatorics.Graph.CubicGraphs.ThreeMatching.Prism

open SimpleGraph
open PetersenReplacement (Base)

section BaseGraph

variable {X Y : Type*}

/-- The graph specified by the three port indices at each vertex of the replaceable part. -/
def baseGraph (B : Base X Y) : SimpleGraph (X ⊕ Y) where
  Adj
    | .inl x, .inr y | .inr y, .inl x => ∃ i, B.mate i x = y
    | _, _ => False
  symm := ⟨by intro u v h; cases u <;> cases v <;> exact h⟩
  loopless := ⟨by intro u; cases u <;> exact id⟩

private theorem baseAdj_inl_inr_iff_existsUnique (B : Base X Y) (x : X) (y : Y) :
    (baseGraph B).Adj (.inl x) (.inr y) ↔ ∃! i : Fin 3, B.mate i x = y := by
  change (∃ i, B.mate i x = y) ↔ ∃! i, B.mate i x = y
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, hi, fun j hj => B.distinct x (hj.trans hi.symm)⟩
  · rintro ⟨i, hi, _⟩
    exact ⟨i, hi⟩

end BaseGraph

variable {t : ℕ}

section Coordinates

variable [NeZero t] (ht : 4 ≤ t) (he : Even t)

include ht in
private theorem next_val (i : Fin t) :
    (i + 1).val = i.val + 1 ∨ ((i + 1).val = 0 ∧ i.val + 1 = t) := by
  have hval : (i+1).val = (i.val+1) % t := by
    simp [Fin.val_add, Nat.mod_eq_of_lt (show 1 < t by omega)]
  by_cases hi : i.val+1 < t
  · exact Or.inl (hval.trans (Nat.mod_eq_of_lt hi))
  · have hwrap : i.val+1 = t := by omega
    exact Or.inr ⟨by simp [hval, hwrap], hwrap⟩

include ht in
private theorem prev_val (i : Fin t) :
    (i-1).val + 1 = i.val ∨ (i.val = 0 ∧ (i-1).val + 1 = t) := by
  rcases next_val ht (i-1) with h | h
  · exact Or.inl (by simpa using h.symm)
  · exact Or.inr (by simpa using h)

include ht in
private theorem next_ne_self (i : Fin t) : i + 1 ≠ i := by
  intro h
  have hstep := next_val ht i
  rw [h] at hstep
  omega

include ht in
private theorem prev_ne_self (i : Fin t) : i - 1 ≠ i := by
  intro h
  have hstep := prev_val ht i
  rw [h] at hstep
  omega

include ht in
private theorem next_ne_prev (i : Fin t) : i + 1 ≠ i - 1 := by
  intro h
  have hf := next_val ht i
  have hb := prev_val ht i
  rw [h] at hf
  omega

include ht he in
private theorem parity_next (i : Fin t) :
    (i+1).val % 2 = 0 ↔ ¬ (i.val % 2 = 0) := by
  have hEven := Nat.even_iff.mp he
  obtain h | ⟨h, hwrap⟩ := next_val ht i <;> omega

include ht he in
private theorem parity_prev (i : Fin t) :
    (i-1).val % 2 = 0 ↔ ¬ (i.val % 2 = 0) := by
  have h := parity_next ht he (i-1)
  rw [sub_add_cancel] at h
  tauto

/-- For each parity of starting column, exchange the endpoints of its rail edges. -/
def parityMate (evenStart : Bool) (i : Fin t) : Fin t :=
  if (i.val % 2 = 0 ↔ evenStart = true) then i + 1 else i - 1

include ht he in
private theorem parityMate_involutive (evenStart : Bool) :
    Function.Involutive (parityMate (t := t) evenStart) := by
  intro i
  by_cases h : i.val % 2 = 0 <;> cases evenStart <;>
    simp [parityMate, parity_next ht he, parity_prev ht he, h]

def parityEquiv (evenStart : Bool) : Fin t ≃ Fin t :=
  (parityMate_involutive ht he evenStart).toPerm _

/-- Port indices 0, 1 and 2 are rungs, even-start rail edges and odd-start rail edges. -/
def indexedMate : Fin 3 → Fin t ≃ Fin t :=
  ![Equiv.refl _, parityEquiv ht he true, parityEquiv ht he false]

private theorem indexedMate_distinct (x : Fin t) :
    Function.Injective (fun i => indexedMate ht he i x) := by
  intro i j hij
  have hn := next_ne_self ht x
  have hp := prev_ne_self ht x
  have hnp := next_ne_prev ht x
  have hn' := Ne.symm hn
  have hp' := Ne.symm hp
  have hnp' := Ne.symm hnp
  fin_cases i <;> fin_cases j <;>
    by_cases h : x.val % 2 = 0 <;> simp_all [indexedMate, parityEquiv, parityMate]

/-- Both parts of the checkerboard bipartition are indexed by the columns. -/
def indexedBase : Base (Fin t) (Fin t) :=
  ⟨indexedMate ht he, indexedMate_distinct ht he⟩

private theorem exists_mate_iff (x y : Fin t) :
    (∃ i : Fin 3, (indexedBase ht he).mate i x = y) ↔
      y = x ∨ y = x + 1 ∨ y = x - 1 := by
  rw [Fin.exists_fin_succ, Fin.exists_fin_succ, Fin.exists_fin_one]
  by_cases h : x.val % 2 = 0 <;>
    simp [indexedBase, indexedMate, parityEquiv, parityMate, h] <;>
    tauto

/-- Convert a column and its bipartition label to a physical rail. -/
def row (i : Fin t) (side : Bool) : Bool :=
  if i.val % 2 = 0 then side else !side

omit [NeZero t] in
private theorem row_twice (i : Fin t) (b : Bool) : row i (row i b) = b := by
  by_cases h : i.val % 2 = 0 <;> simp [row, h]

omit [NeZero t] in
private theorem row_same (i : Fin t) (b c : Bool) : row i b = row i c ↔ b = c := by
  constructor
  · intro h
    simpa only [row_twice] using congrArg (row i) h
  · exact congrArg _

include ht he in
private theorem row_next (i : Fin t) (b : Bool) : row (i+1) b = row i (!b) := by
  by_cases h : i.val % 2 = 0 <;> simp [row, parity_next ht he, h]

include ht he in
private theorem row_prev (i : Fin t) (b : Bool) : row (i-1) b = row i (!b) := by
  by_cases h : i.val % 2 = 0 <;> simp [row, parity_prev ht he, h]

omit [NeZero t] in
/-- The checkerboard sum carrier in ordinary column and rail coordinates. -/
def coordinates : Fin t ⊕ Fin t ≃ Vertex t where
  toFun := Sum.elim (fun x => (x, row x false)) (fun y => (y, row y true))
  invFun v := if row v.1 v.2 then .inr v.1 else .inl v.1
  left_inv := by
    intro u
    cases u <;> simp [row_twice]
  right_inv := by
    rintro ⟨i, b⟩
    by_cases h : row i b = true
    · have heq := congrArg (row i) h
      simp [row_twice] at heq
      simpa [h] using heq.symm
    · have hf : row i b = false := Bool.eq_false_of_not_eq_true h
      have heq := congrArg (row i) hf
      simp [row_twice] at heq
      simpa [hf] using heq.symm

include ht in
private theorem cycle_adj_iff (i j : Fin t) :
    (cycleGraph t).Adj i j ↔ j = i + 1 ∨ j = i - 1 := by
  rw [cycleGraph_adj']
  have hone (k : Fin t) : k.val = 1 ↔ k = 1 := by
    rw [Fin.ext_iff]
    simp [Nat.mod_eq_of_lt (show 1 < t by omega)]
  rw [hone, hone, sub_eq_iff_eq_add', sub_eq_iff_eq_add', or_comm, eq_sub_iff_add_eq]
  exact or_congr Iff.rfl eq_comm

include ht he in
private theorem physical_adj_row (i j : Fin t) (b c : Bool) :
    (physical t).Adj (i, row i b) (j, row j c) ↔
      c = !b ∧ (j = i ∨ j = i + 1 ∨ j = i - 1) := by
  have hflip : b ≠ c ↔ c = !b := by cases b <;> cases c <;> decide
  have hflip' : b = !c ↔ c = !b := by cases b <;> cases c <;> decide
  change (((cycleGraph t).Adj i j ∧ row i b = row j c) ∨
      (row i b ≠ row j c ∧ i = j)) ↔ _
  rw [cycle_adj_iff ht]
  constructor
  · rintro (⟨rfl | rfl, hb⟩ | ⟨hb, rfl⟩)
    · rw [row_next ht he, row_same, hflip'] at hb
      exact ⟨hb, Or.inr (Or.inl rfl)⟩
    · rw [row_prev ht he, row_same, hflip'] at hb
      exact ⟨hb, Or.inr (Or.inr rfl)⟩
    · rw [ne_eq, row_same, ← ne_eq, hflip] at hb
      exact ⟨hb, Or.inl rfl⟩
  · rintro ⟨hb, rfl | rfl | rfl⟩
    · exact Or.inr ⟨fun h => (hflip.mpr hb) ((row_same _ _ _).mp h), rfl⟩
    · exact Or.inl ⟨Or.inl rfl,
        (row_next ht he _ _).symm ▸ (row_same _ _ _).mpr (hflip'.mpr hb)⟩
    · exact Or.inl ⟨Or.inr rfl,
        (row_prev ht he _ _).symm ▸ (row_same _ _ _).mpr (hflip'.mpr hb)⟩

def baseIso : baseGraph (indexedBase ht he) ≃g physical t where
  toEquiv := coordinates
  map_rel_iff' := by
    intro u v
    cases u with
    | inl x =>
      cases v with
      | inl y =>
        change (physical t).Adj (x, row x false) (y, row y false) ↔ False
        rw [physical_adj_row ht he]
        simp
      | inr y =>
        change (physical t).Adj (x, row x false) (y, row y true) ↔
          ∃ i : Fin 3, (indexedBase ht he).mate i x = y
        rw [physical_adj_row ht he, exists_mate_iff ht he]
        simp
    | inr y =>
      cases v with
      | inl x =>
        change (physical t).Adj (y, row y true) (x, row x false) ↔
          ∃ i : Fin 3, (indexedBase ht he).mate i x = y
        rw [adj_comm, physical_adj_row ht he, exists_mate_iff ht he]
        simp
      | inr x =>
        change (physical t).Adj (y, row y true) (x, row x true) ↔ False
        rw [physical_adj_row ht he]
        simp

end Coordinates

end D5.S3.Combinatorics.Graph.CubicGraphs.ThreeMatching.Prism

namespace D5.S3.Combinatorics.Graph.CubicGraphs.ThreeMatching.Prism

open SimpleGraph
open PetersenReplacement (Base Fiber RootPort)

variable {t : ℕ}

/-- Build the replaceable and untouched parts of the circular ladder on two copies of `Fin t`. -/
def evenPrismBase (ht : 4 ≤ t) (he : Even t) : Base (Fin t) (Fin t) :=
  let : NeZero t := ⟨by omega⟩
  indexedBase ht he

def evenPrismBase_iso (ht : 4 ≤ t) (he : Even t) :
    baseGraph (evenPrismBase ht he) ≃g physical t := by
  let : NeZero t := ⟨by omega⟩
  exact baseIso ht he

/-- The cut bound on the very same bipartite base used to index the replacement ports. -/
theorem three_le_cut (ht : 4 ≤ t) (he : Even t) (side : Set (Fin t ⊕ Fin t))
    {u v : Fin t ⊕ Fin t} (hu : u ∈ side) (hv : v ∉ side) :
    3 ≤ (cutEdges (baseGraph (evenPrismBase ht he)) side).encard := by
  let iso := evenPrismBase_iso ht he
  let side' : Set (Vertex t) := iso '' side
  have hu' : iso u ∈ side' := ⟨u, hu, rfl⟩
  have hv' : iso v ∉ side' := by
    rintro ⟨z, hz, heq⟩
    exact hv (iso.injective heq ▸ hz)
  have hsub :
      cutEdges (physical t) side' ⊆
        Sym2.map iso '' cutEdges (baseGraph (evenPrismBase ht he)) side := by
    rintro e ⟨a, ha, b, hb, hab, rfl⟩
    obtain ⟨x, hx, rfl⟩ := ha
    obtain ⟨y, rfl⟩ := iso.surjective b
    have hy : y ∉ side := fun hy => hb ⟨y, hy, rfl⟩
    exact ⟨s(x,y), ⟨x, hx, y, hy, (iso.map_adj_iff).mp hab, rfl⟩, rfl⟩
  exact (physical_three_le_cut ht side' hu' hv').trans
    ((Set.encard_mono hsub).trans (Set.encard_image_le _ _))

theorem connected_delete_vertex (ht : 4 ≤ t) (he : Even t) (z : Fin t ⊕ Fin t) :
    ((baseGraph (evenPrismBase ht he)).induce {v | v ≠ z}).Connected := by
  let iso := evenPrismBase_iso ht he
  have hbij : Set.BijOn iso {v | v ≠ z} {v | v ≠ iso z} := by
    refine ⟨fun _ hx heq => hx (iso.injective heq), iso.injective.injOn, ?_⟩
    intro y hy
    obtain ⟨x, rfl⟩ := iso.surjective y
    exact ⟨x, fun heq => hy (congrArg iso heq), rfl⟩
  exact (iso.induce hbij).connected_iff.mpr (physical_connected_delete_vertex (iso z))

theorem base_adj_iff_unique_external {X Y : Type*} [DecidableEq X]
    (B : Base X Y) (S : Finset X) (ports : X → Fin 3 ≃ RootPort) (x : X) (y : Y) :
    (baseGraph B).Adj (.inl x) (.inr y) ↔
    ∃! u : Fiber S x,
      (PetersenReplacement.graph S B ports).Adj (.inr ⟨x,u⟩) (.inl y) := by
  rw [baseAdj_inl_inr_iff_existsUnique]
  constructor
  · rintro ⟨i, hi, huniq⟩
    refine ⟨PetersenReplacement.endpoint S ports x i, ?_, ?_⟩
    · exact (PetersenReplacement.adj_external S B ports).mpr ⟨i, rfl, hi.symm⟩
    · intro v hv
      obtain ⟨j, hvj, hyj⟩ := (PetersenReplacement.adj_external S B ports).mp hv
      simpa only [huniq j hyj.symm] using hvj
  · rintro ⟨u, hu, _⟩
    obtain ⟨i, _, hi⟩ := (PetersenReplacement.adj_external S B ports).mp hu
    exact ⟨i, hi.symm, fun j hj => B.distinct x (hj.trans hi)⟩

end D5.S3.Combinatorics.Graph.CubicGraphs.ThreeMatching.Prism
