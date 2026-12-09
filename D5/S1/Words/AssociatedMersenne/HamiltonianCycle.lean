/- GID: D5/S1/Words/AssociatedMersenne/HamiltonianCycle
   generality: G
   mirror-B: D5/B/S1/Words/AssociatedMersenne/HamiltonianCycle
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Maximal one-run words force a proper cycle in every candidate Hamiltonian cycle. -/

/-
admission_basis: open-problem-resolution (#42114; Proved).
proof_shape: no_hamiltonian_cycle = content.
Direct frozen dependencies include
  D5/S1/Words/AssociatedMersenne/CircularWords
  D5/S1/Words/AssociatedMersenne/SingleRunDegrees
-/

import D5.S1.Words.AssociatedMersenne.SingleRunDegrees
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

/-!
The associated Mersenne graphs have no spanning simple cycle at any word length.
This is the Hamiltonian-cycle clause of Wei and Yang, *Associated Mersenne graphs*,
arXiv:2407.08237v1, Question 6.1. At length zero the empty word is the sole
vertex and there are no edges.
-/

namespace D5.S1.Words.AssociatedMersenne.HamiltonianCycle

open CircularWords SingleRunDegrees

/-- A labelled circular word satisfying the run constraint. -/
abbrev Vertex (n : Nat) := {w : Fin n → Bool // Admissible w}

private theorem flip_iff_one_difference {n : Nat} (u v : Vertex n) :
    (∃ i, CircularWords.flip u.val i = v.val) ↔
      ∃ i, u.val i ≠ v.val i ∧ ∀ j, j ≠ i → u.val j = v.val j := by
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_, ?_⟩
    · rw [← hi, CircularWords.flip, Function.update_self]
      exact (Bool.not_ne_self (u.val i)).symm
    · intro j hj
      rw [← hi, CircularWords.flip, Function.update_of_ne hj]
  · rintro ⟨i, hi, hrest⟩
    refine ⟨i, funext fun j => ?_⟩
    by_cases h : j = i
    · subst j
      rw [CircularWords.flip, Function.update_self]
      cases hu : u.val i <;> cases hv : v.val i <;> simp_all
    · rw [CircularWords.flip, Function.update_of_ne h]
      exact hrest j h

/-- Vertices are labelled admissible words, with one edge per single-bit flip. -/
def graph (n : Nat) : SimpleGraph (Vertex n) where
  Adj u v := ∃ i, CircularWords.flip u.val i = v.val
  symm := ⟨by
    intro u v huv
    obtain ⟨i, hi, hrest⟩ := (flip_iff_one_difference u v).mp huv
    exact (flip_iff_one_difference v u).mpr ⟨i, hi.symm, fun j hj => (hrest j hj).symm⟩⟩
  loopless := ⟨by
    intro u huu
    obtain ⟨i, hi, _⟩ := (flip_iff_one_difference u u).mp huu
    exact hi rfl⟩

private noncomputable def legalFlips {n : Nat} (w : Fin n → Bool) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i => Admissible (CircularWords.flip w i)

private theorem mem_legalFlips {n : Nat} {w : Fin n → Bool} {i : Fin n} :
    i ∈ legalFlips w ↔ Admissible (CircularWords.flip w i) := by
  classical
  simp [legalFlips]

private theorem flip_mem_of_eq {n : Nat} {u v : Vertex n} {i : Fin n}
    (hi : CircularWords.flip u.val i = v.val) : i ∈ legalFlips u.val := by
  apply mem_legalFlips.mpr
  rw [hi]
  exact v.property

private theorem neighbors_eq_of_degree_le_one {n : Nat} {u v w : Vertex n}
    (hd : degree u.val ≤ 1) (hv : (graph n).Adj u v) (hw : (graph n).Adj u w) :
    v = w := by
  obtain ⟨i, hi⟩ := hv
  obtain ⟨j, hj⟩ := hw
  change (legalFlips u.val).card ≤ 1 at hd
  have hij := Finset.card_le_one.mp hd i (flip_mem_of_eq (v := v) hi)
    j (flip_mem_of_eq (v := w) hj)
  subst j
  exact Subtype.ext (hi.symm.trans hj)

private theorem neighbors_of_degree_two {n : Nat} {u a b v : Vertex n}
    (hd : degree u.val = 2) (ha : (graph n).Adj u a) (hb : (graph n).Adj u b)
    (hab : a ≠ b) (hv : (graph n).Adj u v) : v = a ∨ v = b := by
  classical
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb
  obtain ⟨q, hq⟩ := hv
  have hij : i ≠ j := by
    intro h
    subst j
    exact hab (Subtype.ext (hi.symm.trans hj))
  change (legalFlips u.val).card = 2 at hd
  have hp : ({i, j} : Finset (Fin n)) = legalFlips u.val := by
    apply Finset.eq_of_subset_of_card_le
    · intro p hp
      rcases (show p = i ∨ p = j by simpa using hp) with rfl | rfl
      · exact flip_mem_of_eq (v := a) hi
      · exact flip_mem_of_eq (v := b) hj
    · rw [Finset.card_pair hij, hd]
  have hmem : q ∈ ({i, j} : Finset (Fin n)) := by
    rw [hp]
    exact flip_mem_of_eq (v := v) hq
  rcases (show q = i ∨ q = j by simpa using hmem) with rfl | rfl
  · exact Or.inl (Subtype.ext (hq.symm.trans hi))
  · exact Or.inr (Subtype.ext (hq.symm.trans hj))

private theorem cycAdd_period {n : Nat} (i : Fin n) : cycAdd i n = i := by
  apply Fin.ext
  rw [cycAdd_val, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

private theorem succ_pred_index {n : Nat} (i : Fin n) :
    cycAdd (cycAdd i (n - 1)) 1 = i := by
  rw [cycAdd_assoc, show n - 1 + 1 = n by have := i.isLt; omega, cycAdd_period]

private theorem pred_succ_index {n : Nat} (i : Fin n) :
    cycAdd (cycAdd i 1) (n - 1) = i := by
  rw [cycAdd_assoc, show 1 + (n - 1) = n by have := i.isLt; omega, cycAdd_period]

private theorem succ_index_ne {n : Nat} (hn : 1 < n) (i : Fin n) : cycAdd i 1 ≠ i := by
  intro h
  have := (cycAdd_inj i hn (by omega : 0 < n)).mp (h.trans (cycAdd_zero i).symm)
  omega

section CyclicOrder

variable {V : Type*} {G : SimpleGraph V}

/-- A cyclic ordering of every vertex with an edge at each consecutive pair. -/
private structure CyclicOrder (G : SimpleGraph V) where
  size : Nat
  size_ge : 3 ≤ size
  label : Fin size ≃ V
  adj_succ : ∀ i, G.Adj (label i) (label (cycAdd i 1))

private theorem cycleGraph_adj_iff_succ {k : Nat} (hk : 3 ≤ k) (i j : Fin k) :
    (SimpleGraph.cycleGraph k).Adj i j ↔ j = cycAdd i 1 ∨ i = cycAdd j 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  have hs (p : Fin (m + 3)) : cycAdd p 1 = p + 1 := by
    apply Fin.ext
    rw [cycAdd_val, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m + 3)]
  simp only [SimpleGraph.cycleGraph_adj, hs, sub_eq_iff_eq_add', or_comm]

private def cycleCopy {k : Nat} (hk : 3 ≤ k) (f : Fin k → V)
    (hinj : Function.Injective f) (hstep : ∀ i, G.Adj (f i) (f (cycAdd i 1))) :
    SimpleGraph.Copy (SimpleGraph.cycleGraph k) G :=
  ⟨⟨f, by
    intro i j hij
    rcases (cycleGraph_adj_iff_succ hk i j).mp hij with rfl | rfl
    · exact hstep _
    · exact (hstep _).symm⟩, hinj⟩

private theorem cyclicOrder_of_walk [Finite V] [DecidableEq V]
    {v : V} {p : G.Walk v v} (hp : p.IsHamiltonianCycle) : Nonempty (CyclicOrder G) := by
  let : Fintype V := Fintype.ofFinite _
  have hk : 3 ≤ p.length := hp.isCycle.three_le_length
  obtain ⟨f⟩ := (SimpleGraph.cycleGraph_isContained_iff hk).mpr ⟨v, p, hp.isCycle, rfl⟩
  have hf : Function.Bijective (fun i => f i) := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    exact ⟨f.injective, by simpa only [Fintype.card_fin] using hp.length_eq⟩
  let e := Equiv.ofBijective (fun i => f i) hf
  refine ⟨⟨p.length, hk, e, ?_⟩⟩
  intro i
  change G.Adj (f i) (f (cycAdd i 1))
  exact f.toHom.map_rel ((cycleGraph_adj_iff_succ hk i (cycAdd i 1)).mpr (Or.inl rfl))

namespace CyclicOrder

/-- The vertex immediately after `x` in the spanning cyclic order. -/
private def next (c : CyclicOrder G) (x : V) : V := c.label (cycAdd (c.label.symm x) 1)

private def prev (c : CyclicOrder G) (x : V) : V :=
  c.label (cycAdd (c.label.symm x) (c.size - 1))

private theorem next_prev (c : CyclicOrder G) (x : V) : c.next (c.prev x) = x := by
  simp only [next, prev, Equiv.symm_apply_apply, succ_pred_index, Equiv.apply_symm_apply]

private theorem prev_next (c : CyclicOrder G) (x : V) : c.prev (c.next x) = x := by
  simp only [next, prev, Equiv.symm_apply_apply, pred_succ_index, Equiv.apply_symm_apply]

private theorem next_adj (c : CyclicOrder G) (x : V) : G.Adj x (c.next x) := by
  simpa only [next, Equiv.apply_symm_apply] using c.adj_succ (c.label.symm x)

private theorem prev_adj (c : CyclicOrder G) (x : V) : G.Adj x (c.prev x) := by
  simpa only [c.next_prev] using (c.next_adj (c.prev x)).symm

private theorem next_ne_prev (c : CyclicOrder G) (x : V) : c.next x ≠ c.prev x := by
  intro h
  have hk := c.size_ge
  have he := (cycAdd_inj (c.label.symm x) (by omega : 1 < c.size)
    (by omega : c.size - 1 < c.size)).mp (c.label.injective h)
  omega

/-- The spanning cyclic order selects the edge from a vertex to either cyclic neighbor. -/
private def UsesEdge (c : CyclicOrder G) (x y : V) : Prop := y = c.next x ∨ y = c.prev x

private theorem usesEdge_symm (c : CyclicOrder G) {x y : V} (h : c.UsesEdge x y) :
    c.UsesEdge y x := by
  rcases h with rfl | rfl
  · exact Or.inr (c.prev_next x).symm
  · exact Or.inl (c.next_prev x).symm

private theorem pair_matches {a b x y : V} (hne : x ≠ y)
    (hx : x = a ∨ x = b) (hy : y = a ∨ y = b) :
    (a = x ∨ a = y) ∧ (b = x ∨ b = y) := by
  rcases hx with hxa | hxb
  · rcases hy with hya | hyb
    · exact (hne (hxa.trans hya.symm)).elim
    · exact ⟨Or.inl hxa.symm, Or.inr hyb.symm⟩
  · rcases hy with hya | hyb
    · exact ⟨Or.inr hya.symm, Or.inl hxb.symm⟩
    · exact (hne (hxb.trans hyb.symm)).elim

private theorem forces_pair (c : CyclicOrder G) {x a b : V}
    (hall : ∀ y, G.Adj x y → y = a ∨ y = b) : c.UsesEdge x a ∧ c.UsesEdge x b :=
  pair_matches (c.next_ne_prev x) (hall _ (c.next_adj x)) (hall _ (c.prev_adj x))

private theorem next_mem_of_two (c : CyclicOrder G) {S : Set V} {x a b : V}
    (ha : a ∈ S) (hb : b ∈ S) (hne : a ≠ b)
    (hea : c.UsesEdge x a) (heb : c.UsesEdge x b) : c.next x ∈ S := by
  rcases (pair_matches (a := c.next x) (b := c.prev x) hne hea heb).1 with h | h
  · exact h.symm ▸ ha
  · exact h.symm ▸ hb

private theorem all_mem_of_next_closed (c : CyclicOrder G) {S : Set V} {x : V}
    (hx : x ∈ S) (hclosed : ∀ y ∈ S, c.next y ∈ S) : ∀ y, y ∈ S := by
  let i := c.label.symm x
  have hall (j : Nat) : c.label (cycAdd i j) ∈ S := by
    induction j with
    | zero => simpa only [i, cycAdd_zero, Equiv.apply_symm_apply] using hx
    | succ j ih =>
      have h := hclosed _ ih
      simpa only [next, Equiv.symm_apply_apply, cycAdd_assoc] using h
  intro y
  simpa only [cycAdd_offset, Equiv.apply_symm_apply] using hall (offset i (c.label.symm y))

end CyclicOrder
end CyclicOrder

section Runs

private def runWord {n : Nat} (r : Nat) (i : Fin n) (q : Fin n) : Bool :=
  decide (offset i q < r)

private theorem runWord_at {n : Nat} (r : Nat) (i : Fin n) {j : Nat} (hj : j < n) :
    runWord r i (cycAdd i j) = decide (j < r) := by
  have he : offset i (cycAdd i j) = j :=
    (cycAdd_inj i (offset_lt _ _) hj).mp (cycAdd_offset i (cycAdd i j))
  simp only [runWord, he]

private theorem runWord_start {n r : Nat} (i : Fin n) (hr : 0 < r) (hrn : r < n) :
    IsOneRunStart (runWord r i) i r := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← cycAdd_sub_one, runWord_at r i (by omega : n - 1 < n)]
    simp [show ¬ n - 1 < r by omega]
  · intro j hj
    rw [runWord_at r i (by omega : j < n)]
    simp [hj]
  · rw [runWord_at r i hrn]
    simp

private theorem runWord_only_start {n r : Nat} {i q : Fin n}
    (h : IsMarkedStart (runWord r i) q) : q = i := by
  let j := offset i q
  have hj : j < n := offset_lt i q
  have hq : cycAdd i j = q := cycAdd_offset i q
  have hp := marked_start_predecessor h
  have ht := marked_start_true h
  rw [← hq, runWord_at r i hj] at ht
  have hjr : j < r := of_decide_eq_true ht
  by_contra hne
  have hjpos : 0 < j := by
    by_contra hz
    have hj0 : j = 0 := by omega
    rw [hj0, cycAdd_zero] at hq
    exact hne hq.symm
  rw [← hq, cycAdd_predecessor_pos i j hjpos,
    runWord_at r i (by omega : j - 1 < n)] at hp
  simp [show j - 1 < r by omega] at hp

private theorem runWord_admissible {n r : Nat} (i : Fin n) (hr : 0 < r) (hbig : 2 * r < n) :
    Admissible (runWord r i) := by
  have hs := runWord_start i hr (by omega : r < n)
  refine ⟨Or.inr ⟨cycAdd i r, hs.2.2⟩, ?_⟩
  intro q t ht j hj
  by_cases ht0 : t = 0
  · subst t
    have hj0 : j = 0 := by omega
    subst j
    simpa only [cycAdd_zero] using ht.2.2
  · have hqi : q = i := runWord_only_start ⟨t, by omega, ht⟩
    subst q
    have he : t = r := one_run_length_unique ht hs
    subst t
    rw [cycAdd_assoc, runWord_at r i (by omega : r + j < n)]
    simp [show ¬ r + j < r by omega]

private theorem runWord_eq_params {n r t : Nat} {i j : Fin n}
    (hr : 0 < r) (hrt : r < n) (ht : 0 < t) (htt : t < n)
    (he : runWord r i = runWord t j) : i = j ∧ r = t := by
  have hs := runWord_start i hr hrt
  rw [he] at hs
  have hij := runWord_only_start ⟨r, hr, hs⟩
  subst j
  exact ⟨rfl, one_run_length_unique hs (runWord_start i ht htt)⟩

private theorem runWord_is_rotation {n : Nat} (r : Nat) (i : Fin n) :
    ∃ a, runWord r i = rotateWord (singleRun n r) a := by
  let z : Fin n := ⟨0, by have := i.isLt; omega⟩
  let a : Fin n := ⟨offset i z, offset_lt i z⟩
  have ha : cycAdd i a.val = z := cycAdd_offset i z
  refine ⟨a, ?_⟩
  funext q
  have he : cycAdd i (cycAdd a q.val).val = q := by
    rw [cycAdd_index_add, ha]
    apply Fin.ext
    simp [z, cycAdd_val, Nat.mod_eq_of_lt q.isLt]
  calc
    runWord r i q = runWord r i (cycAdd i (cycAdd a q.val).val) :=
      congrArg (runWord r i) he.symm
    _ = rotateWord (singleRun n r) a q := runWord_at r i (cycAdd a q.val).isLt

private theorem degree_runWord {n r : Nat} (i : Fin n) (hr : 0 < r) (hbig : 2 * r < n) :
    degree (runWord r i) =
      min r 2 + if 2 ≤ n - (2 * r + 1) then n - (2 * r + 1) else 0 := by
  obtain ⟨a, ha⟩ := runWord_is_rotation r i
  rw [ha, rotateWord_degree]
  let s := n - (2 * r + 1)
  have hn : n = 2 * r + 1 + s := by dsimp [s]; omega
  change degree (singleRun n r) = min r 2 + if 2 ≤ s then s else 0
  have h := singleRun_degree r s hr
  rw [← hn] at h
  exact h

private theorem delete_last {n r : Nat} (i : Fin n) (hr : 0 < r) (hrn : r < n) :
    CircularWords.flip (runWord r i) (cycAdd i (r - 1)) = runWord (r - 1) i := by
  funext q
  let j := offset i q
  have hj : j < n := offset_lt i q
  have hq : cycAdd i j = q := cycAdd_offset i q
  rw [← hq]
  have hlast : r - 1 < n := by omega
  by_cases he : j = r - 1
  · rw [he, CircularWords.flip, Function.update_self, runWord_at r i hlast,
      runWord_at (r - 1) i hlast]
    simp [show r - 1 < r by omega]
  · have hn : cycAdd i j ≠ cycAdd i (r - 1) :=
      fun h => he ((cycAdd_inj i hj hlast).mp h)
    rw [CircularWords.flip, Function.update_of_ne hn, runWord_at r i hj, runWord_at (r - 1) i hj]
    have hiff : j < r ↔ j < r - 1 := by omega
    simp only [hiff]

private theorem delete_first {n r : Nat} (i : Fin n) (hr : 0 < r) (hrn : r < n) :
    CircularWords.flip (runWord r i) i = runWord (r - 1) (cycAdd i 1) := by
  funext q
  let j := offset i q
  have hj : j < n := offset_lt i q
  have hq : cycAdd i j = q := cycAdd_offset i q
  rw [← hq]
  by_cases hz : j = 0
  · rw [hz, cycAdd_zero, CircularWords.flip, Function.update_self]
    have hfirst := runWord_at r i (by omega : 0 < n)
    rw [cycAdd_zero] at hfirst
    have hlast := runWord_at (r - 1) (cycAdd i 1) (by omega : n - 1 < n)
    rw [pred_succ_index i] at hlast
    rw [hfirst, hlast]
    simp [hr, show ¬ n - 1 < r - 1 by omega]
  · have hne : cycAdd i j ≠ i := by
      intro he
      exact hz ((cycAdd_inj i hj (by omega : 0 < n)).mp (he.trans (cycAdd_zero i).symm))
    rw [CircularWords.flip, Function.update_of_ne hne, runWord_at r i hj]
    have hpos : cycAdd (cycAdd i 1) (j - 1) = cycAdd i j := by
      rw [cycAdd_assoc, show 1 + (j - 1) = j by omega]
    rw [← hpos, runWord_at (r - 1) (cycAdd i 1) (by omega : j - 1 < n)]
    have hiff : j < r ↔ j - 1 < r - 1 := by omega
    simp only [hiff]

private def zeroVertex (n : Nat) : Vertex n := ⟨fun _ => false, zero_admissible n⟩

private def runVertex {n r : Nat} (hr : 0 < r) (hbig : 2 * r < n) (i : Fin n) : Vertex n :=
  ⟨runWord r i, runWord_admissible i hr hbig⟩

private theorem zero_ne_runVertex {n r : Nat} (hr : 0 < r) (hbig : 2 * r < n) (i : Fin n) :
    zeroVertex n ≠ runVertex hr hbig i := by
  intro h
  have he := congrFun (congrArg Subtype.val h) i
  have ht := runWord_at r i (by omega : 0 < n)
  rw [cycAdd_zero] at ht
  change false = runWord r i i at he
  simp [ht, hr] at he

private theorem small_degree {n : Nat} (hn : n ≤ 4) :
    ∃ u : Vertex n, degree u.val ≤ 1 := by
  by_cases h : n ≤ 2
  · refine ⟨zeroVertex n, ?_⟩
    change degree (fun _ : Fin n => false) ≤ 1
    simp [zero_degree, h]
  · let i : Fin n := ⟨0, by omega⟩
    refine ⟨runVertex (r := 1) (by omega) (by omega) i, ?_⟩
    change degree (runWord 1 i) ≤ 1
    rw [degree_runWord (r := 1) i (by omega) (by omega)]
    simp [show ¬ 2 ≤ n - (2 * 1 + 1) by omega]

private theorem small_no_spanning_cycle {n : Nat} (hn : n ≤ 4)
    (c : CyclicOrder (graph n)) : False := by
  obtain ⟨u, hu⟩ := small_degree hn
  exact c.next_ne_prev u (neighbors_eq_of_degree_le_one hu (c.next_adj u) (c.prev_adj u))

private def pairIndex {n : Nat} (j : Fin (2 * n)) : Fin n :=
  ⟨j.val / 2, by have := j.isLt; omega⟩

variable {n r : Nat} (hr : 2 ≤ r) (hbig : 2 * r < n)

private def longVertex (i : Fin n) : Vertex n := runVertex (r := r) (by omega) hbig i

private def shortVertex (i : Fin n) : Vertex n :=
  runVertex (r := r - 1) (by omega) (by omega) i

private theorem long_injective : Function.Injective (longVertex hr hbig) := by
  intro i j hij
  exact (runWord_eq_params (r := r) (t := r) (by omega) (by omega) (by omega) (by omega)
    (congrArg Subtype.val hij)).1

private theorem short_injective : Function.Injective (shortVertex hr hbig) := by
  intro i j hij
  exact (runWord_eq_params (r := r - 1) (t := r - 1) (by omega) (by omega) (by omega) (by omega)
    (congrArg Subtype.val hij)).1

private theorem long_ne_short (i j : Fin n) : longVertex hr hbig i ≠ shortVertex hr hbig j := by
  intro he
  have h :=
    (runWord_eq_params (r := r) (t := r - 1) (by omega) (by omega) (by omega) (by omega)
      (congrArg Subtype.val he)).2
  omega

private theorem adj_last (i : Fin n) :
    (graph n).Adj (longVertex hr hbig i) (shortVertex hr hbig i) :=
  ⟨cycAdd i (r - 1), delete_last (r := r) i (by omega) (by omega)⟩

private theorem adj_first (i : Fin n) :
    (graph n).Adj (longVertex hr hbig i) (shortVertex hr hbig (cycAdd i 1)) :=
  ⟨i, delete_first (r := r) i (by omega) (by omega)⟩

private def cycleVertices : Set (Vertex n) :=
  Set.range (longVertex hr hbig) ∪ Set.range (shortVertex hr hbig)

private theorem zero_outside : zeroVertex n ∉ cycleVertices hr hbig := by
  rintro (⟨i, hi⟩ | ⟨i, hi⟩)
  · exact zero_ne_runVertex (r := r) (by omega) hbig i hi.symm
  · exact zero_ne_runVertex (r := r - 1) (by omega) (by omega) i hi.symm

private theorem long_degree (hmax : n ≤ 2 * r + 2) (i : Fin n) :
    degree (longVertex hr hbig i).val = 2 := by
  change degree (runWord r i) = 2
  rw [degree_runWord (r := r) i (by omega) hbig, Nat.min_eq_right hr]
  simp [show ¬ 2 ≤ n - (2 * r + 1) by omega]

private theorem short_ne_succ (i : Fin n) :
    shortVertex hr hbig i ≠ shortVertex hr hbig (cycAdd i 1) :=
  fun h => succ_index_ne (by omega) i ((short_injective hr hbig h).symm)

private theorem long_ne_pred (i : Fin n) :
    longVertex hr hbig i ≠ longVertex hr hbig (cycAdd i (n - 1)) := by
  intro h
  have hi := long_injective hr hbig h
  have hp := succ_pred_index i
  rw [← hi] at hp
  exact succ_index_ne (by omega) i hp

private theorem endpoint_edges_forced (hmax : n ≤ 2 * r + 2) (c : CyclicOrder (graph n))
    (i : Fin n) : c.UsesEdge (longVertex hr hbig i) (shortVertex hr hbig i) ∧
      c.UsesEdge (longVertex hr hbig i) (shortVertex hr hbig (cycAdd i 1)) := by
  exact c.forces_pair fun _ hy =>
    neighbors_of_degree_two (long_degree hr hbig hmax i) (adj_last hr hbig i)
      (adj_first hr hbig i) (short_ne_succ hr hbig i) hy

private theorem cycleVertices_next_closed (hmax : n ≤ 2 * r + 2) (c : CyclicOrder (graph n)) :
    ∀ x ∈ cycleVertices hr hbig, c.next x ∈ cycleVertices hr hbig := by
  rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · have h := endpoint_edges_forced hr hbig hmax c i
    exact c.next_mem_of_two (S := cycleVertices hr hbig)
      (Or.inr ⟨i, rfl⟩) (Or.inr ⟨cycAdd i 1, rfl⟩)
      (short_ne_succ hr hbig i) h.1 h.2
  · let p := cycAdd i (n - 1)
    have hp : cycAdd p 1 = i := succ_pred_index i
    have he := (endpoint_edges_forced hr hbig hmax c p).2
    rw [hp] at he
    exact c.next_mem_of_two (S := cycleVertices hr hbig)
      (Or.inl ⟨i, rfl⟩) (Or.inl ⟨p, rfl⟩) (long_ne_pred hr hbig i)
      (c.usesEdge_symm (endpoint_edges_forced hr hbig hmax c i).1) (c.usesEdge_symm he)

/-- Starting at short run zero, the labels alternate between short and long runs. -/
private def cycleLabel (j : Fin (2 * n)) : Vertex n :=
  if j.val % 2 = 0 then shortVertex hr hbig (pairIndex j)
  else longVertex hr hbig (pairIndex j)

private theorem cycleLabel_injective : Function.Injective (cycleLabel hr hbig) := by
  intro i j h
  by_cases hi : i.val % 2 = 0 <;> by_cases hj : j.val % 2 = 0
  · have he : pairIndex i = pairIndex j :=
      short_injective hr hbig (by simpa only [cycleLabel, ite_eq_left hi, ite_eq_left hj] using h)
    have hv : i.val / 2 = j.val / 2 := congrArg Fin.val he
    exact Fin.ext (by omega)
  · have he : shortVertex hr hbig (pairIndex i) = longVertex hr hbig (pairIndex j) := by
      simpa only [cycleLabel, ite_eq_left hi, ite_eq_right hj] using h
    exact (long_ne_short hr hbig _ _ he.symm).elim
  · have he : longVertex hr hbig (pairIndex i) = shortVertex hr hbig (pairIndex j) := by
      simpa only [cycleLabel, ite_eq_right hi, ite_eq_left hj] using h
    exact (long_ne_short hr hbig _ _ he).elim
  · have he : pairIndex i = pairIndex j :=
      long_injective hr hbig (by simpa only [cycleLabel, ite_eq_right hi, ite_eq_right hj] using h)
    have hv : i.val / 2 = j.val / 2 := congrArg Fin.val he
    exact Fin.ext (by omega)

private theorem cycleLabel_range : Set.range (cycleLabel hr hbig) = cycleVertices hr hbig := by
  ext x
  constructor
  · rintro ⟨j, rfl⟩
    by_cases h : j.val % 2 = 0
    · rw [cycleLabel, ite_eq_left h]
      exact Or.inr ⟨pairIndex j, rfl⟩
    · rw [cycleLabel, ite_eq_right h]
      exact Or.inl ⟨pairIndex j, rfl⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · have hi := i.isLt
      let j : Fin (2 * n) := ⟨2 * i.val + 1, by omega⟩
      have hpar : ¬ j.val % 2 = 0 := by dsimp [j]; omega
      have hidx : pairIndex j = i := Fin.ext (by change (2 * i.val + 1) / 2 = i.val; omega)
      exact ⟨j, by simp only [cycleLabel, ite_eq_right hpar, hidx]⟩
    · have hi := i.isLt
      let j : Fin (2 * n) := ⟨2 * i.val, by omega⟩
      have hpar : j.val % 2 = 0 := by dsimp [j]; omega
      have hidx : pairIndex j = i := Fin.ext (by change (2 * i.val) / 2 = i.val; omega)
      exact ⟨j, by simp only [cycleLabel, ite_eq_left hpar, hidx]⟩

private theorem cycleLabel_step {R : Vertex n → Vertex n → Prop}
    (hsymm : ∀ {u v}, R u v → R v u)
    (hlast : ∀ i, R (longVertex hr hbig i) (shortVertex hr hbig i))
    (hfirst : ∀ i, R (longVertex hr hbig i) (shortVertex hr hbig (cycAdd i 1)))
    (j : Fin (2 * n)) : R (cycleLabel hr hbig j) (cycleLabel hr hbig (cycAdd j 1)) := by
  have hj := j.isLt
  have hv : (cycAdd j 1).val = if j.val + 1 < 2 * n then j.val + 1 else 0 := by
    rw [cycAdd_val]
    split
    · rename_i h
      exact Nat.mod_eq_of_lt h
    · have he : j.val + 1 = 2 * n := by omega
      rw [he, Nat.mod_self]
  by_cases he : j.val % 2 = 0
  · have hlt : j.val + 1 < 2 * n := by omega
    rw [ite_eq_left hlt] at hv
    have hodd : ¬ (cycAdd j 1).val % 2 = 0 := by omega
    have hpair : pairIndex (cycAdd j 1) = pairIndex j := by
      apply Fin.ext
      change (cycAdd j 1).val / 2 = j.val / 2
      omega
    simpa only [cycleLabel, ite_eq_left he, ite_eq_right hodd, hpair]
      using hsymm (hlast (pairIndex j))
  · have heven : (cycAdd j 1).val % 2 = 0 := by
      split at hv <;> omega
    have hpair : pairIndex (cycAdd j 1) = cycAdd (pairIndex j) 1 := by
      apply Fin.ext
      rw [cycAdd_val (pairIndex j) 1]
      change (cycAdd j 1).val / 2 = (j.val / 2 + 1) % n
      by_cases hlt : j.val + 1 < 2 * n
      · have hsmall : j.val / 2 + 1 < n := by omega
        rw [ite_eq_left hlt] at hv
        rw [hv, Nat.mod_eq_of_lt hsmall]
        omega
      · have hwrap : j.val / 2 + 1 = n := by omega
        rw [ite_eq_right hlt] at hv
        simp [hv, hwrap]
    simpa only [cycleLabel, ite_eq_right he, ite_eq_left heven, hpair] using hfirst (pairIndex j)

private theorem maximal_run_bounds {n : Nat} (hn : 5 ≤ n) :
    2 ≤ (n - 1) / 2 ∧ 2 * ((n - 1) / 2) < n ∧ n ≤ 2 * ((n - 1) / 2) + 2 := by
  omega

/-- The endpoint deletions give a proper cycle of length `2 * n`.
A spanning cyclic order must select each edge and preserve the cycle's vertex set. -/
private theorem proper_forced_cycle {n : Nat} (hn : 5 ≤ n) :
    ∃ f : SimpleGraph.Copy (SimpleGraph.cycleGraph (2 * n)) (graph n),
      (∃ v, v ∉ Set.range f) ∧
      ∀ c : CyclicOrder (graph n),
        (∀ j : Fin (2 * n), c.UsesEdge (f j) (f (cycAdd j 1))) ∧
        ∀ v ∈ Set.range f, c.next v ∈ Set.range f := by
  obtain ⟨hr, hbig, hmax⟩ := maximal_run_bounds hn
  let f := cycleCopy (G := graph n) (by omega : 3 ≤ 2 * n)
    (cycleLabel hr hbig) (cycleLabel_injective hr hbig)
    (cycleLabel_step hr hbig (R := (graph n).Adj)
      (fun h => h.symm) (adj_last hr hbig) (adj_first hr hbig))
  have hf : Set.range f = cycleVertices hr hbig := cycleLabel_range hr hbig
  refine ⟨f, ⟨zeroVertex n, ?_⟩, ?_⟩
  · rw [hf]
    exact zero_outside hr hbig
  · intro c
    constructor
    · intro j
      exact cycleLabel_step hr hbig (R := c.UsesEdge) (fun h => c.usesEdge_symm h)
        (fun i => (endpoint_edges_forced hr hbig hmax c i).1)
        (fun i => (endpoint_edges_forced hr hbig hmax c i).2) j
    · rw [hf]
      exact cycleVertices_next_closed hr hbig hmax c

private theorem zero_not_isCycle {v : Vertex 0} (p : (graph 0).Walk v v) :
    ¬ p.IsCycle := by
  cases p with
  | nil => exact SimpleGraph.Walk.not_isCycle_nil
  | cons h _ =>
    obtain ⟨i, _⟩ := h
    exact Fin.elim0 i

/-- The cycle clause of Wei and Yang's Question 6.1 for every word length. -/
theorem no_hamiltonian_cycle (n : Nat) (v : Vertex n)
    (p : (graph n).Walk v v) : p.IsCycle → ¬ p.tail.IsHamiltonian := by
  by_cases hz : n = 0
  · subst n
    intro hp
    exact (zero_not_isCycle p hp).elim
  intro hp ht
  have hh : p.IsHamiltonianCycle :=
    SimpleGraph.Walk.isHamiltonianCycle_isCycle_and_isHamiltonian_tail.mpr ⟨hp, ht⟩
  obtain ⟨c⟩ := cyclicOrder_of_walk (G := graph n) hh
  by_cases hsmall : n ≤ 4
  · exact small_no_spanning_cycle hsmall c
  · obtain ⟨f, ⟨outside, houtside⟩, hforced⟩ := proper_forced_cycle (by omega : 5 ≤ n)
    let i : Fin (2 * n) := ⟨0, by omega⟩
    have hi : f i ∈ Set.range f := ⟨i, rfl⟩
    exact houtside (c.all_mem_of_next_closed hi (hforced c).2 outside)

end Runs
end D5.S1.Words.AssociatedMersenne.HamiltonianCycle
