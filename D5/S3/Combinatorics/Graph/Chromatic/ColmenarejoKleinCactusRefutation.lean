/- GID: D5/S3/Combinatorics/Graph/Chromatic/ColmenarejoKleinCactusRefutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Chromatic/ColmenarejoKleinCactusRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Graph/Chromatic/ColmenarejoKleinCactusRefutation.claim; result=D5/S3/Combinatorics/Graph/Chromatic/ColmenarejoKleinCactusRefutation.result; claim=D5/S3/Combinatorics/Graph/Chromatic/ColmenarejoKleinCactusRefutation.claim
   digest: A cycle of every length at least four with two adjacent pendant leaves gives unequal q-linear coefficients. -/

import D5.S3.Combinatorics.Graph.Chromatic.ColmenarejoKleinCyclicCounts
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The source graph, positive colourings, acyclic orientations and their q-coefficients. -/

namespace ColmenarejoKlein

noncomputable section
attribute [local instance] Classical.propDecidable

private theorem add_one_castSucc {n : ℕ} (i : Fin (n + 3)) :
    (i.castSucc : Cycle n) + 1 = i.succ := by
  apply Fin.ext
  rw [Fin.val_add, Fin.val_one]
  change (i.val + 1) % (n + 4) = i.val + 1
  exact Nat.mod_eq_of_lt (by have := i.isLt; omega)


def Arc {n : ℕ} (o : Orientation n) : Vertex n → Vertex n → Prop
  | .inl i, .inl j => (j = i + 1 ∧ o (.inl i) = true) ∨
                       (i = j + 1 ∧ o (.inl j) = false)
  | .inl i, .inr j => i = attach j ∧ o (.inr j) = true
  | .inr j, .inl i => i = attach j ∧ o (.inr j) = false
  | .inr _, .inr _ => False

/-- The two choices on each indexed edge produce precisely these arcs. -/
private theorem arc_iff_edge {n : ℕ} (o : Orientation n) (v w : Vertex n) :
    Arc o v w ↔ ∃ e : Edge n,
      (o e = true ∧ tail e = v ∧ head e = w) ∨
      (o e = false ∧ head e = v ∧ tail e = w) := by
  constructor
  · cases v with
    | inl i =>
      cases w with
      | inl j =>
        rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
        · exact ⟨.inl i, Or.inl ⟨h,rfl,rfl⟩⟩
        · exact ⟨.inl j, Or.inr ⟨h,rfl,rfl⟩⟩
      | inr j =>
        rintro ⟨rfl,h⟩
        exact ⟨.inr j, Or.inl ⟨h,rfl,rfl⟩⟩
    | inr j =>
      cases w with
      | inl i =>
        rintro ⟨rfl,h⟩
        exact ⟨.inr j, Or.inr ⟨h,rfl,rfl⟩⟩
      | inr k => simp [Arc]
  · rintro ⟨e, (⟨h,rfl,rfl⟩ | ⟨h,rfl,rfl⟩)⟩ <;>
      cases e <;> simp [Arc, tail, head, h]

def Acyclic {n : ℕ} (o : Orientation n) : Prop :=
  ∀ v, ¬ Relation.TransGen (Arc o) v v

private def Loop {n : ℕ} (o : Orientation n) (v : Vertex n) : Prop :=
  Relation.TransGen (Arc o) v v

private theorem loop_neighbors {n : ℕ} (o : Orientation n) {v : Vertex n}
    (hv : Loop o v) :
    (∃ w, Arc o v w ∧ Loop o w) ∧ (∃ w, Arc o w v ∧ Loop o w) := by
  obtain ⟨w,hw,hpath⟩ := Relation.TransGen.head'_iff.mp hv
  obtain ⟨z,hpath',hz⟩ := Relation.TransGen.tail'_iff.mp hv
  exact ⟨⟨w,hw,Relation.TransGen.tail' hpath hw⟩,
         ⟨z,hz,Relation.TransGen.head' hz hpath'⟩⟩

private theorem no_leaf_loop {n : ℕ} (o : Orientation n) (j : Fin 2) :
    ¬ Loop o (.inr j) := by
  intro h
  obtain ⟨⟨w,hw,_⟩,⟨z,hz,_⟩⟩ := loop_neighbors o h
  cases w <;> cases z <;> simp only [Arc] at hw hz
  exact Bool.noConfusion (hw.2.symm.trans hz.2)

private theorem loop_cycle_step {n : ℕ} (o : Orientation n) (i : Cycle n)
    (h : Loop o (.inl i)) :
    Loop o (.inl (i+1)) ∧ o (.inl i) = o (.inl (i-1)) := by
  obtain ⟨⟨w,hw,hwloop⟩,⟨z,hz,hzloop⟩⟩ := loop_neighbors o h
  cases w with
  | inr j => exact False.elim (no_leaf_loop o j hwloop)
  | inl j =>
    cases z with
    | inr k => exact False.elim (no_leaf_loop o k hzloop)
    | inl k =>
      change (j = i + 1 ∧ o (.inl i) = true) ∨
        (i = j + 1 ∧ o (.inl j) = false) at hw
      change (i = k + 1 ∧ o (.inl k) = true) ∨
        (k = i + 1 ∧ o (.inl i) = false) at hz
      rcases hw with ⟨hj,hd⟩ | ⟨hj,hd⟩ <;>
        rcases hz with ⟨hk,he⟩ | ⟨hk,he⟩
      · have hk' : k = i - 1 := (eq_sub_iff_add_eq).2 hk.symm
        exact ⟨hj ▸ hwloop, hd.trans (hk' ▸ he).symm⟩
      · exact False.elim (Bool.noConfusion (hd.symm.trans he))
      · have hjk : j = k := add_right_cancel (hj.symm.trans hk)
        exact False.elim (Bool.noConfusion (hd.symm.trans (hjk.symm ▸ he)))
      · have hj' : j = i - 1 := (eq_sub_iff_add_eq).2 hj.symm
        exact ⟨hk ▸ hzloop, he.trans (hj' ▸ hd).symm⟩

private theorem all_loop_of_loop {n : ℕ} (o : Orientation n) (i : Cycle n)
    (h : Loop o (.inl i)) : ∀ j : Cycle n, Loop o (.inl j) := by
  have hstep (k : Cycle n) : Loop o (.inl (i + k)) := by
    induction k using Fin.induction with
    | zero => simpa using h
    | succ k ih =>
      rw [← add_one_castSucc, ← add_assoc]
      exact (loop_cycle_step o _ ih).1
  intro j
  simpa [add_comm i] using hstep (j-i)

private theorem cyclic_of_loop {n : ℕ} (o : Orientation n) (v : Vertex n)
    (h : Loop o v) : Cyclic o := by
  cases v with
  | inr j => exact False.elim (no_leaf_loop o j h)
  | inl i =>
    have hall := all_loop_of_loop o i h
    refine ⟨o (.inl 0), fun j => ?_⟩
    induction j using Fin.induction with
    | zero => rfl
    | succ k ih =>
      have he := (loop_cycle_step o k.succ (hall k.succ)).2
      rw [← add_one_castSucc, add_sub_cancel_right] at he
      simpa only [add_one_castSucc] using he.trans ih

private theorem loop_of_cyclic {n : ℕ} (o : Orientation n) (h : Cyclic o) :
    Loop o (.inl 0) := by
  obtain ⟨d,hd⟩ := h
  cases d
  · have hpath (i : Cycle n) : Relation.ReflTransGen (Arc o) (.inl i) (.inl 0) := by
      induction i using Fin.induction with
      | zero => exact .refl
      | succ i ih =>
        refine Relation.ReflTransGen.head ?_ ih
        exact Or.inr ⟨(add_one_castSucc i).symm, hd _⟩
    refine Relation.TransGen.head' ?_ (hpath (Fin.last (n + 3)))
    exact Or.inr ⟨by simp, hd _⟩
  · have hpath (i : Cycle n) : Relation.ReflTransGen (Arc o) (.inl 0) (.inl i) := by
      induction i using Fin.induction with
      | zero => exact .refl
      | succ i ih =>
        exact Relation.ReflTransGen.tail ih (Or.inl ⟨(add_one_castSucc i).symm, hd _⟩)
    refine Relation.TransGen.tail' (hpath (Fin.last (n+3))) ?_
    exact Or.inl ⟨by simp, hd _⟩

/-- A directed cycle exists exactly when all cycle edges point consistently
around the cycle. Pendant edges cannot occur in a directed closed walk. -/
private theorem acyclic_iff_not_cyclic {n : ℕ} (o : Orientation n) :
    Acyclic o ↔ ¬ Cyclic o :=
  ⟨fun h hc => h _ (loop_of_cyclic o hc),
    fun h v hv => h (cyclic_of_loop o v hv)⟩

/-- The cardinality of proper coloring and acyclic orientation pairs
with the prescribed monomial and precisely one ascent. -/
def acyclicCoeff (n : ℕ) (a b : Cycle n) : ℕ :=
  Fintype.card {p : All n a b // Acyclic p.val.2}

private theorem acyclic_coeff_eq (n : ℕ) (a b : Cycle n) :
    acyclicCoeff n a b = coeff n a b := by
  apply Fintype.card_congr
  exact Equiv.subtypeEquiv (Equiv.refl _) (fun p => acyclic_iff_not_cyclic p.val.2)

/-- Uniform coefficient difference for the two monomials exchanged by
the transposition of colors 1 and 2 (one-based notation). -/
private theorem uniform_acyclic_difference (n : ℕ) :
    acyclicCoeff n 1 (lastColor n) = acyclicCoeff n 0 (lastColor n) + 2 := by
  rw [acyclic_coeff_eq, acyclic_coeff_eq, uniform_kernel_difference]

private theorem successor_ne_self {n : ℕ} (i : Cycle n) : i + 1 ≠ i := by
  intro h
  have h' : (1 : Cycle n) = 0 := by
    calc
      1 = (i + 1) - i := by abel
      _ = 0 := by rw [h, sub_self]
  exact one_ne_zero h'

private theorem successor_ne_predecessor {n : ℕ} (i : Cycle n) : i + 1 + 1 ≠ i := by
  intro h
  have h' : (1 : Cycle n) + 1 = 0 := by
    calc
      1 + 1 = (i + 1 + 1) - i := by abel
      _ = 0 := by rw [h, sub_self]
  have hv := congrArg Fin.val h'
  simp [Fin.val_add, Nat.mod_eq_of_lt (show 2 < n+4 by omega)] at hv

private theorem endpoints_ne {n : ℕ} (e : Edge n) : tail e ≠ head e := by
  cases e with
  | inl i => exact fun h => successor_ne_self i (Sum.inl.inj h).symm
  | inr j => simp [tail,head]

private theorem same_endpoints {n : ℕ} (e f : Edge n) :
    tail e = tail f → head e = head f → e = f := by
  cases e <;> cases f <;> simp [tail,head]

private theorem not_reversed_endpoints {n : ℕ} (e f : Edge n) :
    ¬ (tail e = head f ∧ head e = tail f) := by
  cases e <;> cases f
  · intro h
    have h₁ := Sum.inl.inj h.1
    have h₂ := Sum.inl.inj h.2
    exact successor_ne_predecessor _ (by rw [h₂, ← h₁])
  all_goals simp [tail, head]

/-- The simple graph specified by the cycle edges and two pendant edges. -/
def graph (n : ℕ) : SimpleGraph (Vertex n) where
  Adj v w := ∃ e : Edge n, (tail e = v ∧ head e = w) ∨ (head e = v ∧ tail e = w)
  symm := by
    constructor
    intro v w
    rintro ⟨e, (⟨h₁,h₂⟩ | ⟨h₁,h₂⟩)⟩
    · exact ⟨e,Or.inr ⟨h₂,h₁⟩⟩
    · exact ⟨e,Or.inl ⟨h₂,h₁⟩⟩
  loopless := by
    constructor
    intro v
    rintro ⟨e,(⟨h₁,h₂⟩ | ⟨h₁,h₂⟩)⟩
    · exact endpoints_ne e (h₁.trans h₂.symm)
    · exact endpoints_ne e (h₂.trans h₁.symm)

/-- Each index denotes a different unoriented edge of the simple graph,
and every edge has an index. -/
def edgeEquiv (n : ℕ) : Edge n ≃ (graph n).edgeSet :=
  Equiv.ofBijective (fun e => ⟨s(tail e,head e),
    ⟨e,Or.inl ⟨rfl,rfl⟩⟩⟩) (by
    constructor
    · intro e f h
      have he : s(tail e,head e) = s(tail f,head f) := congrArg Subtype.val h
      rcases Sym2.eq_iff.mp he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · exact same_endpoints e f h₁ h₂
      · exact False.elim (not_reversed_endpoints e f ⟨h₁,h₂⟩)
    · rintro ⟨edge,hedge⟩
      induction edge using Sym2.ind with
      | h v w =>
        change (graph n).Adj v w at hedge
        obtain ⟨e,(⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)⟩ := hedge
        · exact ⟨e,rfl⟩
        · exact ⟨e,Subtype.ext Sym2.eq_swap⟩)

private theorem proper_iff_graph {n : ℕ} (c : Coloring n) :
    Proper c ↔ ∀ v w, (graph n).Adj v w → c v ≠ c w := by
  constructor
  · intro hc v w
    rintro ⟨e, (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)⟩
    · exact hc e
    · exact Ne.symm (hc e)
  · intro hc e
    exact hc _ _ ⟨e,Or.inl ⟨rfl,rfl⟩⟩

def IsOrientation {n : ℕ} (R : Vertex n → Vertex n → Prop) : Prop :=
  (∀ v w, (graph n).Adj v w ↔ R v w ∨ R w v) ∧
  (∀ v w, ¬(R v w ∧ R w v))

private theorem arc_forward {n : ℕ} (o : Orientation n) (e : Edge n) :
    Arc o (tail e) (head e) ↔ o e = true := by
  rw [arc_iff_edge]
  constructor
  · rintro ⟨f, (⟨h,h₁,h₂⟩ | ⟨h,h₁,h₂⟩)⟩
    · rwa [same_endpoints f e h₁ h₂] at h
    · exact False.elim (not_reversed_endpoints f e ⟨h₂,h₁⟩)
  · intro h
    exact ⟨e,Or.inl ⟨h,rfl,rfl⟩⟩

private theorem arc_backward {n : ℕ} (o : Orientation n) (e : Edge n) :
    Arc o (head e) (tail e) ↔ o e = false := by
  rw [arc_iff_edge]
  constructor
  · rintro ⟨f, (⟨h,h₁,h₂⟩ | ⟨h,h₁,h₂⟩)⟩
    · exact False.elim (not_reversed_endpoints f e ⟨h₁,h₂⟩)
    · rwa [same_endpoints f e h₂ h₁] at h
  · intro h
    exact ⟨e,Or.inr ⟨h,rfl,rfl⟩⟩

private theorem arc_isOrientation {n : ℕ} (o : Orientation n) : IsOrientation (Arc o) := by
  constructor
  · intro v w
    constructor
    · rintro ⟨e, (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)⟩ <;>
        rw [arc_forward, arc_backward] <;> cases o e <;> simp
    · intro h
      rcases h with h | h
      · rcases (arc_iff_edge o v w).mp h with ⟨e,(⟨_,h₁,h₂⟩ | ⟨_,h₁,h₂⟩)⟩
        · exact ⟨e,Or.inl ⟨h₁,h₂⟩⟩
        · exact ⟨e,Or.inr ⟨h₁,h₂⟩⟩
      · rcases (arc_iff_edge o w v).mp h with ⟨e,(⟨_,h₁,h₂⟩ | ⟨_,h₁,h₂⟩)⟩
        · exact ⟨e,Or.inr ⟨h₂,h₁⟩⟩
        · exact ⟨e,Or.inl ⟨h₂,h₁⟩⟩
  · intro v w
    rintro ⟨h,h'⟩
    rcases (arc_iff_edge o v w).mp h with ⟨e,(⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩)⟩ <;>
      rw [arc_forward] at * <;> rw [arc_backward] at * <;> simp_all

private theorem orientation_exists_unique {n : ℕ} (R : Vertex n → Vertex n → Prop)
    (hR : IsOrientation R) : ∃! o : Orientation n, Arc o = R := by
  let o : Orientation n := fun e => decide (R (tail e) (head e))
  have htrue (e : Edge n) : o e = true ↔ R (tail e) (head e) := by simp [o]
  have hfalse (e : Edge n) : o e = false ↔ R (head e) (tail e) := by
    have ha := (hR.1 (tail e) (head e)).mp ⟨e,Or.inl ⟨rfl,rfl⟩⟩
    have hb := hR.2 (tail e) (head e)
    simp only [o, decide_eq_false_iff_not]
    tauto
  refine ⟨o, ?_, ?_⟩
  · funext v w
    apply propext
    rw [arc_iff_edge]
    constructor
    · rintro ⟨e,(⟨h,rfl,rfl⟩ | ⟨h,rfl,rfl⟩)⟩
      · exact (htrue e).mp h
      · exact (hfalse e).mp h
    · intro h
      obtain ⟨e,(⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)⟩ := (hR.1 v w).mpr (Or.inl h)
      · exact ⟨e,Or.inl ⟨(htrue e).mpr h,rfl,rfl⟩⟩
      · exact ⟨e,Or.inr ⟨(hfalse e).mpr h,rfl,rfl⟩⟩
  · intro p hp
    funext e
    have h := arc_forward p e
    rw [hp, ← htrue e] at h
    exact Bool.eq_iff_iff.mpr h.symm

private theorem oneAscent_iff_card {n : ℕ} (c : Coloring n) (o : Orientation n) :
    OneAscent c o ↔ (Finset.univ.filter (Asc c o)).card = 1 := by
  rw [OneAscent, Finset.card_eq_one]
  constructor
  · rintro ⟨e,he,hu⟩
    refine ⟨e,?_⟩
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨hu f, fun h => h ▸ he⟩
  · rintro ⟨e,he⟩
    have h (f : Edge n) : Asc c o f ↔ f = e := by
      have hf := Finset.ext_iff.mp he f
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] using hf
    exact ⟨e,(h e).mpr rfl,fun f hf => (h f).mp hf⟩

private theorem cycle_neighbors {n : ℕ} {v : Vertex n}
    (p : (graph n).Walk v v) (hp : p.IsCycle) {u : Vertex n}
    (hu : u ∈ p.support) :
    ∃ x y, x ≠ y ∧ s(u,x) ∈ p.edges ∧ s(u,y) ∈ p.edges := by
  let q := p.rotate u hu
  have hq : q.IsCycle := hp.rotate hu
  have hne : q.snd ≠ q.penultimate := by
    intro h
    have he : q.edges.head (SimpleGraph.Walk.edges_eq_nil.not.mpr hq.not_nil) =
        q.edges.getLast (SimpleGraph.Walk.edges_eq_nil.not.mpr hq.not_nil) := by
      rw [SimpleGraph.Walk.head_edges_eq_mk_start_snd,
        SimpleGraph.Walk.getLast_edges_eq_mk_penultimate_end,h,Sym2.eq_swap]
    obtain ⟨e,he⟩ := (hq.isTrail.edges_nodup.head_eq_getLast_iff _).mp he
    have hlen := hq.three_le_length
    have hlen' := q.length_edges
    rw [he] at hlen'
    simp at hlen'
    omega
  refine ⟨q.snd,q.penultimate,hne,?_,?_⟩
  · exact (p.rotate_edges u hu).perm.mem_iff.mp (q.mk_start_snd_mem_edges hq.not_nil)
  · exact (p.rotate_edges u hu).perm.mem_iff.mp
      (Sym2.eq_swap ▸ q.mk_penultimate_end_mem_edges hq.not_nil)

private theorem adj_leaf {n : ℕ} {j : Fin 2} {w : Vertex n}
    (h : (graph n).Adj (.inr j) w) : w = .inl (attach j) := by
  rcases h with ⟨e,(⟨h₁,h₂⟩ | ⟨h₁,h₂⟩)⟩ <;> cases e <;> simp_all [tail,head]

private theorem adj_cycle {n : ℕ} {i k : Cycle n}
    (h : (graph n).Adj (.inl i) (.inl k)) : k = i + 1 ∨ k = i - 1 := by
  rcases h with ⟨e, (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)⟩ <;> cases e
  · exact Or.inl ((Sum.inl.inj h₂).symm.trans (congrArg (· + 1) (Sum.inl.inj h₁)))
  · cases h₂
  · exact Or.inr ((eq_sub_iff_add_eq).mpr
      ((congrArg (· + 1) (Sum.inl.inj h₂).symm).trans (Sum.inl.inj h₁)))
  · cases h₁

private theorem leaf_not_mem_support {n : ℕ} {v : Vertex n}
    (p : (graph n).Walk v v) (hp : p.IsCycle) (j : Fin 2) :
    Sum.inr j ∉ p.support := by
  intro h
  obtain ⟨x,y,hne,hx,hy⟩ := cycle_neighbors p hp h
  exact hne ((adj_leaf (p.adj_of_mem_edges hx)).trans
    (adj_leaf (p.adj_of_mem_edges hy)).symm)

private theorem cycle_edge_of_mem_support {n : ℕ} {v : Vertex n}
    (p : (graph n).Walk v v) (hp : p.IsCycle) (i : Cycle n)
    (hi : Sum.inl i ∈ p.support) :
    s(Sum.inl i, Sum.inl (i+1)) ∈ p.edges := by
  obtain ⟨x,y,hne,hx,hy⟩ := cycle_neighbors p hp hi
  cases x with
  | inr j =>
    exact False.elim (leaf_not_mem_support p hp j (p.snd_mem_support_of_mem_edges hx))
  | inl j =>
    cases y with
    | inr k =>
      exact False.elim (leaf_not_mem_support p hp k (p.snd_mem_support_of_mem_edges hy))
    | inl k =>
      rcases adj_cycle (p.adj_of_mem_edges hx) with hj | hj
      · simpa only [hj] using hx
      · rcases adj_cycle (p.adj_of_mem_edges hy) with hk | hk
        · simpa only [hk] using hy
        · exact False.elim (hne (congrArg Sum.inl (hj.trans hk.symm)))

private theorem all_cycle_edges_mem {n : ℕ} {v : Vertex n}
    (p : (graph n).Walk v v) (hp : p.IsCycle) (i : Cycle n) :
    s(Sum.inl i, Sum.inl (i+1)) ∈ p.edges := by
  have hv : v ∈ p.support := p.start_mem_support
  obtain ⟨j,hj⟩ : ∃ j : Cycle n, v = .inl j := by
    cases v with
    | inl j => exact ⟨j,rfl⟩
    | inr k => exact False.elim (leaf_not_mem_support p hp k hv)
  have hmem (k : Cycle n) : Sum.inl (j+k) ∈ p.support := by
    induction k using Fin.induction with
    | zero => simpa [hj] using hv
    | succ k ih =>
      rw [← add_one_castSucc, ← add_assoc]
      exact p.snd_mem_support_of_mem_edges (cycle_edge_of_mem_support p hp _ ih)
  exact cycle_edge_of_mem_support p hp i (by simpa [add_comm j] using hmem (i-j))

/-- Every simple cycle has exactly the cycle edges. This proves the cactus
condition in the conjecture using Mathlib's actual `Walk.IsCycle`. -/
private theorem cycle_edge_set {n : ℕ} {v : Vertex n}
    (p : (graph n).Walk v v) (hp : p.IsCycle) (e : Sym2 (Vertex n)) :
    e ∈ p.edges ↔ ∃ i : Cycle n, e = s(Sum.inl i,Sum.inl (i+1)) := by
  constructor
  · intro he
    induction e using Sym2.ind with
    | h x y =>
      obtain ⟨f,(⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)⟩ := (p.adj_of_mem_edges he)
      · cases f with
        | inl i => exact ⟨i,rfl⟩
        | inr j =>
          exact False.elim (leaf_not_mem_support p hp j (p.snd_mem_support_of_mem_edges he))
      · cases f with
        | inl i => exact ⟨i,Sym2.eq_swap⟩
        | inr j =>
          exact False.elim (leaf_not_mem_support p hp j (p.fst_mem_support_of_mem_edges he))
  · rintro ⟨i,rfl⟩
    exact all_cycle_edges_mem p hp i

private theorem cycles_same_edges {n : ℕ} {u v : Vertex n} (p : (graph n).Walk u u)
    (q : (graph n).Walk v v) (hp : p.IsCycle) (hq : q.IsCycle) :
    ∀ e, e ∈ p.edges ↔ e ∈ q.edges := by
  intro e
  rw [cycle_edge_set p hp, cycle_edge_set q hq]

/-- The paper uses positive integer colors. For the two monomials in question,
their support is precisely the colors 1 through n+4. -/
def positiveMultiplicity {n : ℕ} (c : Vertex n → ℕ) (k : ℕ) : ℕ :=
  Fintype.card {v // c v = k}

def PositiveProfile {n : ℕ} (a b : Cycle n) (c : Vertex n → ℕ) : Prop :=
  ∀ k, positiveMultiplicity c k =
    if 1 ≤ k ∧ k ≤ n+4 then
      1 + (if k = a.val+1 then 1 else 0) + (if k = b.val+1 then 1 else 0)
    else 0

def positiveColor {n : ℕ} (c : Coloring n) (v : Vertex n) : ℕ := (c v).val + 1

private theorem positiveMultiplicity_eq {n : ℕ} (c : Coloring n) (k : Cycle n) :
    positiveMultiplicity (positiveColor c) (k.val + 1) = Multiplicity c k := by
  apply Fintype.card_congr
  refine Equiv.subtypeEquiv (Equiv.refl _) (fun v => ?_)
  change (c v).val + 1 = k.val + 1 ↔ c v = k
  exact ⟨fun h => Fin.ext (by omega), fun h => by rw [h]⟩

private theorem positiveProfile_iff {n : ℕ} (a b : Cycle n) (c : Coloring n) :
    PositiveProfile a b (positiveColor c) ↔ Profile a b c := by
  constructor
  · intro h k
    have hk := h (k.val+1)
    rw [positiveMultiplicity_eq] at hk
    have hr : 1 ≤ k.val+1 ∧ k.val+1 ≤ n+4 := by have := k.isLt; omega
    rw [ite_eq_left hr] at hk
    have ha : k.val+1 = a.val+1 ↔ k = a := by
      exact ⟨fun h => Fin.ext (by omega),fun h => by rw [h]⟩
    have hb : k.val+1 = b.val+1 ↔ k = b := by
      exact ⟨fun h => Fin.ext (by omega),fun h => by rw [h]⟩
    simpa only [ha,hb] using hk
  · intro h k
    by_cases hr : 1 ≤ k ∧ k ≤ n+4
    · let j : Cycle n := ⟨k-1, by omega⟩
      have hj : j.val+1 = k := by change k-1+1 = k; omega
      rw [← hj, positiveMultiplicity_eq]
      rw [hj, ite_eq_left hr]
      have he := h j
      have ha : k = a.val+1 ↔ j = a := by
        rw [← hj]
        exact ⟨fun h => Fin.ext (by omega),fun h => by rw [h]⟩
      have hb : k = b.val+1 ↔ j = b := by
        rw [← hj]
        exact ⟨fun h => Fin.ext (by omega),fun h => by rw [h]⟩
      simpa only [ha,hb] using he
    · rw [ite_eq_right hr]
      unfold positiveMultiplicity
      let : IsEmpty {v : Vertex n // positiveColor c v = k} :=
        ⟨fun v => hr (by
          have hv := v.property
          have hh := (c v.val).isLt
          unfold positiveColor at hv
          omega)⟩
      exact Fintype.card_eq_zero

private theorem positive_in_range {n : ℕ} {a b : Cycle n}
    (c : Vertex n → ℕ) (hc : PositiveProfile a b c) (v : Vertex n) :
    1 ≤ c v ∧ c v ≤ n+4 := by
  by_contra hn
  have h := hc (c v)
  rw [ite_eq_right hn] at h
  have hz : 0 < positiveMultiplicity c (c v) := by
    unfold positiveMultiplicity
    exact Fintype.card_pos_iff.mpr ⟨⟨v,rfl⟩⟩
  omega

private theorem positiveColor_exists_unique {n : ℕ} {a b : Cycle n}
    (c : Vertex n → ℕ) (hc : PositiveProfile a b c) :
    ∃! f : Coloring n, positiveColor f = c := by
  let f : Coloring n := fun v => ⟨c v - 1, by
    have := positive_in_range c hc v
    omega⟩
  refine ⟨f, ?_, ?_⟩
  · funext v
    have := positive_in_range c hc v
    change c v - 1 + 1 = c v
    omega
  · intro g hg
    funext v
    apply Fin.ext
    have hv := congrFun hg v
    change (g v).val + 1 = c v at hv
    change (g v).val = c v - 1
    omega

private theorem positiveColor_injective {n : ℕ} :
    Function.Injective (positiveColor : Coloring n → Vertex n → ℕ) := by
  intro c d h
  funext v
  apply Fin.ext
  have hv := congrFun h v
  change (c v).val+1 = (d v).val+1 at hv
  omega

private theorem proper_positive_iff {n : ℕ} (c : Coloring n) :
    Proper c ↔ ∀ v w, (graph n).Adj v w → positiveColor c v ≠ positiveColor c w := by
  rw [proper_iff_graph]
  constructor
  · intro h v w hadj he
    apply h v w hadj
    apply Fin.ext
    change (c v).val+1 = (c w).val+1 at he
    omega
  · intro h v w hadj he
    exact h v w hadj (congrArg (fun k : Cycle n => k.val + 1) he)

def RelationAsc {n : ℕ} (c : Vertex n → ℕ) (R : Vertex n → Vertex n → Prop)
    (e : Edge n) : Prop :=
  (R (tail e) (head e) ∧ c (tail e) < c (head e)) ∨
  (R (head e) (tail e) ∧ c (head e) < c (tail e))

private theorem relationAsc_iff {n : ℕ} (c : Coloring n) (o : Orientation n) (e : Edge n) :
    RelationAsc (positiveColor c) (Arc o) e ↔ Asc c o e := by
  unfold RelationAsc Asc
  rw [arc_forward, arc_backward]
  simp only [positiveColor, Nat.add_lt_add_iff_right]
  cases h : o e <;> simp

private theorem relationAscent_card {n : ℕ} (c : Coloring n) (o : Orientation n) :
    (Finset.univ.filter (RelationAsc (positiveColor c) (Arc o))).card = 1 ↔ OneAscent c o := by
  rw [oneAscent_iff_card]
  have he : Finset.univ.filter (RelationAsc (positiveColor c) (Arc o)) =
      Finset.univ.filter (Asc c o) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, relationAsc_iff]
  rw [he]

/-- Proper positive-integer colorings paired with actual acyclic orientations
of the simple graph, having the specified monomial and q-degree one. -/
abbrev PaperPairs (n : ℕ) (a b : Cycle n) :=
  {p : (Vertex n → ℕ) × (Vertex n → Vertex n → Prop) //
    (∀ v w, (graph n).Adj v w → p.1 v ≠ p.1 w) ∧ PositiveProfile a b p.1 ∧
    IsOrientation p.2 ∧ (∀ v, ¬ Relation.TransGen p.2 v v) ∧
    (Finset.univ.filter (RelationAsc p.1 p.2)).card = 1}

def paperCoeff (n : ℕ) (a b : Cycle n) : ℕ := Nat.card (PaperPairs n a b)

private def paperMap {n : ℕ} {a b : Cycle n}
    (p : {p : All n a b // Acyclic p.val.2}) : PaperPairs n a b :=
  ⟨(positiveColor p.val.val.1, Arc p.val.val.2),
    (proper_positive_iff _).mp p.val.property.1.1,
    (positiveProfile_iff a b _).mpr p.val.property.1.2,
    arc_isOrientation _, p.property,
    (relationAscent_card _ _).mpr p.val.property.2⟩

private theorem paperMap_bijective {n : ℕ} {a b : Cycle n} :
    Function.Bijective (paperMap : {p : All n a b // Acyclic p.val.2} → PaperPairs n a b) := by
  constructor
  · intro p q h
    have hc := congrArg (fun x : PaperPairs n a b => x.val.1) h
    have hr := congrArg (fun x : PaperPairs n a b => x.val.2) h
    have he : p.val.val.1 = q.val.val.1 := positiveColor_injective hc
    obtain ⟨r,hr',hu⟩ := orientation_exists_unique (Arc p.val.val.2) (arc_isOrientation _)
    have hp : p.val.val.2 = r := hu _ rfl
    have hq : q.val.val.2 = r := hu _ hr.symm
    exact Subtype.ext (Subtype.ext (Prod.ext he (hp.trans hq.symm)))
  · intro p
    obtain ⟨c,hc,_⟩ := positiveColor_exists_unique p.val.1 p.property.2.1
    obtain ⟨o,ho,_⟩ := orientation_exists_unique p.val.2 p.property.2.2.1
    have hproper : Proper c := (proper_positive_iff c).mpr (by rw [hc]; exact p.property.1)
    have hprofile : Profile a b c := (positiveProfile_iff a b c).mp (by rw [hc]; exact p.property.2.1)
    have hacyc : Acyclic o := by unfold Acyclic; rw [ho]; exact p.property.2.2.2.1
    have hasc : OneAscent c o := (relationAscent_card c o).mp (by
      rw [hc,ho]
      exact p.property.2.2.2.2)
    exact ⟨⟨⟨(c,o), ⟨hproper,hprofile⟩,hasc⟩,hacyc⟩,Subtype.ext (Prod.ext hc ho)⟩

private theorem paperCoeff_eq (n : ℕ) (a b : Cycle n) :
    paperCoeff n a b = acyclicCoeff n a b := by
  unfold paperCoeff acyclicCoeff
  rw [← Nat.card_eq_fintype_card]
  exact (Nat.card_congr (Equiv.ofBijective _ paperMap_bijective)).symm

/-- Exact degree-one coefficient comparison using the paper's positive
integer colors and all acyclic orientations. -/
private theorem uniform_paper_difference (n : ℕ) :
    paperCoeff n 1 (lastColor n) = paperCoeff n 0 (lastColor n) + 2 := by
  rw [paperCoeff_eq,paperCoeff_eq,uniform_acyclic_difference]

/-- All terms of the given x-monomial in the total orientation sum,
with arbitrary q-degree. -/
abbrev PaperMonomialPairs (n : ℕ) (a b : Cycle n) :=
  {p : (Vertex n → ℕ) × (Vertex n → Vertex n → Prop) //
    (∀ v w, (graph n).Adj v w → p.1 v ≠ p.1 w) ∧ PositiveProfile a b p.1 ∧
    IsOrientation p.2 ∧ (∀ v, ¬ Relation.TransGen p.2 v v)}

private abbrev MonomialPairs (n : ℕ) (a b : Cycle n) :=
  {p : Valid n a b × Orientation n // Acyclic p.2}

private def monomialMap {n : ℕ} {a b : Cycle n} (p : MonomialPairs n a b) :
    PaperMonomialPairs n a b :=
  ⟨(positiveColor p.val.1.val, Arc p.val.2),
    (proper_positive_iff _).mp p.val.1.property.1,
    (positiveProfile_iff a b _).mpr p.val.1.property.2, arc_isOrientation _, p.property⟩

private theorem monomialMap_bijective {n : ℕ} {a b : Cycle n} :
    Function.Bijective (monomialMap : MonomialPairs n a b → PaperMonomialPairs n a b) := by
  constructor
  · intro p q h
    have hc := congrArg (fun x : PaperMonomialPairs n a b => x.val.1) h
    have hr := congrArg (fun x : PaperMonomialPairs n a b => x.val.2) h
    have he : p.val.1.val = q.val.1.val := positiveColor_injective hc
    obtain ⟨r,_,hu⟩ := orientation_exists_unique (Arc p.val.2) (arc_isOrientation _)
    exact Subtype.ext (Prod.ext (Subtype.ext he) ((hu _ rfl).trans (hu _ hr.symm).symm))
  · intro p
    obtain ⟨c,hc,_⟩ := positiveColor_exists_unique p.val.1 p.property.2.1
    obtain ⟨o,ho,_⟩ := orientation_exists_unique p.val.2 p.property.2.2.1
    have hproper : Proper c := (proper_positive_iff c).mpr (by rw [hc]; exact p.property.1)
    have hprofile : Profile a b c := (positiveProfile_iff a b c).mp (by rw [hc]; exact p.property.2.1)
    have hacyc : Acyclic o := by unfold Acyclic; rw [ho]; exact p.property.2.2.2
    exact ⟨⟨(⟨c,hproper,hprofile⟩,o),hacyc⟩,Subtype.ext (Prod.ext hc ho)⟩

private noncomputable instance {n : ℕ} {a b : Cycle n} :
    Fintype (PaperMonomialPairs n a b) :=
  Fintype.ofEquiv (MonomialPairs n a b) (Equiv.ofBijective _ monomialMap_bijective)

def paperAscents {n : ℕ} {a b : Cycle n} (p : PaperMonomialPairs n a b) : ℕ :=
  (Finset.univ.filter (RelationAsc p.val.1 p.val.2)).card

/-- The coefficient of the chosen x-monomial, as an actual polynomial in q.
Each pair contributes q to the power of its number of ascents. -/
def paperQ (n : ℕ) (a b : Cycle n) : Polynomial ℕ :=
  ∑ p : PaperMonomialPairs n a b, Polynomial.X ^ paperAscents p

private def degreeOneEquiv (n : ℕ) (a b : Cycle n) :
    {p : PaperMonomialPairs n a b // paperAscents p = 1} ≃ PaperPairs n a b where
  toFun p := ⟨p.val.val,p.val.property.1,p.val.property.2.1,
    p.val.property.2.2.1,p.val.property.2.2.2,p.property⟩
  invFun p := ⟨⟨p.val,p.property.1,p.property.2.1,p.property.2.2.1,
    p.property.2.2.2.1⟩,p.property.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem paperQ_coeff_one (n : ℕ) (a b : Cycle n) :
    (paperQ n a b).coeff 1 = paperCoeff n a b := by
  unfold paperQ paperCoeff
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_X_pow, eq_comm (a := (1 : ℕ))]
  rw [Finset.sum_boole]
  rw [← Fintype.card_subtype]
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_congr (degreeOneEquiv n a b)

/-- The actual q-linear coefficients differ by two for every cycle
length n+4, establishing the registered uniform counterexample. -/
private theorem uniform_q_linear_difference (n : ℕ) :
    (paperQ n 1 (lastColor n)).coeff 1 =
      (paperQ n 0 (lastColor n)).coeff 1 + 2 := by
  rw [paperQ_coeff_one,paperQ_coeff_one,uniform_paper_difference]

/-- Every integer length m ≥ 4 occurs in the family. -/
private theorem uniform_q_linear_difference_of_ge_four (m : ℕ) (hm : 4 ≤ m) :
    ∃ n : ℕ, n + 4 = m ∧
      (paperQ n 1 (lastColor n)).coeff 1 =
        (paperQ n 0 (lastColor n)).coeff 1 + 2 :=
  ⟨m-4,Nat.sub_add_cancel hm,uniform_q_linear_difference (m-4)⟩

/-- The degree-one consequence of Conjecture 3.14 for this cactus family:
the two exchanged monomials would have equal q-linear coefficients. -/
def claim : Prop :=
  ∀ m : ℕ, 4 ≤ m →
    (paperQ (m - 4) 1 (lastColor (m - 4))).coeff 1 =
      (paperQ (m - 4) 0 (lastColor (m - 4))).coeff 1

/-- The registered exact refutation of the degree-one consequence. -/
theorem result : ¬ claim := by
  intro h
  have heq := h 4 (by omega)
  change (paperQ 0 1 (lastColor 0)).coeff 1 = (paperQ 0 0 (lastColor 0)).coeff 1 at heq
  have hdiff := uniform_q_linear_difference 0
  omega


end
end ColmenarejoKlein
