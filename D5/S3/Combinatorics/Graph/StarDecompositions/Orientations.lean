/- GID: D5/S3/Combinatorics/Graph/StarDecompositions/Orientations
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/StarDecompositions/Orientations
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Tail assignments, stars, cyclic allocation and vertex deletion. -/

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Tail assignments, stars, cyclic allocation and vertex deletion. -/

section

open Finset

namespace D5.S3.Combinatorics.Graph.StarDecompositions

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Choosing the tail of each edge specifies exactly one direction for that edge. -/
structure Orientation (G : SimpleGraph V) where
  tail : G.edgeSet → V
  tail_mem : ∀ e : G.edgeSet, tail e ∈ (e : Sym2 V)

variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The number of edges with tail at a given vertex. -/
def Orientation.outdegree (o : Orientation G) (v : V) : ℕ :=
  (univ.filter fun e => o.tail e = v).card

private theorem card_internalEdges (X : Finset V) :
    (univ.filter fun e : G.edgeSet => (e : Sym2 V).toFinset ⊆ X).card =
      (G.induce (X : Set V)).edgeFinset.card := by
  rw [← G.card_filter_edgeFinset_toFinset_subset X]
  let forget : G.edgeSet ↪ Sym2 V := ⟨Subtype.val, Subtype.val_injective⟩
  rw [← card_map forget]
  congr 1
  ext e
  simp [forget, SimpleGraph.mem_edgeFinset, and_comm]

/-- An orientation respecting vertex capacities exists exactly when each induced
subgraph has at most as many edges as the sum of its vertex capacities.
The sufficient direction matches each edge to a distinct slot at one of its endpoints. -/
theorem exists_orientation_capacity_iff (capacity : V → ℕ) :
    (∃ o : Orientation G, ∀ v, o.outdegree v ≤ capacity v) ↔
      ∀ X : Finset V, (G.induce (X : Set V)).edgeFinset.card ≤ ∑ v ∈ X, capacity v := by
  classical
  constructor
  · rintro ⟨o, ho⟩ X
    rw [← card_internalEdges (G := G)]
    calc
      (univ.filter fun e : G.edgeSet => (e : Sym2 V).toFinset ⊆ X).card
          ≤ (univ.filter fun e => o.tail e ∈ X).card := by
            apply card_le_card
            intro e he
            exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2
              (Sym2.mem_toFinset.mpr (o.tail_mem e))⟩
      _ = ∑ v ∈ X, o.outdegree v := (sum_card_fiberwise_eq_card_filter _ _ _).symm
      _ ≤ ∑ v ∈ X, capacity v := sum_le_sum fun v _ => ho v
  · intro h
    let slots (X : Finset V) : Finset (Σ v, Fin (capacity v)) :=
      X.sigma fun _ => univ
    have card_slots (X : Finset V) : (slots X).card = ∑ v ∈ X, capacity v := by
      simp [slots, card_sigma]
    let choices (e : G.edgeSet) := slots (e : Sym2 V).toFinset
    have hall (E : Finset G.edgeSet) : E.card ≤ (E.biUnion choices).card := by
      let X := E.biUnion fun e => (e : Sym2 V).toFinset
      have union_choices : E.biUnion choices = slots X := by
        ext z
        simp [choices, slots, X]
      have inside : E ⊆ univ.filter fun e : G.edgeSet => (e : Sym2 V).toFinset ⊆ X :=
        fun e he => mem_filter.mpr ⟨mem_univ _, fun v hv => mem_biUnion.mpr ⟨e, he, hv⟩⟩
      rw [union_choices, card_slots]
      exact (card_le_card inside).trans ((card_internalEdges (G := G) X).trans_le (h X))
    obtain ⟨matching, h_injective, h_incident⟩ :=
      (all_card_le_biUnion_card_iff_existsInjective' choices).mp hall
    let o : Orientation G :=
      ⟨fun e => (matching e).1, fun e => by
        simpa [choices, slots] using h_incident e⟩
    refine ⟨o, fun v => ?_⟩
    have h_card := card_le_card_of_injOn matching
      (s := univ.filter fun e => o.tail e = v) (t := slots {v})
      (fun e he => by
        simpa [slots, o] using (mem_filter.mp he).2) h_injective.injOn
    simpa [Orientation.outdegree, card_slots] using h_card

/-- The induced-subgraph inequalities suffice for exact outdegrees when the
total prescribed outdegree equals the edge count. -/
theorem exists_orientation_outdegree_iff (score : V → ℕ) :
    (∃ o : Orientation G, ∀ v, o.outdegree v = score v) ↔
      (∑ v, score v) = G.edgeFinset.card ∧
        ∀ X : Finset V, (G.induce (X : Set V)).edgeFinset.card ≤ ∑ v ∈ X, score v := by
  have total (o : Orientation G) : (∑ v, o.outdegree v) = G.edgeFinset.card := by
    simpa [Orientation.outdegree, G.card_edgeSet] using
      sum_card_fiberwise_eq_card_filter (univ : Finset G.edgeSet) (univ : Finset V) o.tail
  constructor
  · rintro ⟨o, ho⟩
    exact ⟨by simpa only [ho] using total o,
      (exists_orientation_capacity_iff score).mp ⟨o, fun v => (ho v).le⟩⟩
  · rintro ⟨hsum, h⟩
    obtain ⟨o, ho⟩ := (exists_orientation_capacity_iff score).mpr h
    refine ⟨o, fun v => le_antisymm (ho v) ?_⟩
    by_contra! hlt
    have hltSum := sum_lt_sum (fun w (_ : w ∈ univ) => ho w) ⟨v, mem_univ v, hlt⟩
    rw [total o, hsum] at hltSum
    exact (Nat.lt_irrefl _) hltSum

/-- Membership in the additive semigroup generated by the two allowed leaf counts. -/
def StarScore (k n : ℕ) : Prop := ∃ a b : ℕ, n = a * k + b * (k + 1)

/-- An explicit partition of the edge set. At center `v`, each index in
`Fin (small v)` labels a block of `k` edges and each index in `Fin (large v)`
labels a block of `k + 1` edges. The equivalence assigns every edge to exactly
one slot. The incidence condition makes each block a star in a simple graph. -/
structure StarDecomposition (G : SimpleGraph V) (k : ℕ) where
  small : V → ℕ
  large : V → ℕ
  pack : (Σ v : V, (Fin (small v) × Fin k) ⊕ (Fin (large v) × Fin (k + 1))) ≃ G.edgeSet
  center_mem : ∀ slot, slot.1 ∈ (pack slot : Sym2 V)

private theorem card_tailFiber (o : Orientation G) (v : V) :
    Fintype.card {e : G.edgeSet // o.tail e = v} = o.outdegree v := by
  rw [Fintype.card_subtype, Orientation.outdegree]

/-- A decomposition into the two allowed star sizes exists exactly when all
tails can be assigned so that each outdegree lies in the allowed semigroup. -/
theorem starDecomposition_iff_orientation (k : ℕ) :
    Nonempty (StarDecomposition G k) ↔
      ∃ o : Orientation G, ∀ v, StarScore k (o.outdegree v) := by
  classical
  constructor
  · rintro ⟨d⟩
    let o : Orientation G :=
      ⟨fun e => (d.pack.symm e).1, fun e => by simpa using d.center_mem (d.pack.symm e)⟩
    refine ⟨o, fun v => ⟨d.small v, d.large v, ?_⟩⟩
    let slots (w : V) := (Fin (d.small w) × Fin k) ⊕ (Fin (d.large w) × Fin (k + 1))
    let correspondingFiber :
        {e : G.edgeSet // o.tail e = v} ≃ {s : (Σ w, slots w) // s.1 = v} :=
      d.pack.symm.subtypeEquiv fun _ => Iff.rfl
    let slotsAtCenter : {s : (Σ w, slots w) // s.1 = v} ≃ slots v :=
      { toFun := fun s => s.2 ▸ s.1.2
        invFun := fun s => ⟨⟨v, s⟩, rfl⟩
        left_inv := by rintro ⟨⟨_, s⟩, rfl⟩; rfl
        right_inv := by intro s; rfl }
    rw [← card_tailFiber]
    simpa [slots] using Fintype.card_congr (correspondingFiber.trans slotsAtCenter)
  · rintro ⟨o, ho⟩
    choose a b hab using ho
    let slots (v : V) := (Fin (a v) × Fin k) ⊕ (Fin (b v) × Fin (k + 1))
    let packAtCenter (v : V) : slots v ≃ {e : G.edgeSet // o.tail e = v} :=
      Fintype.equivOfCardEq (by simp [slots, card_tailFiber, hab v])
    let pack := (Equiv.sigmaCongrRight packAtCenter).trans (Equiv.sigmaFiberEquiv o.tail)
    refine ⟨⟨a, b, pack, fun s => ?_⟩⟩
    change s.1 ∈ ((packAtCenter s.1 s.2).1 : Sym2 V)
    let e := packAtCenter s.1 s.2
    exact (congrArg (fun v : V => v ∈ (e.1 : Sym2 V)) e.2).mp (o.tail_mem e.1)

/-- The canonical quotient and remainder give an exact test and a representation
with exactly `n % k` copies of the larger star. -/
theorem starScore_iff_mod_le_div {k n : ℕ} (hk : 0 < k) :
    StarScore k n ↔ n % k ≤ n / k := by
  constructor
  · rintro ⟨a, b, rfl⟩
    have h : a * k + b * (k + 1) = b + (a + b) * k := by ring
    rw [h, Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ hk]
    calc
      b % k ≤ b := Nat.mod_le _ _
      _ ≤ a + b := Nat.le_add_left _ _
      _ ≤ b / k + (a + b) := Nat.le_add_left _ _
  · intro h
    refine ⟨n / k - n % k, n % k, ?_⟩
    calc
      n = (n / k) * k + n % k := by
        rw [Nat.mul_comm, Nat.add_comm, Nat.mod_add_div]
      _ = (n / k - n % k + n % k) * k + n % k := by
        rw [Nat.sub_add_cancel h]
      _ = (n / k - n % k) * k + (n % k) * (k + 1) := by ring

/-- If the part containing `pivot` has at least `k(k-1)` vertices, sending
all its incident edges towards it gives a decomposition. -/
theorem starDecomposition_of_largePart {k : ℕ} (hk : 0 < k)
    (hmulti : G.IsCompleteMultipartite) (pivot : V)
    (hsize : k * (k - 1) ≤ (univ.filter fun v => ¬ G.Adj v pivot).card) :
    Nonempty (StarDecomposition G k) := by
  let part : Finset V := univ.filter fun v => ¬ G.Adj v pivot
  have no_internal (u v : V) (hu : u ∈ part) (hv : v ∈ part) : ¬ G.Adj u v := by
    have hup : ¬ G.Adj u pivot := (mem_filter.mp hu).2
    have hvp : ¬ G.Adj pivot v := fun h => (mem_filter.mp hv).2 h.symm
    exact hmulti.trans _ _ _ hup hvp
  have cross (u v : V) (hu : u ∉ part) (hv : v ∈ part) : G.Adj u v := by
    by_contra hn
    exact hu (mem_filter.mpr ⟨mem_univ _, hmulti.trans _ _ _ hn (mem_filter.mp hv).2⟩)
  let o : Orientation G :=
    { tail := fun e => if (e : Sym2 V).out.1 ∈ part then (e : Sym2 V).out.2
        else (e : Sym2 V).out.1
      tail_mem := fun e => by
        split
        · exact Sym2.out_snd_mem _
        · exact Sym2.out_fst_mem _ }
  have tails_outside (e : G.edgeSet) : o.tail e ∉ part := by
    change (if (e : Sym2 V).out.1 ∈ part then (e : Sym2 V).out.2
        else (e : Sym2 V).out.1) ∉ part
    split
    · rename_i h
      intro hsecond
      apply no_internal _ _ h hsecond
      apply G.mem_edgeSet.mp
      rw [Sym2.mk_fst_out_snd_out]
      exact e.property
    · assumption
  apply (starDecomposition_iff_orientation (G := G) k).mpr
  refine ⟨o, fun v => ?_⟩
  by_cases hv : v ∈ part
  · have hempty : (univ.filter fun e => o.tail e = v) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      exact tails_outside e ((mem_filter.mp he).2.symm ▸ hv)
    exact ⟨0, 0, by simp [Orientation.outdegree, hempty]⟩
  · have hle : part.card ≤ o.outdegree v := by
      let edge (w : part) : G.edgeSet := ⟨s(v, w.1), G.mem_edgeSet.mpr (cross _ _ hv w.2)⟩
      have edge_mem (w : part) : o.tail (edge w) = v := by
        rcases Sym2.mem_iff.mp (o.tail_mem (edge w)) with h | h
        · exact h
        · exact (tails_outside (edge w) (h.symm ▸ w.2)).elim
      have inj : Function.Injective edge := by
        intro w z h
        have hval := congrArg Subtype.val h
        change s(v, w.1) = s(v, z.1) at hval
        rcases Sym2.eq_iff.mp hval with h | h
        · exact Subtype.ext h.2
        · exact (hv (h.1.symm ▸ z.2)).elim
      let toFiber (w : part) : {e : G.edgeSet // o.tail e = v} := ⟨edge w, edge_mem w⟩
      have hcard := Fintype.card_le_of_injective toFiber
        (fun _ _ h => inj (congrArg Subtype.val h))
      simpa only [Fintype.card_coe, card_tailFiber] using hcard
    apply (starScore_iff_mod_le_div hk).mpr
    have hdiv : k - 1 ≤ o.outdegree v / k :=
      (Nat.le_div_iff_mul_le hk).mpr (by
        rw [Nat.mul_comm]
        exact hsize.trans hle)
    exact (Nat.le_sub_one_of_lt (Nat.mod_lt _ hk)).trans hdiv


end D5.S3.Combinatorics.Graph.StarDecompositions

end

section

open Finset

namespace D5.S3.Combinatorics.Graph.StarDecompositions

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The directed arcs defined by an edge-tail assignment. -/
def Orientation.Arc (o : Orientation G) (v w : V) : Prop :=
  ∃ h : G.Adj v w, o.tail ⟨s(v, w), G.mem_edgeSet.mpr h⟩ = v

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem Orientation.arc_xor (o : Orientation G) {v w : V} (h : G.Adj v w) :
    o.Arc v w ↔ ¬ o.Arc w v := by
  let e : G.edgeSet := ⟨s(v, w), G.mem_edgeSet.mpr h⟩
  have he : (⟨s(w, v), G.mem_edgeSet.mpr h.symm⟩ : G.edgeSet) = e :=
    Subtype.ext (Sym2.eq_swap)
  have hvw := h.ne
  have ht : o.tail e = v ∨ o.tail e = w := Sym2.mem_iff.mp (o.tail_mem e)
  change (∃ _ : G.Adj v w, o.tail e = v) ↔ ¬ ∃ _ : G.Adj w v, _
  simp only [exists_const, h, h.symm, he]
  rcases ht with ht | ht
  · simp [ht, hvw]
  · simp [ht, hvw.symm]

/-- An orientation's outgoing edges at a vertex correspond to its outgoing neighbors. -/
theorem Orientation.outdegree_eq_card_arcs (o : Orientation G) (v : V)
    [DecidablePred (o.Arc v)] :
    o.outdegree v = (univ.filter (o.Arc v)).card := by
  classical
  rw [Orientation.outdegree, ← Fintype.card_subtype, ← Fintype.card_subtype]
  let toEdge : {w // o.Arc v w} → {e : G.edgeSet // o.tail e = v} := fun w =>
    ⟨⟨s(v, w.val), G.mem_edgeSet.mpr w.property.choose⟩, w.property.choose_spec⟩
  symm
  apply Fintype.card_congr (Equiv.ofBijective toEdge ⟨?_, ?_⟩)
  · intro w z h
    have hs : s(v, w.val) = s(v, z.val) := congrArg (fun e => e.val.val) h
    rcases Sym2.eq_iff.mp hs with hs | hs
    · exact Subtype.ext hs.2
    · exact (w.property.choose.ne hs.2.symm).elim
  · intro e
    let edge := e.val
    have ht : o.tail edge = v := e.property
    have hv : v ∈ (edge : Sym2 V) := by
      rw [← ht]
      exact o.tail_mem edge
    obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hv
    have ha : G.Adj v w := G.mem_edgeSet.mp (hw.symm ▸ e.val.property)
    have he : (⟨s(v, w), G.mem_edgeSet.mpr ha⟩ : G.edgeSet) = e.val := Subtype.ext hw.symm
    exact ⟨⟨w, ha, by simpa only [he] using e.property⟩, Subtype.ext he⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem Orientation.exists_of_arcs (arc : V → V → Prop)
    (hAdj : ∀ v w, arc v w → G.Adj v w)
    (hXor : ∀ v w, G.Adj v w → (arc v w ↔ ¬ arc w v)) :
    ∃ o : Orientation G, ∀ v w, o.Arc v w ↔ arc v w := by
  classical
  let o : Orientation G :=
    ⟨fun e => if arc e.val.out.1 e.val.out.2 then e.val.out.1 else e.val.out.2,
      fun e => by
        split
        · exact Sym2.out_fst_mem _
        · exact Sym2.out_snd_mem _⟩
  have tail_of_arc (v w : V) (h : arc v w) :
      o.tail ⟨s(v,w), G.mem_edgeSet.mpr (hAdj _ _ h)⟩ = v := by
    have hout := Sym2.mk_fst_out_snd_out s(v,w)
    rcases Sym2.eq_iff.mp hout with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · change (if arc (s(v,w) : Sym2 V).out.1 (s(v,w) : Sym2 V).out.2 then _ else _) = v
      rw [h1, h2, ite_eq_left h]
    · change (if arc (s(v,w) : Sym2 V).out.1 (s(v,w) : Sym2 V).out.2 then _ else _) = v
      rw [h1, h2, ite_eq_right ((hXor _ _ (hAdj _ _ h)).mp h)]
  refine ⟨o, fun v w => ⟨?_, fun h => ⟨hAdj _ _ h, tail_of_arc v w h⟩⟩⟩
  rintro ⟨hAdj', ht⟩
  by_contra h
  have hr : arc w v := by simpa using mt (hXor _ _ hAdj').mpr h
  have he : (⟨s(w,v), G.mem_edgeSet.mpr (hAdj _ _ hr)⟩ : G.edgeSet) =
      ⟨s(v,w), G.mem_edgeSet.mpr hAdj'⟩ := Subtype.ext Sym2.eq_swap
  exact hAdj'.ne (ht.symm.trans (by simpa only [he] using tail_of_arc w v hr))


end D5.S3.Combinatorics.Graph.StarDecompositions

end

section

open Finset

namespace D5.S3.Combinatorics.Graph.StarDecompositions

/-- Consecutive blocks, read cyclically, embed each row into the columns.
Every column occurs exactly `q` times when the total length is `q * n`. -/
private theorem exists_cyclic_embeddings {m n q : ℕ} (hn : 0 < n)
    (width : Fin m → ℕ) (hwidth : ∀ i, width i ≤ n)
    (htotal : (∑ i, width i) = q * n) :
    ∃ f : ∀ i, Fin (width i) ↪ Fin n,
      ∀ j : Fin n, Fintype.card {s : Σ i, Fin (width i) // f s.1 s.2 = j} = q := by
  let : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let slots := (Σ i : Fin m, Fin (width i))
  let packed : slots ≃ Fin q × Fin n :=
    finSigmaFinEquiv.trans ((finCongr htotal).trans finProdFinEquiv.symm)
  let f (i : Fin m) (x : Fin (width i)) : Fin n := (packed ⟨i, x⟩).2
  have f_val (i : Fin m) (x : Fin (width i)) :
      (f i x : ℕ) = ((∑ t : Fin i, width (Fin.castLE i.is_lt.le t)) + x) % n := by
    change ((finProdFinEquiv.symm (finCongr htotal (finSigmaFinEquiv ⟨i, x⟩))).2 : ℕ) = _
    simp [finProdFinEquiv]
  have f_inj (i : Fin m) : Function.Injective (f i) := by
    intro x y h
    let start := ∑ t : Fin i, width (Fin.castLE i.is_lt.le t)
    have hsum : (⟨start % n, Nat.mod_lt _ hn⟩ : Fin n) + x.castLE (hwidth i) =
        (⟨start % n, Nat.mod_lt _ hn⟩ : Fin n) + y.castLE (hwidth i) := by
      apply Fin.ext
      change (start % n + (x : ℕ)) % n = (start % n + (y : ℕ)) % n
      rw [Nat.mod_add_mod, Nat.mod_add_mod]
      simpa only [f_val, start] using congrArg Fin.val h
    have hcast : x.castLE (hwidth i) = y.castLE (hwidth i) := add_left_cancel hsum
    exact Fin.ext (congrArg (fun z : Fin n => z.val) hcast)
  refine ⟨fun i => ⟨f i, f_inj i⟩, fun j => ?_⟩
  let unpair : {p : Fin q × Fin n // p.2 = j} ≃ Fin q :=
    { toFun := fun p => p.1.1
      invFun := fun i => ⟨(i, j), rfl⟩
      left_inv := by rintro ⟨⟨i, _⟩, rfl⟩; rfl
      right_inv := by intro i; rfl }
  let fiber : {s : slots // (packed s).2 = j} ≃ Fin q :=
    (packed.subtypeEquiv fun _ => Iff.rfl).trans unpair
  exact (Fintype.card_congr fiber).trans (Fintype.card_fin _)

/-- A zero-one matrix with the given row sums and constant column sum.
The row bound rules out revisiting a column within a cyclic block. -/
theorem exists_cyclic_allocation {m n q : ℕ} (hn : 0 < n)
    (width : Fin m → ℕ) (hwidth : ∀ i, width i ≤ n)
    (htotal : (∑ i, width i) = q * n) :
    ∃ row : Fin m → Finset (Fin n),
      (∀ i, (row i).card = width i) ∧
      ∀ j, (univ.filter fun i => j ∈ row i).card = q := by
  obtain ⟨f, hf⟩ := exists_cyclic_embeddings hn width hwidth htotal
  let row (i : Fin m) : Finset (Fin n) := univ.map (f i)
  refine ⟨row, fun i => by simp [row], fun j => ?_⟩
  have hmem (i : Fin m) : j ∈ row i ↔ ∃ x, f i x = j := by simp [row]
  let index : {s : (Σ i, Fin (width i)) // f s.1 s.2 = j} →
      {i : Fin m // j ∈ row i} := fun s => ⟨s.1.1, (hmem _).mpr ⟨s.1.2, s.2⟩⟩
  have index_inj : Function.Injective index := by
    rintro ⟨⟨i, x⟩, hx⟩ ⟨⟨i', x'⟩, hx'⟩ heq
    have hii : i = i' := congrArg Subtype.val heq
    subst i'
    obtain rfl := (f i).injective (hx.trans hx'.symm)
    rfl
  have index_surj : Function.Surjective index := by
    rintro ⟨i, hi⟩
    obtain ⟨x, hx⟩ := (hmem i).mp hi
    exact ⟨⟨⟨i, x⟩, hx⟩, rfl⟩
  have hcard := Fintype.card_congr (Equiv.ofBijective index ⟨index_inj, index_surj⟩)
  rw [← Fintype.card_subtype (fun i : Fin m => j ∈ row i)]
  exact hcard.symm.trans (hf j)


end D5.S3.Combinatorics.Graph.StarDecompositions

end

section

open Finset

namespace D5.S3.Combinatorics.Graph.StarDecompositions

private theorem bipartite_from_matrix {a b k : ℕ}
    (row : Fin a → Finset (Fin b))
    (hleft : ∀ i, StarScore k (row i).card)
    (hright : ∀ j, StarScore k (univ.filter fun i => j ∉ row i).card) :
    Nonempty (StarDecomposition (completeBipartiteGraph (Fin a) (Fin b)) k) := by
  classical
  let G := completeBipartiteGraph (Fin a) (Fin b)
  let edge (p : Fin a × Fin b) : G.edgeSet := ⟨s(.inl p.1, .inr p.2), by
    simp [G, completeBipartiteGraph_adj]⟩
  have edge_inj : Function.Injective edge := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ he
    have h := congrArg Subtype.val he
    change s(Sum.inl i, Sum.inr j) = s(Sum.inl i', Sum.inr j') at h
    simpa [Sym2.eq_iff] using h
  have edge_surj : Function.Surjective edge := by
    rintro ⟨e, he⟩
    change e ∈ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet at he
    rw [SimpleGraph.edgeSet_completeBipartiteGraph] at he
    obtain ⟨p, hp⟩ := he
    exact ⟨p, Subtype.ext hp⟩
  let pack := Equiv.ofBijective edge ⟨edge_inj, edge_surj⟩
  let tail (p : Fin a × Fin b) : Fin a ⊕ Fin b :=
    if p.2 ∈ row p.1 then .inl p.1 else .inr p.2
  let o : Orientation G :=
    ⟨tail ∘ pack.symm, fun e => by
      let p := pack.symm e
      have he : edge p = e := pack.apply_symm_apply e
      change tail p ∈ (e : Sym2 (Fin a ⊕ Fin b))
      rw [← he]
      change tail p ∈ s(Sum.inl p.1, Sum.inr p.2)
      simp [tail, apply_ite]⟩
  have fiberCount (v : Fin a ⊕ Fin b) :
      Fintype.card {p : Fin a × Fin b // tail p = v} = o.outdegree v := by
    rw [Orientation.outdegree, ← Fintype.card_subtype (fun e : G.edgeSet => o.tail e = v)]
    exact Fintype.card_congr (pack.subtypeEquiv (fun p => by simp [o]))
  apply (starDecomposition_iff_orientation (G := G) k).mpr
  refine ⟨o, fun v => ?_⟩
  rw [← fiberCount]
  cases v with
  | inl i =>
      have h (p : Fin a × Fin b) : tail p = .inl i ↔ p.1 = i ∧ p.2 ∈ row i := by
        by_cases hp : p.2 ∈ row p.1
        · simp [tail, hp]
          exact fun he => he ▸ hp
        · simp only [tail, ite_eq_right hp, reduceCtorEq, false_iff, not_and]
          exact fun he hi => hp (he.symm ▸ hi)
      let equiv : {p : Fin a × Fin b // tail p = .inl i} ≃ (row i : Type) :=
        { toFun := fun p => ⟨p.1.2, (h p.1).mp p.2 |>.2⟩
          invFun := fun j => ⟨(i, j.1), (h _).mpr ⟨rfl, j.2⟩⟩
          left_inv := fun p => Subtype.ext (Prod.ext ((h p.1).mp p.2 |>.1).symm rfl)
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr equiv, Fintype.card_coe]
      exact hleft i
  | inr j =>
      have h (p : Fin a × Fin b) : tail p = .inr j ↔ p.2 = j ∧ j ∉ row p.1 := by
        by_cases hp : p.2 ∈ row p.1
        · simp only [tail, ite_eq_left hp, reduceCtorEq, false_iff, not_and]
          exact fun he hj => hj (he ▸ hp)
        · simp [tail, hp]
          exact fun he => he ▸ hp
      let equiv : {p : Fin a × Fin b // tail p = .inr j} ≃ {i : Fin a // j ∉ row i} :=
        { toFun := fun p => ⟨p.1.1, (h p.1).mp p.2 |>.2⟩
          invFun := fun i => ⟨(i.1, j), (h _).mpr ⟨rfl, i.2⟩⟩
          left_inv := fun p => Subtype.ext (Prod.ext rfl ((h p.1).mp p.2 |>.1).symm)
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr equiv, Fintype.card_subtype]
      exact hright j

private theorem bipartite_from_cyclic_widths {a b k q : ℕ} (hb : 0 < b)
    (width : Fin a → ℕ) (hwidth : ∀ i, width i ≤ b)
    (hscore : ∀ i, StarScore k (width i)) (htotal : (∑ i, width i) = q * b)
    (hother : StarScore k (a - q)) :
    Nonempty (StarDecomposition (completeBipartiteGraph (Fin a) (Fin b)) k) := by
  obtain ⟨row, hrow, hcol⟩ := exists_cyclic_allocation hb width hwidth htotal
  apply bipartite_from_matrix row (fun i => hrow i ▸ hscore i)
  intro j
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin a)))
    (p := fun i => j ∈ row i)
  rw [hcol, card_univ, Fintype.card_fin] at h
  have hc : (univ.filter fun i => j ∉ row i).card = a - q := by omega
  rw [hc]
  exact hother

private theorem bipartite_of_score_product {a b k q : ℕ}
    (hk : 0 < k) (hb : k + 1 ≤ b) (hbudget : q * b ≤ a * k)
    (hproduct : StarScore k (q * b)) (hother : StarScore k (a - q)) :
    Nonempty (StarDecomposition (completeBipartiteGraph (Fin a) (Fin b)) k) := by
  obtain ⟨small, large, hrep⟩ := hproduct
  have hcount : small + large ≤ a := by
    apply (Nat.le_of_mul_le_mul_right · hk)
    calc
      (small + large) * k ≤ small * k + large * (k + 1) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_one]
        omega
      _ = q * b := hrep.symm
      _ ≤ a * k := hbudget
  let labels : Fin a ≃ Fin small ⊕ (Fin large ⊕ Fin (a - (small + large))) :=
    (finCongr (Nat.add_sub_of_le hcount).symm).trans
      (finSumFinEquiv.symm.trans
        ((Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _)).trans (Equiv.sumAssoc _ _ _)))
  let size : Fin small ⊕ (Fin large ⊕ Fin (a - (small + large))) → ℕ
    | .inl _ => k
    | .inr (.inl _) => k + 1
    | .inr (.inr _) => 0
  let width := size ∘ labels
  apply bipartite_from_cyclic_widths (q := q) (show 0 < b by omega) width
  · intro i
    change size (labels i) ≤ b
    rcases labels i with i' | (i' | i') <;> simp [size] <;> omega
  · intro i
    change StarScore k (size (labels i))
    rcases labels i with i' | (i' | i')
    · exact ⟨1, 0, by simp [size]⟩
    · exact ⟨0, 1, by simp [size]⟩
    · exact ⟨0, 0, by simp [size]⟩
  · rw [Fintype.sum_equiv labels width size (fun _ => rfl)]
    simp [Fintype.sum_sum_type, size, ← hrep]
  · exact hother

/-- Lee's bipartite branch at the sharp bipartite threshold. -/
theorem starDecomposition_completeBipartite {a b k : ℕ} (hk : 4 ≤ k) (hab : b ≤ a)
    (hthreshold : k * k - 1 ≤ a + b) :
    Nonempty (StarDecomposition (completeBipartiteGraph (Fin a) (Fin b)) k) := by
  have hpos : 0 < k := by omega
  by_cases has : StarScore k a
  · apply bipartite_from_matrix (fun _ => ∅)
    · intro i
      exact ⟨0, 0, by simp⟩
    · intro j
      simpa using has
  by_cases hbs : StarScore k b
  · apply bipartite_from_matrix (fun _ => univ)
    · intro i
      simpa using hbs
    · intro j
      exact ⟨0, 0, by simp⟩
  let q := a / k
  let u := a % k
  have ha : a = q * k + u := by
    simpa [q, u, Nat.mul_comm, Nat.add_comm] using (Nat.mod_add_div a k).symm
  have hu : u < k := Nat.mod_lt _ hpos
  have hqu : q < u := by
    exact Nat.lt_of_not_ge (fun h => has ((starScore_iff_mod_le_div hpos).mpr h))
  have hq : q ≤ k - 2 := by omega
  have hq' : q + 1 ≤ k - 1 := by omega
  have ha_lt : a < k * (k - 1) := by
    calc
      a = q * k + u := ha
      _ < (q + 1) * k := by rw [Nat.add_mul, Nat.one_mul]; omega
      _ ≤ k * (k - 1) := by rw [Nat.mul_comm k]; exact Nat.mul_le_mul_right _ hq'
  have hk2 : 0 < k * k := Nat.mul_pos hpos hpos
  have hthreshold' : k * k ≤ a + b + 1 := by omega
  have hka : k * k = k * (k - 1) + k := by
    calc
      k * k = k * (k - 1 + 1) := congrArg (k * ·) (by omega)
      _ = k * (k - 1) + k := by rw [Nat.mul_add, Nat.mul_one]
  have hb : k + 1 ≤ b := by
    have hbk : k ≤ b := by omega
    by_contra! h
    have heq : b = k := by omega
    exact hbs ⟨1, 0, by simp [heq]⟩
  have hprod : k * (k - 1) ≤ u * b := by
    have habZ : (a : ℤ) = (q : ℤ) * k + u := by exact_mod_cast ha
    have htZ : (k : ℤ) * k ≤ (a : ℤ) + b + 1 := by exact_mod_cast hthreshold'
    have huZ : (q : ℤ) + 1 ≤ u := by exact_mod_cast (Nat.succ_le_of_lt hqu)
    have huK : (u : ℤ) + 1 ≤ k := by exact_mod_cast (Nat.succ_le_of_lt hu)
    have hqZ : (q : ℤ) + 2 ≤ k := by exact_mod_cast (show q + 2 ≤ k by omega)
    have hkZ : (0 : ℤ) ≤ k := Int.natCast_nonneg _
    have hq0 : (0 : ℤ) ≤ q := Int.natCast_nonneg _
    have hu0 : (0 : ℤ) ≤ u := Int.natCast_nonneg _
    have hdiff : (2 : ℤ) * k ≤ ((k : ℤ) - q) * k :=
      mul_le_mul_of_nonneg_right (by omega) hkZ
    have h1 := mul_nonneg hu0 (show 0 ≤ (b : ℤ) - ((k : ℤ) - q) * k + 1 + u by
      nlinarith only [habZ, htZ])
    have h2 := mul_nonneg (show 0 ≤ (u : ℤ) - q - 1 by omega)
      (show 0 ≤ ((k : ℤ) - q) * k - 1 - u - (q + 1) by linarith only [hdiff, huK, hqZ])
    have h3 := mul_nonneg (show 0 ≤ (k : ℤ) - 2 - q by omega)
      (show 0 ≤ ((k : ℤ) + 1) * q + 1 by positivity)
    have h4 : (k : ℤ) * ((k : ℤ) - 1) ≤ (u : ℤ) * b := by
      linear_combination h1 + h2 + h3
    have hk1 : (1 : ℕ) ≤ k := by omega
    exact_mod_cast (show (k : ℤ) * ((k - 1 : ℕ) : ℤ) ≤ (u : ℤ) * b by
      simpa [Nat.cast_sub hk1] using h4)
  have hproduct : StarScore k (u * b) := by
    apply (starScore_iff_mod_le_div hpos).mpr
    have hdiv : k - 1 ≤ u * b / k :=
      (Nat.le_div_iff_mul_le hpos).mpr (by simpa [Nat.mul_comm] using hprod)
    exact (Nat.le_sub_one_of_lt (Nat.mod_lt _ hpos)).trans hdiv
  apply bipartite_of_score_product (q := u) hpos hb
  · exact (Nat.mul_le_mul_right b hu.le).trans (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left k hab)
  · exact hproduct
  · exact ⟨q, 0, by simp [ha]⟩


end D5.S3.Combinatorics.Graph.StarDecompositions

end

section

open Finset

namespace D5.S3.Combinatorics.Graph.StarDecompositions

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Restore a vertex by placing every restored edge in a star centered there. -/
theorem starDecomposition_of_deleteVertex {k : ℕ} (v : V)
    (hdegree : StarScore k (G.degree v))
    (hdelete : Nonempty (StarDecomposition (G.induce {w | w ≠ v}) k)) :
    Nonempty (StarDecomposition G k) := by
  classical
  let keep : Set V := {w | w ≠ v}
  let H := G.induce keep
  obtain ⟨o, ho⟩ := (starDecomposition_iff_orientation (G := H) k).mp hdelete
  let emb : Sym2 keep ↪ Sym2 V := (Function.Embedding.subtype (· ∈ keep)).sym2Map
  let retained := {e : G.edgeSet // v ∉ (e : Sym2 V)}
  have hmap : H.edgeFinset.map emb = G.edgeFinset ∩ keep.toFinset.sym2 :=
    G.map_edgeFinset_induce
  have in_image (e : H.edgeSet) : emb e.1 ∈ G.edgeFinset ∩ keep.toFinset.sym2 := by
    rw [← hmap]
    exact mem_map.mpr ⟨e.1, H.mem_edgeFinset.mpr e.2, rfl⟩
  let lift (e : H.edgeSet) : retained := by
    have h := mem_inter.mp (in_image e)
    refine ⟨⟨emb e.1, G.mem_edgeFinset.mp h.1⟩, fun hv => ?_⟩
    exact (Set.mem_toFinset.mp (mem_sym2_iff.mp h.2 v hv)) rfl
  have lift_inj : Function.Injective lift := by
    intro a b h
    exact Subtype.ext (emb.injective (congrArg (fun x : retained => x.1.1) h))
  have lift_surj : Function.Surjective lift := by
    rintro ⟨e, he⟩
    have hm : e.1 ∈ H.edgeFinset.map emb := by
      rw [hmap]
      refine mem_inter.mpr ⟨G.mem_edgeFinset.mpr e.2, mem_sym2_iff.mpr fun w hw => ?_⟩
      exact Set.mem_toFinset.mpr (fun hwv => he (hwv ▸ hw))
    obtain ⟨e', he', heq⟩ := mem_map.mp hm
    exact ⟨⟨e', H.mem_edgeFinset.mp he'⟩, Subtype.ext (Subtype.ext heq)⟩
  let carry := Equiv.ofBijective lift ⟨lift_inj, lift_surj⟩
  let restored : Orientation G :=
    { tail := fun e => if he : v ∈ (e : Sym2 V) then v else (o.tail (carry.symm ⟨e, he⟩)).1
      tail_mem := fun e => by
        split
        · assumption
        · rename_i he
          have heq := congrArg (fun x : retained => x.1.1) (carry.apply_symm_apply ⟨e, he⟩)
          change emb (carry.symm ⟨e, he⟩).1 = e.1 at heq
          rw [← heq]
          exact Sym2.mem_map.mpr ⟨_, o.tail_mem _, rfl⟩ }
  have tail_at_v (e : G.edgeSet) : restored.tail e = v ↔ v ∈ (e : Sym2 V) := by
    refine ⟨fun h => h ▸ restored.tail_mem e, fun he => ?_⟩
    simp [restored, he]
  apply (starDecomposition_iff_orientation (G := G) k).mpr
  refine ⟨restored, fun w => ?_⟩
  by_cases hw : w = v
  · subst w
    have hcount : restored.outdegree v = G.degree v := by
      rw [Orientation.outdegree, ← G.card_incidenceFinset_eq_degree, G.incidenceFinset_eq_filter]
      let forget : G.edgeSet ↪ Sym2 V := ⟨Subtype.val, Subtype.val_injective⟩
      rw [← card_map forget]
      congr 1
      ext e
      simp [forget, tail_at_v, G.mem_edgeFinset, and_comm]
    rwa [hcount]
  · let w' : keep := ⟨w, hw⟩
    have htail (e : H.edgeSet) : o.tail e = w' ↔ restored.tail (carry e).1 = w := by
      have he := (carry e).2
      change o.tail e = w' ↔ (if h : v ∈ ((carry e).1 : Sym2 V) then v
        else (o.tail (carry.symm ⟨(carry e).1, h⟩)).1) = w
      rw [dite_eq_right he]
      change o.tail e = w' ↔ (o.tail (carry.symm (carry e))).1 = w
      rw [carry.symm_apply_apply]
      exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
    let e1 : {e : H.edgeSet // o.tail e = w'} ≃ {e : retained // restored.tail e.1 = w} :=
      carry.subtypeEquiv htail
    let e2 : {e : retained // restored.tail e.1 = w} ≃ {e : G.edgeSet // restored.tail e = w} :=
      { toFun := fun e => ⟨e.1.1, e.2⟩
        invFun := fun e => ⟨⟨e.1, fun hv => hw (e.2.symm.trans ((tail_at_v _).mpr hv))⟩, e.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hcount := Fintype.card_congr (e1.trans e2)
    rw [Fintype.card_subtype, Fintype.card_subtype] at hcount
    change o.outdegree w' = restored.outdegree w at hcount
    rw [← hcount]
    exact ho w'

/-- Deleting a vertex lowers the degree sum of any surviving edge by at most two. -/
theorem deleteVertex_adjacentDegreeSum {bound : ℕ} (v : V)
    (hbound : ∀ u w, G.Adj u w → bound + 2 ≤ G.degree u + G.degree w)
    {u w : {x : V // x ≠ v}} (huw : (G.induce {x | x ≠ v}).Adj u w) :
    bound ≤ (G.induce {x | x ≠ v}).degree u + (G.induce {x | x ≠ v}).degree w := by
  let keep : Set V := {x | x ≠ v}
  have degree_le (x : keep) :
      G.degree x.1 ≤ (G.induce keep).degree x + 1 := by
    have hmap := congrArg Finset.card (G.map_neighborFinset_induce (s := keep) x)
    rw [card_map, SimpleGraph.card_neighborFinset_eq_degree] at hmap
    have herase :
        G.neighborFinset x.1 ∩ keep.toFinset =
          (G.neighborFinset x.1).erase v := by
      ext z
      simp [keep, and_comm]
    rw [herase] at hmap
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hmap]
    by_cases hv : v ∈ G.neighborFinset x.1
    · exact (card_erase_add_one hv).ge
    · rw [erase_eq_of_notMem hv]
      omega
  have h := hbound u.1 w.1 huw
  have hu := degree_le u
  have hw := degree_le w
  change bound ≤ (G.induce keep).degree u + (G.induce keep).degree w
  omega


end D5.S3.Combinatorics.Graph.StarDecompositions

end
