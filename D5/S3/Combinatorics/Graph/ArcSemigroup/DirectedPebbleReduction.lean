/- GID: D5/S3/Combinatorics/Graph/ArcSemigroup/DirectedPebbleReduction
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/ArcSemigroup/DirectedPebbleReduction
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Arc word compression reduces to the undirected cubic pebble bound. -/

import D5.S3.Combinatorics.Graph.ArcSemigroup.PolynomialBound
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Algebra.Ring.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Combinatorics.Digraph.Orientation
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.EquivFin

/-!
# Reducing directed pebble compression to undirected pebble compression

A sweep visits the predecessors of a known vacancy in reverse order around a
simple directed cycle. It moves an occupied predecessor into the vacancy and
advances the vacancy pointer even when the predecessor is already empty. Each
sweep shifts every label on the cycle forward one vertex. The first sweep
starts with the prescribed move, so its suffix and the remaining sweeps give
the inverse walk.

For a strongly connected digraph, use the underlying simple graph to align the
target's occupied set with the source's. An undirected cubic bound for
reachable labeled configurations with equal occupied sets then gives an
undirected plan to the exact target. Each step against an arc's direction is
implemented by reversing a legal directed move.

The sweep is the cycle construction for the simple-move reversal in Nebel,
*The Computational Complexity of Multi-Agent Pathfinding on Directed Graphs*,
§5, Proposition 4 (author manuscript). The undirected input is the equal
occupied set case of the bound in Kornhauser, Miller and Spirakis,
*Coordinating Pebble Motion on Graphs*, FOCS 1984, §§2.1 and 2.4.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.ArcSemigroup.DirectedPebbleReduction

open Function Relation
open PolynomialBound

section Inverse

open Fin.NatCast

variable {V L : Type} {G : Digraph V}

/-- The spanning subgraph containing exactly the successor arcs of the enumeration. -/
private def cycleDigraph {s : ℕ} (cycle : Fin s ↪ V) : Digraph V :=
  ⟨fun u v => ∃ i, u = cycle i ∧ v = cycle (finRotate s i)⟩

private theorem simple_path {u v : V} (h : ReflTransGen G.Adj u v) :
    ∃ n : ℕ, ∃ path : Fin (n + 1) ↪ V, path 0 = u ∧ path (Fin.last n) = v ∧
      ∀ i : Fin n, G.Adj (path i.castSucc) (path i.succ) := by
  induction h with
  | refl =>
    exact ⟨0, ⟨fun _ => u, fun a b _ => Fin.ext (by have := a.isLt; have := b.isLt; omega)⟩,
      rfl, rfl, fun i => i.elim0⟩
  | @tail v w _ edge ih =>
    obtain ⟨n, path, start, finish, arcs⟩ := ih
    by_cases seen : ∃ i, path i = w
    · obtain ⟨i, hi⟩ := seen
      let bound : i.val + 1 ≤ n + 1 := i.isLt
      refine ⟨i.val, (Fin.castLEEmb bound).trans path, start, hi, ?_⟩
      intro j
      let k : Fin n := ⟨j.val, by have := j.isLt; have := i.isLt; omega⟩
      exact arcs k
    · let extend : Fin (n + 2) → V := Fin.snoc path w
      have injective : Injective extend :=
        Fin.snoc_injective_of_injective path.injective seen
      refine ⟨n + 1, ⟨extend, injective⟩, ?_, by simp [extend], ?_⟩
      · change extend ((0 : Fin (n + 1)).castSucc) = u
        simpa [extend] using start
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · rw [show (Fin.last n).succ = Fin.last (n + 1) from rfl]
          simpa [extend, finish] using edge
        · change G.Adj (extend j.castSucc.castSucc) (extend j.succ.castSucc)
          simpa only [extend, Fin.snoc_castSucc] using arcs j

/-- An arc between distinct vertices and a directed return walk give a simple directed cycle.
The arc is the closing arc of the enumeration, from the last vertex to vertex zero. -/
private theorem exists_directed_cycle_through_arc {u v : V} (hne : u ≠ v) (edge : G.Adj u v)
    (returnPath : ReflTransGen G.Adj v u) :
    ∃ n : ℕ, 0 < n ∧ ∃ cycle : Fin (n + 1) ↪ V,
      cycle 0 = v ∧ cycle (Fin.last n) = u ∧ cycleDigraph cycle ≤ G := by
  obtain ⟨n, path, start, finish, arcs⟩ := simple_path returnPath
  have positive : 0 < n := by
    by_contra! h
    have : n = 0 := by omega
    subst n
    exact hne (finish.symm.trans start)
  refine ⟨n, positive, path, start, finish, ?_⟩
  intro a b hab
  obtain ⟨i, rfl, rfl⟩ := hab
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa [finRotate_last, start, finish] using edge
  · have h : finRotate (n + 1) j.castSucc = j.succ := finRotate_of_lt j.isLt
    rw [h]
    exact arcs j

private theorem walk_append {A : Type} {R : A → A → Prop} {a b c : A} {m n : ℕ}
    (p : Walk R a b m) (q : Walk R b c n) : Walk R a c (m + n) := by
  induction q with
  | nil => simpa using p
  | snoc _ h ih => simpa [Nat.add_assoc] using Walk.snoc ih h

private theorem walk_of_subgraph [DecidableEq V] {H : Digraph V} (sub : H ≤ G)
    {f g : L → V} {k : ℕ} (walk : Walk (HoleStep H) f g k) : Walk (HoleStep G) f g k := by
  induction walk with
  | nil => exact .nil _
  | snoc _ move ih =>
    obtain ⟨u, v, edge, occupied, vacant, rfl⟩ := move
    exact .snoc ih ⟨u, v, sub edge, occupied, vacant, rfl⟩

/-- Extend a map of cycle indices by the identity outside the cycle. -/
private noncomputable def cycleMap {s : ℕ} (cycle : Fin s ↪ V)
    (onCycle : Fin s → Fin s) (v : V) : V := by
  classical
  exact if h : v ∈ Set.range cycle then cycle (onCycle (Classical.choose h)) else v

@[simp] private theorem cycleMap_on {s : ℕ} (cycle : Fin s ↪ V) (onCycle : Fin s → Fin s)
    (i : Fin s) : cycleMap cycle onCycle (cycle i) = cycle (onCycle i) := by
  classical
  have h : cycle i ∈ Set.range cycle := ⟨i, rfl⟩
  have hi : Classical.choose h = i := cycle.injective (Classical.choose_spec h)
  simp only [cycleMap, dite_eq_left h, hi]

private theorem cycleMap_off {s : ℕ} (cycle : Fin s ↪ V) (onCycle : Fin s → Fin s)
    {v : V} (h : v ∉ Set.range cycle) : cycleMap cycle onCycle v = v := by
  classical
  simp [cycleMap, h]

/-- After processing the indices above the cutoff, their original labels have advanced by one. -/
private noncomputable def sweepState {n : ℕ} (cycle : Fin (n + 1) ↪ V)
    (f : L → V) (cutoff : Fin (n + 1)) : L → V :=
  cycleMap cycle (fun i => if cutoff < i then finRotate (n + 1) i else i) ∘ f

private theorem sweepState_last {n : ℕ} (cycle : Fin (n + 1) ↪ V) (f : L → V) :
    sweepState cycle f (Fin.last n) = f := by
  funext label
  by_cases h : f label ∈ Set.range cycle
  · obtain ⟨i, hi⟩ := h
    simp [sweepState, ← hi, not_lt.mpr (Fin.le_last i)]
  · simpa only [sweepState, comp_apply] using cycleMap_off cycle _ h

private theorem sweepState_zero {n : ℕ} (cycle : Fin (n + 1) ↪ V) (f : L → V)
    (vacant : ∀ label, f label ≠ cycle 0) :
    sweepState cycle f 0 = cycleMap cycle (finRotate (n + 1)) ∘ f := by
  funext label
  by_cases h : f label ∈ Set.range cycle
  · obtain ⟨i, hi⟩ := h
    have hi0 : 0 < i := pos_iff_ne_zero.mpr fun h => vacant label (hi.symm.trans (congrArg cycle h))
    simp [sweepState, ← hi, hi0]
  · simp only [sweepState, comp_apply, cycleMap_off _ _ h]

private theorem outside_ne {s : ℕ} {cycle : Fin s ↪ V} {v : V}
    (hv : v ∉ Set.range cycle) (i : Fin s) : v ≠ cycle i :=
  fun heq => hv ⟨i, heq.symm⟩

private theorem sweepState_vacant {n : ℕ} (cycle : Fin (n + 1) ↪ V) (f : L → V)
    (vacant : ∀ label, f label ≠ cycle 0) (cutoff : Fin (n + 1)) :
    ∀ label, sweepState cycle f cutoff label ≠ cycle (finRotate (n + 1) cutoff) := by
  intro label
  by_cases h : f label ∈ Set.range cycle
  · obtain ⟨i, hi⟩ := h
    simp only [sweepState, comp_apply, ← hi, cycleMap_on]
    intro heq
    have same := cycle.injective heq
    split at same
    next above =>
      exact (ne_of_gt above) ((finRotate (n + 1)).injective same)
    next notAbove =>
      by_cases last : cutoff = Fin.last n
      · rw [last, finRotate_last] at same
        exact vacant label (hi.symm.trans (congrArg cycle same))
      · rw [Fin.ext_iff, coe_finRotate_of_ne_last last] at same
        have le := Fin.le_iff_val_le_val.mp (le_of_not_gt notAbove)
        omega
  · simpa only [sweepState, comp_apply, cycleMap_off _ _ h] using outside_ne h _

private theorem sweepState_arcMap [DecidableEq V] {n : ℕ} (cycle : Fin (n + 1) ↪ V)
    (f : L → V) (i : Fin n) :
    sweepState cycle f i.castSucc =
      arcMap (cycle i.succ) (cycle (finRotate (n + 1) i.succ)) ∘
        sweepState cycle f i.succ := by
  funext label
  by_cases h : f label ∈ Set.range cycle
  · obtain ⟨j, hj⟩ := h
    simp only [sweepState, comp_apply, ← hj, cycleMap_on]
    have boundary : i.castSucc < j ↔ i.succ ≤ j := by
      simp only [Fin.lt_def, Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_succ]
      omega
    simp only [boundary]
    rcases lt_trichotomy j i.succ with below | same | above
    · have hne : cycle j ≠ cycle i.succ := fun eq => (ne_of_lt below) (cycle.injective eq)
      simp [below.le.not_gt, below.not_ge, arcMap, hne]
    · subst j
      simp [arcMap]
    · have hne : cycle (finRotate (n + 1) j) ≠ cycle i.succ := by
        intro heq
        have hidx := cycle.injective heq
        have hpos : (0 : Fin (n + 1)) < i.succ := Fin.succ_pos _
        by_cases last : j = Fin.last n
        · rw [last, finRotate_last] at hidx
          exact (ne_of_lt hpos) hidx
        · rw [Fin.ext_iff, coe_finRotate_of_ne_last last] at hidx
          have lt := Fin.lt_def.mp above
          omega
      simp only [ite_eq_left above, ite_eq_left above.le, arcMap, ite_eq_right hne]
  · simp only [sweepState, comp_apply, cycleMap_off _ _ h, arcMap, ite_eq_right (outside_ne h _)]

private theorem walk_arcMap_into_hole [DecidableEq V] {u v : V} {f : L → V}
    (edge : G.Adj u v) (vacant : ∀ label, f label ≠ v) :
    ∃ k, Walk (HoleStep G) f (arcMap u v ∘ f) k ∧ k ≤ 1 := by
  by_cases occupied : ∃ label, f label = u
  · exact ⟨1, .snoc (.nil _) ⟨u, v, edge, occupied, vacant, rfl⟩, le_rfl⟩
  · have same : arcMap u v ∘ f = f := by
      funext label
      exact ite_eq_right (fun h => occupied ⟨label, h⟩)
    rw [same]
    exact ⟨0, Walk.nil f, Nat.zero_le _⟩

private theorem finish_sweep [DecidableEq V] {n : ℕ} (cycle : Fin (n + 1) ↪ V)
    (arcs : cycleDigraph cycle ≤ G) (f : L → V) (vacant : ∀ label, f label ≠ cycle 0)
    (cutoff : Fin (n + 1)) :
    ∃ k, Walk (HoleStep G) (sweepState cycle f cutoff)
      (cycleMap cycle (finRotate (n + 1)) ∘ f) k ∧ k ≤ cutoff.val := by
  induction cutoff using Fin.induction with
  | zero => rw [sweepState_zero cycle f vacant]; exact ⟨0, .nil _, le_rfl⟩
  | succ i ih =>
    obtain ⟨tailLength, tailWalk, tailBound⟩ := ih
    obtain ⟨stepLength, step, stepBound⟩ :=
      walk_arcMap_into_hole (arcs ⟨i.succ, rfl, rfl⟩)
        (sweepState_vacant cycle f vacant i.succ)
    rw [← sweepState_arcMap cycle f i] at step
    exact ⟨stepLength + tailLength, walk_append step tailWalk, by
      simp only [Fin.val_succ, Fin.val_castSucc] at *
      omega⟩

private noncomputable def turn {n : ℕ} (cycle : Fin (n + 1) ↪ V)
    (f : L → V) (k : ℕ) : L → V :=
  cycleMap cycle (fun i => i + (k : Fin (n + 1))) ∘ f

private theorem turn_period {n : ℕ} (cycle : Fin (n + 1) ↪ V) (f : L → V) :
    turn cycle f (n + 1) = f := by
  funext label
  by_cases h : f label ∈ Set.range cycle
  · obtain ⟨i, hi⟩ := h
    simp only [turn, comp_apply, ← hi, cycleMap_on, Fin.natCast_self, add_zero]
  · simp only [turn, comp_apply, cycleMap_off _ _ h]

private theorem one_turn [DecidableEq V] {n : ℕ} (cycle : Fin (n + 1) ↪ V)
    (f : L → V) (vacant : ∀ label, f label ≠ cycle 0) (k : ℕ) :
    ∃ length, Walk (HoleStep (cycleDigraph cycle)) (turn cycle f k) (turn cycle f (k + 1))
      length ∧ length ≤ n := by
  let shifted := (Equiv.addRight (k : Fin (n + 1))).toEmbedding.trans cycle
  have shifted_apply (i : Fin (n + 1)) : shifted i = cycle (i + (k : Fin (n + 1))) := rfl
  have add_rotate (i : Fin (n + 1)) :
      finRotate (n + 1) (i + (k : Fin (n + 1))) =
        finRotate (n + 1) i + (k : Fin (n + 1)) := by
    simp only [finRotate_apply]
    ac_rfl
  have sub : cycleDigraph shifted ≤ cycleDigraph cycle := by
    intro u v h
    obtain ⟨i, rfl, rfl⟩ := h
    exact ⟨i + (k : Fin (n + 1)), rfl, congrArg cycle (add_rotate i).symm⟩
  have vacant' : ∀ label, turn cycle f k label ≠ shifted 0 := by
    intro label
    rw [shifted_apply]
    by_cases h : f label ∈ Set.range cycle
    · obtain ⟨i, hi⟩ := h
      simp only [turn, comp_apply, ← hi, cycleMap_on]
      intro heq
      have eq := cycle.injective heq
      exact vacant label (hi.symm.trans (congrArg cycle (add_right_cancel eq)))
    · simpa only [turn, comp_apply, cycleMap_off _ _ h] using outside_ne h _
  have next : cycleMap shifted (finRotate (n + 1)) ∘ turn cycle f k = turn cycle f (k + 1) := by
    funext label
    by_cases h : f label ∈ Set.range cycle
    · obtain ⟨i, hi⟩ := h
      simp only [turn, comp_apply, ← hi, cycleMap_on]
      rw [← shifted_apply, cycleMap_on, shifted_apply, finRotate_apply, Nat.cast_succ]
      congr 1
      ac_rfl
    · have off : f label ∉ Set.range shifted := by
        rintro ⟨i, hi⟩
        exact h ⟨_, (shifted_apply i).symm.trans hi⟩
      simp only [turn, comp_apply, cycleMap_off _ _ h, cycleMap_off _ _ off]
  simpa only [sweepState_last, next, Fin.val_last] using
    finish_sweep shifted sub (turn cycle f k) vacant' (Fin.last n)

private theorem turns [DecidableEq V] {n : ℕ} (cycle : Fin (n + 1) ↪ V)
    (f : L → V) (vacant : ∀ label, f label ≠ cycle 0) (k count : ℕ) :
    ∃ length, Walk (HoleStep (cycleDigraph cycle)) (turn cycle f k) (turn cycle f (k + count))
      length ∧ length ≤ count * n := by
  induction count with
  | zero => exact ⟨0, .nil _, Nat.zero_le _⟩
  | succ count ih =>
    obtain ⟨leftLength, left, leftBound⟩ := ih
    obtain ⟨rightLength, right, rightBound⟩ := one_turn cycle f vacant (k + count)
    exact ⟨leftLength + rightLength, walk_append left right, by
      simpa [Nat.succ_mul] using Nat.add_le_add leftBound rightBound⟩

/-- Reverse the closing move on an explicit directed cycle of size `n + 1`.
Every step of the returned walk is a legal move on a successor arc of the cycle. -/
private theorem reverse_on_cycle [DecidableEq V] {n : ℕ} (hn : 0 < n)
    (cycle : Fin (n + 1) ↪ V) (f : L → V)
    (vacant : ∀ label, f label ≠ cycle 0) :
    ∃ k, Walk (HoleStep (cycleDigraph cycle))
      (arcMap (cycle (Fin.last n)) (cycle 0) ∘ f) f k ∧ k ≤ (n + 1) * n - 1 := by
  let beforeLast : Fin n := ⟨n - 1, by omega⟩
  have last : beforeLast.succ = Fin.last n := Fin.ext (by
    simp only [beforeLast, Fin.val_succ, Fin.val_last]
    omega)
  have first : sweepState cycle f beforeLast.castSucc =
      arcMap (cycle (Fin.last n)) (cycle 0) ∘ f := by
    rw [sweepState_arcMap, last, finRotate_last, sweepState_last]
  have one : cycleMap cycle (finRotate (n + 1)) ∘ f = turn cycle f 1 := by
    have rotate : (finRotate (n + 1) : Fin (n + 1) → Fin (n + 1)) =
        fun i => i + 1 := funext finRotate_apply
    simp only [turn, Nat.cast_one, rotate]
  obtain ⟨firstLength, firstWalk, firstBound⟩ :=
    finish_sweep cycle le_rfl f vacant beforeLast.castSucc
  rw [first, one] at firstWalk
  obtain ⟨restLength, restWalk, restBound⟩ := turns cycle f vacant 1 n
  rw [Nat.add_comm 1 n, turn_period] at restWalk
  refine ⟨firstLength + restLength, walk_append firstWalk restWalk, ?_⟩
  have sumBound := Nat.add_le_add firstBound restBound
  simp only [Fin.val_castSucc, beforeLast] at sumBound
  rw [Nat.succ_mul]
  omega

/-- A legal move in a strongly connected digraph lies on a simple directed cycle
on which it can be reversed. Both the original move and every step of the
inverse use arcs of that same cycle. -/
private theorem reverse_holeStep_on_cycle [DecidableEq V]
    (strong : ∀ u v, ReflTransGen G.Adj u v) {f g : L → V} (move : HoleStep G f g) :
    ∃ n : ℕ, 0 < n ∧ ∃ cycle : Fin (n + 1) ↪ V,
      cycleDigraph cycle ≤ G ∧ (∀ label, f label ≠ cycle 0) ∧
      HoleStep (cycleDigraph cycle) f g ∧
      ∃ k, Walk (HoleStep (cycleDigraph cycle)) g f k ∧ k ≤ (n + 1) * n - 1 := by
  obtain ⟨u, v, edge, ⟨label, atSource⟩, vacant, rfl⟩ := move
  have distinct : u ≠ v := fun h => vacant label (atSource.trans h)
  obtain ⟨n, hn, cycle, start, finish, sub⟩ :=
    exists_directed_cycle_through_arc distinct edge (strong v u)
  have closing : (cycleDigraph cycle).Adj u v :=
    ⟨Fin.last n, finish.symm, by rw [finRotate_last, start]⟩
  have vacantOnCycle : ∀ label, f label ≠ cycle 0 := by simpa only [start] using vacant
  refine ⟨n, hn, cycle, sub, vacantOnCycle, ⟨u, v, closing, ⟨label, atSource⟩, vacant, rfl⟩, ?_⟩
  simpa only [start, finish] using reverse_on_cycle hn cycle f vacantOnCycle

/-- Any single directed labeled-hole move in a finite strongly connected digraph
can be reversed using at most the square of the number of vertices. -/
theorem reverse_holeStep [Fintype V] [DecidableEq V]
    (strong : ∀ u v, ReflTransGen G.Adj u v) {f g : L → V} (move : HoleStep G f g) :
    ∃ k, Walk (HoleStep G) g f k ∧ k ≤ Fintype.card V ^ 2 := by
  obtain ⟨n, _, cycle, sub, _, _, k, walk, bound⟩ := reverse_holeStep_on_cycle strong move
  have sizeBound : n + 1 ≤ Fintype.card V := by
    simpa using Fintype.card_le_of_injective cycle cycle.injective
  refine ⟨k, walk_of_subgraph sub walk, bound.trans ?_⟩
  rw [pow_two]
  exact (Nat.sub_le _ _).trans (Nat.mul_le_mul sizeBound (n.le_succ.trans sizeBound))


end Inverse


/-- The bidirected digraph of a simple graph. -/
def bidirected {V : Type} (H : SimpleGraph V) : Digraph V := ⟨H.Adj⟩

/-- A uniform cubic diameter bound for reachable labeled configurations with equal
occupied sets. Intermediate placements may have different occupied sets. -/
def UndirectedEqualOccupiedCubic (C : ℕ) : Prop :=
  ∀ n p : ℕ, 0 < p → p < n → ∀ H : SimpleGraph (Fin n), H.Connected →
    ∀ f g : Fin p → Fin n, Injective f → Injective g → Set.range f = Set.range g →
      ReflTransGen (HoleStep (bidirected H)) f g →
      ∃ k, Walk (HoleStep (bidirected H)) f g k ∧ k ≤ C * n ^ 3

section Transfer

variable {V L : Type} [DecidableEq V] {G : Digraph V}

private theorem injective_step {V L : Type} [DecidableEq V] {G : Digraph V}
    {f g : L → V} (h : HoleStep G f g) (hf : Injective f) : Injective g := by
  obtain ⟨u, v, _, _, hv, rfl⟩ := h
  intro a b hab
  apply hf
  change arcMap u v (f a) = arcMap u v (f b) at hab
  by_cases ha : f a = u
  · by_cases hb : f b = u
    · exact ha.trans hb.symm
    · have he : v = f b := by simpa [arcMap, ha, hb] using hab
      exact (hv b he.symm).elim
  · by_cases hb : f b = u
    · have he : f a = v := by simpa [arcMap, ha, hb] using hab
      exact (hv a he).elim
    · simpa [arcMap, ha, hb] using hab

private theorem reverse_step {V L : Type} [DecidableEq V] {G : Digraph V}
    {f : L → V} {u v : V} (ha : G.Adj v u) (hu : ∃ x, f x = u)
    (hv : ∀ x, f x ≠ v) : HoleStep G (arcMap u v ∘ f) f := by
  obtain ⟨x, hx⟩ := hu
  have hne : u ≠ v := by
    intro e
    exact hv x (hx.trans e)
  refine ⟨v, u, ha, ⟨x, by simp [arcMap, hx]⟩, ?_, ?_⟩
  · intro y
    by_cases hy : f y = u
    · simp [arcMap, hy, hne.symm]
    · simp [arcMap, hy]
  · funext y
    by_cases hy : f y = u
    · simp [arcMap, hy]
    · simp [arcMap, hy, hv y]

private theorem walk_toClosure {A : Type} {R : A → A → Prop} {a b : A} {n : ℕ}
    (walk : Walk R a b n) : ReflTransGen R a b := by
  induction walk with
  | nil => exact .refl
  | snoc _ step ih => exact ih.tail step

private theorem injective_reach {f g : L → V} (reach : ReflTransGen (HoleStep G) f g)
    (hf : Injective f) : Injective g := by
  induction reach with
  | refl => exact hf
  | tail _ step ih => exact injective_step step ih

private theorem range_arcMap {f : L → V} {u v : V} (occupied : u ∈ Set.range f) :
    Set.range (arcMap u v ∘ f) = insert v (Set.range f \ {u}) := by
  ext x
  constructor
  · rintro ⟨label, rfl⟩
    by_cases atSource : f label = u
    · simp [arcMap, atSource]
    · simp [arcMap, atSource]
  · intro hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · obtain ⟨label, h⟩ := occupied
      exact ⟨label, by simp [arcMap, h]⟩
    · obtain ⟨⟨label, h⟩, hne⟩ := hx
      exact ⟨label, by simp [arcMap, h, Set.notMem_singleton_iff.mp hne]⟩

/-- Move occupancy from the head to the tail of a simple path, preserving
occupancy at every other vertex. Each arc is used once. -/
private theorem exchange_occupied_along_path {n : ℕ} (path : Fin (n + 2) ↪ V)
    (edges : ∀ i : Fin (n + 1), G.Adj (path i.castSucc) (path i.succ)) (f : L → V)
    (occupied : path 0 ∈ Set.range f) (vacant : path (Fin.last (n + 1)) ∉ Set.range f) :
    ∃ g, Walk (HoleStep G) f g (n + 1) ∧
      Set.range g = insert (path (Fin.last (n + 1))) (Set.range f \ {path 0}) := by
  induction n generalizing f with
  | zero =>
    let g := arcMap (path 0) (path (Fin.last 1)) ∘ f
    exact ⟨g, .snoc (.nil f) ⟨_, _, edges 0, occupied, fun x h => vacant ⟨x, h⟩, rfl⟩,
      range_arcMap occupied⟩
  | succ n ih =>
    let a := path 0
    let b := path (Fin.succ 0)
    let c := path (Fin.last (n + 2))
    let tail := (Fin.succEmb (n + 2)).trans path
    have hab : a ≠ b := fun h => by
      have e : (0 : ℕ) = 1 := congrArg Fin.val (path.injective h)
      omega
    have hac : a ≠ c := fun h => by
      have e : (0 : ℕ) = n + 2 := congrArg Fin.val (path.injective h)
      omega
    have hbc : b ≠ c := fun h => by
      have e : (1 : ℕ) = n + 2 := congrArg Fin.val (path.injective h)
      omega
    have edge : G.Adj a b := edges 0
    have tailEdges (i : Fin (n + 1)) : G.Adj (tail i.castSucc) (tail i.succ) := edges i.succ
    change a ∈ Set.range f at occupied
    change c ∉ Set.range f at vacant
    by_cases hb : b ∈ Set.range f
    · obtain ⟨mid, walk, hm⟩ := ih tail tailEdges f hb vacant
      change Set.range mid = insert c (Set.range f \ {b}) at hm
      have haMid : a ∈ Set.range mid := by simp [hm, hab, occupied]
      have hbMid : b ∉ Set.range mid := by simp [hm, hbc]
      let g := arcMap a b ∘ mid
      refine ⟨g, walk.snoc ⟨a, b, edge, haMid, fun x h => hbMid ⟨x, h⟩, rfl⟩, ?_⟩
      change Set.range (arcMap a b ∘ mid) = insert c (Set.range f \ {a})
      rw [range_arcMap haMid, hm]
      ext x
      by_cases ha : x = a <;> by_cases hb' : x = b <;> by_cases hc : x = c <;>
        simp_all
    · let mid := arcMap a b ∘ f
      have hm : Set.range mid = insert b (Set.range f \ {a}) := range_arcMap occupied
      have hbMid : b ∈ Set.range mid := by simp [hm]
      have hcMid : c ∉ Set.range mid := by simp [hm, Ne.symm hbc, vacant]
      obtain ⟨g, walk, hg⟩ := ih tail tailEdges mid hbMid hcMid
      change Set.range g = insert c (Set.range mid \ {b}) at hg
      have first : Walk (HoleStep G) f mid 1 :=
        .snoc (.nil f) ⟨a, b, edge, occupied, fun x h => hb ⟨x, h⟩, rfl⟩
      refine ⟨g, by simpa [Nat.add_comm] using walk_append first walk, ?_⟩
      change Set.range g = insert c (Set.range f \ {a})
      rw [hg, hm]
      ext x
      by_cases hx : x = b <;> simp_all

private def occupiedSites [Fintype L] (f : L → V) : Finset V := Finset.univ.image f

@[simp] private theorem mem_occupiedSites [Fintype L] {f : L → V} {v : V} :
    v ∈ occupiedSites f ↔ v ∈ Set.range f := by simp [occupiedSites]

private theorem card_occupiedSites [Fintype L] {f : L → V} (hf : Injective f) :
    (occupiedSites f).card = Fintype.card L := by
  simp [occupiedSites, Finset.card_image_of_injective _ hf]

/-- Align the occupied sets by exchanging a surplus vertex with a deficit vertex
along a simple path. Each exchange eliminates one surplus vertex. -/
private theorem align_occupied_sets [Fintype V] [Finite L]
    (connected : ∀ u v, ReflTransGen G.Adj u v) {f target : L → V}
    (hf : Injective f) (ht : Injective target) :
    ∃ g k, Walk (HoleStep G) f g k ∧ Set.range g = Set.range target ∧
      k ≤ Fintype.card V ^ 2 := by
  let := Fintype.ofFinite L
  have align (d : ℕ) (f : L → V) (hf : Injective f)
      (hd : (occupiedSites f \ occupiedSites target).card = d) :
      ∃ g k, Walk (HoleStep G) f g k ∧ Set.range g = Set.range target ∧
        k ≤ d * Fintype.card V := by
    induction d using Nat.strong_induction_on generalizing f with
    | h d ih =>
      by_cases same : occupiedSites f = occupiedSites target
      · refine ⟨f, 0, .nil _, ?_, Nat.zero_le _⟩
        ext x
        simpa only [mem_occupiedSites] using Finset.ext_iff.mp same x
      · have hcard : (occupiedSites f).card = (occupiedSites target).card :=
          (card_occupiedSites hf).trans (card_occupiedSites ht).symm
        have surplus : ∃ a, a ∈ occupiedSites f ∧ a ∉ occupiedSites target := by
          by_contra! h
          exact same (Finset.eq_of_subset_of_card_le h hcard.ge)
        have deficit : ∃ c, c ∈ occupiedSites target ∧ c ∉ occupiedSites f := by
          by_contra! h
          exact same (Finset.eq_of_subset_of_card_le h hcard.le).symm
        obtain ⟨a, ha, ha'⟩ := surplus
        obtain ⟨c, hc', hc⟩ := deficit
        obtain ⟨m, path, start, finish, edges⟩ := simple_path (connected a c)
        cases m with
        | zero =>
          have eq : a = c := start.symm.trans finish
          exact (hc (eq ▸ ha)).elim
        | succ n =>
          have source : path 0 ∈ Set.range f := start ▸ mem_occupiedSites.mp ha
          have dest : path (Fin.last (n + 1)) ∉ Set.range f :=
            finish ▸ (fun h => hc (mem_occupiedSites.mpr h))
          obtain ⟨mid, walk, hm⟩ := exchange_occupied_along_path path edges f source dest
          rw [start, finish] at hm
          have hmid : Injective mid := injective_reach (walk_toClosure walk) hf
          have smaller : occupiedSites mid \ occupiedSites target ⊂
              occupiedSites f \ occupiedSites target := by
            apply Finset.ssubset_iff_subset_ne.mpr
            constructor
            · intro x hx
              simp only [Finset.mem_sdiff, mem_occupiedSites, hm, Set.mem_insert_iff,
                Set.mem_sdiff, Set.mem_singleton_iff] at hx ⊢
              rcases hx with ⟨rfl | h, hnot⟩
              · exact (hnot (mem_occupiedSites.mp hc')).elim
              · exact ⟨h.1, hnot⟩
            · intro eq
              have haDiff : a ∈ occupiedSites f \ occupiedSites target :=
                Finset.mem_sdiff.mpr ⟨ha, ha'⟩
              rw [← eq] at haDiff
              have haMid := mem_occupiedSites.mp (Finset.mem_sdiff.mp haDiff).1
              have hac : a ≠ c := fun e => hc (e ▸ ha)
              simp [hm, hac] at haMid
          have hlt := Finset.card_lt_card smaller
          rw [hd] at hlt
          obtain ⟨g, k, rest, hg, hk⟩ := ih _ hlt mid hmid rfl
          have size : n + 2 ≤ Fintype.card V := by
            simpa only [Fintype.card_fin] using Fintype.card_le_of_injective path path.injective
          refine ⟨g, n + 1 + k, walk_append walk rest, hg, ?_⟩
          calc
            n + 1 + k ≤ Fintype.card V + (occupiedSites mid \ occupiedSites target).card *
                Fintype.card V := Nat.add_le_add (by omega) hk
            _ = ((occupiedSites mid \ occupiedSites target).card + 1) *
                Fintype.card V := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
            _ ≤ d * Fintype.card V := Nat.mul_le_mul_right _ hlt
  obtain ⟨g, k, walk, hg, hk⟩ := align _ f hf rfl
  exact ⟨g, k, walk, hg, hk.trans (by
    rw [pow_two]
    exact Nat.mul_le_mul_right _ (Finset.card_le_univ _))⟩

private theorem transport_step {V' L' : Type} [DecidableEq V'] {H : Digraph V'}
    (vertices : V ≃ V') (labels : L ≃ L')
    (adj : ∀ ⦃u v⦄, G.Adj u v → H.Adj (vertices u) (vertices v))
    {f g : L → V} (step : HoleStep G f g) :
    HoleStep H (vertices ∘ f ∘ labels.symm) (vertices ∘ g ∘ labels.symm) := by
  obtain ⟨u, v, edge, ⟨x, atSource⟩, vacant, rfl⟩ := step
  refine ⟨vertices u, vertices v, adj edge, ⟨labels x, by simp [atSource]⟩,
    fun y eq => vacant (labels.symm y) (vertices.injective eq), ?_⟩
  funext y
  by_cases hy : f (labels.symm y) = u
  · simp [arcMap, hy]
  · simp [arcMap, hy, vertices.injective.ne hy]

private theorem cubic_on_finite_types [Fintype V] [Fintype L] {C : ℕ}
    (cubic : UndirectedEqualOccupiedCubic C) {H : SimpleGraph V} (connected : H.Connected)
    (nontrivial : 0 < Fintype.card L ∧ Fintype.card L < Fintype.card V)
    {f g : L → V} (hf : Injective f) (hg : Injective g) (same : Set.range f = Set.range g)
    (reach : ReflTransGen (HoleStep (bidirected H)) f g) :
    ∃ k, Walk (HoleStep (bidirected H)) f g k ∧ k ≤ C * Fintype.card V ^ 3 := by
  let vertices := Fintype.equivFin V
  let labels := Fintype.equivFin L
  let H' := H.comap vertices.symm
  let name (p : L → V) := vertices ∘ p ∘ labels.symm
  have forward ⦃u v : V⦄ (edge : (bidirected H).Adj u v) :
      (bidirected H').Adj (vertices u) (vertices v) := by
    simpa [H', bidirected] using edge
  have backward ⦃u v : Fin (Fintype.card V)⦄ (edge : (bidirected H').Adj u v) :
      (bidirected H).Adj (vertices.symm u) (vertices.symm v) := edge
  have connected' : H'.Connected :=
    connected.map ⟨vertices, @forward⟩ vertices.surjective
  have transport_reach {a b : L → V} (w : ReflTransGen (HoleStep (bidirected H)) a b) :
      ReflTransGen (HoleStep (bidirected H')) (name a) (name b) := by
    induction w with
    | refl => exact .refl
    | tail _ step ih => exact ih.tail (transport_step vertices labels forward step)
  have range_name (p : L → V) : Set.range (name p) = vertices '' Set.range p := by
    change Set.range (vertices ∘ (p ∘ labels.symm)) = vertices '' Set.range p
    rw [Set.range_comp, labels.symm.surjective.range_comp]
  have same' : Set.range (name f) = Set.range (name g) := by
    rw [range_name, range_name, same]
  obtain ⟨k, walk, bound⟩ := cubic _ _ nontrivial.1 nontrivial.2 H' connected' (name f) (name g)
    (vertices.injective.comp (hf.comp labels.symm.injective))
    (vertices.injective.comp (hg.comp labels.symm.injective)) same' (transport_reach reach)
  have transport {a b : Fin (Fintype.card L) → Fin (Fintype.card V)} {k : ℕ}
      (walk : Walk (HoleStep (bidirected H')) a b k) :
      Walk (HoleStep (bidirected H)) (vertices.symm ∘ a ∘ labels)
        (vertices.symm ∘ b ∘ labels) k := by
    induction walk with
    | nil => exact .nil _
    | snoc _ step ih => exact ih.snoc (transport_step vertices.symm labels.symm backward step)
  exact ⟨k, by simpa [name, Function.comp_def] using transport walk, bound⟩

private theorem reverse_undirected_walk {H : SimpleGraph V} {f g : L → V} {n : ℕ}
    (walk : Walk (HoleStep (bidirected H)) f g n) : Walk (HoleStep (bidirected H)) g f n := by
  induction walk with
  | nil => exact .nil _
  | snoc _ step ih =>
    obtain ⟨u, v, edge, occupied, vacant, rfl⟩ := step
    have reverseEdge : H.Adj v u := (show H.Adj u v from edge).symm
    have reversed := reverse_step (G := bidirected H) reverseEdge occupied vacant
    simpa [Nat.add_comm] using walk_append ((Walk.nil _).snoc reversed) ih

private theorem compress_undirected [Fintype V] [Fintype L] {C : ℕ}
    (cubic : UndirectedEqualOccupiedCubic C) {H : SimpleGraph V} (connected : H.Connected)
    (nontrivial : 0 < Fintype.card L ∧ Fintype.card L < Fintype.card V)
    {f g : L → V} (hf : Injective f) (reach : ReflTransGen (HoleStep (bidirected H)) f g) :
    ∃ k, Walk (HoleStep (bidirected H)) f g k ∧ k ≤ (C + 1) * Fintype.card V ^ 3 := by
  have connected' (u v : V) : ReflTransGen (bidirected H).Adj u v :=
    (H.reachable_iff_reflTransGen u v).mp (connected u v)
  have hg := injective_reach reach hf
  obtain ⟨aligned, a, alignment, same, ha⟩ := align_occupied_sets connected' hg hf
  have aligned_injective := injective_reach (walk_toClosure alignment) hg
  obtain ⟨k, short, hk⟩ := cubic_on_finite_types cubic connected nontrivial hf aligned_injective
    same.symm (reach.trans (walk_toClosure alignment))
  have hn : 0 < Fintype.card V := by omega
  refine ⟨k + a, walk_append short (reverse_undirected_walk alignment), ?_⟩
  rw [Nat.succ_mul]
  exact Nat.add_le_add hk (ha.trans (Nat.pow_le_pow_right hn (by decide)))

private theorem lift_undirected_walk [Fintype V]
    (strong : ∀ u v, ReflTransGen G.Adj u v) {f g : L → V} {k : ℕ}
    (walk : Walk (HoleStep (bidirected G.toSimpleGraphInclusive)) f g k) :
    ∃ m, Walk (HoleStep G) f g m ∧ m ≤ k * Fintype.card V ^ 2 := by
  induction walk with
  | nil => exact ⟨0, .nil _, Nat.zero_le _⟩
  | @snoc b c k _ step ih =>
    obtain ⟨m, left, hm⟩ := ih
    have simulate : ∃ t, Walk (HoleStep G) b c t ∧ t ≤ Fintype.card V ^ 2 := by
      obtain ⟨u, v, edge, occupied, vacant, rfl⟩ := step
      rcases edge.2 with forward | backward
      · have hpos := Fintype.card_pos_iff.mpr (⟨u⟩ : Nonempty V)
        exact ⟨1, .snoc (.nil _) ⟨u, v, forward, occupied, vacant, rfl⟩, Nat.pow_pos hpos⟩
      · exact reverse_holeStep strong (reverse_step backward occupied vacant)
    obtain ⟨t, right, ht⟩ := simulate
    exact ⟨m + t, walk_append left right, by simpa [Nat.add_mul] using Nat.add_le_add hm ht⟩

end Transfer

/-- An equal-occupied-set undirected cubic bound gives the uniform directed
fifth-power bound, with one extra unit in the coefficient for alignment. -/
theorem pebbleBound_of_undirected {C : ℕ} (cubic : UndirectedEqualOccupiedCubic C) :
    PebbleBound (C + 1) := by
  intro V L _ _ _ G loopless strong f g hf reach
  by_cases nontrivial : 0 < Fintype.card L ∧ Fintype.card L < Fintype.card V
  · have edge_subset (u v : V) (edge : G.Adj u v) : G.toSimpleGraphInclusive.Adj u v :=
      ⟨fun eq => loopless u (eq ▸ edge), Or.inl edge⟩
    have hpos : 0 < Fintype.card V := by omega
    let : Nonempty V := Fintype.card_pos_iff.mp hpos
    have connected : G.toSimpleGraphInclusive.Connected :=
      ⟨fun u v => (G.toSimpleGraphInclusive.reachable_iff_reflTransGen u v).mpr
        (ReflTransGen.mono edge_subset u v (strong u v))⟩
    have embed : HoleStep (L := L) G ≤ HoleStep (L := L) (bidirected G.toSimpleGraphInclusive) := by
      rintro _ _ ⟨u, v, edge, occupied, vacant, rfl⟩
      exact ⟨u, v, edge_subset u v edge, occupied, vacant, rfl⟩
    obtain ⟨k, short, hk⟩ :=
      compress_undirected cubic connected nontrivial hf (ReflTransGen.mono embed f g reach)
    obtain ⟨m, walk, hm⟩ := lift_undirected_walk strong short
    refine ⟨m, walk, hm.trans ?_⟩
    calc
      k * Fintype.card V ^ 2 ≤ ((C + 1) * Fintype.card V ^ 3) * Fintype.card V ^ 2 :=
        Nat.mul_le_mul_right _ hk
      _ = (C + 1) * Fintype.card V ^ 5 := by ring
  · have eq : f = g := by
      rcases reach.cases_head with eq | ⟨_, ⟨u, v, _, ⟨x, _⟩, vacant, _⟩, _⟩
      · exact eq
      · have hL := Fintype.card_pos_iff.mpr (⟨x⟩ : Nonempty L)
        have le := Fintype.card_le_of_injective f hf
        have same : Fintype.card L = Fintype.card V := by omega
        obtain ⟨y, hy⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, same⟩).2 v
        exact (vacant y hy).elim
    exact ⟨0, eq ▸ Walk.nil f, Nat.zero_le _⟩

/-- The original polynomial word-length conclusion from the undirected
equal-occupied-set cubic diameter assumption. -/
theorem result (h : ∃ C : ℕ, UndirectedEqualOccupiedCubic C) : PolynomialWordLength := by
  obtain ⟨C, cubic⟩ := h
  exact PolynomialBound.result ⟨C + 1, pebbleBound_of_undirected cubic⟩

end D5.S3.Combinatorics.Graph.ArcSemigroup.DirectedPebbleReduction
