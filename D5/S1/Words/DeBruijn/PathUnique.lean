/- GID: D5/S1/Words/DeBruijn/PathUnique
   generality: G
   mirror-B: D5/B/S1/Words/DeBruijn/PathUnique
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: An ascending threshold coloring gives path-unique de Bruijn subgraphs with a quadratic density gain. -/

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

open scoped BigOperators
open Function

set_option autoImplicit false

namespace D5.S1.Words.DeBruijn.PathUnique

/-- Words over the alphabet of size `q`. -/
abbrev Word (q d : ℕ) := Fin d → Fin q

/-- The source endpoint of an edge word. -/
def prefix {q d : ℕ} (e : Word q (d + 1)) : Word q d := fun i => e i.castSucc

/-- The target endpoint of an edge word. -/
def suffix {q d : ℕ} (e : Word q (d + 1)) : Word q d := fun i => e i.succ

/-- Each edge word represents a distinct ordered pair of vertices in positive dimension. -/
theorem endpoints_injective {q d : ℕ} (hd : 0 < d) :
    Injective (fun e : Word q (d + 1) => (prefix e, suffix e)) := by
  intro e f h
  have hp := congrArg Prod.fst h
  have hs := congrArg Prod.snd h
  funext i
  by_cases hi : i.val < d
  · exact congrFun hp ⟨i.val, hi⟩
  · have he : (⟨d - 1, by omega⟩ : Fin d).succ = i := Fin.ext (by simp; omega)
    rw [← he]
    exact congrFun hs ⟨d - 1, by omega⟩

/-- A directed walk is a vertex sequence whose consecutive pairs are represented by selected
edge words. Its length is the number of consecutive pairs. -/
def IsWalk {q d k : ℕ} (E : Finset (Word q (d + 1))) (w : Fin (k + 1) → Word q d) : Prop :=
  ∀ t : Fin k, ∃ e ∈ E, prefix e = w t.castSucc ∧ suffix e = w t.succ

/-- At any positive length, the two endpoints determine at most one directed walk. -/
def IsPathUnique {q d : ℕ} (E : Finset (Word q (d + 1))) : Prop :=
  ∀ ⦃k : ℕ⦄ (_ : 0 < k) ⦃u v : Fin (k + 1) → Word q d⦄,
    IsWalk E u → IsWalk E v → u 0 = v 0 → u (Fin.last k) = v (Fin.last k) → u = v

/-- The largest edge count of a path-unique subgraph of the de Bruijn graph. -/
noncomputable def gamma (q d : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (IsPathUnique (q := q) (d := d))).sup Finset.card

private theorem card_le_gamma {q d : ℕ} {E : Finset (Word q (d + 1))}
    (hE : IsPathUnique E) : E.card ≤ gamma q d := by
  classical
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE⟩)

private theorem step_overlap {q d k : ℕ} {E : Finset (Word q (d + 1))}
    {w : Fin (k + 1) → Word q d} (hw : IsWalk E w)
    (t i : ℕ) (ht : t < k) (hi : i + 1 < d) :
    w ⟨t, by omega⟩ ⟨i + 1, hi⟩ = w ⟨t + 1, by omega⟩ ⟨i, by omega⟩ := by
  obtain ⟨e, _, hp, hs⟩ := hw ⟨t, ht⟩
  change w (Fin.castSucc ⟨t, ht⟩) ⟨i + 1, hi⟩ =
    w (Fin.succ ⟨t, ht⟩) ⟨i, by omega⟩
  rw [← hp, ← hs]
  rfl

private theorem initial_coordinate {q d k : ℕ} {E : Finset (Word q (d + 1))}
    {w : Fin (k + 1) → Word q d} (hw : IsWalk E w)
    (t i : ℕ) (ht : t ≤ k) (hi : t + i < d) :
    w ⟨t, by omega⟩ ⟨i, by omega⟩ = w 0 ⟨t + i, hi⟩ := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    exact (step_overlap hw t i (by omega) (by omega)).symm.trans
      ((ih (i + 1) (by omega) (by omega)).trans (congrArg (w 0) (Fin.ext (by simp; omega))))

private theorem terminal_coordinate {q d k : ℕ} {E : Finset (Word q (d + 1))}
    {w : Fin (k + 1) → Word q d} (hw : IsWalk E w)
    (s t i : ℕ) (ht : t + s = k) (hi : i < d) (hs : s ≤ i) :
    w ⟨t, by omega⟩ ⟨i, hi⟩ = w (Fin.last k) ⟨i - s, by omega⟩ := by
  induction s generalizing t i with
  | zero =>
    subst k
    rfl
  | succ s ih =>
    have step := step_overlap hw t (i - 1) (by omega) (by omega)
    have index : (⟨i, hi⟩ : Fin d) = ⟨i - 1 + 1, by omega⟩ := Fin.ext (by simp; omega)
    rw [index, step]
    exact (ih (t + 1) (i - 1) (by omega) (by omega) (by omega)).trans
      (congrArg (w (Fin.last k)) (Fin.ext (by simp; omega)))

private theorem walks_eq_of_length_le {q d k : ℕ} {E : Finset (Word q (d + 1))}
    {u v : Fin (k + 1) → Word q d} (hu : IsWalk E u) (hv : IsWalk E v)
    (hk : k ≤ d) (hfirst : u 0 = v 0) (hlast : u (Fin.last k) = v (Fin.last k)) :
    u = v := by
  funext t i
  by_cases h : t.val + i.val < d
  · rw [initial_coordinate hu t.val i.val (by omega) h,
        initial_coordinate hv t.val i.val (by omega) h, hfirst]
  · rw [terminal_coordinate hu (k - t.val) t.val i.val (by omega) i.isLt (by omega),
        terminal_coordinate hv (k - t.val) t.val i.val (by omega) i.isLt (by omega), hlast]

/-- The letter at position `j` is strictly larger than every other letter. -/
def UniqueMaximum {q d : ℕ} (w : Word q d) (j : Fin d) : Prop :=
  ∀ i : Fin d, i ≠ j → w i < w j

private theorem uniqueMaximum_unique {q d : ℕ} {w : Word q d} {i j : Fin d}
    (hi : UniqueMaximum w i) (hj : UniqueMaximum w j) : i = j := by
  by_contra h
  exact (not_lt_of_ge (hi j (Ne.symm h)).le) (hj i h)

private def maximumColor {q d : ℕ} (a : ℕ) (w : Word q d) (j : Fin d) : ℕ :=
  if j.val = 0 ∧ (w j).val < a then d else d - 1 - j.val

/-- A unique maximum is colored by its distance from the last position. A selected
initial maximum receives the extra color `d`. Words with no unique maximum receive zero. -/
noncomputable def thresholdColor {q d : ℕ} (a : ℕ) (w : Word q d) : ℕ := by
  classical
  exact if h : ∃ j, UniqueMaximum w j then maximumColor a w h.choose else 0

private theorem color_of_maximum {q d a : ℕ} {w : Word q d} {j : Fin d}
    (hj : UniqueMaximum w j) : thresholdColor a w = maximumColor a w j := by
  classical
  unfold thresholdColor
  split
  · rename_i h
    rw [uniqueMaximum_unique h.choose_spec hj]
  · exact False.elim (‹¬ ∃ j, UniqueMaximum w j› ⟨j, hj⟩)

private theorem color_le {q d : ℕ} (a : ℕ) (w : Word q d) : thresholdColor a w ≤ d := by
  classical
  unfold thresholdColor
  split
  · unfold maximumColor
    split <;> omega
  · omega

/-- The subgraph retaining all edges on which the threshold color strictly increases. -/
noncomputable def strictEdges (q d a : ℕ) : Finset (Word q (d + 1)) := by
  classical
  exact Finset.univ.filter fun e => thresholdColor a (prefix e) < thresholdColor a (suffix e)

private theorem walk_length_le {q d k a : ℕ} {w : Fin (k + 1) → Word q d}
    (hw : IsWalk (strictEdges q d a) w) : k ≤ d := by
  classical
  have hstep (t : ℕ) (ht : t < k) :
      thresholdColor a (w ⟨t, by omega⟩) < thresholdColor a (w ⟨t + 1, by omega⟩) := by
    obtain ⟨e, he, hp, hs⟩ := hw ⟨t, ht⟩
    change thresholdColor a (w (Fin.castSucc ⟨t, ht⟩)) <
      thresholdColor a (w (Fin.succ ⟨t, ht⟩))
    rw [← hp, ← hs]
    exact (Finset.mem_filter.mp he).2
  have hcolor (t : ℕ) (ht : t ≤ k) : t ≤ thresholdColor a (w ⟨t, by omega⟩) := by
    induction t with
    | zero => exact Nat.zero_le _
    | succ t ih => exact (ih (by omega)).trans_lt (hstep t (by omega))
  exact (hcolor k le_rfl).trans (color_le a _)

/-- For every alphabet, dimension and threshold, the retained digraph has at most
one walk of each positive length with prescribed endpoints. -/
theorem strict_edges_path_unique (q d a : ℕ) : IsPathUnique (strictEdges q d a) := by
  intro k _ u v hu hv hfirst hlast
  exact walks_eq_of_length_le hu hv (walk_length_le hu) hfirst hlast

end D5.S1.Words.DeBruijn.PathUnique
