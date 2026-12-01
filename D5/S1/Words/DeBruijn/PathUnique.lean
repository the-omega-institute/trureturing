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
import Mathlib.Basic.Real.Basic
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
def edgePrefix {q d : ℕ} (e : Word q (d + 1)) : Word q d := fun i => e i.castSucc

/-- The target endpoint of an edge word. -/
def edgeSuffix {q d : ℕ} (e : Word q (d + 1)) : Word q d := fun i => e i.succ

/-- Each edge word represents a distinct ordered pair of vertices in positive dimension. -/
theorem endpoints_injective {q d : ℕ} (hd : 0 < d) :
    Injective (fun e : Word q (d + 1) => (edgePrefix e, edgeSuffix e)) := by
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
  ∀ t : Fin k, ∃ e ∈ E, edgePrefix e = w t.castSucc ∧ edgeSuffix e = w t.succ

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
  | zero => simp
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
  exact Finset.univ.filter fun e => thresholdColor a (edgePrefix e) < thresholdColor a (edgeSuffix e)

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

private theorem of_insertNth_maximum {q n : ℕ} (j : Fin (n + 1)) (r : Fin q)
    (tail : Fin n → Fin r.val) :
    UniqueMaximum (Fin.insertNth j r (fun i => (⟨(tail i).val, by omega⟩ : Fin q))) j := by
  intro i hi
  rcases j.eq_self_or_eq_succAbove i with h | ⟨i, rfl⟩
  · exact (hi h).elim
  rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
  exact (tail i).isLt

private theorem prefix_maximum {q d : ℕ} {e : Word q (d + 1)} {j : Fin d}
    (h : UniqueMaximum e j.castSucc) : UniqueMaximum (edgePrefix e) j :=
  fun i hi => h i.castSucc (fun eq => hi (Fin.ext (congrArg (Fin.val : Fin (d + 1) → ℕ) eq)))

private theorem suffix_maximum {q d : ℕ} {e : Word q (d + 1)} {j : Fin d}
    (h : UniqueMaximum e j.succ) : UniqueMaximum (edgeSuffix e) j :=
  fun i hi => h i.succ (fun eq => hi (Fin.ext (Nat.succ.inj (congrArg Fin.val eq))))

private theorem interior_mem_strictEdges {q d a : ℕ} {e : Word q (d + 1)}
    {j : Fin (d + 1)} (hj₀ : 0 < j.val) (hjd : j.val < d) (hj : UniqueMaximum e j) :
    e ∈ strictEdges q d a := by
  classical
  let p : Fin d := ⟨j.val, hjd⟩
  let s : Fin d := ⟨j.val - 1, by omega⟩
  have hp : p.castSucc = j := Fin.ext rfl
  have hs : s.succ = j := Fin.ext (by dsimp [s]; omega)
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  rw [color_of_maximum (prefix_maximum (hp ▸ hj : UniqueMaximum e p.castSucc)),
      color_of_maximum (suffix_maximum (hs ▸ hj : UniqueMaximum e s.succ))]
  unfold maximumColor
  have hp₀ : ¬ (p.val = 0 ∧ (edgePrefix e p).val < a) := by
    intro h
    exact (Nat.ne_of_gt hj₀) h.1
  rw [ite_eq_right hp₀]
  split <;> dsimp [p, s] <;> omega

private abbrev InteriorData (q n : ℕ) := Fin (n + 1) × (Σ r : Fin q, Fin (n + 2) → Fin r.val)

private def interiorPosition {n : ℕ} (j : Fin (n + 1)) : Fin (n + 3) :=
  ⟨j.val + 1, by omega⟩

private def interiorEdge {q n : ℕ} (x : InteriorData q n) : Word q (n + 3) :=
  Fin.insertNth (interiorPosition x.1) x.2.1 (fun i => ⟨(x.2.2 i).val, by omega⟩)

private theorem interior_maximum {q n : ℕ} (x : InteriorData q n) :
    UniqueMaximum (interiorEdge x) (interiorPosition x.1) :=
  of_insertNth_maximum _ _ _

private theorem interiorEdge_injective {q n : ℕ} : Injective (@interiorEdge q n) := by
  rintro ⟨j, r, x⟩ ⟨j', r', x'⟩ h
  have hp := uniqueMaximum_unique (interior_maximum (q := q) (n := n) (j, ⟨r, x⟩))
    (h.symm ▸ interior_maximum (q := q) (n := n) (j', ⟨r', x'⟩))
  change interiorPosition j = interiorPosition j' at hp
  have hj : j = j' := Fin.ext (Nat.succ.inj (congrArg Fin.val hp))
  subst j'
  have hr := congrFun h (interiorPosition j)
  simp only [interiorEdge, Fin.insertNth_apply_same] at hr
  subst r'
  have hx : x = x' := by
    funext i
    have he := congrFun h ((interiorPosition j).succAbove i)
    simp only [interiorEdge, Fin.insertNth_apply_succAbove] at he
    exact Fin.ext (congrArg (Fin.val : Fin q → ℕ) he)
  subst x'
  rfl

private abbrev ExtraData (q n a : ℕ) :=
  Fin (q - a) × (Σ r : Fin a, Fin (n + 1) → Fin r.val)

private def extraEdge {q n a : ℕ} (ha : a ≤ q) (x : ExtraData q n a) : Word q (n + 3) :=
  Fin.cons (⟨a + x.1.val, by omega⟩ : Fin q)
    (Fin.cons (⟨x.2.1.val, by omega⟩ : Fin q) (fun i => ⟨(x.2.2 i).val, by omega⟩))

private theorem extra_maximum {q n a : ℕ} (ha : a ≤ q) (x : ExtraData q n a) :
    UniqueMaximum (extraEdge ha x) 0 := by
  intro i hi
  refine Fin.cases (fun h => (h rfl).elim) (fun j _ => ?_) i hi
  refine Fin.cases ?_ (fun k => ?_) j
  · simp only [extraEdge, Fin.cons_succ, Fin.cons_zero, Fin.lt_def]
    omega
  · simp only [extraEdge, Fin.cons_succ, Fin.cons_zero, Fin.lt_def]
    have := (x.2.2 k).isLt
    omega

private theorem extra_suffix_maximum {q n a : ℕ} (ha : a ≤ q) (x : ExtraData q n a) :
    UniqueMaximum (edgeSuffix (extraEdge ha x)) 0 := by
  intro i hi
  refine Fin.cases (fun h => (h rfl).elim) (fun j _ => ?_) i hi
  exact (x.2.2 j).isLt

private theorem extra_mem_strictEdges {q n a : ℕ} (ha : a ≤ q) (x : ExtraData q n a) :
    extraEdge ha x ∈ strictEdges q (n + 2) a := by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  have hp : UniqueMaximum (edgePrefix (extraEdge ha x)) 0 :=
    prefix_maximum (extra_maximum ha x)
  rw [color_of_maximum hp, color_of_maximum (extra_suffix_maximum ha x)]
  simp only [maximumColor, Fin.val_zero, true_and]
  have hfirst : ¬ (edgePrefix (extraEdge ha x) 0).val < a := by
    change ¬ a + x.1.val < a
    omega
  have hsecond : (edgeSuffix (extraEdge ha x) 0).val < a := x.2.1.isLt
  rw [ite_eq_right hfirst, ite_eq_left hsecond]
  omega

private theorem extraEdge_injective {q n a : ℕ} (ha : a ≤ q) :
    Injective (@extraEdge q n a ha) := by
  rintro ⟨b, r, x⟩ ⟨b', r', x'⟩ h
  have hb := congrArg Fin.val (congrFun h 0)
  change a + b.val = a + b'.val at hb
  have hr := congrFun h ((0 : Fin (n + 2)).succ)
  change (⟨r.val, _⟩ : Fin q) = ⟨r'.val, _⟩ at hr
  obtain rfl : b = b' := Fin.ext (Nat.add_left_cancel hb)
  obtain rfl : r = r' := Fin.ext (congrArg (Fin.val : Fin q → ℕ) hr)
  have hx : x = x' := by
    funext i
    have hi := congrFun h i.succ.succ
    exact Fin.ext (congrArg (Fin.val : Fin q → ℕ) hi)
  subst x'
  rfl

private theorem edge_classes_disjoint {q n a : ℕ} (ha : a ≤ q)
    (x : InteriorData q n) (y : ExtraData q n a) : interiorEdge x ≠ extraEdge ha y := by
  intro h
  have eq := uniqueMaximum_unique (interior_maximum x) (h.symm ▸ extra_maximum ha y)
  have hval := congrArg Fin.val eq
  change x.1.val + 1 = 0 at hval
  omega

/-- The sum of the `p`th powers of the first `n` nonnegative integers. -/
def powerSum (p n : ℕ) : ℕ := ∑ r ∈ Finset.range n, r ^ p

/-- The interior-maximum and threshold edge classes provide disjoint contributions to
the number of strictly ascending edges. -/
theorem strict_edges_card_lower {q d a : ℕ} (hd : 2 ≤ d) (ha : a ≤ q) :
    (d - 1) * powerSum d q + (q - a) * powerSum (d - 1) a ≤ (strictEdges q d a).card := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  let inside : Finset (Word q (n + 3)) :=
    Finset.univ.map ⟨interiorEdge, interiorEdge_injective⟩
  let extra : Finset (Word q (n + 3)) := Finset.univ.map ⟨extraEdge ha, extraEdge_injective ha⟩
  have hdisj : Disjoint inside extra := by
    refine Finset.disjoint_left.mpr ?_
    intro e he he'
    obtain ⟨x, _, hx⟩ := Finset.mem_map.mp he
    obtain ⟨y, _, hy⟩ := Finset.mem_map.mp he'
    exact edge_classes_disjoint ha x y (hx.trans hy.symm)
  have hsub : inside ∪ extra ⊆ strictEdges q (n + 2) a := by
    intro e he
    rcases Finset.mem_union.mp he with he | he
    · obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp he
      exact interior_mem_strictEdges (j := interiorPosition x.1)
        (by simp [interiorPosition]) (by dsimp [interiorPosition]; omega) (interior_maximum x)
    · obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp he
      exact extra_mem_strictEdges ha y
  have hinside : inside.card = (n + 1) * powerSum (n + 2) q := by
    simp [inside, InteriorData, Fintype.card_sigma, powerSum]
    exact Fin.sum_univ_eq_sum_range (fun r => r ^ (n + 2)) q
  have hextra : extra.card = (q - a) * powerSum (n + 1) a := by
    simp [extra, ExtraData, Fintype.card_sigma, powerSum]
    exact Or.inl (Fin.sum_univ_eq_sum_range (fun r => r ^ (n + 1)) a)
  simpa only [show n + 2 - 1 = n + 1 by omega, Finset.card_union_of_disjoint hdisj, hinside, hextra] using Finset.card_le_card hsub

end D5.S1.Words.DeBruijn.PathUnique
