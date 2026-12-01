/- GID: D5/S1/Words/DeBruijn/PathUnique
   generality: G
   mirror-B: D5/B/S1/Words/DeBruijn/PathUnique
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Threshold colors yield path-unique de Bruijn subgraphs with a quadratic gain. -/

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# A quadratic gain for path-unique de Bruijn subgraphs

Strictly increasing threshold colors bound walk lengths. Two disjoint edge
classes give a power-sum count and a uniform lower bound on the extremal density.
-/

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
  exact Finset.univ.filter fun e =>
    thresholdColor a (edgePrefix e) < thresholdColor a (edgeSuffix e)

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

private theorem strict_edges_card_lower_of_le {q d a : ℕ} (hd : 2 ≤ d) (ha : a ≤ q) :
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
    simp [inside, InteriorData, Fintype.card_sigma, powerSum,
      ← Fin.sum_univ_eq_sum_range (fun r => r ^ (n + 2)) q]
  have hextra : extra.card = (q - a) * powerSum (n + 1) a := by
    simp [extra, ExtraData, Fintype.card_sigma, powerSum,
      ← Fin.sum_univ_eq_sum_range (fun r => r ^ (n + 1)) a]
  simpa only [show n + 2 - 1 = n + 1 by omega, Finset.card_union_of_disjoint hdisj, hinside, hextra]
    using Finset.card_le_card hsub

private theorem thresholdColor_saturates {q d a : ℕ} (ha : q ≤ a) (w : Word q d) :
    thresholdColor a w = thresholdColor q w := by
  classical
  by_cases h : ∃ j, UniqueMaximum w j
  · rw [color_of_maximum h.choose_spec, color_of_maximum h.choose_spec]
    have hq := (w h.choose).isLt
    simp only [maximumColor, hq, hq.trans_le ha, and_true]
  · simp only [thresholdColor, dite_eq_right h]

private theorem strictEdges_saturates {q d a : ℕ} (ha : q ≤ a) :
    strictEdges q d a = strictEdges q d q := by
  classical
  unfold strictEdges
  exact Finset.filter_congr fun e _ => by
    rw [thresholdColor_saturates ha (edgePrefix e), thresholdColor_saturates ha (edgeSuffix e)]

private theorem singleton_crossing {q a : ℕ} (e : Word q 2) :
    e ∈ strictEdges q 1 a ↔ a ≤ (e 0).val ∧ (e 1).val < a := by
  classical
  have color (w : Word q 1) : thresholdColor a w = if (w 0).val < a then 1 else 0 := by
    have h : UniqueMaximum w 0 := fun i hi => (hi (Subsingleton.elim i 0)).elim
    rw [color_of_maximum (a := a) h]
    simp [maximumColor]
  simp only [strictEdges, Finset.mem_filter, Finset.mem_univ, true_and, color]
  change (if (e 0).val < a then 1 else 0) < (if (e 1).val < a then 1 else 0) ↔ _
  split <;> split <;> omega

private theorem singleton_card_of_le {q a : ℕ} (ha : a ≤ q) :
    (strictEdges q 1 a).card = (q - a) * a := by
  classical
  let encode (x : Fin (q - a) × Fin a) : Word q 2 :=
    Fin.cons ⟨a + x.1.val, by omega⟩ (fun _ => ⟨x.2.val, by omega⟩)
  let decode (e : Word q 2) (he : e ∈ strictEdges q 1 a) : Fin (q - a) × Fin a :=
    (⟨(e 0).val - a, by have := (singleton_crossing e).mp he; omega⟩,
      ⟨(e 1).val, ((singleton_crossing e).mp he).2⟩)
  calc
    (strictEdges q 1 a).card = (Finset.univ : Finset (Fin (q - a) × Fin a)).card := by
      refine Finset.card_bij' decode (fun x _ => encode x)
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro x hx
        apply (singleton_crossing _).mpr
        exact ⟨Nat.le_add_right _ _, x.2.isLt⟩
      · intro e he
        have hx := ((singleton_crossing e).mp he).1
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact Fin.ext (Nat.add_sub_of_le hx)
        · rw [show j = 0 from Subsingleton.elim j 0]
          rfl
      · intro x hx
        apply Prod.ext
        · exact Fin.ext (by change a + x.1.val - a = x.1.val; omega)
        · rfl
    _ = _ := by simp

private theorem singleton_card (q a : ℕ) :
    (strictEdges q 1 a).card = (q - a) * a := by
  by_cases ha : a ≤ q
  · exact singleton_card_of_le ha
  · have hqa : q ≤ a := by omega
    rw [strictEdges_saturates hqa, singleton_card_of_le (le_refl q), Nat.sub_self,
      Nat.sub_eq_zero_of_le hqa]
    simp

/-- The interior-maximum and threshold edge classes give a lower bound on the number of
strictly ascending edges for every natural threshold. -/
theorem strict_edges_card_lower {q d a : ℕ} (hd : 1 ≤ d) :
    (d - 1) * powerSum d q + (q - a) * powerSum (d - 1) a ≤ (strictEdges q d a).card := by
  by_cases hd₁ : d = 1
  · subst d
    simp [singleton_card, powerSum]
  have hd₂ : 2 ≤ d := by omega
  by_cases ha : a ≤ q
  · exact strict_edges_card_lower_of_le hd₂ ha
  · have hqa : q ≤ a := Nat.le_of_not_ge ha
    rw [strictEdges_saturates hqa]
    simpa only [Nat.sub_eq_zero_of_le hqa, Nat.sub_self, zero_mul, add_zero] using
      (strict_edges_card_lower_of_le hd₂ (le_refl q))

private theorem power_step_le (p r : ℕ) :
    (r + 1 : ℝ) ^ (p + 1) - (r : ℝ) ^ (p + 1) ≤
      (p + 1 : ℝ) * (((r + 1 : ℝ) ^ p + (r : ℝ) ^ p) / 2) := by
  let term (i : ℕ) := (r + 1 : ℝ) ^ i * (r : ℝ) ^ (p - i)
  have hgeom := geom_sum₂_mul (r + 1 : ℝ) (r : ℝ) (p + 1)
  rw [show (r + 1 : ℝ) - r = 1 by ring, mul_one] at hgeom
  change ∑ i ∈ Finset.range (p + 1), term i = _ at hgeom
  have hpair (i : ℕ) (hi : i ∈ Finset.range (p + 1)) :
      term i + term (p + 1 - 1 - i) ≤ (r + 1 : ℝ) ^ p + (r : ℝ) ^ p := by
    have hip : i ≤ p := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hpow (j : ℕ) : (r : ℝ) ^ j ≤ (r + 1 : ℝ) ^ j :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    have h := mul_nonneg (sub_nonneg.mpr (hpow i)) (sub_nonneg.mpr (hpow (p - i)))
    have hx := pow_add (r + 1 : ℝ) i (p - i)
    have hy := pow_add (r : ℝ) i (p - i)
    rw [Nat.add_sub_of_le hip] at hx hy
    dsimp only [term]
    rw [Nat.add_sub_cancel, Nat.sub_sub_self hip]
    nlinarith only [h, hx, hy]
  have hsum := Finset.sum_le_sum hpair
  rw [Finset.sum_add_distrib, Finset.sum_range_reflect term, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, hgeom] at hsum
  push_cast at hsum
  linarith only [hsum]

private theorem powerSum_lower (p n : ℕ) :
    (n : ℝ) ^ (p + 1) / (p + 1 : ℝ) - ((n : ℝ) ^ p - (0 : ℝ) ^ p) / 2 ≤
      (powerSum p n : ℝ) := by
  induction n with
  | zero => simp [powerSum]
  | succ n ih =>
    have hsum : (powerSum p (n + 1) : ℝ) = (powerSum p n : ℝ) + (n : ℝ) ^ p := by
      unfold powerSum
      rw [Finset.sum_range_succ]
      push_cast
      rfl
    have hpos : (0 : ℝ) < p + 1 := by positivity
    have hstep := (div_le_div_iff_of_pos_right hpos).2 (power_step_le p n)
    rw [mul_div_cancel_left₀ _ hpos.ne', sub_div] at hstep
    push_cast
    rw [hsum]
    linarith only [ih, hstep]

/-- The extremal edge count divided by the number of available edge words. -/
noncomputable def density (q d : ℕ) : ℝ := (gamma q d : ℝ) / (q : ℝ) ^ (d + 1)

/-- The normalized count of the two disjoint classes is a finite lower bound on density. -/
theorem threshold_density_lower {q d a : ℕ} (hd : 1 ≤ d) :
    (↑((d - 1) * powerSum d q + (q - a) * powerSum (d - 1) a) : ℝ) /
      (q : ℝ) ^ (d + 1) ≤ density q d := by
  have hcount := (strict_edges_card_lower (q := q) (a := a) hd).trans
    (card_le_gamma (strict_edges_path_unique q d a))
  unfold density
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcount) (by positivity)

private theorem analytic_density_lower {q d a : ℕ} (hq : 0 < q) (hd : 1 ≤ d) :
    ((d : ℝ) - 1) / (d + 1) + (↑(q - a) : ℝ) / q * ((a : ℝ) / q) ^ d / d -
      (((d : ℝ) - 1) / (2 * q) +
        (↑(q - a) : ℝ) * ((a : ℝ) ^ (d - 1) - (0 : ℝ) ^ (d - 1)) /
          (2 * (q : ℝ) ^ (d + 1))) ≤ density q d := by
  have hx : (0 : ℝ) < q := by exact_mod_cast hq
  have hd' : 0 < (d : ℝ) := by positivity
  have hpred : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    simpa only [Nat.cast_one] using (Nat.cast_sub (R := ℝ) hd)
  have hpred₁ : d - 1 + 1 = d := by omega
  have hcast₁ : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by rw [hpred]; ring
  have hfirst := mul_le_mul_of_nonneg_left (powerSum_lower d q)
    (show 0 ≤ (d : ℝ) - 1 by rw [← hpred]; positivity)
  rw [zero_pow (by omega : d ≠ 0), sub_zero] at hfirst
  have hsecond := mul_le_mul_of_nonneg_left (powerSum_lower (d - 1) a)
    (Nat.cast_nonneg (α := ℝ) (q - a))
  rw [hpred₁, hcast₁] at hsecond
  have hmain : ((d : ℝ) - 1) * ((q : ℝ) ^ (d + 1) / (d + 1)) +
      (↑(q - a) : ℝ) * ((a : ℝ) ^ d / d) -
      (((d : ℝ) - 1) * ((q : ℝ) ^ d / 2) +
        (↑(q - a) : ℝ) * (((a : ℝ) ^ (d - 1) - (0 : ℝ) ^ (d - 1)) / 2)) ≤
      (↑((d - 1) * powerSum d q + (q - a) * powerSum (d - 1) a) : ℝ) := by
    push_cast [hpred]
    linarith only [hfirst, hsecond]
  refine le_trans ?_ (threshold_density_lower (q := q) (d := d) (a := a) hd)
  apply (le_div_iff₀ (by positivity)).mpr
  convert hmain using 1
  rw [div_pow, pow_succ (q : ℝ) d]
  field_simp

private theorem ratio_finite {q d n : ℕ} (hq : 0 < q) (hd : 1 ≤ d) (hn : 1 ≤ n) :
    ((d : ℝ) - 1) / (d + 1) + (1 / (n : ℝ)) * (1 - 1 / (n : ℝ)) ^ d / d -
      ((d : ℝ) / 2 + 1 / d) / q ≤ density q d := by
  let m := q / n
  let a := q - m
  let x : ℝ := 1 - 1 / (n : ℝ)
  let t : ℝ := (m : ℝ) / q
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hd' : (0 : ℝ) < d := by positivity
  have hn' : (0 : ℝ) < n := by positivity
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hx₀ : 0 ≤ x := sub_nonneg.mpr ((div_le_iff₀ hn').2 (by simpa using hn₁))
  have hx₁ : x ≤ 1 := sub_le_self _ (by positivity)
  have hr := Nat.mod_lt q (by omega : 0 < n)
  have hr' : (↑(q % n) : ℝ) < n := by exact_mod_cast hr
  have hdiv : (n : ℝ) * (m : ℝ) + (↑(q % n) : ℝ) = q := by
    exact_mod_cast (Nat.div_add_mod q n)
  have ht₁ : t ≤ 1 / (n : ℝ) := by
    apply (div_le_div_iff₀ hq' hn').2
    have hr₀ : (0 : ℝ) ≤ (↑(q % n) : ℝ) := by positivity
    linarith only [hdiv, hr₀]
  have ht₂ : 1 / (n : ℝ) - t ≤ 1 / (q : ℝ) := by
    change 1 / (n : ℝ) - (m : ℝ) / q ≤ 1 / (q : ℝ)
    rw [sub_le_iff_le_add, ← add_div]
    apply (div_le_div_iff₀ hn' hq').2
    nlinarith only [hdiv, hr']
  have hm : m ≤ q := Nat.div_le_self _ _
  have ha : a ≤ q := Nat.sub_le _ _
  have hqa : q - a = m := Nat.sub_sub_self hm
  have hat : (a : ℝ) / q = 1 - t := by
    change (↑(q-m) : ℝ) / q = 1 - t
    rw [Nat.cast_sub hm, sub_div, div_self hq'.ne']
  have hpow : x ^ d ≤ ((a : ℝ) / q) ^ d := by
    apply pow_le_pow_left₀ hx₀
    rw [hat]
    exact sub_le_sub_left ht₁ 1
  have hmul := mul_le_mul_of_nonneg_left hpow (show 0 ≤ t by dsimp [t]; positivity)
  have hpow₁ : x ^ d ≤ 1 := by simpa using pow_le_pow_left₀ hx₀ hx₁ d
  have hgain : (1 / (n : ℝ)) * x ^ d / d - 1 / ((d : ℝ) * q) ≤
      t * ((a : ℝ) / q) ^ d / d := by
    have h := mul_le_mul ht₂ hpow₁ (show 0 ≤ x ^ d by positivity)
      (show 0 ≤ (1 : ℝ) / q by positivity)
    rw [sub_mul, mul_one] at h
    rw [show (1 : ℝ) / ((d : ℝ) * q) = (1 / (q : ℝ)) / d by ring, ← sub_div]
    exact div_le_div_of_nonneg_right (by linarith only [h, hmul]) hd'.le
  have herr_num :
      (↑(q - a) : ℝ) * ((a : ℝ) ^ (d - 1) - (0 : ℝ) ^ (d - 1)) ≤ (q : ℝ) ^ d := by
    have ha' : (a : ℝ) ≤ q := by exact_mod_cast ha
    have hqa' : (↑(q - a) : ℝ) ≤ q := by exact_mod_cast Nat.sub_le q a
    calc
      _ ≤ (q : ℝ) * (q : ℝ) ^ (d - 1) := by
        apply mul_le_mul hqa' _ _ hq'.le
        · exact (sub_le_self _ (by positivity)).trans (pow_le_pow_left₀ (by positivity) ha' _)
        · exact sub_nonneg.mpr (pow_le_pow_left₀ (by positivity) (by positivity) _)
      _ = _ := by rw [mul_comm, ← pow_succ, show d - 1 + 1 = d by omega]
  have herr := div_le_div_of_nonneg_right herr_num
    (show (0 : ℝ) ≤ 2 * (q : ℝ) ^ (d + 1) by positivity)
  rw [show (q : ℝ) ^ d / (2 * (q : ℝ) ^ (d + 1)) = 1 / (2 * (q : ℝ)) by
    rw [pow_succ]
    field_simp] at herr
  have h := analytic_density_lower (a := a) hq hd
  rw [hqa] at h herr
  change _ ≤ (↑m / ↑q : ℝ) * ((a : ℝ) / q) ^ d / d at hgain
  have heq : ((d : ℝ) - 1) / (2 * q) + 1 / (2 * (q : ℝ)) + 1 / ((d : ℝ) * q) =
      ((d : ℝ) / 2 + 1 / d) / q := by field_simp; ring
  change _ + 1 / (n : ℝ) * x ^ d / d - _ ≤ _
  linarith only [h, hgain, herr, heq]

private theorem density_le_one (q d : ℕ) : density q d ≤ 1 := by
  by_cases hq : q = 0
  · subst q
    simp [density]
  have hq' : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero hq
  have hcard : gamma q d ≤ q ^ (d + 1) := by
    classical
    let candidates := Finset.univ.filter (IsPathUnique (q := q) (d := d))
    have hn : candidates.Nonempty := by
      refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      intro k hk u _ hu
      obtain ⟨e, he, _, _⟩ := hu ⟨0, hk⟩
      exact (Finset.notMem_empty e he).elim
    obtain ⟨E, _, hmax⟩ := candidates.exists_mem_eq_sup hn Finset.card
    change gamma q d = E.card at hmax
    rw [hmax]
    simpa using (Finset.card_le_univ E)
  unfold density
  apply (div_le_iff₀ (by positivity)).mpr
  rw [one_mul]
  exact_mod_cast hcard

private theorem ratio_limit (d n : ℕ) (hd : 1 ≤ d) (hn : 1 ≤ n) :
    ((d : ℝ) - 1) / (d + 1) + (1 / (n : ℝ)) * (1 - 1 / (n : ℝ)) ^ d / d ≤
      Filter.liminf (fun q : ℕ => density q d) Filter.atTop := by
  let c : ℝ := ((d : ℝ) - 1) / (d + 1) + (1 / (n : ℝ)) * (1 - 1 / (n : ℝ)) ^ d / d
  let e : ℝ := (d : ℝ) / 2 + 1 / d
  change c ≤ _
  by_contra! hlt
  obtain ⟨b, hb', hb⟩ := exists_between hlt
  apply (not_le_of_gt hb')
  apply Filter.le_liminf_of_le (Filter.isCoboundedUnder_ge_of_le Filter.atTop
    (fun q => density_le_one q d))
  obtain ⟨N, hN⟩ := exists_nat_gt (e / (c - b))
  refine Filter.eventually_atTop.2 ⟨max 1 N, fun q hq => ?_⟩
  have hq₁ : 0 < q := lt_of_lt_of_le Nat.zero_lt_one ((le_max_left _ _).trans hq)
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq₁
  have hNq : (N : ℝ) ≤ q := by exact_mod_cast ((le_max_right 1 N).trans hq)
  have hlt := (div_lt_iff₀ (sub_pos.mpr hb)).mp (hN.trans_le hNq)
  have herr : e / q < c - b := (div_lt_iff₀ hq').mpr (by linarith only [hlt])
  have hbound := ratio_finite hq₁ hd hn
  change c - e / q ≤ density q d at hbound
  linarith only [hbound, herr]

/-- The normalized extremal lower bound at the limiting threshold ratio `d/(d+1)`. -/
theorem result (d : ℕ) (hd : 1 ≤ d) :
    ((d : ℝ) - 1) / (d + 1) + (d : ℝ) ^ (d - 1) / ((d : ℝ) + 1) ^ (d + 1) ≤
      Filter.liminf (fun q : ℕ => density q d) Filter.atTop := by
  have h := ratio_limit d (d + 1) hd (by omega)
  push_cast at h
  convert h using 1
  have hd' : (0 : ℝ) < d := by positivity
  rw [show 1 - 1 / ((d : ℝ) + 1) = d / ((d : ℝ) + 1) by field_simp; ring,
    div_pow, pow_succ ((d : ℝ) + 1),
    show (d : ℝ) ^ d = (d : ℝ) ^ (d - 1) * (d : ℝ) by
      rw [← pow_succ, show d - 1 + 1 = d by omega]]
  field_simp

end D5.S1.Words.DeBruijn.PathUnique
