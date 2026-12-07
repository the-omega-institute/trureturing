/- GID: D5/S3/Combinatorics/Graph/Products/OddCylinderMajority
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Products/OddCylinderMajority
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Prod]
   utility: none
   digest: The exact majority C-chromatic number of odd-height cylinders. -/

module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.Fintype.Option
import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Push

/-!
# Majority C-colouring of odd-height cylinders

The majority condition is Lu's same-class neighbour inequality
(arXiv:2609.31674v1, §1). The full-row branch and the attaining blocks use §5.
The odd-row budget settles the remaining odd-height cases, including the
nineteen-column, eleven-row instance in §7.
-/

public section

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.Products.OddCylinderMajority

open SimpleGraph Finset
open scoped BigOperators

/-- The Cartesian product of the cycle on `m` vertices and the path on `n` vertices. -/
abbrev cylinder (m n : ℕ) : SimpleGraph (Fin m × Fin n) :=
  (cycleGraph m).boxProd (pathGraph n)

instance (m n : ℕ) : DecidableRel (cylinder m n).Adj := fun x y =>
  inferInstanceAs (Decidable
    ((cycleGraph m).Adj x.1 y.1 ∧ x.2 = y.2 ∨ (pathGraph n).Adj x.2 y.2 ∧ x.1 = y.1))

variable {V κ : Type*} [Fintype V] [DecidableEq κ]

/-- The neighbours of a vertex with its own colour. -/
def sameColourNeighbours (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → κ) (v : V) : Finset V :=
  (G.neighborFinset v).filter (fun w => f w = f v)

private theorem mem_sameColourNeighbours {G : SimpleGraph V} [DecidableRel G.Adj]
    {f : V → κ} {v w : V} :
    w ∈ sameColourNeighbours G f v ↔ G.Adj v w ∧ f w = f v := by
  simp [sameColourNeighbours, SimpleGraph.mem_neighborFinset]

/-- Lu's majority condition, with the ceiling written as a natural-number inequality. -/
def IsMajority (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → κ) : Prop :=
  ∀ v, G.degree v ≤ 2 * (sameColourNeighbours G f v).card

/-- The largest count of nonempty majority classes. Surjectivity excludes unused colours. -/
noncomputable def majorityNumber (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  sSup {k : ℕ | ∃ f : V → Fin k, Function.Surjective f ∧ IsMajority G f}

/-- The majority C-chromatic number as a readout in the width and half-height. -/
noncomputable def oddCylinderNumber (m t : ℕ) : ℕ :=
  majorityNumber (cylinder m (2 * t + 1))

private theorem path_degree_bounds {n : ℕ} (hn : 2 ≤ n) (y : Fin n) :
    1 ≤ (pathGraph n).degree y ∧ (pathGraph n).degree y ≤ 2 := by
  change 1 ≤ ((pathGraph n).neighborFinset y).card ∧
    ((pathGraph n).neighborFinset y).card ≤ 2
  constructor
  · apply Finset.card_pos.mpr
    by_cases h : y.val + 1 < n
    · exact ⟨⟨y.val + 1, h⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr
        (pathGraph_adj.mpr (Or.inl rfl))⟩
    · exact ⟨⟨y.val - 1, by omega⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr
        (pathGraph_adj.mpr (Or.inr (by change y.val - 1 + 1 = y.val; omega)))⟩
  · calc
      ((pathGraph n).neighborFinset y).card =
          (((pathGraph n).neighborFinset y).image Fin.val).card :=
        (Finset.card_image_of_injective _ Fin.val_injective).symm
      _ ≤ ({y.val - 1, y.val + 1} : Finset ℕ).card := by
        apply Finset.card_le_card
        intro z hz
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
        have ha := pathGraph_adj.mp ((SimpleGraph.mem_neighborFinset _ _ _).mp hw)
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      _ ≤ 2 := Finset.card_le_two

private theorem cycle_degree {m : ℕ} (hm : 4 ≤ m) (x : Fin m) :
    (cycleGraph m).degree x = 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  exact cycleGraph_degree_three_le

private theorem majority_iff_two {m n : ℕ} (hm : 4 ≤ m) (hn : 2 ≤ n)
    (f : Fin m × Fin n → κ) :
    IsMajority (cylinder m n) f ↔
      ∀ v, 2 ≤ (sameColourNeighbours (cylinder m n) f v).card := by
  unfold IsMajority
  constructor
  · intro h v
    have hd := h v
    rw [degree_boxProd, cycle_degree hm] at hd
    have := (path_degree_bounds hn v.2).1
    omega
  · intro h v
    rw [degree_boxProd, cycle_degree hm]
    have := (path_degree_bounds hn v.2).2
    have := h v
    omega

private theorem cycle_adj_iff_rotate {m : ℕ} (hm : 4 ≤ m) (x z : Fin m) :
    (cycleGraph m).Adj x z ↔ z = (finRotate m).symm x ∨ z = finRotate m x := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  change z ∈ (cycleGraph (k + 2)).neighborSet x ↔ _
  rw [cycleGraph_neighborSet]
  simp

/-- A nonempty proper cyclic row has an outgoing boundary in the forward direction. -/
private theorem exists_forward_boundary {m : ℕ} {P : Fin m → Prop}
    (hin : ∃ x, P x) (hout : ∃ z, ¬ P z) :
    ∃ x, P x ∧ ¬ P (finRotate m x) := by
  classical
  by_contra h
  have step (x : Fin m) (hx : P x) : P (finRotate m x) := by
    by_contra hs
    exact h ⟨x, hx, hs⟩
  obtain ⟨x, hx⟩ := hin
  obtain ⟨z, hz⟩ := hout
  have : NeZero m := x.neZero
  have iter (j : ℕ) : P ((finRotate m)^[j] x) := by
    induction j with
    | zero => exact hx
    | succ j ih => simpa only [Function.iterate_succ_apply'] using step _ ih
  have reach := iter (z - x).val
  rw [← finCycle_eq_finRotate_iterate (k := z - x), finCycle_apply, add_sub_cancel] at reach
  exact hz reach

variable {m n : ℕ}

private def slice (f : Fin m × Fin n → κ) (c : κ) (y : Fin n) : Finset (Fin m) :=
  univ.filter fun x => f (x, y) = c

private theorem mem_slice {f : Fin m × Fin n → κ} {c : κ} {y : Fin n} {x : Fin m} :
    x ∈ slice f c y ↔ f (x, y) = c := by
  simp [slice]

/-- A same-colour neighbour of a vertex in the bottom row lies horizontally or
directly above it. -/
private theorem bottom_neighbour (hm : 4 ≤ m) {f : Fin m × Fin n → κ}
    {c : κ} {x : Fin m} {y : Fin n} (hx : f (x, y) = c)
    (hmin : ∀ r : Fin n, r < y → ∀ z : Fin m, f (z, r) ≠ c)
    {w : Fin m × Fin n} (hw : w ∈ sameColourNeighbours (cylinder m n) f (x, y)) :
    f w = c ∧
      ((w.2 = y ∧ (w.1 = (finRotate m).symm x ∨ w.1 = finRotate m x)) ∨
        (w.1 = x ∧ w.2.val = y.val + 1)) := by
  obtain ⟨ha, hc⟩ := mem_sameColourNeighbours.mp hw
  have hcolour := hc.trans hx
  refine ⟨hcolour, ?_⟩
  rcases boxProd_adj.mp ha with ⟨hedge, hr⟩ | ⟨hedge, hcol⟩
  · exact Or.inl ⟨hr.symm, (cycle_adj_iff_rotate hm _ _).mp hedge⟩
  · rcases pathGraph_adj.mp hedge with hu | hd
    · exact Or.inr ⟨hcol.symm, hu.symm⟩
    · have hbelow : w.2 < y := by
        change w.2.val + 1 = y.val at hd
        omega
      exact (hmin w.2 hbelow w.1 hcolour).elim

/-- Two distinct neighbours at the bottom row require a horizontal neighbour.
If one horizontal neighbour is missing, they also require a vertical neighbour. -/
private theorem bottom_neighbours (hm : 4 ≤ m) {f : Fin m × Fin n → κ}
    {c : κ} {x : Fin m} {y : Fin n} (hx : f (x, y) = c)
    (hmin : ∀ r : Fin n, r < y → ∀ z : Fin m, f (z, r) ≠ c)
    (hdegree : 2 ≤ (sameColourNeighbours (cylinder m n) f (x, y)).card) :
    (f ((finRotate m).symm x, y) = c ∨ f (finRotate m x, y) = c) ∧
    ((f ((finRotate m).symm x, y) ≠ c ∨ f (finRotate m x, y) ≠ c) →
      ∃ r : Fin n, r.val = y.val + 1 ∧ f (x, r) = c) := by
  obtain ⟨a, ha, b, hb, hne⟩ := Finset.one_lt_card.mp hdegree
  obtain ⟨hac, ha⟩ := bottom_neighbour hm hx hmin ha
  obtain ⟨hbc, hb⟩ := bottom_neighbour hm hx hmin hb
  have hrow (w : Fin m × Fin n) (hw : f w = c) (hr : w.2 = y) :
      f (w.1, y) = c := by simpa only [← hr, Prod.eta] using hw
  constructor
  · rcases ha with ⟨har, hah⟩ | ⟨hax, hay⟩
    · rcases hah with h | h
      · exact Or.inl (h ▸ hrow a hac har)
      · exact Or.inr (h ▸ hrow a hac har)
    · rcases hb with ⟨hbr, hbh⟩ | ⟨hbx, hby⟩
      · rcases hbh with h | h
        · exact Or.inl (h ▸ hrow b hbc hbr)
        · exact Or.inr (h ▸ hrow b hbc hbr)
      · exact (hne (Prod.ext (hax.trans hbx.symm) (Fin.ext (hay.trans hby.symm)))).elim
  · intro hmissing
    rcases ha with ⟨har, hah⟩ | ⟨hax, hay⟩
    · rcases hb with ⟨hbr, hbh⟩ | ⟨hbx, hby⟩
      · have heq (w : Fin m × Fin n) (hw : f w = c) (hr : w.2 = y)
            (z : Fin m) (hz : f (z, y) ≠ c) : w.1 ≠ z :=
          fun h => hz (h ▸ hrow w hw hr)
        apply (hne (Prod.ext ?_ (har.trans hbr.symm))).elim
        rcases hmissing with hs | hs
        · exact (hah.resolve_left (heq a hac har _ hs)).trans
            (hbh.resolve_left (heq b hbc hbr _ hs)).symm
        · exact (hah.resolve_right (heq a hac har _ hs)).trans
            (hbh.resolve_right (heq b hbc hbr _ hs)).symm
      · exact ⟨b.2, hby, by simpa only [← hbx, Prod.eta] using hbc⟩
    · exact ⟨a.2, hay, by simpa only [← hax, Prod.eta] using hac⟩

/-- If the lowest occupied row is proper, both it and the next row contain at least
two vertices of the class. -/
private theorem bottom_two_rows (hm : 4 ≤ m) {f : Fin m × Fin n → κ}
    {c : κ} {y : Fin n} (hy : ∃ x : Fin m, f (x, y) = c)
    (hproper : ∃ z : Fin m, f (z, y) ≠ c)
    (hmin : ∀ r : Fin n, r < y → ∀ z : Fin m, f (z, r) ≠ c)
    (hd : ∀ v, 2 ≤ (sameColourNeighbours (cylinder m n) f v).card) :
    ∃ r : Fin n, r.val = y.val + 1 ∧ 2 ≤ (slice f c y).card ∧ 2 ≤ (slice f c r).card := by
  classical
  obtain ⟨a, ha, ham⟩ := exists_forward_boundary hy hproper
  obtain ⟨z, hz, hza⟩ := exists_forward_boundary hproper (by
    obtain ⟨x, hx⟩ := hy
    exact ⟨x, not_not_intro hx⟩)
  let b := finRotate m z
  have hb : f (b, y) = c := not_not.mp hza
  have hbm : f ((finRotate m).symm b, y) ≠ c := by
    change f ((finRotate m).symm (finRotate m z), y) ≠ c
    rwa [Equiv.symm_apply_apply]
  have hbottomA := bottom_neighbours hm ha hmin (hd (a, y))
  have hbottomB := bottom_neighbours hm hb hmin (hd (b, y))
  have hab : a ≠ b := by
    intro h
    have hbmissing : f ((finRotate m).symm a, y) ≠ c := h.symm ▸ hbm
    exact ham (hbottomA.1.resolve_left hbmissing)
  obtain ⟨r, hr, har⟩ := hbottomA.2 (Or.inr ham)
  obtain ⟨s, hs, hbs⟩ := hbottomB.2 (Or.inl hbm)
  have hrs : s = r := Fin.ext (hs.trans hr.symm)
  subst s
  exact ⟨r, hr, Finset.one_lt_card.mpr ⟨a, mem_slice.mpr ha, b, mem_slice.mpr hb, hab⟩,
    Finset.one_lt_card.mpr ⟨a, mem_slice.mpr har, b, mem_slice.mpr hbs, hab⟩⟩

private def budget (f : Fin m × Fin n → κ) (c : κ) (rows : Finset (Fin n)) : ℕ :=
  ∑ y ∈ rows, (slice f c y).card / 2

omit [DecidableEq κ] in
private theorem lowest_row {f : Fin m × Fin n → κ} (c : κ)
    (hc : ∃ v, f v = c) :
    ∃ y : Fin n, (∃ x : Fin m, f (x, y) = c) ∧
      ∀ r : Fin n, r < y → ∀ z : Fin m, f (z, r) ≠ c := by
  classical
  let rows : Finset (Fin n) := univ.filter fun y => ∃ x : Fin m, f (x, y) = c
  have h : rows.Nonempty := by
    obtain ⟨⟨x, y⟩, hxy⟩ := hc
    exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, x, hxy⟩⟩
  let y := rows.min' h
  have hy := Finset.min'_mem rows h
  refine ⟨y, (Finset.mem_filter.mp hy).2, ?_⟩
  intro r hr z hz
  have hmem : r ∈ rows := Finset.mem_filter.mpr ⟨Finset.mem_univ r, z, hz⟩
  exact (not_le_of_gt hr) (Finset.min'_le _ _ hmem)

private theorem two_le_budget (hm : 4 ≤ m) {f : Fin m × Fin n → κ}
    (hd : ∀ v, 2 ≤ (sameColourNeighbours (cylinder m n) f v).card)
    (c : κ) (hc : ∃ v, f v = c) :
    2 ≤ budget f c univ := by
  classical
  obtain ⟨y, hy, hmin⟩ := lowest_row c hc
  by_cases h : ∃ z : Fin m, f (z, y) ≠ c
  · obtain ⟨r, hr, hycard, hrcard⟩ := bottom_two_rows hm hy h hmin hd
    have hne : y ≠ r := by
      intro he
      have := congrArg Fin.val he
      omega
    have hsub : ({y, r} : Finset (Fin n)) ⊆ univ := Finset.subset_univ _
    have hb := Finset.sum_le_sum_of_subset hsub (f := fun j => (slice f c j).card / 2)
    rw [Finset.sum_pair hne] at hb
    change 2 ≤ ∑ j : Fin n, (slice f c j).card / 2
    omega
  · push Not at h
    have hs : slice f c y = univ := by ext x; simp [mem_slice, h]
    have hb := Finset.single_le_sum
      (f := fun j => (slice f c j).card / 2) (fun j _ => Nat.zero_le _)
      (Finset.mem_univ y)
    rw [hs, Finset.card_univ, Fintype.card_fin] at hb
    change 2 ≤ ∑ j : Fin n, (slice f c j).card / 2
    omega

private def oddRows (t : ℕ) : Finset (Fin (2 * t + 1)) :=
  univ.map ⟨fun i : Fin t => ⟨2 * i.val + 1, by have := i.isLt; omega⟩,
    fun i j h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩

private theorem mem_oddRows {t : ℕ} (y : Fin (2 * t + 1)) :
    y ∈ oddRows t ↔ y.val % 2 = 1 := by
  rw [oddRows, Finset.mem_map]
  constructor
  · rintro ⟨i, _, hi⟩
    have h := congrArg Fin.val hi
    change 2 * i.val + 1 = y.val at h
    omega
  · intro hy
    let i : Fin t := ⟨y.val / 2, by have := y.isLt; omega⟩
    exact ⟨i, Finset.mem_univ i, Fin.ext (by change 2 * (y.val / 2) + 1 = y.val; omega)⟩

private theorem odd_budget_pos {t : ℕ} (hm : 4 ≤ m) {f : Fin m × Fin (2 * t + 1) → κ}
    (hd : ∀ v, 2 ≤ (sameColourNeighbours (cylinder m (2 * t + 1)) f v).card)
    (c : κ) (hc : ∃ v, f v = c)
    (hproper : ∀ y : Fin (2 * t + 1), ∃ z : Fin m, f (z, y) ≠ c) :
    1 ≤ budget f c (oddRows t) := by
  obtain ⟨y, hy, hmin⟩ := lowest_row c hc
  obtain ⟨r, hr, hycard, hrcard⟩ := bottom_two_rows hm hy (hproper y) hmin hd
  have hone : ∃ j ∈ oddRows t, 2 ≤ (slice f c j).card := by
    by_cases h : y.val % 2 = 1
    · exact ⟨y, (mem_oddRows y).mpr h, hycard⟩
    · exact ⟨r, (mem_oddRows r).mpr (by omega), hrcard⟩
  obtain ⟨j, hj, hjcard⟩ := hone
  have hb := Finset.single_le_sum
    (f := fun i => (slice f c i).card / 2) (fun i _ => Nat.zero_le _) hj
  change 1 ≤ ∑ i ∈ oddRows t, (slice f c i).card / 2
  omega

private theorem sum_budgets_le [Fintype κ] (f : Fin m × Fin n → κ)
    (rows : Finset (Fin n)) :
    ∑ c : κ, budget f c rows ≤ rows.card * (m / 2) := by
  have row_bound (y : Fin n) : ∑ c : κ, (slice f c y).card / 2 ≤ m / 2 := by
    have hcover : ∑ c : κ, (slice f c y).card = m := by
      simpa only [slice, Finset.card_univ, Fintype.card_fin] using
        (Finset.card_eq_sum_card_fiberwise (f := fun x : Fin m => f (x, y))
          (t := (univ : Finset κ)) (s := univ) (fun x _ => Finset.mem_univ (f (x, y)))).symm
    have htwo : 2 * (∑ c : κ, (slice f c y).card / 2) ≤ m := by
      rw [Finset.mul_sum]
      calc
        (∑ c : κ, 2 * ((slice f c y).card / 2)) ≤ ∑ c : κ, (slice f c y).card :=
          Finset.sum_le_sum fun c _ => by omega
        _ = m := hcover
    omega
  simp only [budget]
  rw [Finset.sum_comm]
  calc
    (∑ y ∈ rows, ∑ c : κ, (slice f c y).card / 2) ≤ ∑ _y ∈ rows, m / 2 :=
      Finset.sum_le_sum fun y _ => row_bound y
    _ = rows.card * (m / 2) := by simp

private theorem majority_upper {t k : ℕ} (hm : 4 ≤ m) (ht : 1 ≤ t)
    {f : Fin m × Fin (2 * t + 1) → Fin k} (hs : Function.Surjective f)
    (hf : IsMajority (cylinder m (2 * t + 1)) f) :
    k ≤ 1 + t * (m / 2) := by
  classical
  have hd := (majority_iff_two hm (by omega) f).mp hf
  by_cases hfull : ∃ c : Fin k, ∃ y : Fin (2 * t + 1), ∀ x : Fin m, f (x, y) = c
  · obtain ⟨c, y, hy⟩ := hfull
    have hslice : slice f c y = univ := by ext x; simp [mem_slice, hy]
    have hlarge : m / 2 ≤ budget f c univ := by
      have hb := Finset.single_le_sum
        (f := fun j => (slice f c j).card / 2) (fun j _ => Nat.zero_le _)
        (Finset.mem_univ y)
      simpa only [budget, hslice, Finset.card_univ, Fintype.card_fin] using hb
    have hrest : (k - 1) * 2 ≤
        ∑ d ∈ (univ : Finset (Fin k)).erase c, budget f d univ := by
      have hb := Finset.sum_le_sum
        (s := (univ : Finset (Fin k)).erase c) (f := fun _ => 2)
        (g := fun d => budget f d univ) (fun d _ => two_le_budget hm hd d (hs d))
      simpa only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, Finset.card_erase_of_mem (Finset.mem_univ c),
        Finset.card_univ, Fintype.card_fin] using hb
    have htotal := sum_budgets_le f (univ : Finset (Fin (2 * t + 1)))
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ c),
      Finset.card_univ, Fintype.card_fin, Nat.add_mul, Nat.mul_assoc, Nat.one_mul] at htotal
    omega
  · push Not at hfull
    have hl : k ≤ ∑ c : Fin k, budget f c (oddRows t) := by
      simpa using (Finset.sum_le_sum (s := (univ : Finset (Fin k))) (f := fun _ => 1)
        (g := fun c => budget f c (oddRows t)) (fun c _ => odd_budget_pos hm hd c (hs c) (hfull c)))
    have hu := sum_budgets_le f (oddRows t)
    have hcard : (oddRows t).card = t := by
      simp [oddRows]
    rw [hcard] at hu
    omega

private def blockColumn (hm : 4 ≤ m) (x : Fin m) : Fin (m / 2) :=
  ⟨min (x.val / 2) (m / 2 - 1), by omega⟩

/-- The final row has its own colour. Every other colour labels a row pair and a
column interval. The last interval absorbs a leftover column when the width is odd. -/
def pairedColouring (hm : 4 ≤ m) (t : ℕ) (v : Fin m × Fin (2 * t + 1)) :
    Option (Fin t × Fin (m / 2)) :=
  if h : v.2.val / 2 < t then some (⟨v.2.val / 2, h⟩, blockColumn hm v.1) else none

private theorem paired_surjective (hm : 4 ≤ m) (t : ℕ) :
    Function.Surjective (pairedColouring hm t) := by
  intro c
  cases c with
  | none =>
    refine ⟨(⟨0, by omega⟩, ⟨2 * t, by omega⟩), ?_⟩
    have h : ¬ (2 * t) / 2 < t := by omega
    exact dite_eq_right h
  | some pair =>
    obtain ⟨i, j⟩ := pair
    have hi := i.isLt
    have hj := j.isLt
    let r : Fin (2 * t + 1) := ⟨2 * i.val, by omega⟩
    let x : Fin m := ⟨2 * j.val, by omega⟩
    have hquot : r.val / 2 = i.val := by change (2 * i.val) / 2 = i.val; omega
    have hrow : r.val / 2 < t := hquot ▸ hi
    refine ⟨(x, r), ?_⟩
    unfold pairedColouring
    rw [dite_eq_left hrow]
    congr 1
    apply Prod.ext
    · exact Fin.ext hquot
    · apply Fin.ext
      change min ((2 * j.val) / 2) (m / 2 - 1) = j.val
      omega

private theorem blockColumn_neighbour (hm : 4 ≤ m) (x : Fin m) :
    ∃ z : Fin m, (cycleGraph m).Adj x z ∧ blockColumn hm z = blockColumn hm x := by
  have hx := x.isLt
  have adjacent (z : Fin m) (hz : x.val + 1 = z.val ∨ z.val + 1 = x.val) :
      (cycleGraph m).Adj x z := pathGraph_le_cycleGraph (pathGraph_adj.mpr hz)
  by_cases h : x.val % 2 = 1 ∨ x.val + 1 = m
  · let z : Fin m := ⟨x.val - 1, by omega⟩
    refine ⟨z, adjacent z (Or.inr (by change x.val - 1 + 1 = x.val; omega)), ?_⟩
    apply Fin.ext
    change min ((x.val - 1) / 2) (m / 2 - 1) = min (x.val / 2) (m / 2 - 1)
    omega
  · let z : Fin m := ⟨x.val + 1, by omega⟩
    refine ⟨z, adjacent z (Or.inl rfl), ?_⟩
    apply Fin.ext
    change min ((x.val + 1) / 2) (m / 2 - 1) = min (x.val / 2) (m / 2 - 1)
    omega

private theorem paired_majority (hm : 4 ≤ m) {t : ℕ} (ht : 1 ≤ t) :
    IsMajority (cylinder m (2 * t + 1)) (pairedColouring hm t) := by
  apply (majority_iff_two hm (by omega) _).mpr
  rintro ⟨x, y⟩
  apply Finset.one_lt_card.mpr
  by_cases hy : y.val / 2 < t
  · obtain ⟨z, hz, hzcol⟩ := blockColumn_neighbour hm x
    have alt : ∃ r : Fin (2 * t + 1), (pathGraph (2 * t + 1)).Adj y r ∧
        r.val / 2 = y.val / 2 := by
      by_cases h : y.val % 2 = 0
      · refine ⟨⟨y.val + 1, by omega⟩, pathGraph_adj.mpr (Or.inl rfl), ?_⟩
        change (y.val + 1) / 2 = y.val / 2
        omega
      · refine ⟨⟨y.val - 1, by have := y.isLt; omega⟩, pathGraph_adj.mpr (Or.inr ?_), ?_⟩
        · change y.val - 1 + 1 = y.val
          omega
        · change (y.val - 1) / 2 = y.val / 2
          omega
    obtain ⟨r, hr, hrow⟩ := alt
    have hrc : r.val / 2 < t := hrow ▸ hy
    refine ⟨(z, y), mem_sameColourNeighbours.mpr ⟨boxProd_adj_left.mpr hz, ?_⟩,
      (x, r), mem_sameColourNeighbours.mpr ⟨boxProd_adj_right.mpr hr, ?_⟩, ?_⟩
    · unfold pairedColouring
      rw [dite_eq_left hy, dite_eq_left hy]
      exact congrArg (fun c => some ((⟨y.val / 2, hy⟩ : Fin t), c)) hzcol
    · unfold pairedColouring
      rw [dite_eq_left hrc, dite_eq_left hy]
      exact congrArg (fun i => some (i, blockColumn hm x)) (Fin.ext hrow)
    · intro h
      exact (cycleGraph m).ne_of_adj hz (congrArg Prod.fst h).symm
  · have hcard : 1 < ((cycleGraph m).neighborFinset x).card := by
      change 1 < (cycleGraph m).degree x
      rw [cycle_degree hm]
      decide
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard
    refine ⟨(a, y), mem_sameColourNeighbours.mpr ⟨boxProd_adj_left.mpr
      ((SimpleGraph.mem_neighborFinset _ _ _).mp ha), ?_⟩,
      (b, y), mem_sameColourNeighbours.mpr ⟨boxProd_adj_left.mpr
      ((SimpleGraph.mem_neighborFinset _ _ _).mp hb), ?_⟩, ?_⟩
    · simp [pairedColouring, hy]
    · simp [pairedColouring, hy]
    · exact fun h => hab (congrArg Prod.fst h)

private theorem majority_transport {G : SimpleGraph V} [DecidableRel G.Adj]
    {τ : Type*} [DecidableEq τ] (e : κ ≃ τ) {f : V → κ} (hf : IsMajority G f) :
    IsMajority G (e ∘ f) := by
  intro v
  have heq : sameColourNeighbours G (e ∘ f) v = sameColourNeighbours G f v := by
    ext w
    simp [mem_sameColourNeighbours]
  rw [heq]
  exact hf v

/-- Lu's majority C-chromatic number on every cylinder of odd height at least three. -/
theorem oddCylinderNumber_eq (m t : ℕ) (hm : 4 ≤ m) (ht : 1 ≤ t) :
    oddCylinderNumber m t = 1 + t * (m / 2) := by
  classical
  let palette := Option (Fin t × Fin (m / 2))
  have hcard : Fintype.card palette = 1 + t * (m / 2) := by
    simp [palette, Fintype.card_prod, Nat.add_comm]
  let e : palette ≃ Fin (1 + t * (m / 2)) :=
    (Fintype.equivFin palette).trans (finCongr hcard)
  let S := {k : ℕ | ∃ f : Fin m × Fin (2 * t + 1) → Fin k, Function.Surjective f ∧
    IsMajority (cylinder m (2 * t + 1)) f}
  have hmem : 1 + t * (m / 2) ∈ S :=
    ⟨e ∘ pairedColouring hm t, e.surjective.comp (paired_surjective hm t),
      majority_transport e (paired_majority hm ht)⟩
  have hub : ∀ k ∈ S, k ≤ 1 + t * (m / 2) := by
    rintro k ⟨f, hs, hf⟩
    exact majority_upper hm ht hs hf
  change sSup S = 1 + t * (m / 2)
  exact le_antisymm (csSup_le ⟨_, hmem⟩ hub) (le_csSup ⟨_, hub⟩ hmem)

end D5.S3.Combinatorics.Graph.Products.OddCylinderMajority
