/- GID: D5/S3/Combinatorics/Graph/LadderCut/FourDeletionColumns
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/LadderCut/FourDeletionColumns
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact projection of cyclic ladder components to surviving columns. -/

import D5.S3.Combinatorics.Graph.LadderCut.BipartiteLadderRows

/-! Contracting the surviving rung in each occupied column preserves the
components of a circular or Möbius ladder after vertex deletion. -/

set_option autoImplicit false

namespace BipartiteLadder

variable {n : ℕ} [NeZero n]

/-- The surviving vertices in physical rail coordinates. -/
abbrev RowSurvivor (d : Finset (Vertex n)) := {v : Vertex n // v ∉ d}

/-- A column is occupied when it has at least one surviving vertex. -/
def columnOccupied (d : Finset (Vertex n)) (i : Fin n) : Prop :=
  ∃ b : Bool, (i, b) ∉ d

/-- The occupied columns after deletion. -/
abbrev OccupiedColumn (d : Finset (Vertex n)) := {i : Fin n // columnOccupied d i}

/-- Project a surviving vertex onto its occupied column. -/
def survivorColumn {d : Finset (Vertex n)} (v : RowSurvivor d) : OccupiedColumn d :=
  ⟨v.val.1, ⟨v.val.2, v.property⟩⟩

omit [NeZero n] in
private theorem survivorColumn_surjective (d : Finset (Vertex n)) :
    Function.Surjective (survivorColumn (d := d)) := by
  rintro ⟨i, b, hb⟩
  exact ⟨⟨(i, b), hb⟩, rfl⟩

/-- The graph between surviving vertices of the physical ladder. -/
abbrev rowSurvivorGraph (twisted : Bool) (hn : 2 ≤ n) (d : Finset (Vertex n)) :
    SimpleGraph (RowSurvivor d) :=
  (rowGraph n twisted hn).induce {v | v ∉ d}

/-- Two distinct occupied columns are adjacent when a rail edge survives
between them. -/
def survivorColumnGraph (twisted : Bool) (hn : 2 ≤ n) (d : Finset (Vertex n)) :
    SimpleGraph (OccupiedColumn d) :=
  (rowSurvivorGraph twisted hn d).map survivorColumn

private theorem row_reachable_of_same_column (twisted : Bool) (hn : 2 ≤ n)
    {d : Finset (Vertex n)} (u v : RowSurvivor d) (h : survivorColumn u = survivorColumn v) :
    (rowSurvivorGraph twisted hn d).Reachable u v := by
  rcases u with ⟨⟨i, b⟩, hb⟩
  rcases v with ⟨⟨j, c⟩, hc⟩
  have hij : i = j := congrArg Subtype.val h
  subst j
  by_cases hbc : b = c
  · subst c
    exact .rfl
  · have hc' : c = !b := by cases b <;> cases c <;> simp_all
    exact SimpleGraph.Adj.reachable (G := rowSurvivorGraph twisted hn d) (Or.inl ⟨rfl, hc'⟩)

/-- Projection preserves and reflects reachability for every deletion set. -/
theorem row_reachable_iff_column_reachable (twisted : Bool) (hn : 2 ≤ n)
    {d : Finset (Vertex n)} (u v : RowSurvivor d) :
    (rowSurvivorGraph twisted hn d).Reachable u v ↔
      (survivorColumnGraph twisted hn d).Reachable (survivorColumn u) (survivorColumn v) := by
  let R := rowSurvivorGraph twisted hn d
  let C := survivorColumnGraph twisted hn d
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => exact .rfl
    | @cons a b c hab _ ih =>
      by_cases h : survivorColumn a = survivorColumn b
      · simpa only [h] using ih
      · exact (SimpleGraph.map_adj_apply' (G := R) hab h).reachable.trans ih
  · have lift {i j : OccupiedColumn d} (w : C.Walk i j) :
        ∀ a b : RowSurvivor d, survivorColumn a = i → survivorColumn b = j →
          R.Reachable a b := by
      induction w with
      | nil =>
        intro a b ha hb
        exact row_reachable_of_same_column twisted hn a b (ha.trans hb.symm)
      | cons hij _ ih =>
        intro a b ha hb
        obtain ⟨_, x, y, hxy, hx, hy⟩ := (SimpleGraph.map_adj' survivorColumn R _ _).mp hij
        exact (row_reachable_of_same_column twisted hn a x (ha.trans hx.symm)).trans
          (hxy.reachable.trans (ih y b hy hb))
    rintro ⟨w⟩
    exact lift w u v rfl rfl

/-- Each ladder component maps to exactly one component of the graph of
occupied columns, and every column component is attained. -/
noncomputable def rowComponentEquivColumn (twisted : Bool) (hn : 2 ≤ n)
    (d : Finset (Vertex n)) :
    (rowSurvivorGraph twisted hn d).ConnectedComponent ≃
      (survivorColumnGraph twisted hn d).ConnectedComponent := by
  let R := rowSurvivorGraph twisted hn d
  let C := survivorColumnGraph twisted hn d
  let p : R.ConnectedComponent → C.ConnectedComponent :=
    Quot.map survivorColumn (fun a b h => (row_reachable_iff_column_reachable twisted hn a b).mp h)
  apply Equiv.ofBijective p
  constructor
  · intro a b
    induction a, b using SimpleGraph.ConnectedComponent.ind₂ with
    | h u v =>
      intro h
      apply SimpleGraph.ConnectedComponent.sound
      exact (row_reachable_iff_column_reachable twisted hn u v).mpr
        (SimpleGraph.ConnectedComponent.exact h)
  · intro c
    induction c using SimpleGraph.ConnectedComponent.ind with
    | h i =>
      obtain ⟨v, hv⟩ := survivorColumn_surjective d i
      exact ⟨R.connectedComponentMk v, congrArg C.connectedComponentMk hv⟩

/-- The component equivalence sends a vertex component to the component of
its occupied column. -/
@[simp] theorem rowComponentEquivColumn_mk (twisted : Bool) (hn : 2 ≤ n)
    (d : Finset (Vertex n)) (v : RowSurvivor d) :
    rowComponentEquivColumn twisted hn d ((rowSurvivorGraph twisted hn d).connectedComponentMk v) =
      (survivorColumnGraph twisted hn d).connectedComponentMk (survivorColumn v) :=
  rfl

/-- Connectivity, including nonemptiness, is equivalent in the two graphs. -/
theorem row_connected_iff_column_connected (twisted : Bool) (hn : 2 ≤ n)
    (d : Finset (Vertex n)) :
    (rowSurvivorGraph twisted hn d).Connected ↔ (survivorColumnGraph twisted hn d).Connected := by
  rw [SimpleGraph.connected_iff, SimpleGraph.connected_iff]
  constructor
  · rintro ⟨hp, ⟨v⟩⟩
    refine ⟨?_, ⟨survivorColumn v⟩⟩
    intro i j
    obtain ⟨a, rfl⟩ := survivorColumn_surjective d i
    obtain ⟨b, rfl⟩ := survivorColumn_surjective d j
    exact (row_reachable_iff_column_reachable twisted hn a b).mp (hp a b)
  · rintro ⟨hp, ⟨i⟩⟩
    obtain ⟨v, _⟩ := survivorColumn_surjective d i
    exact ⟨fun a b => (row_reachable_iff_column_reachable twisted hn a b).mpr
      (hp (survivorColumn a) (survivorColumn b)), ⟨v⟩⟩

/-- The forward boundary of a column retains at least one rail edge. -/
def railJoined (twisted : Bool) (hn : 2 ≤ n) (d : Finset (Vertex n)) (i : Fin n) : Prop :=
  ∃ b c : Bool, (i, b) ∉ d ∧ (next i, c) ∉ d ∧
    (rowGraph n twisted hn).Adj (i, b) (next i, c)

/-- The projected graph is the cycle of columns restricted to occupied
columns and surviving rail boundaries. -/
theorem survivorColumnGraph_adj_iff (twisted : Bool) (hn : 2 ≤ n)
    {d : Finset (Vertex n)} (i j : OccupiedColumn d) :
    (survivorColumnGraph twisted hn d).Adj i j ↔
      (j.val = next i.val ∧ railJoined twisted hn d i.val) ∨
      (i.val = next j.val ∧ railJoined twisted hn d j.val) := by
  let R := rowSurvivorGraph twisted hn d
  rw [survivorColumnGraph, SimpleGraph.map_adj']
  constructor
  · rintro ⟨hne, ⟨⟨a, b⟩, hb⟩, ⟨⟨a', c⟩, hc⟩, h, hi, hj⟩
    have ha : a = i.val := congrArg Subtype.val hi
    have ha' : a' = j.val := congrArg Subtype.val hj
    subst a
    subst a'
    have h' : (rowGraph n twisted hn).Adj (i.val, b) (j.val, c) := h
    rcases h' with ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩
    · exact (hne (Subtype.ext he.symm)).elim
    · exact Or.inl ⟨he, b, c, hb, he ▸ hc, he ▸ h⟩
    · have hs := SimpleGraph.Adj.symm (G := rowGraph n twisted hn) h
      exact Or.inr ⟨he, c, b, hc, he ▸ hb, he ▸ hs⟩
  · have forward (a b : OccupiedColumn d) (h : b.val = next a.val)
        (hj : railJoined twisted hn d a.val) :
        ∃ u v : RowSurvivor d, R.Adj u v ∧ survivorColumn u = a ∧ survivorColumn v = b := by
      obtain ⟨x, y, hx, hy, hxy⟩ := hj
      exact ⟨⟨(a.val, x), hx⟩, ⟨(next a.val, y), hy⟩, hxy,
        Subtype.ext rfl, Subtype.ext h.symm⟩
    rintro (⟨he, hj⟩ | ⟨he, hj⟩)
    · exact ⟨fun h => next_ne hn i.val (he.symm.trans (congrArg Subtype.val h).symm),
        forward i j he hj⟩
    · obtain ⟨u, v, h, hu, hv⟩ := forward j i he hj
      exact ⟨fun h => next_ne hn j.val (he.symm.trans (congrArg Subtype.val h)),
        v, u, h.symm, hv, hu⟩

private theorem next_add_origin (i o : Fin n) : next (i + o) = next i + o := by
  simp only [next, add_right_comm]

private theorem next_sub_origin (i o : Fin n) : next (i - o) = next i - o := by
  simp only [next, sub_eq_add_neg, add_right_comm]

private theorem next_val_of_step {i : Fin n} (hi : i.val + 1 < n) :
    (next i).val = i.val + 1 := by
  rcases next_index i with h | h
  · exact h
  · omega

/-- Every intact forward column interval gives a walk between its endpoints. -/
private theorem column_reachable_of_interval (twisted : Bool) (hn : 2 ≤ n)
    {d : Finset (Vertex n)} (origin : Fin n) (a b : OccupiedColumn d)
    (hab : (a.val - origin).val ≤ (b.val - origin).val)
    (hlink : ∀ i : Fin n, (a.val - origin).val ≤ i.val →
      i.val < (b.val - origin).val → railJoined twisted hn d (i + origin)) :
    (survivorColumnGraph twisted hn d).Reachable a b := by
  generalize hk : (b.val - origin).val = k at hab hlink
  induction k generalizing b with
  | zero =>
    have he : a.val - origin = b.val - origin := Fin.ext (by omega)
    have e : a = b := Subtype.ext (sub_left_injective he)
    subst b
    exact .rfl
  | succ k ih =>
    by_cases he : (a.val - origin).val = k + 1
    · have e : a = b := Subtype.ext (sub_left_injective (Fin.ext (he.trans hk.symm)))
      subst b
      exact .rfl
    · let i : Fin n := ⟨k, by have := (b.val - origin).isLt; omega⟩
      have hi : i.val + 1 < n := by have := (b.val - origin).isLt; change k + 1 < n; omega
      obtain ⟨x, y, hx, hy, hxy⟩ := hlink i (by change _ ≤ k; omega) (by simp [i])
      let c : OccupiedColumn d := ⟨i + origin, x, hx⟩
      have hc : (c.val - origin).val = k := by simp [c, i]
      have hb : b.val = next c.val := by
        have h : b.val - origin = next i := Fin.ext (hk.trans (next_val_of_step hi).symm)
        simpa only [c, next_add_origin] using (sub_eq_iff_eq_add.mp h)
      exact (ih c hc (by omega) (fun j hj hj' => hlink j hj (by omega))).trans
        ((survivorColumnGraph_adj_iff twisted hn c b).mpr
          (Or.inl ⟨hb, x, y, hx, hy, hxy⟩)).reachable

/-- After opening the cyclic column order at a missing boundary, two occupied
columns are in the same component exactly when the intervening boundaries
all retain rail edges. -/
theorem column_reachable_iff_interval_of_missing_boundary (twisted : Bool) (hn : 2 ≤ n)
    {d : Finset (Vertex n)} (origin : Fin n)
    (hmissing : ¬ railJoined twisted hn d (prev origin)) (a b : OccupiedColumn d)
    (hab : (a.val - origin).val ≤ (b.val - origin).val) :
    (survivorColumnGraph twisted hn d).Reachable a b ↔
      ∀ i : Fin n, (a.val - origin).val ≤ i.val →
        i.val < (b.val - origin).val → railJoined twisted hn d (i + origin) := by
  classical
  refine ⟨?_, column_reachable_of_interval twisted hn origin a b hab⟩
  intro hreach i hai hib
  by_contra hi
  let side (v : OccupiedColumn d) : Prop := (v.val - origin).val ≤ i.val
  have forward (u v : OccupiedColumn d) (hnxt : v.val = next u.val)
      (hlink : railJoined twisted hn d u.val) : side u ↔ side v := by
    have hrot : v.val - origin = next (u.val - origin) := by
      rw [hnxt, next_sub_origin]
    rcases next_index (u.val - origin) with hs | ⟨_, hs⟩
    · rw [← hrot] at hs
      have hne : (u.val - origin).val ≠ i.val := by
        intro h
        have he : u.val - origin = i := Fin.ext h
        exact hi ((sub_eq_iff_eq_add.mp he) ▸ hlink)
      change (u.val - origin).val ≤ i.val ↔ (v.val - origin).val ≤ i.val
      omega
    · have he : u.val - origin = prev origin - origin := by
        have hz : next (prev origin - origin) = 0 := by
          rw [next_sub_origin, next_prev, sub_self]
        have ht := next_index (prev origin - origin)
        rw [hz, Fin.val_zero] at ht
        apply Fin.ext
        omega
      exact (hmissing (sub_left_injective he ▸ hlink)).elim
  have edge (u v : OccupiedColumn d) (h : (survivorColumnGraph twisted hn d).Adj u v) :
      side u ↔ side v := by
    rcases (survivorColumnGraph_adj_iff twisted hn u v).mp h with ⟨hnxt, hlink⟩ | ⟨hnxt, hlink⟩
    · exact forward u v hnxt hlink
    · exact (forward v u hnxt hlink).symm
  obtain ⟨walk⟩ := hreach
  have transport {u v : OccupiedColumn d}
      (w : (survivorColumnGraph twisted hn d).Walk u v) : side u ↔ side v := by
    induction w with
    | nil => rfl
    | cons h _ ih => exact (edge _ _ h).trans ih
  exact (Nat.not_le.mpr hib) ((transport walk).mp hai)

/-- With every column occupied, the ladder disconnects exactly when two
distinct forward boundaries lose both rail edges. -/
theorem row_not_connected_iff_two_missing_boundaries_of_all_occupied
    (twisted : Bool) (hn : 2 ≤ n) (d : Finset (Vertex n))
    (hocc : ∀ i, columnOccupied d i) :
    ¬ (rowSurvivorGraph twisted hn d).Connected ↔
      ∃ i j : Fin n, i ≠ j ∧ ¬ railJoined twisted hn d i ∧ ¬ railJoined twisted hn d j := by
  classical
  rw [row_connected_iff_column_connected]
  let col (i : Fin n) : OccupiedColumn d := ⟨i, hocc i⟩
  have coord_end (i : Fin n) : (i - next i).val + 1 = n := by
    have hz : next (i - next i) = 0 := by rw [next_sub_origin, sub_self]
    have h := next_index (i - next i)
    rw [hz, Fin.val_zero] at h
    omega
  constructor
  · intro hdis
    by_contra hnopair
    let cut : Fin n := if h : ∃ i, ¬ railJoined twisted hn d i then h.choose else 0
    have hjoin (j : Fin n) (hj : j ≠ cut) : railJoined twisted hn d j := by
      by_contra hnoj
      have hsome : ∃ i, ¬ railJoined twisted hn d i := ⟨j, hnoj⟩
      have hnoc : ¬ railJoined twisted hn d cut := by
        simpa only [cut, dite_eq_left hsome] using hsome.choose_spec
      exact hnopair ⟨j, cut, hj, hnoj, hnoc⟩
    let origin := next cut
    have interval (a b : OccupiedColumn d)
        (hab : (a.val - origin).val ≤ (b.val - origin).val) :
        (survivorColumnGraph twisted hn d).Reachable a b := by
      apply column_reachable_of_interval twisted hn origin a b hab
      intro j _ hj
      apply hjoin
      intro he
      have he' : j = cut - origin := eq_sub_of_add_eq he
      have ht := coord_end cut
      have hb := (b.val - origin).isLt
      change (cut - origin).val + 1 = n at ht
      rw [he'] at hj
      omega
    apply hdis
    refine (SimpleGraph.connected_iff _).mpr ⟨?_, ⟨col 0⟩⟩
    intro a b
    by_cases hab : (a.val - origin).val ≤ (b.val - origin).val
    · exact interval a b hab
    · exact (interval b a (by omega)).symm
  · rintro ⟨i, j, hij, hi, hj⟩ hconn
    let origin := next i
    have hmissing : ¬ railJoined twisted hn d (prev origin) := by
      simpa [origin, prev, next] using hi
    have hreach := hconn.preconnected (col origin) (col i)
    have hab : ((col origin).val - origin).val ≤ ((col i).val - origin).val := by
      simp [col]
    have hall := (column_reachable_iff_interval_of_missing_boundary
      twisted hn origin hmissing (col origin) (col i) hab).mp hreach
    have hjlt : (j - origin).val < ((col i).val - origin).val := by
      change (j - origin).val < (i - origin).val
      have hnval : (i - origin).val + 1 = n := coord_end i
      have hjval := (j - origin).isLt
      have hne : (j - origin).val ≠ (i - origin).val :=
        fun h => hij (sub_left_injective (Fin.ext h)).symm
      omega
    have hzero : ((col origin).val - origin).val ≤ (j - origin).val := by simp [col]
    exact hj (by simpa only [sub_add_cancel] using hall (j - origin) hzero hjlt)

/-- With one empty column, the remaining path disconnects exactly when an
interior forward boundary loses both rail edges. -/
theorem row_not_connected_iff_missing_boundary_of_one_empty
    (twisted : Bool) (hn : 3 ≤ n) (d : Finset (Vertex n)) (empty : Fin n)
    (he : ¬ columnOccupied d empty) (hocc : ∀ i, i ≠ empty → columnOccupied d i) :
    ¬ (rowSurvivorGraph twisted (by omega) d).Connected ↔
      ∃ i : Fin n, i ≠ empty ∧ next i ≠ empty ∧
        ¬ railJoined twisted (by omega) d i := by
  classical
  rw [row_connected_iff_column_connected]
  have hn₂ : 2 ≤ n := by omega
  have hmissing : ¬ railJoined twisted hn₂ d (prev empty) := by
    rintro ⟨_, c, _, hc, _⟩
    exact he ⟨c, by simpa only [next_prev] using hc⟩
  have pos (v : OccupiedColumn d) : 0 < (v.val - empty).val := by
    have hne : v.val ≠ empty := fun h => he (h ▸ v.property)
    have hz : v.val - empty ≠ 0 := sub_ne_zero.mpr hne
    have hnz : (v.val - empty).val ≠ 0 := fun h => hz (Fin.ext (by simpa using h))
    omega
  let first : OccupiedColumn d := ⟨next empty, hocc _ (next_ne hn₂ _)⟩
  let last : OccupiedColumn d := ⟨prev empty, hocc _ (prev_ne hn₂ _)⟩
  have hfirst : (first.val - empty).val = 1 := by
    change (next empty - empty).val = 1
    simp [next, add_comm empty, Fin.val_one, Nat.mod_eq_of_lt (show 1 < n by omega)]
  have hlast : (last.val - empty).val + 1 = n := by
    have hzero : next (prev empty - empty) = 0 := by
      rw [next_sub_origin, next_prev, sub_self]
    have h := next_index (prev empty - empty)
    rw [hzero, Fin.val_zero] at h
    change (prev empty - empty).val + 1 = n
    omega
  constructor
  · intro hdis
    by_contra hno
    apply hdis
    refine (SimpleGraph.connected_iff _).mpr ⟨?_, ⟨first⟩⟩
    have interval (a b : OccupiedColumn d)
        (hab : (a.val - empty).val ≤ (b.val - empty).val) :
        (survivorColumnGraph twisted hn₂ d).Reachable a b := by
      apply column_reachable_of_interval twisted hn₂ empty a b hab
      intro j ha hb
      have hjpos := pos a
      have hjlt := (b.val - empty).isLt
      have ne₁ : j + empty ≠ empty := by
        intro h
        have hz : j = 0 := eq_sub_of_add_eq h |>.trans (sub_self empty)
        rw [hz, Fin.val_zero] at ha
        omega
      have ne₂ : next (j + empty) ≠ empty := by
        intro h
        have hz : next j = 0 := by
          rw [next_add_origin] at h
          exact (eq_sub_of_add_eq h).trans (sub_self empty)
        have hs := next_val_of_step (i := j) (by omega)
        rw [hz, Fin.val_zero] at hs
        omega
      by_contra h
      exact hno ⟨_, ne₁, ne₂, h⟩
    intro a b
    by_cases hab : (a.val - empty).val ≤ (b.val - empty).val
    · exact interval a b hab
    · exact (interval b a (by omega)).symm
  · rintro ⟨i, hi, hni, hj⟩ hconn
    have hab : (first.val - empty).val ≤ (last.val - empty).val := by omega
    have hall := (column_reachable_iff_interval_of_missing_boundary twisted hn₂ empty
      hmissing first last hab).mp (hconn.preconnected first last)
    have hpos := pos (⟨i, hocc i hi⟩ : OccupiedColumn d)
    change 0 < (i - empty).val at hpos
    have hs : (i - empty).val < (last.val - empty).val := by
      have hb := (i - empty).isLt
      rcases next_index (i - empty) with hs | ⟨hz, _⟩
      · have ht := (next (i - empty)).isLt
        omega
      · have hz' : next (i - empty) = 0 := Fin.ext (by simpa using hz)
        rw [next_sub_origin] at hz'
        exact (hni (sub_eq_zero.mp hz')).elim
    exact hj (by simpa only [sub_add_cancel] using hall (i - empty) (by omega) hs)

/-- The rail at the next column matched to the given rail. The seam of the
Möbius ladder flips the rail. -/
def nextRail (twisted : Bool) (i : Fin n) (b : Bool) : Bool :=
  if i.val + 1 = n ∧ twisted = true then !b else b

omit [NeZero n] in
private theorem nextRail_involutive (twisted : Bool) (i : Fin n) :
    Function.Involutive (nextRail twisted i) := by
  intro b
  by_cases h : i.val + 1 = n ∧ twisted = true <;> simp [nextRail, h]

private theorem next_next_ne_self (hn : 3 ≤ n) (i : Fin n) : next (next i) ≠ i := by
  intro h
  have h₁ := next_index i
  have h₂ := next_index (next i)
  rw [h] at h₂
  omega

private theorem row_adj_next_iff (twisted : Bool) (hn : 3 ≤ n) (i : Fin n) (b c : Bool) :
    (rowGraph n twisted (by omega)).Adj (i, b) (next i, c) ↔ c = nextRail twisted i b := by
  change (next i = i ∧ c = !b) ∨
    (next i = next i ∧ c = nextRail twisted i b) ∨
    (i = next (next i) ∧ b = nextRail twisted (next i) c) ↔ _
  simp [next_ne (by omega : 2 ≤ n) i, Ne.symm (next_next_ne_self hn i)]

private theorem railJoined_of_full_left (twisted : Bool) (hn : 3 ≤ n)
    {d : Finset (Vertex n)} {i : Fin n} (hfull : ∀ b : Bool, (i, b) ∉ d)
    (hright : columnOccupied d (next i)) : railJoined twisted (by omega) d i := by
  obtain ⟨c, hc⟩ := hright
  exact ⟨nextRail twisted i c, c, hfull _, hc,
    (row_adj_next_iff twisted hn i _ _).mpr (nextRail_involutive twisted i c).symm⟩

private theorem railJoined_of_full_right (twisted : Bool) (hn : 3 ≤ n)
    {d : Finset (Vertex n)} {i : Fin n} (hleft : columnOccupied d i)
    (hfull : ∀ c : Bool, (next i, c) ∉ d) : railJoined twisted (by omega) d i := by
  obtain ⟨b, hb⟩ := hleft
  exact ⟨b, nextRail twisted i b, hb, hfull _, (row_adj_next_iff twisted hn i _ _).mpr rfl⟩

/-- Both endpoints have exactly one survivor, and the two surviving rails
are unmatched across this forward boundary. -/
def nonmatchingSurvivors (twisted : Bool) (d : Finset (Vertex n)) (i : Fin n) : Prop :=
  ∃ b c : Bool, (i, b) ∉ d ∧ (i, !b) ∈ d ∧
    (next i, c) ∉ d ∧ (next i, !c) ∈ d ∧ c ≠ nextRail twisted i b

omit [NeZero n] in
private theorem rail_eq_of_ne_complement (b c : Bool) (h : c ≠ !b) : c = b := by
  cases b <;> cases c <;> simp_all

/-- At a boundary with occupied endpoints, both rail edges disappear
exactly when the two unique survivors lie on unmatched rails. -/
theorem not_railJoined_iff_nonmatchingSurvivors (twisted : Bool) (hn : 3 ≤ n)
    {d : Finset (Vertex n)} {i : Fin n} (hi : columnOccupied d i)
    (hj : columnOccupied d (next i)) :
    ¬ railJoined twisted (by omega) d i ↔ nonmatchingSurvivors twisted d i := by
  classical
  obtain ⟨b, hb⟩ := hi
  obtain ⟨c, hc⟩ := hj
  constructor
  · intro hmissing
    have full {j : Fin n} {x : Bool} (hx : (j, x) ∉ d) (hx' : (j, !x) ∉ d)
        (y : Bool) : (j, y) ∉ d := by
      by_cases hy : y = !x
      · simpa only [hy] using hx'
      · simpa only [rail_eq_of_ne_complement x y hy] using hx
    refine ⟨b, c, hb, ?_, hc, ?_, ?_⟩
    · by_contra hb'
      exact hmissing (railJoined_of_full_left twisted hn (full hb hb') ⟨c, hc⟩)
    · by_contra hc'
      exact hmissing (railJoined_of_full_right twisted hn ⟨b, hb⟩ (full hc hc'))
    · intro h
      exact hmissing ⟨b, c, hb, hc, (row_adj_next_iff twisted hn i _ _).mpr h⟩
  · rintro ⟨x, y, _, hx, _, hy, hne⟩ ⟨u, v, hu, hv, hadj⟩
    have hu' : u = x := rail_eq_of_ne_complement x u (fun h => hu (h.symm ▸ hx))
    have hv' : v = y := rail_eq_of_ne_complement y v (fun h => hv (h.symm ▸ hy))
    subst u
    subst v
    exact hne ((row_adj_next_iff twisted hn i _ _).mp hadj)

private theorem next_sub_self_val (hn : 2 ≤ n) (i : Fin n) :
    (next i - i).val = 1 := by
  simp [next, add_comm i, Nat.mod_eq_of_lt (show 1 < n by omega)]

private theorem prev_sub_self_val (i : Fin n) :
    (prev i - i).val + 1 = n := by
  have hzero : next (prev i - i) = 0 := by
    rw [next_sub_origin, next_prev, sub_self]
  have h := next_index (prev i - i)
  rw [hzero, Fin.val_zero] at h
  omega

private theorem column_connected_of_adjacent_empty (twisted : Bool) (hn : 3 ≤ n)
    {d : Finset (Vertex n)} (e : Fin n) (he : ¬ columnOccupied d e)
    (hne : ¬ columnOccupied d (next e))
    (hfull : ∀ i, i ≠ e → i ≠ next e → ∀ b : Bool, (i, b) ∉ d) :
    (survivorColumnGraph twisted (by omega) d).Connected := by
  let first : OccupiedColumn d := ⟨next (next e), false,
    hfull _ (next_next_ne_self hn e) (next_ne (by omega) (next e)) false⟩
  refine (SimpleGraph.connected_iff _).mpr ⟨?_, ⟨first⟩⟩
  have lower (v : OccupiedColumn d) : 2 ≤ (v.val - e).val := by
    have h₀ : (v.val - e).val ≠ 0 := by
      intro h
      have hz : v.val - e = 0 := Fin.ext (by simpa using h)
      exact he (sub_eq_zero.mp hz ▸ v.property)
    have h₁ : (v.val - e).val ≠ 1 := by
      intro h
      have hv : v.val - e = next e - e := Fin.ext (h.trans (next_sub_self_val (by omega) e).symm)
      exact hne (sub_left_injective hv ▸ v.property)
    omega
  have full (j : Fin n) (hj : 2 ≤ j.val) : ∀ b : Bool, (j + e, b) ∉ d := by
    apply hfull
    · intro h
      have hz : j = 0 := (eq_sub_of_add_eq h).trans (sub_self e)
      rw [hz, Fin.val_zero] at hj
      omega
    · intro h
      have hs := next_sub_self_val (by omega) e
      rw [← eq_sub_of_add_eq h] at hs
      omega
  have interval (a b : OccupiedColumn d)
      (hab : (a.val - e).val ≤ (b.val - e).val) :
      (survivorColumnGraph twisted (by omega) d).Reachable a b := by
    apply column_reachable_of_interval twisted (by omega) e a b hab
    intro j haj hjb
    have ha := lower a
    have hb := (b.val - e).isLt
    apply railJoined_of_full_left twisted hn (full j (by omega))
    refine ⟨false, ?_⟩
    rw [next_add_origin]
    apply full
    rw [next_val_of_step (by omega)]
    omega
  intro a b
  by_cases hab : (a.val - e).val ≤ (b.val - e).val
  · exact interval a b hab
  · exact (interval b a (by omega)).symm

/-- When the only deletions empty two distinct columns, disconnection is
equivalent to the two empty columns being nonadjacent in the cyclic order. -/
theorem row_not_connected_iff_nonadjacent_of_two_empty (twisted : Bool) (hn : 5 ≤ n)
    {d : Finset (Vertex n)} {a b : Fin n} (hne : a ≠ b)
    (ha : ¬ columnOccupied d a) (hb : ¬ columnOccupied d b)
    (hfull : ∀ i, i ≠ a → i ≠ b → ∀ c : Bool, (i, c) ∉ d) :
    ¬ (rowSurvivorGraph twisted (by omega) d).Connected ↔ next a ≠ b ∧ next b ≠ a := by
  constructor
  · intro hdis
    rw [row_connected_iff_column_connected] at hdis
    constructor
    · intro h
      subst b
      exact hdis (column_connected_of_adjacent_empty twisted (by omega) a ha hb hfull)
    · intro h
      subst a
      exact hdis (column_connected_of_adjacent_empty twisted (by omega) b hb ha
        (fun i hi hj => hfull i hj hi))
  · rintro ⟨hab, hba⟩ hconn
    have hn₂ : 2 ≤ n := by omega
    let first : OccupiedColumn d := ⟨next a, false, hfull _ (next_ne hn₂ a) hab false⟩
    have hprev : prev a ≠ b := fun h => hba (h ▸ next_prev a)
    let last : OccupiedColumn d := ⟨prev a, false, hfull _ (prev_ne hn₂ a) hprev false⟩
    have hmissing : ¬ railJoined twisted hn₂ d (prev a) := by
      rintro ⟨_, c, _, hc, _⟩
      exact ha ⟨c, by simpa only [next_prev] using hc⟩
    have hfirst : (first.val - a).val = 1 := next_sub_self_val hn₂ a
    have hlast : (last.val - a).val + 1 = n := prev_sub_self_val a
    let C := survivorColumnGraph twisted hn₂ d
    let componentEquiv := rowComponentEquivColumn twisted hn₂ d
    haveI := hconn.preconnected.subsingleton_connectedComponent
    have hReach : C.Reachable first last := by
      apply SimpleGraph.ConnectedComponent.exact
      exact componentEquiv.symm.injective (Subsingleton.elim _ _)
    have hall := (column_reachable_iff_interval_of_missing_boundary twisted hn₂ a
      hmissing first last (by omega)).mp hReach
    have hlt : (b - a).val < (last.val - a).val := by
      have hbound := (b - a).isLt
      have hval : (b - a).val ≠ (last.val - a).val :=
        fun h => hprev (sub_left_injective (Fin.ext h)).symm
      omega
    have hpos : 0 < (b - a).val := by
      have hz : (b - a).val ≠ 0 :=
        fun h => hne.symm (sub_eq_zero.mp (Fin.ext (by simpa using h)))
      omega
    have hlink := hall (b - a) (by omega) hlt
    rw [sub_add_cancel] at hlink
    obtain ⟨c, _, hc, _, _⟩ := hlink
    exact hb ⟨c, hc⟩

/-- Columns in which both vertices were deleted. -/
def emptyColumns (d : Finset (Vertex n)) : Finset (Fin n) :=
  Finset.univ.filter fun i => (i, false) ∈ d ∧ (i, true) ∈ d

/-- Columns in which exactly one vertex was deleted. -/
def singleDeletionColumns (d : Finset (Vertex n)) : Finset (Fin n) :=
  d.image Prod.fst \ emptyColumns d

omit [NeZero n] in
@[simp] theorem mem_emptyColumns_iff {d : Finset (Vertex n)} {i : Fin n} :
    i ∈ emptyColumns d ↔ ¬ columnOccupied d i := by
  constructor
  · intro h
    obtain ⟨hf, ht⟩ : (i, false) ∈ d ∧ (i, true) ∈ d := by simpa [emptyColumns] using h
    rintro ⟨b, hb⟩
    cases b
    · exact hb hf
    · exact hb ht
  · intro h
    have hf : (i, false) ∈ d := by by_contra hf; exact h ⟨false, hf⟩
    have ht : (i, true) ∈ d := by by_contra ht; exact h ⟨true, ht⟩
    simp [emptyColumns, hf, ht]

omit [NeZero n] in
private theorem emptyColumns_subset_image (d : Finset (Vertex n)) :
    emptyColumns d ⊆ d.image Prod.fst := by
  intro i hi
  obtain ⟨hf, _⟩ : (i, false) ∈ d ∧ (i, true) ∈ d := by simpa [emptyColumns] using hi
  exact Finset.mem_image_of_mem Prod.fst hf

omit [NeZero n] in
open scoped BigOperators in
private theorem card_eq_card_image_add_card_emptyColumns (d : Finset (Vertex n)) :
    d.card = (d.image Prod.fst).card + (emptyColumns d).card := by
  classical
  have fiber (i : Fin n) (hi : i ∈ d.image Prod.fst) :
      (d.filter fun v => v.1 = i).card = 1 + (if i ∈ emptyColumns d then 1 else 0) := by
    have hfilter : (d.filter fun v => v.1 = i) =
        ({(i, false), (i, true)} : Finset (Vertex n)).filter (· ∈ d) := by
      ext ⟨j, b⟩
      cases b <;> simp [and_comm]
    have hhit : (i, false) ∈ d ∨ (i, true) ∈ d := by
      obtain ⟨⟨j, b⟩, hv, rfl⟩ := Finset.mem_image.mp hi
      cases b
      · exact Or.inl hv
      · exact Or.inr hv
    rw [hfilter]
    rcases hhit with hf | ht
    · by_cases ht : (i, true) ∈ d <;>
        simp [emptyColumns, Finset.filter_insert, Finset.filter_singleton, hf, ht]
    · by_cases hf : (i, false) ∈ d <;>
        simp [emptyColumns, Finset.filter_insert, Finset.filter_singleton, hf, ht]
  calc
    d.card = ∑ i ∈ d.image Prod.fst, (d.filter fun v => v.1 = i).card :=
      Finset.card_eq_sum_card_image Prod.fst d
    _ = ∑ i ∈ d.image Prod.fst, (1 + (if i ∈ emptyColumns d then 1 else 0)) :=
      Finset.sum_congr rfl fiber
    _ = (d.image Prod.fst).card + (emptyColumns d).card := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_mem,
        Finset.inter_eq_right.mpr (emptyColumns_subset_image d)]
      simp

omit [NeZero n] in
/-- Every deletion belongs to a column with one deletion or to a pair of
deletions in an empty column. -/
theorem card_eq_card_singleDeletionColumns_add_twice_card_emptyColumns (d : Finset (Vertex n)) :
    d.card = (singleDeletionColumns d).card + 2 * (emptyColumns d).card := by
  have h := Finset.card_sdiff_add_card_eq_card (emptyColumns_subset_image d)
  change (singleDeletionColumns d).card + (emptyColumns d).card = (d.image Prod.fst).card at h
  rw [card_eq_card_image_add_card_emptyColumns, ← h]
  omega

/-- The three disconnecting column patterns for four deletions. -/
def fourDeletionPattern (twisted : Bool) (d : Finset (Vertex n)) : Prop :=
  (∃ a b : Fin n, a ≠ b ∧ emptyColumns d = {a, b} ∧
    (singleDeletionColumns d).card = 0 ∧ next a ≠ b ∧ next b ≠ a) ∨
  (∃ e : Fin n, emptyColumns d = {e} ∧ (singleDeletionColumns d).card = 2 ∧
    ∃ i : Fin n, nonmatchingSurvivors twisted d i) ∨
  (emptyColumns d = ∅ ∧ (singleDeletionColumns d).card = 4 ∧
    ∃ i j : Fin n, i ≠ j ∧ nonmatchingSurvivors twisted d i ∧
      nonmatchingSurvivors twisted d j)

omit [NeZero n] in
private theorem occupied_of_not_mem_emptyColumns {d : Finset (Vertex n)} {i : Fin n}
    (hi : i ∉ emptyColumns d) : columnOccupied d i := by
  classical
  exact not_not.mp (mt mem_emptyColumns_iff.mpr hi)

private theorem occupied_of_nonmatchingSurvivors {twisted : Bool} {d : Finset (Vertex n)}
    {i : Fin n} (h : nonmatchingSurvivors twisted d i) :
    columnOccupied d i ∧ columnOccupied d (next i) := by
  obtain ⟨b, c, hb, _, hc, _, _⟩ := h
  exact ⟨⟨b, hb⟩, ⟨c, hc⟩⟩

/-- Exact four-deletion disconnection classification for circular and
Möbius ladders of size at least five. -/
theorem row_not_connected_iff_fourDeletionPattern (twisted : Bool) (hn : 5 ≤ n)
    {d : Finset (Vertex n)} (hd : d.card = 4) :
    ¬ (rowSurvivorGraph twisted (by omega) d).Connected ↔ fourDeletionPattern twisted d := by
  classical
  have hn₃ : 3 ≤ n := by omega
  have count := card_eq_card_singleDeletionColumns_add_twice_card_emptyColumns d
  rw [hd] at count
  have two (a b : Fin n) (hne : a ≠ b) (he : emptyColumns d = {a, b})
      (hs : (singleDeletionColumns d).card = 0) :
      ¬ (rowSurvivorGraph twisted (by omega) d).Connected ↔ next a ≠ b ∧ next b ≠ a := by
    have himage : emptyColumns d = d.image Prod.fst := by
      apply Finset.eq_of_subset_of_card_le (emptyColumns_subset_image d)
      have hc := Finset.card_sdiff_add_card_eq_card (emptyColumns_subset_image d)
      change (singleDeletionColumns d).card + _ = _ at hc
      omega
    apply row_not_connected_iff_nonadjacent_of_two_empty twisted hn hne
    · exact mem_emptyColumns_iff.mp (by simp [he])
    · exact mem_emptyColumns_iff.mp (by simp [he])
    · intro i hia hib c hc
      have hi := Finset.mem_image_of_mem Prod.fst hc
      change i ∈ d.image Prod.fst at hi
      rw [← himage, he] at hi
      simp [hia, hib] at hi
  have one (e : Fin n) (he : emptyColumns d = {e}) :
      ¬ (rowSurvivorGraph twisted (by omega) d).Connected ↔
        ∃ i : Fin n, nonmatchingSurvivors twisted d i := by
    have hEmpty : ¬ columnOccupied d e := mem_emptyColumns_iff.mp (by simp [he])
    have hOcc (i : Fin n) (hi : i ≠ e) : columnOccupied d i :=
      occupied_of_not_mem_emptyColumns (by simpa [he] using hi)
    rw [row_not_connected_iff_missing_boundary_of_one_empty twisted hn₃ d e hEmpty hOcc]
    constructor
    · rintro ⟨i, hi, hj, hmissing⟩
      exact ⟨i, (not_railJoined_iff_nonmatchingSurvivors twisted hn₃
        (hOcc i hi) (hOcc (next i) hj)).mp hmissing⟩
    · rintro ⟨i, hi⟩
      obtain ⟨hleft, hright⟩ := occupied_of_nonmatchingSurvivors hi
      exact ⟨i, fun h => hEmpty (h ▸ hleft), fun h => hEmpty (h ▸ hright),
        (not_railJoined_iff_nonmatchingSurvivors twisted hn₃ hleft hright).mpr hi⟩
  have zero (he : emptyColumns d = ∅) :
      ¬ (rowSurvivorGraph twisted (by omega) d).Connected ↔
        ∃ i j : Fin n, i ≠ j ∧ nonmatchingSurvivors twisted d i ∧
          nonmatchingSurvivors twisted d j := by
    have hOcc (i : Fin n) : columnOccupied d i :=
      occupied_of_not_mem_emptyColumns (by simp [he])
    rw [row_not_connected_iff_two_missing_boundaries_of_all_occupied _ _ d hOcc]
    simp only [not_railJoined_iff_nonmatchingSurvivors twisted hn₃ (hOcc _) (hOcc _)]
  constructor
  · intro hDis
    rcases (show (emptyColumns d).card = 0 ∨ (emptyColumns d).card = 1 ∨
      (emptyColumns d).card = 2 by omega) with h₀ | h₁ | h₂
    · have he := Finset.card_eq_zero.mp h₀
      exact Or.inr (Or.inr ⟨he, by omega, (zero he).mp hDis⟩)
    · obtain ⟨e, he⟩ := Finset.card_eq_one.mp h₁
      exact Or.inr (Or.inl ⟨e, he, by omega, (one e he).mp hDis⟩)
    · obtain ⟨a, b, hne, he⟩ := Finset.card_eq_two.mp h₂
      have hs : (singleDeletionColumns d).card = 0 := by omega
      exact Or.inl ⟨a, b, hne, he, hs, (two a b hne he hs).mp hDis⟩
  · rintro (⟨a, b, hne, he, hs, hab⟩ | ⟨e, he, _, h⟩ | ⟨he, _, h⟩)
    · exact (two a b hne he hs).mpr hab
    · exact (one e he).mpr h
    · exact (zero he).mpr h

/-- The complex generated by the four-vertex deletion sets that disconnect
the physical ladder. This is the \(2n-4\)-cut complex of Agarwal, Basak,
Dubey and Ghosh (arXiv:2612.16996v1, Question 9.2). -/
def fourDeletionCutComplex (twisted : Bool) (hn : 5 ≤ n) :
    PreAbstractSimplicialComplex (Vertex n) where
  faces := {s | s.Nonempty ∧ ∃ d : Finset (Vertex n),
    d.card = 4 ∧ ¬ (rowSurvivorGraph twisted (by omega) d).Connected ∧ s ⊆ d}
  isRelLowerSet_faces := by
    rintro s ⟨hs, d, hd, hdis, hsd⟩
    exact ⟨hs, fun _ hts ht => ⟨ht, d, hd, hdis, hts.trans hsd⟩⟩

/-- The facets are precisely the four-element sets satisfying the column
classification. -/
theorem fourDeletionCutComplex_facet_iff (twisted : Bool) (hn : 5 ≤ n)
    (d : Finset (Vertex n)) :
    Maximal (· ∈ fourDeletionCutComplex twisted hn) d ↔
      d.card = 4 ∧ fourDeletionPattern twisted d := by
  have face_of_cut (e : Finset (Vertex n)) (he : e.card = 4)
      (hdis : ¬ (rowSurvivorGraph twisted (by omega) e).Connected) :
      e ∈ fourDeletionCutComplex twisted hn :=
    ⟨Finset.card_pos.mp (by omega), e, he, hdis, Finset.Subset.rfl⟩
  constructor
  · intro h
    obtain ⟨_, e, he, hdis, hde⟩ := h.prop
    have hEq : d = e := h.eq_of_le (face_of_cut e he hdis) hde
    subst e
    exact ⟨he, (row_not_connected_iff_fourDeletionPattern twisted hn he).mp hdis⟩
  · rintro ⟨hd, h⟩
    refine ⟨face_of_cut d hd ((row_not_connected_iff_fourDeletionPattern twisted hn hd).mpr h), ?_⟩
    rintro s ⟨_, e, he, _, hse⟩ hds
    have hEq : d = e := Finset.eq_of_subset_of_card_le (hds.trans hse) (by rw [hd, he])
    exact hEq ▸ hse

end BipartiteLadder
