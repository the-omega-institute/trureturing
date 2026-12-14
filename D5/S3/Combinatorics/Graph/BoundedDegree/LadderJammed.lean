/- GID: D5/S3/Combinatorics/Graph/BoundedDegree/LadderJammed
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/BoundedDegree/LadderJammed
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Prod]
   utility: none
   digest: Column configurations and rank counts for jammed sets of open ladders. -/

module

public import D5.S3.Combinatorics.Graph.BoundedDegree.ParkingConjecture52
import all D5.S3.Combinatorics.Graph.BoundedDegree.ParkingConjecture52
import Batteries.Tactic.OpenPrivate
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

/-! # Maximal independent sets in a two-row strip -/

public section

set_option autoImplicit false

namespace Parking.Ladder

open SimpleGraph
open scoped BigOperators
open private Parking.jammed_iff from D5.S3.Combinatorics.Graph.BoundedDegree.ParkingConjecture52

/-- Full columns between optional singleton columns, in left-to-right order. -/
def columns (m : ℕ) (left right : Option Bool) : List (Finset Bool) :=
  left.toList.map (fun row => {row}) ++ List.replicate m Finset.univ ++
    right.toList.map (fun row => {row})

/-- Vertices of a two-row strip with the indicated available rows in each column. -/
abbrev Vertex {n : ℕ} (rows : Fin n → Finset Bool) :=
  { v : Fin n × Bool // v.2 ∈ rows v.1 }

/-- The strip is the induced subgraph of the path times the two-vertex complete graph. -/
@[expose] def graph {n : ℕ} (rows : Fin n → Finset Bool) : SimpleGraph (Vertex rows) :=
  ((pathGraph n).boxProd (⊤ : SimpleGraph Bool)).induce {v : Fin n × Bool | v.2 ∈ rows v.1}

private theorem adj_iff {n : ℕ} {rows : Fin n → Finset Bool} (v w : Vertex rows) :
    (graph rows).Adj v w ↔
      ((v.val.1.val + 1 = w.val.1.val ∨ w.val.1.val + 1 = v.val.1.val) ∧
        v.val.2 = w.val.2) ∨ (v.val.2 ≠ w.val.2 ∧ v.val.1 = w.val.1) := by
  simp only [graph, induce_adj, boxProd_adj, pathGraph_adj, top_adj]

instance {n : ℕ} (rows : Fin n → Finset Bool) : DecidableRel (graph rows).Adj :=
  fun v w => by
    change Decidable (_ ∧ _ ∨ _ ∧ _)
    simp only [pathGraph_adj, top_adj]
    infer_instance

/-- The open ladder with `m` full columns and the specified singleton ends. -/
@[expose] def graphWithEnds (m : ℕ) (left right : Option Bool) :
    SimpleGraph (Vertex (columns m left right).get) :=
  graph (columns m left right).get

instance (m : ℕ) (left right : Option Bool) :
    DecidableRel (graphWithEnds m left right).Adj :=
  inferInstanceAs (DecidableRel (graph (columns m left right).get).Adj)

/-- A column choice is empty or occupies one of the two rows. -/
abbrev Choice := Option Bool

/-- A transition checks the middle column against its two neighbors. -/
@[expose] def Step (rows : Finset Bool) (previous current next : Choice) : Prop :=
  match current with
  | none => ∀ row ∈ rows, previous = some row ∨ next = some row
  | some row => row ∈ rows ∧ previous ≠ some row ∧ next ≠ some row

instance (rows : Finset Bool) (a b c : Choice) : Decidable (Step rows a b c) := by
  cases b with
  | none => exact inferInstanceAs (Decidable (∀ r ∈ rows, a = some r ∨ c = some r))
  | some row => exact inferInstanceAs (Decidable (row ∈ rows ∧ a ≠ some row ∧ c ≠ some row))

/-- Choices outside the strip are empty. -/
def atColumn {n : ℕ} (choices : Fin n → Choice) (i : ℕ) : Choice :=
  if hi : i < n then choices ⟨i, hi⟩ else none

/-- Check every column with a prescribed left neighbor and an empty right exterior. -/
@[expose] def ValidFrom {n : ℕ} (rows : Fin n → Finset Bool) (previous : Choice)
    (choices : Fin n → Choice) : Prop :=
  ∀ i, Step (rows i)
    (if i.val = 0 then previous else atColumn choices (i.val - 1))
    (choices i) (atColumn choices (i.val + 1))

/-- The local transition rule holds in each column, with empty exterior neighbors. -/
abbrev Valid {n : ℕ} (rows : Fin n → Finset Bool) (choices : Fin n → Choice) : Prop :=
  ValidFrom rows none choices

instance {n : ℕ} (rows : Fin n → Finset Bool) (previous : Choice)
    (choices : Fin n → Choice) : Decidable (ValidFrom rows previous choices) := by
  unfold ValidFrom
  infer_instance

/-- Select the vertex in the indicated row of each occupied column. -/
def picked {n : ℕ} {rows : Fin n → Finset Bool} (choices : Fin n → Choice) :
    Finset (Vertex rows) :=
  Finset.univ.filter fun v => choices v.val.1 = some v.val.2

private theorem mem_picked {n : ℕ} {rows : Fin n → Finset Bool}
    (p : Fin n → Choice) (v : Vertex rows) :
    v ∈ picked p ↔ p v.val.1 = some v.val.2 := by
  simp [picked]

private theorem previous_eq {n : ℕ} (p : Fin n → Choice) (i j : Fin n)
    (h : j.val + 1 = i.val) :
    (if i.val = 0 then none else atColumn p (i.val - 1)) = p j := by
  have hi : i.val ≠ 0 := by omega
  have hj : i.val - 1 = j.val := by omega
  simp [hi, hj, atColumn, j.isLt]

private theorem next_eq {n : ℕ} (p : Fin n → Choice) (i j : Fin n)
    (h : i.val + 1 = j.val) :
    atColumn p (i.val + 1) = p j := by
  simp [h, atColumn, j.isLt]

private theorem valid_jammed {n : ℕ} {rows : Fin n → Finset Bool}
    {p : Fin n → Choice} (hp : Valid rows p) : jammed (graph rows) (picked p) := by
  rw [jammed_iff]
  constructor
  · intro v hv w hw hadj
    have hv' := (mem_picked p v).mp hv
    have hw' := (mem_picked p w).mp hw
    rcases (adj_iff v w).mp hadj with ⟨h | h, hrow⟩ | ⟨hrow, hcol⟩
    · have hs := hp v.val.1
      rw [hv', next_eq p _ _ h] at hs
      exact hs.2.2 (hw'.trans (congrArg some hrow.symm))
    · have hs := hp v.val.1
      rw [hv', previous_eq p _ _ h] at hs
      exact hs.2.1 (hw'.trans (congrArg some hrow.symm))
    · exact hrow (Option.some.inj (hv'.symm.trans (hcol ▸ hw')))
  · intro w
    let i := w.val.1
    let row := w.val.2
    have hrow : row ∈ rows i := w.property
    cases h : p i with
    | some b =>
      have hi := hp i
      rw [h] at hi
      let v : Vertex rows := ⟨(i, b), hi.1⟩
      refine ⟨v, (mem_picked p v).mpr h, ?_⟩
      by_cases hb : b = row
      · exact Or.inl (Subtype.ext (Prod.ext rfl hb))
      · exact Or.inr ((adj_iff v w).mpr (Or.inr ⟨hb, rfl⟩))
    | none =>
      have hi := hp i
      rw [h] at hi
      rcases hi row hrow with hprev | hnext
      · by_cases hz : i.val = 0
        · simp [hz] at hprev
        have hj : i.val - 1 < n := by have := i.isLt; omega
        let j : Fin n := ⟨i.val - 1, hj⟩
        have hj' : j.val + 1 = i.val := by dsimp [j]; omega
        rw [previous_eq p i j hj'] at hprev
        have hh := hp j
        rw [hprev] at hh
        let v : Vertex rows := ⟨(j, row), hh.1⟩
        exact ⟨v, (mem_picked p v).mpr hprev,
          Or.inr ((adj_iff v w).mpr (Or.inl ⟨Or.inl hj', rfl⟩))⟩
      · by_cases hb : i.val + 1 < n
        · let j : Fin n := ⟨i.val + 1, hb⟩
          rw [next_eq p i j rfl] at hnext
          have hh := hp j
          rw [hnext] at hh
          let v : Vertex rows := ⟨(j, row), hh.1⟩
          exact ⟨v, (mem_picked p v).mpr hnext,
            Or.inr ((adj_iff v w).mpr (Or.inl ⟨Or.inr rfl, rfl⟩))⟩
        · simp [atColumn, hb] at hnext

/-- Read a column of a vertex set, giving priority to row `true` if both occur. -/
private def readColumn {n : ℕ} {rows : Fin n → Finset Bool}
    (s : Finset (Vertex rows)) (i : Fin n) : Choice :=
  if ∃ h : true ∈ rows i, (⟨(i, true), h⟩ : Vertex rows) ∈ s then some true
  else if ∃ h : false ∈ rows i, (⟨(i, false), h⟩ : Vertex rows) ∈ s then some false
  else none

private theorem readColumn_some {n : ℕ} {rows : Fin n → Finset Bool}
    {s : Finset (Vertex rows)} (hs : jammed (graph rows) s) (i : Fin n) (r : Bool) :
    readColumn s i = some r ↔ ∃ h : r ∈ rows i, (⟨(i, r), h⟩ : Vertex rows) ∈ s := by
  have hindep := ((jammed_iff (graph rows) s).mp hs).1
  have hnot (ht : ∃ h : true ∈ rows i, (⟨(i, true), h⟩ : Vertex rows) ∈ s)
      (hf : ∃ h : false ∈ rows i, (⟨(i, false), h⟩ : Vertex rows) ∈ s) : False := by
    obtain ⟨ht, hts⟩ := ht
    obtain ⟨hf, hfs⟩ := hf
    exact hindep _ hts _ hfs ((adj_iff ⟨(i, true), ht⟩ ⟨(i, false), hf⟩).mpr
      (Or.inr ⟨(by change true ≠ false; decide), rfl⟩))
  cases r <;> by_cases ht : ∃ h : true ∈ rows i, (⟨(i, true), h⟩ : Vertex rows) ∈ s
  · simp [readColumn, ht]
    exact fun h hf => hnot ht ⟨h, hf⟩
  · simp [readColumn, ht]
  · simp [readColumn, ht]
  · simp [readColumn, ht]

private theorem readColumn_valid {n : ℕ} {rows : Fin n → Finset Bool}
    {s : Finset (Vertex rows)} (hs : jammed (graph rows) s) :
    Valid rows (readColumn s) := by
  obtain ⟨hindep, hcover⟩ := (jammed_iff (graph rows) s).mp hs
  let p := readColumn s
  intro i
  change Step (rows i) (if i.val = 0 then none else atColumn p (i.val - 1))
    (p i) (atColumn p (i.val + 1))
  cases hi : p i with
  | some row =>
    obtain ⟨hr, hvs⟩ := (readColumn_some hs i row).mp hi
    refine ⟨hr, ?_, ?_⟩
    · by_cases hz : i.val = 0
      · simp [hz]
      have hj : i.val - 1 < n := by have := i.isLt; omega
      let j : Fin n := ⟨i.val - 1, hj⟩
      have hji : j.val + 1 = i.val := by dsimp [j]; omega
      rw [previous_eq p i j hji]
      intro h
      obtain ⟨hw, hws⟩ := (readColumn_some hs j row).mp h
      exact hindep _ hvs _ hws ((adj_iff ⟨(i, row), hr⟩ ⟨(j, row), hw⟩).mpr
        (Or.inl ⟨Or.inr hji, rfl⟩))
    · by_cases hn : i.val + 1 < n
      · let j : Fin n := ⟨i.val + 1, hn⟩
        rw [next_eq p i j rfl]
        intro h
        obtain ⟨hw, hws⟩ := (readColumn_some hs j row).mp h
        exact hindep _ hvs _ hws ((adj_iff ⟨(i, row), hr⟩ ⟨(j, row), hw⟩).mpr
          (Or.inl ⟨Or.inl rfl, rfl⟩))
      · simp [atColumn, hn]
  | none =>
    intro row hr
    let w : Vertex rows := ⟨(i, row), hr⟩
    obtain ⟨v, hv, heq | hadj⟩ := hcover w
    · subst v
      have h := (readColumn_some hs i row).mpr ⟨hr, hv⟩
      simp [p, h] at hi
    · have h := (readColumn_some hs v.val.1 v.val.2).mpr ⟨v.property, hv⟩
      rcases (adj_iff v w).mp hadj with ⟨hcol | hcol, hrow⟩ | ⟨_, hcol⟩
      · left
        rw [previous_eq p i v.val.1 hcol]
        exact h.trans (congrArg some hrow)
      · right
        rw [next_eq p i v.val.1 hcol]
        exact h.trans (congrArg some hrow)
      · change v.val.1 = i at hcol
        rw [hcol] at h
        simp [p, h] at hi

/-- The local transfer words and jammed sets describe the same configurations. -/
def jammedEquiv {n : ℕ} (rows : Fin n → Finset Bool) :
    {p : Fin n → Choice // Valid rows p} ≃
      {s : Finset (Vertex rows) // jammed (graph rows) s} where
  toFun p := ⟨picked p.val, valid_jammed p.property⟩
  invFun s := ⟨readColumn s.val, readColumn_valid s.property⟩
  left_inv p := by
    apply Subtype.ext
    funext i
    change readColumn (picked p.val) i = p.val i
    have hs := valid_jammed p.property
    cases h : p.val i with
    | none =>
      cases hr : readColumn (picked p.val) i with
      | none => rfl
      | some row =>
        obtain ⟨hr', hm⟩ := (readColumn_some hs i row).mp hr
        have := (mem_picked p.val ⟨(i, row), hr'⟩).mp hm
        simp [h] at this
    | some row =>
      have hi := p.property i
      rw [h] at hi
      exact (readColumn_some hs i row).mpr ⟨hi.1, (mem_picked p.val _).mpr h⟩
  right_inv s := by
    apply Subtype.ext
    ext v
    rw [mem_picked, readColumn_some s.property]
    exact ⟨fun ⟨_, hv⟩ => hv, fun hv => ⟨v.property, hv⟩⟩

/-- Number of occupied columns of a transfer word. -/
def rank {n : ℕ} (p : Fin n → Choice) : ℕ :=
  (Finset.univ.filter fun i => (p i).isSome).card

/-- Occupancy agrees under the transfer correspondence. -/
theorem jammedEquiv_card {n : ℕ} (rows : Fin n → Finset Bool)
    (p : {p : Fin n → Choice // Valid rows p}) :
    (jammedEquiv rows p).val.card = rank p.val := by
  change (picked p.val).card = rank p.val
  unfold rank
  refine Finset.card_bij (fun v _ => v.val.1) ?_ ?_ ?_
  · intro v hv
    simp [(mem_picked p.val v).mp hv]
  · intro v hv w hw h
    have hv' := (mem_picked p.val v).mp hv
    have hw' := (mem_picked p.val w).mp hw
    exact Subtype.ext (Prod.ext h (Option.some.inj (hv'.symm.trans (h ▸ hw'))))
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    cases h : p.val i with
    | none => simp [h] at hi
    | some row =>
      have hp := p.property i
      rw [h] at hp
      exact ⟨⟨(i, row), hp.1⟩, (mem_picked p.val _).mpr h, rfl⟩

private theorem atColumn_tail {n : ℕ} (p : Fin (n + 1) → Choice) (i : ℕ) :
    atColumn p (i + 1) = atColumn (Fin.tail p) i := by
  by_cases h : i < n
  · simp [atColumn, h, Nat.succ_lt_succ h, Fin.tail, Fin.succ]
  · have h' : ¬ i + 1 < n + 1 := by omega
    simp [atColumn, h, h']

private theorem validFrom_cons (rows : List (Finset Bool)) (mask : Finset Bool)
    (a : Choice) (p : Fin (mask :: rows).length → Choice) :
    ValidFrom (mask :: rows).get a p ↔
      Step mask a (p 0) (atColumn (Fin.tail p) 0) ∧
        ValidFrom rows.get (p 0) (Fin.tail p) := by
  unfold ValidFrom
  change (∀ i : Fin (rows.length + 1), _) ↔ _
  rw [Fin.forall_fin_succ]
  simp only [Fin.val_zero, ite_true, List.get_cons_zero, atColumn_tail, Fin.val_succ,
    Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
  apply and_congr_right'
  apply forall_congr'
  intro i
  change Step (rows.get i) (atColumn p i.val) (p i.succ)
      (atColumn (Fin.tail p) (i.val + 1)) ↔
    Step (rows.get i)
      (if i.val = 0 then p 0 else atColumn (Fin.tail p) (i.val - 1)) (p i.succ)
      (atColumn (Fin.tail p) (i.val + 1))
  have hprevious : atColumn p i.val =
      (if i.val = 0 then p 0 else atColumn (Fin.tail p) (i.val - 1)) := by
    by_cases h : i.val = 0
    · simp [h, atColumn]
    · rw [ite_eq_right h, ← atColumn_tail, Nat.sub_add_cancel (by omega : 1 ≤ i.val)]
  rw [hprevious]

private theorem rank_cons {n : ℕ} (b : Choice) (p : Fin n → Choice) :
    rank (Fin.cons b p) = b.isSome.toNat + rank p := by
  simp only [rank, Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_succ,
    Fin.cons_zero, Fin.cons_succ]
  congr 1
  cases b <;> rfl

/-- The rank count of paths with left neighbor `a` and first choice `b`.
The final transition uses the empty exterior choice. -/
def transfer : List (Finset Bool) → Choice → Choice → ℕ → ℕ
  | [], _, b, k => if b = none ∧ k = 0 then 1 else 0
  | mask :: rows, a, b, k =>
    if b.isSome.toNat ≤ k then
      ∑ c : Choice, if Step mask a b c then transfer rows b c (k - b.isSome.toNat) else 0
    else 0

private abbrev Paths (rows : List (Finset Bool)) (a b : Choice) (k : ℕ) :=
  {p : Fin rows.length → Choice //
    ValidFrom rows.get a p ∧ atColumn p 0 = b ∧ rank p = k}

private theorem sum_card_split {A B : Type} [Finite A] [Fintype B] (f : A → B) :
    Nat.card A = ∑ b : B, Nat.card {x : A // f x = b} := by
  classical
  let : Fintype A := Fintype.ofFinite _
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_eq_fintype_card,
    Fintype.card_sigma]
  exact Finset.sum_congr rfl fun _ _ => Nat.card_eq_fintype_card.symm

private theorem card_eq_zero_of_empty (A : Type) (h : A → False) :
    Nat.card A = 0 := by
  let : IsEmpty A := ⟨h⟩
  exact Nat.card_of_isEmpty

private theorem paths_nil (a b : Choice) (k : ℕ) :
    Nat.card (Paths [] a b k) = if b = none ∧ k = 0 then 1 else 0 := by
  have he (p : Fin 0 → Choice) : atColumn p 0 = none ∧ rank p = 0 := by
    simp [atColumn, rank]
  by_cases h : b = none ∧ k = 0
  · obtain ⟨rfl, rfl⟩ := h
    simp only [and_self, ite_true]
    let : Unique (Paths [] a none 0) :=
      { default := ⟨Fin.elim0, (fun i => i.elim0), he _⟩
        uniq := fun _ => Subtype.ext (funext fun i => i.elim0) }
    exact Nat.card_unique
  · rw [ite_eq_right h]
    apply card_eq_zero_of_empty
    intro p
    exact h ⟨p.property.2.1.symm.trans (he p.val).1, p.property.2.2.symm.trans (he p.val).2⟩

private def paths_cons_equiv (rows : List (Finset Bool)) (mask : Finset Bool)
    (a b c : Choice) (k : ℕ) (hk : b.isSome.toNat ≤ k) (hs : Step mask a b c) :
    {p : Paths (mask :: rows) a b k // atColumn (Fin.tail p.val) 0 = c} ≃
      Paths rows b c (k - b.isSome.toNat) where
  toFun p := ⟨Fin.tail p.val.val, by
    obtain ⟨hv, hb, hcard⟩ := p.val.property
    have hb' : p.val.val 0 = b := by simpa [atColumn] using hb
    have ht := (validFrom_cons rows mask a _).mp hv
    refine ⟨?_, p.property, ?_⟩
    · exact Eq.mp (congrArg (fun first => ValidFrom rows.get first (Fin.tail p.val.val)) hb') ht.2
    rw [← Fin.cons_self_tail p.val.val, rank_cons, hb'] at hcard
    omega⟩
  invFun p := ⟨⟨Fin.cons b p.val, by
    refine ⟨(validFrom_cons rows mask a _).mpr ?_, by simp [atColumn], ?_⟩
    · simpa only [Fin.cons_zero, Fin.tail_cons, p.property.2.1] using
        And.intro hs p.property.1
    · rw [rank_cons, p.property.2.2]
      omega⟩, by simpa only [Fin.tail_cons] using p.property.2.1⟩
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    have hb' : p.val.val 0 = b := by simpa [atColumn] using p.val.property.2.1
    change Fin.cons b (Fin.tail p.val.val) = p.val.val
    exact (congrArg (fun first => Fin.cons first (Fin.tail p.val.val)) hb'.symm).trans
      (Fin.cons_self_tail p.val.val)
  right_inv p := by
    apply Subtype.ext
    change Fin.tail (Fin.cons (α := fun _ : Fin (rows.length + 1) => Choice) b p.val) = p.val
    exact Fin.tail_cons (α := fun _ : Fin (rows.length + 1) => Choice) b p.val

/-- A transfer count counts exactly the valid paths of the prescribed rank
and initial choice. -/
private theorem transfer_eq_paths (rows : List (Finset Bool)) (a b : Choice) (k : ℕ) :
    transfer rows a b k = Nat.card (Paths rows a b k) := by
  induction rows generalizing a b k with
  | nil => exact (paths_nil a b k).symm
  | cons mask rows ih =>
    rw [transfer]
    by_cases hk : b.isSome.toNat ≤ k
    · rw [ite_eq_left hk, sum_card_split (fun p : Paths (mask :: rows) a b k =>
        atColumn (Fin.tail p.val) 0)]
      apply Finset.sum_congr rfl
      intro c _
      by_cases hs : Step mask a b c
      · rw [ite_eq_left hs, ih, Nat.card_congr (paths_cons_equiv rows mask a b c k hk hs)]
      · rw [ite_eq_right hs, card_eq_zero_of_empty]
        intro p
        have hb' : p.val.val 0 = b := by simpa [atColumn] using p.val.property.2.1
        apply hs
        exact Eq.mp (congrArg₂ (Step mask a) hb' p.property)
          ((validFrom_cons rows mask a _).mp p.val.property.1).1
    · rw [ite_eq_right hk, card_eq_zero_of_empty]
      intro p
      have hb' : p.val 0 = b := by simpa [atColumn] using p.property.2.1
      have h := p.property.2.2
      rw [← Fin.cons_self_tail p.val, rank_cons, hb'] at h
      omega

/-- The number of jammed sets with exactly `k` vertices in a strip. -/
noncomputable def jammedRankCount (rows : List (Finset Bool)) (k : ℕ) : ℕ :=
  Nat.card {s : Finset (Vertex rows.get) // jammed (graph rows.get) s ∧ s.card = k}

/-- The exact rank histogram is the sum over the three initial column choices. -/
theorem jammedRankCount_eq_transfer (rows : List (Finset Bool)) (k : ℕ) :
    jammedRankCount rows k = ∑ b : Choice, transfer rows none b k := by
  let e : {p : Fin rows.length → Choice // Valid rows.get p ∧ rank p = k} ≃
      {s : Finset (Vertex rows.get) // jammed (graph rows.get) s ∧ s.card = k} :=
    (Equiv.subtypeSubtypeEquivSubtypeInter (Valid rows.get) (fun p => rank p = k)).symm.trans
      ((Equiv.subtypeEquiv (jammedEquiv rows.get) (fun p => by rw [jammedEquiv_card])).trans
        (Equiv.subtypeSubtypeEquivSubtypeInter (jammed (graph rows.get)) (fun s => s.card = k)))
  rw [jammedRankCount, ← Nat.card_congr e, sum_card_split (fun p => atColumn p.val 0)]
  apply Finset.sum_congr rfl
  intro b _
  rw [transfer_eq_paths]
  exact Nat.card_congr {
    toFun := fun p => ⟨p.val.val, p.val.property.1, p.property, p.val.property.2⟩
    invFun := fun p => ⟨⟨p.val, p.property.1, p.property.2.2⟩, p.property.2.1⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

end Parking.Ladder
