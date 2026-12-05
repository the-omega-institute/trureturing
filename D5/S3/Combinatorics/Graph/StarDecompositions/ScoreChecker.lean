/- GID: D5/S3/Combinatorics/Graph/StarDecompositions/ScoreChecker
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/StarDecompositions/ScoreChecker
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/StarDecompositions/FiniteReduction.decomposition_of_checkScores; instance=D5/S3/Combinatorics/Graph/StarDecompositions/CertificatesFourToSix.scores_4_9
   digest: Exact checks of multipartite orientation scores using sorted prefixes. -/

import Mathlib.Data.List.Sort
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Tactic.Ring

/-! Exact checks of multipartite orientation scores using sorted prefixes. -/

section

namespace D5.S3.Combinatorics.Graph.StarDecompositions.Finite

/-- Descending positive partitions of `total` with entries at most `cap`
and at most `fuel` parts. -/
def partitions : (fuel total cap : Nat) → List (List Nat)
  | _, 0, _ => [[]]
  | 0, _ + 1, _ => []
  | fuel + 1, total + 1, cap =>
      (List.range (min cap (total + 1))).flatMap fun a =>
        (partitions fuel (total - a) (a + 1)).map ((a + 1) :: ·)

private theorem mem_partitions {parts : List Nat} {fuel cap : Nat}
    (hpos : ∀ a ∈ parts, 0 < a) (hsort : parts.Pairwise (· ≥ ·))
    (hcap : ∀ a ∈ parts, a ≤ cap) (hlen : parts.length ≤ fuel) :
    parts ∈ partitions fuel parts.sum cap := by
  induction parts generalizing fuel cap with
  | nil => cases fuel <;> simp [partitions]
  | cons a tail ih =>
    have ha := hpos a (by simp)
    cases a with
    | zero => omega
    | succ a =>
      cases fuel with
      | zero => simp at hlen
      | succ fuel =>
        simp only [List.sum_cons]
        rw [show a + 1 + tail.sum = (a + tail.sum) + 1 by omega]
        simp only [partitions, List.mem_flatMap, List.mem_map]
        refine ⟨a, List.mem_range.mpr ?_, tail, ?_, rfl⟩
        · have hb := hcap (a + 1) (by simp)
          omega
        · rw [show a + tail.sum - a = tail.sum by omega]
          exact ih (fun b hb => hpos b (by simp [hb]))
            (List.pairwise_cons.mp hsort).2 (List.pairwise_cons.mp hsort).1
            (by simpa using hlen)

/-- Positivity of entries bounds the length by the sum. -/
theorem length_le_sum_of_pos {parts : List Nat} (hpos : ∀ a ∈ parts, 0 < a) :
    parts.length ≤ parts.sum := by
  induction parts with
  | nil => simp
  | cons a tail ih =>
    have ha := hpos a (by simp)
    have ht := ih (fun b hb => hpos b (by simp [hb]))
    simp only [List.length_cons, List.sum_cons]
    omega

/-- The minimum adjacent degree sum of a descending part list with at least two
positive parts. The two largest parts attain the minimum. -/
def degreeSum (parts : List Nat) : Nat := parts.sum + (parts.drop 2).sum

/-- The quotient and remainder certify a representation by `k` and `k + 1`. -/
def allowed (k score : Nat) : Bool := decide (score % k ≤ score / k)

/-- Inequalities excluding the cases settled by the symbolic constructions. -/
def candidate (k size : Nat) (parts : List Nat) : Bool :=
  match parts with
  | a :: _ :: _ :: _ =>
    if k = 4 then
      decide (parts.sum = size ∧ size ≤ 15 ∧ a < 12 ∧ 16 ≤ degreeSum parts)
    else
      decide ((parts.drop 1).sum = size ∧ k < size ∧ size < 2 * k ∧
        a < k * (k - 2) ∧ k * k ≤ degreeSum parts)
  | _ => false

/-- Decrement one part and restore descending order. A zero part may stay at
the end since at least two nonempty parts survive each candidate deletion. -/
def deleteVertex (parts : List Nat) (i : Nat) : List Nat :=
  (parts.modify i (· - 1)).insertionSort (· ≥ ·)

/-- The original degree is allowed and the smaller graph retains the threshold. -/
def deletable (k : Nat) (parts : List Nat) : Bool :=
  (List.range parts.length).any fun i =>
    allowed k (parts.sum - parts[i]!) && decide (k * k ≤ degreeSum (deleteVertex parts i))

/-- One batch is indexed by total order for `k = 4` and by the order outside
a largest part for `5 ≤ k ≤ 8`. -/
def batch (k size : Nat) : List (List Nat) :=
  let raw :=
    if k = 4 then partitions size size 11
    else (partitions size size size).flatMap fun tail =>
      (List.range (k * (k - 2))).filterMap fun a =>
        if tail.headD 0 ≤ a then some (a :: tail) else none
  raw.filter fun parts => candidate k size parts && !deletable k parts

theorem mem_batch {k size : Nat} {parts : List Nat}
    (hpos : ∀ a ∈ parts, 0 < a) (hsort : parts.Pairwise (· ≥ ·))
    (hc : candidate k size parts = true) (hd : deletable k parts = false) :
    parts ∈ batch k size := by
  rcases parts with _ | ⟨a, _ | ⟨b, _ | ⟨c, tail⟩⟩⟩
  · simp [candidate] at hc
  · simp [candidate] at hc
  · simp [candidate] at hc
  simp only [batch, List.mem_filter, hc, hd, Bool.not_false, Bool.and_self, and_true]
  by_cases hk : k = 4
  · simp only [hk, ite_true, candidate, decide_eq_true_eq] at hc ⊢
    obtain ⟨hsum, _, ha, _⟩ := hc
    subst size
    exact mem_partitions hpos hsort (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · have := (List.pairwise_cons.mp hsort).1 x hx
        omega) (length_le_sum_of_pos hpos)
  · simp only [hk, ite_false, candidate, decide_eq_true_eq] at hc ⊢
    obtain ⟨hsum, _, _, ha, _⟩ := hc
    change (b :: c :: tail).sum = size at hsum
    subst size
    apply List.mem_flatMap.mpr
    refine ⟨b :: c :: tail, ?_, ?_⟩
    · have hp : ∀ x ∈ b :: c :: tail, 0 < x := fun x hx => hpos x (List.mem_cons_of_mem _ hx)
      exact mem_partitions hp (List.pairwise_cons.mp hsort).2
        (fun x hx => List.le_sum_of_mem hx) (length_le_sum_of_pos hp)
    · apply List.mem_filterMap.mpr
      have hba := (List.pairwise_cons.mp hsort).1 b (by simp)
      exact ⟨a, List.mem_range.mpr ha, by simp [hba]⟩

end D5.S3.Combinatorics.Graph.StarDecompositions.Finite

end

section

namespace D5.S3.Combinatorics.Graph.StarDecompositions.Finite

abbrev Rows := List (List Nat)

private def increasing (xs : List Nat) := xs.insertionSort (· ≤ ·)

private theorem increasing_sorted (xs : List Nat) :
    (increasing xs).Pairwise (· ≤ ·) :=
  List.pairwise_insertionSort _ _

private theorem take_sum_mono_cons (a : Nat) {xs : List Nat}
    (ha : ∀ b ∈ xs, a ≤ b) {n : Nat} (hn : n ≤ xs.length) :
    ((a :: xs).take n).sum ≤ (xs.take n).sum := by
  cases n with
  | zero => simp
  | succ n =>
    have h : n < xs.length := by omega
    have hb := ha xs[n] (List.getElem_mem h)
    rw [List.take_succ_cons, List.take_succ_eq_append_getElem h]
    simp only [List.sum_cons, List.sum_append]
    omega

/-- In an increasing list, the sum of a prefix is minimal at its length. -/
private theorem take_sum_le_of_sublist {ys xs : List Nat} (hs : ys.Sublist xs)
    (ho : xs.Pairwise (· ≤ ·)) :
    (xs.take ys.length).sum ≤ ys.sum := by
  induction hs with
  | slnil => simp
  | cons a hs ih =>
    exact (take_sum_mono_cons a (List.pairwise_cons.mp ho).1 hs.length_le).trans
      (ih (List.pairwise_cons.mp ho).2)
  | cons_cons a hs ih =>
    simpa only [List.length_cons, List.take_succ_cons, List.sum_cons] using
      Nat.add_le_add_left (ih (List.pairwise_cons.mp ho).2) a

private theorem sorted_take_sum_le_of_sublist {ys xs : List Nat} (hs : ys.Sublist xs) :
    ((increasing xs).take ys.length).sum ≤ ys.sum := by
  obtain ⟨zs, hperm, hz⟩ := List.exists_perm_sublist hs
    (List.perm_insertionSort (· ≤ ·) xs).symm
  rw [← hperm.length_eq, ← hperm.sum_eq]
  exact take_sum_le_of_sublist hz (increasing_sorted xs)

/-- Number of unordered pairs in a set of the given size. -/
def pairs : Nat → Nat
  | 0 => 0
  | n + 1 => pairs n + n

private theorem pairs_add (a b : Nat) :
    pairs (a + b) = pairs a + pairs b + a * b := by
  induction b with
  | zero => simp [pairs]
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, pairs, ih, pairs, Nat.mul_succ]
    omega

/-- Add each score's zero-based index within its sorted part. -/
private def adjust (start : Nat) : List Nat → List Nat
  | [] => []
  | score :: tail => (score + start) :: adjust (start + 1) tail

@[simp] private theorem length_adjust (start : Nat) (xs : List Nat) :
    (adjust start xs).length = xs.length := by
  induction xs generalizing start with
  | nil => rfl
  | cons a xs ih => simp [adjust, ih]

private theorem take_adjust (start n : Nat) (xs : List Nat) :
    (adjust start xs).take n = adjust start (xs.take n) := by
  induction xs generalizing start n with
  | nil => simp [adjust]
  | cons a xs ih => cases n <;> simp [adjust, ih]

private theorem sum_adjust (start : Nat) (xs : List Nat) :
    (adjust start xs).sum = xs.sum + pairs xs.length + start * xs.length := by
  induction xs generalizing start with
  | nil => simp [adjust, pairs]
  | cons a xs ih =>
    simp only [adjust, List.length_cons, List.sum_cons, pairs, ih]
    ring

private def weights (rows : Rows) : List Nat :=
  rows.flatMap fun row => adjust 0 (increasing row)

private def prefixCheck (n sum bound : Nat) : List Nat → Bool
  | [] => true
  | a :: tail =>
    decide (bound + n ≤ sum + a) && prefixCheck (n + 1) (sum + a) (bound + n) tail

private theorem prefixCheck_sound {xs : List Nat} {n sum : Nat}
    (hprev : pairs n ≤ sum) (h : prefixCheck n sum (pairs n) xs = true)
    {len : Nat} (hlen : len ≤ xs.length) :
    pairs (n + len) ≤ sum + (xs.take len).sum := by
  induction xs generalizing n sum len with
  | nil => simp at hlen; simpa [hlen] using hprev
  | cons a xs ih =>
    cases len with
    | zero => simpa using hprev
    | succ len =>
      simp only [prefixCheck, Bool.and_eq_true, decide_eq_true_eq] at h
      have h' := ih (n := n + 1) (sum := sum + a) h.1 h.2
        (len := len) (by simpa using hlen)
      simpa only [List.take_succ_cons, List.sum_cons, Nat.add_assoc,
        Nat.add_left_comm, Nat.add_comm] using h'

/-- The edge count for part sizes, including empty parts. -/
def edgeCount : List Nat → Nat
  | [] => 0
  | a :: tail => a * tail.sum + edgeCount tail

/-- A subset represented by the selected score occurrences in each part.
Sublist witnesses ensure that repeated scores are counted with multiplicity. -/
inductive Selection : Rows → Rows → Prop
  | nil : Selection [] []
  | cons {ys xs : List Nat} {chosen full : Rows} :
      ys.Sublist xs → Selection chosen full → Selection (ys :: chosen) (xs :: full)

private theorem selection_weights {chosen full : Rows} (h : Selection chosen full) :
    ∃ ws : List Nat, ws.Sublist (weights full) ∧
      ws.length = (chosen.map List.length).sum ∧
      ws.sum ≤ (chosen.map List.sum).sum + (chosen.map fun row => pairs row.length).sum := by
  induction h with
  | nil => exact ⟨[], List.Sublist.slnil, rfl, Nat.le_refl _⟩
  | @cons ys xs chosen full hy hrest ih =>
    obtain ⟨ws, hsub, hlen, hsum⟩ := ih
    let row := (adjust 0 (increasing xs)).take ys.length
    have hl : ys.length ≤ (increasing xs).length := by
      simpa [increasing, List.length_insertionSort] using hy.length_le
    have hrlen : row.length = ys.length := by
      simp [row, Nat.min_eq_left (by simpa using hl)]
    have hrsum : row.sum ≤ ys.sum + pairs ys.length := by
      simp only [row, take_adjust, sum_adjust, Nat.zero_mul, Nat.add_zero,
        List.length_take, Nat.min_eq_left hl]
      exact Nat.add_le_add_right (sorted_take_sum_le_of_sublist hy) _
    refine ⟨row ++ ws, (List.take_sublist _ _).append hsub, ?_, ?_⟩
    · simp [hrlen, hlen]
    · simp only [List.sum_append, List.map_cons, List.sum_cons]
      omega

private theorem edges_add_intrapart (chosen : Rows) :
    edgeCount (chosen.map List.length) + (chosen.map fun row => pairs row.length).sum =
      pairs (chosen.map List.length).sum := by
  induction chosen with
  | nil => rfl
  | cons a tail ih =>
    simp only [edgeCount, List.map_cons, List.sum_cons, pairs_add, ← ih]
    omega

/-- A certificate uses the specified part sizes, contains only allowed scores,
has the correct total and passes all adjusted prefix inequalities. -/
def checkScores (k : Nat) (parts : List Nat) (rows : Rows) : Bool :=
  decide (rows.map List.length = parts) &&
    rows.all (fun row => row.all (allowed k)) &&
    decide ((rows.map List.sum).sum = edgeCount parts) &&
    prefixCheck 0 0 0 (increasing (weights rows))

/-- Soundness for every induced subset, with no restriction on how many
vertices are chosen from a part. -/
theorem checkScores_sound {k : Nat} {parts : List Nat} {rows : Rows}
    (h : checkScores k parts rows = true) :
    rows.map List.length = parts ∧
    (∀ row ∈ rows, ∀ score ∈ row, score % k ≤ score / k) ∧
    (rows.map List.sum).sum = edgeCount parts ∧
    ∀ chosen, Selection chosen rows →
      edgeCount (chosen.map List.length) ≤ (chosen.map List.sum).sum := by
  simp only [checkScores, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hsizes, hallowed⟩, htotal⟩, hprefix⟩ := h
  refine ⟨hsizes, ?_, htotal, fun chosen hchosen => ?_⟩
  · intro row hr score hs
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hallowed row hr) score hs)
  · obtain ⟨ws, hsub, hlen, hsum⟩ := selection_weights hchosen
    have hlength : ws.length ≤ (increasing (weights rows)).length := by
      simpa [increasing, List.length_insertionSort] using hsub.length_le
    have hmin := prefixCheck_sound (n := 0) (sum := 0) (Nat.le_refl 0) hprefix hlength
    simp only [Nat.zero_add] at hmin
    have hpairs := hmin.trans ((sorted_take_sum_le_of_sublist hsub).trans hsum)
    rw [hlen, ← edges_add_intrapart] at hpairs
    omega

/-- A table with exactly the enumerated part lists and checked rows supplies
a certificate for any member of that batch. -/
theorem scores_of_table {k size : Nat} {parts : List Nat} {table : List Rows}
    (hcover : (batch k size == table.map (List.map List.length)) = true)
    (hcheck : table.all (fun row => checkScores k (row.map List.length) row) = true)
    (hp : parts ∈ batch k size) : ∃ rows, checkScores k parts rows = true := by
  rw [eq_of_beq hcover] at hp
  obtain ⟨rows, hrows, rfl⟩ := List.mem_map.mp hp
  exact ⟨rows, List.all_eq_true.mp hcheck rows hrows⟩

end D5.S3.Combinatorics.Graph.StarDecompositions.Finite

end
