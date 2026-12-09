/- GID: D5/S3/Combinatorics/Poset/PreorderPolytope/TwoRowChains
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Poset/PreorderPolytope/TwoRowChains
   mirror-E: none(waiver:symbolic-preorder-polytope-proof)
   anchors: []
   utility: none
   digest: Normalize strict ideal chains on a two-row grid. -/

import D5.S3.Combinatorics.Poset.PreorderPolytope.GreedyVertices
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

/-! Normalize strict ideal chains on a two-row grid. -/

namespace ClarkeDavisHigashitani

open scoped BigOperators

abbrev Grid (n : ℕ) := Fin n × Fin 2

def col {n : ℕ} (i : Fin n) : ℕ := i.val + 1

theorem col_pos {n : ℕ} (i : Fin n) : 0 < col i := by simp [col]

theorem col_le {n : ℕ} (i : Fin n) : col i ≤ n := i.isLt

theorem col_injective {n : ℕ} : Function.Injective (@col n) := by
  intro i j h
  exact Fin.ext (Nat.succ.inj h)

private theorem row_cases (r : Fin 2) : r = 0 ∨ r = 1 := by
  fin_cases r <;> simp

/-- Section 4's upper row has the least row index. A length counts columns
from the left, while the elements of the grid are zero-indexed. -/
def cells (n a b : ℕ) : Finset (Grid n) :=
  Finset.univ.filter fun q => q.1.val < if q.2 = 0 then a else b

@[simp] theorem mem_cells {n a b : ℕ} {q : Grid n} :
    q ∈ cells n a b ↔ q.1.val < if q.2 = 0 then a else b := by simp [cells]

@[simp] theorem mem_cells_upper {n a b : ℕ} {i : Fin n} :
    (i, 0) ∈ cells n a b ↔ col i ≤ a := by simp [col]

@[simp] theorem mem_cells_lower {n a b : ℕ} {i : Fin n} :
    (i, 1) ∈ cells n a b ↔ col i ≤ b := by simp [col]

@[simp] theorem cells_zero (n : ℕ) : cells n 0 0 = ∅ := by ext q; simp

theorem cells_lower (n : ℕ) {a b : ℕ} (h : b ≤ a) : IsLower (cells n a b) := by
  rintro ⟨i, r⟩ ⟨j, s⟩ hj hs
  have hrow := hj.2
  have hcol := hj.1
  rcases row_cases r with rfl | rfl <;> rcases row_cases s with rfl | rfl
  · exact mem_cells_upper.mpr (le_trans (Nat.succ_le_succ hcol) (mem_cells_upper.mp hs))
  · exact mem_cells_upper.mpr (le_trans (Nat.succ_le_succ hcol) ((mem_cells_lower.mp hs).trans h))
  · exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) hrow)
  · exact mem_cells_lower.mpr (le_trans (Nat.succ_le_succ hcol) (mem_cells_lower.mp hs))

theorem cells_card (n : ℕ) {a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) :
    (cells n a b).card = a + b := by
  let top := (Finset.univ.filter (fun i : Fin n => i.val < a)) ×ˢ ({0} : Finset (Fin 2))
  let bot := (Finset.univ.filter (fun i : Fin n => i.val < b)) ×ˢ ({1} : Finset (Fin 2))
  have hc : cells n a b = top ∪ bot := by
    ext ⟨i, r⟩
    rcases row_cases r with rfl | rfl <;> simp [top, bot, cells]
  have hd : Disjoint top bot := by
    rw [Finset.disjoint_left]
    intro q ht hb
    have h0 : q.2 = 0 := by simpa [top] using (Finset.mem_product.mp ht).2
    have h1 : q.2 = 1 := by simpa [bot] using (Finset.mem_product.mp hb).2
    exact (by decide : (0 : Fin 2) ≠ 1) (h0.symm.trans h1)
  rw [hc, Finset.card_union_of_disjoint hd]
  simp [top, bot, Fin.card_filter_val_lt, min_eq_right ha, min_eq_right hb]

theorem lower_is_cells {n : ℕ} {I : Finset (Grid n)} (hI : IsLower I) :
    ∃ a b : ℕ, b ≤ a ∧ a ≤ n ∧ I = cells n a b := by
  let bound (r : Fin 2) := I.sup (fun p => if p.2 = r then col p.1 else 0)
  have hbound (r : Fin 2) : bound r ≤ n := by
    apply Finset.sup_le
    intro ⟨i,s⟩ _
    split_ifs
    · exact col_le i
    · simp
  have hm (i : Fin n) (r : Fin 2) : (i, r) ∈ I ↔ col i ≤ bound r := by
    constructor
    · intro h
      simpa using (Finset.le_sup (f := fun p : Grid n => if p.2 = r then col p.1 else 0) h)
    · intro h
      by_contra hn
      have hh : bound r ≤ i.val := by
        apply Finset.sup_le
        rintro ⟨j,s⟩ hj
        by_cases hr : s = r
        · subst s
          simp only [ite_true]
          by_contra! hc
          exact hn (hI (show (i,r) ≤ (j,r) from ⟨by show i.val ≤ j.val; unfold col at hc; omega, le_rfl⟩) hj)
        · simp [hr]
      unfold col at h
      omega
  refine ⟨bound 0, bound 1, ?_, hbound 0, ?_⟩
  · apply Finset.sup_le
    rintro ⟨i,r⟩ hp
    rcases row_cases r with rfl | rfl
    · simp
    · simp only [ite_true]
      exact (hm i 0).mp (hI (show (i, (0 : Fin 2)) ≤ (i, 1) from ⟨le_rfl, by change (0 : Fin 2) ≤ 1; decide⟩) hp)
  · ext ⟨i,r⟩
    rcases row_cases r with rfl | rfl <;> simp [hm, col]

inductive Move (n : ℕ)
  | U (i : Fin n)
  | L (i : Fin n)
  | M (i : Fin n)
  deriving DecidableEq, Repr

namespace Move

variable {n : ℕ}

def endpoint : Move n → Grid n
  | .U i => (i, 0)
  | .L i | .M i => (i, 1)

def lowerOnly : Move n → Bool
  | .L _ => true
  | _ => false

def upperOnly : Move n → Bool
  | .U _ => true
  | _ => false

def next (a b : ℕ) : Move n → ℕ × ℕ
  | .U i => (col i, b)
  | .L i => (a, col i)
  | .M i => (col i, col i)

def Legal (a b : ℕ) : Move n → Prop
  | .U i => a < col i
  | .L i => b < col i ∧ col i ≤ a
  | .M i => a < col i

theorem next_bounds {a b : ℕ} (h : b ≤ a) (hn : a ≤ n)
    {m : Move n} (hm : m.Legal a b) :
    b ≤ (m.next a b).2 ∧ a ≤ (m.next a b).1 ∧
      (m.next a b).2 ≤ (m.next a b).1 ∧ (m.next a b).1 ≤ n := by
  cases m with
  | U i => exact ⟨le_rfl, hm.le, h.trans hm.le, col_le i⟩
  | L i => exact ⟨hm.1.le, le_rfl, hm.2, hn⟩
  | M i => exact ⟨h.trans hm.le, hm.le, le_rfl, col_le i⟩

def weight (a b : ℕ) (m : Move n) : ℝ :=
  let c := m.next a b
  (c.1 : ℝ) + c.2 - (a : ℝ) - b

theorem weight_pos {a b : ℕ} (h : b ≤ a) {m : Move n} (hm : m.Legal a b) :
    0 < m.weight a b := by
  cases m with
  | U i =>
    have hlt : (a : ℝ) < (col i : ℝ) := by exact_mod_cast hm
    simp only [weight, next]
    linarith
  | L i =>
    have hlt : (b : ℝ) < (col i : ℝ) := by exact_mod_cast hm.1
    simp only [weight, next]
    linarith
  | M i =>
    have hlt : (a : ℝ) < (col i : ℝ) := by exact_mod_cast hm
    have hba : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast h
    simp only [weight, next]
    linarith

theorem step_cells {a b : ℕ} (h : b ≤ a) {m : Move n} (hm : m.Legal a b) :
    step (cells n a b) m.endpoint = cells n (m.next a b).1 (m.next a b).2 := by
  ext ⟨j,r⟩
  cases m with
  | U i =>
    have hi : a < col i := hm
    rcases row_cases r with rfl | rfl
    · simp only [step, Finset.mem_union, endpoint, next, mem_cells_upper, mem_down, Prod.le_def]
      have hj : j ≤ i ↔ col j ≤ col i := by simp only [col, Fin.le_def, Nat.add_le_add_iff_right]
      simp only [hj, le_refl, and_true]
      omega
    · simp [step, endpoint, next, Prod.le_def]
  | L i =>
    have hi : b < col i ∧ col i ≤ a := hm
    rcases row_cases r with rfl | rfl
    · simp only [step, Finset.mem_union, endpoint, next, mem_cells_upper, mem_down, Prod.le_def]
      have hj : j ≤ i ↔ col j ≤ col i := by simp only [col, Fin.le_def, Nat.add_le_add_iff_right]
      simp only [hj, show (0 : Fin 2) ≤ 1 by decide, and_true]
      omega
    · simp only [step, Finset.mem_union, endpoint, next, mem_cells_lower, mem_down, Prod.le_def]
      have hj : j ≤ i ↔ col j ≤ col i := by simp only [col, Fin.le_def, Nat.add_le_add_iff_right]
      simp only [hj, le_refl, and_true]
      omega
  | M i =>
    have hi : a < col i := hm
    rcases row_cases r with rfl | rfl
    · simp only [step, Finset.mem_union, endpoint, next, mem_cells_upper, mem_down, Prod.le_def]
      have hj : j ≤ i ↔ col j ≤ col i := by simp only [col, Fin.le_def, Nat.add_le_add_iff_right]
      simp only [hj, show (0 : Fin 2) ≤ 1 by decide, and_true]
      omega
    · simp only [step, Finset.mem_union, endpoint, next, mem_cells_lower, mem_down, Prod.le_def]
      have hj : j ≤ i ↔ col j ≤ col i := by simp only [col, Fin.le_def, Nat.add_le_add_iff_right]
      simp only [hj, le_refl, and_true]
      omega

theorem endpoint_not_mem {a b : ℕ} (h : b ≤ a) {m : Move n} (hm : m.Legal a b) :
    m.endpoint ∉ cells n a b := by
  cases m with
  | U i => exact fun hmem => (not_le.mpr (show a < col i from hm)) (mem_cells_upper.mp hmem)
  | L i => exact fun hmem => (not_le.mpr hm.1) (mem_cells_lower.mp hmem)
  | M i => exact fun hmem => (not_le.mpr (h.trans_lt hm)) (mem_cells_lower.mp hmem)

/-- A new box in row zero grows only that row. A new box in row one
also grows row zero exactly when it lies beyond the old upper boundary. -/
def ofEndpoint (a : ℕ) (p : Grid n) : Move n :=
  if p.2 = 0 then .U p.1 else if col p.1 ≤ a then .L p.1 else .M p.1

theorem ofEndpoint_endpoint (a : ℕ) (p : Grid n) : (ofEndpoint a p).endpoint = p := by
  obtain ⟨i,r⟩ := p
  rcases row_cases r with rfl | rfl <;> simp [ofEndpoint, endpoint]
  split_ifs <;> rfl

theorem ofEndpoint_legal {a b : ℕ} {p : Grid n} (hp : p ∉ cells n a b) :
    (ofEndpoint a p).Legal a b := by
  rcases p with ⟨i,r⟩
  rcases row_cases r with rfl | rfl
  · simpa only [ofEndpoint, ite_true, Legal] using
      (lt_of_not_ge (fun hi => hp (mem_cells_upper.mpr hi)) : a < col i)
  · have hlow : b < col i := lt_of_not_ge (fun hi => hp (mem_cells_lower.mpr hi))
    by_cases hi : col i ≤ a
    · simpa [ofEndpoint, hi, Legal] using (show b < col i ∧ col i ≤ a from ⟨hlow, hi⟩)
    · simpa [ofEndpoint, hi, Legal] using (lt_of_not_ge hi : a < col i)

theorem mass_cells {a b : ℕ} (h : b ≤ a) (hn : a ≤ n) {m : Move n} (hm : m.Legal a b) :
    mass (cells n a b) m.endpoint = m.weight a b := by
  have hstep := step_cells h hm
  have hb := next_bounds h hn hm
  have hsd : step (cells n a b) m.endpoint \ cells n a b =
      down m.endpoint \ cells n a b := by
    ext q
    simp only [step, Finset.mem_sdiff, Finset.mem_union]
    tauto
  have hcard := Finset.card_sdiff_add_card_eq_card (subset_step (cells n a b) m.endpoint)
  rw [hsd, hstep, cells_card n hn (h.trans hn), cells_card n hb.2.2.2 (hb.2.2.1.trans hb.2.2.2)] at hcard
  have he := congrArg (Nat.cast : ℕ → ℝ) hcard
  simp only [Nat.cast_add] at he
  unfold mass quota weight
  linarith

end Move

variable {n : ℕ}

def Valid : ℕ → ℕ → List (Move n) → Prop
  | _, _, [] => True
  | a, b, m :: ms =>
    m.Legal a b ∧ Valid (m.next a b).1 (m.next a b).2 ms

def Canonical : Bool → ℕ → ℕ → List (Move n) → Prop
  | _, _, _, [] => True
  | lower, a, b, m :: ms =>
    (lower = true → m.upperOnly = false) ∧ m.Legal a b ∧
      Canonical m.lowerOnly (m.next a b).1 (m.next a b).2 ms

theorem Canonical.valid {lower : Bool} {a b : ℕ} {ms : List (Move n)}
    (h : Canonical lower a b ms) : Valid a b ms := by
  induction ms generalizing lower a b with
  | nil => trivial
  | cons m ms ih => exact ⟨h.2.1, ih h.2.2⟩

theorem Canonical.free {lower : Bool} {a b : ℕ} {ms : List (Move n)}
    (h : Canonical lower a b ms) : Canonical false a b ms := by
  cases ms with
  | nil => trivial
  | cons m ms => exact ⟨by simp, h.2⟩

def rowVector : ℕ → ℕ → List (Move n) → Grid n → ℝ
  | _, _, [] => 0
  | a, b, m :: ms =>
    Pi.single m.endpoint (m.weight a b) + rowVector (m.next a b).1 (m.next a b).2 ms

theorem valid_strict {a b : ℕ} {ms : List (Move n)} (hba : b ≤ a) (ha : a ≤ n)
    (hs : Valid a b ms) : Strict (cells n a b) (ms.map Move.endpoint) := by
  induction ms generalizing a b with
  | nil => trivial
  | cons m ms ih =>
    have hh := Move.next_bounds hba ha hs.1
    refine ⟨Move.endpoint_not_mem hba hs.1, ?_⟩
    rw [Move.step_cells hba hs.1]
    exact ih hh.2.2.1 hh.2.2.2 hs.2

theorem rowVector_eq_greedy {a b : ℕ} {ms : List (Move n)} (hba : b ≤ a) (ha : a ≤ n)
    (hs : Valid a b ms) :
    rowVector a b ms = greedy (cells n a b) (ms.map Move.endpoint) := by
  induction ms generalizing a b with
  | nil => rfl
  | cons m ms ih =>
    have hh := Move.next_bounds hba ha hs.1
    simp only [rowVector, List.map_cons, greedy_cons, Move.mass_cells hba ha hs.1,
      Move.step_cells hba hs.1, ih hh.2.2.1 hh.2.2.2 hs.2]

def movesOf : ℕ → ℕ → List (Grid n) → List (Move n)
  | _, _, [] => []
  | a, b, p :: ps =>
    let move := Move.ofEndpoint a p
    let next := move.next a b
    move :: movesOf next.1 next.2 ps

theorem movesOf_spec {a b : ℕ} {ps : List (Grid n)} (hba : b ≤ a) (ha : a ≤ n)
    (hs : Strict (cells n a b) ps) :
    Valid a b (movesOf a b ps) ∧ (movesOf a b ps).map Move.endpoint = ps := by
  induction ps generalizing a b with
  | nil => exact ⟨trivial, rfl⟩
  | cons p ps ih =>
    let m := Move.ofEndpoint a p
    have hm : m.Legal a b := Move.ofEndpoint_legal hs.1
    have he : m.endpoint = p := Move.ofEndpoint_endpoint a p
    have hb := Move.next_bounds hba ha hm
    have ht := hs.2
    rw [← he, Move.step_cells hba hm] at ht
    obtain ⟨htable, hmap⟩ := ih hb.2.2.1 hb.2.2.2 ht
    exact ⟨⟨hm, htable⟩, congrArg (m.endpoint :: ·) hmap |>.trans
      (congrArg (· :: ps) he)⟩

/-- Move a lower-only step past the initial upper-only steps of a canonical
tail. The two moves commute because the lower endpoint is already below
the old upper boundary. -/
def pushLower (j : Fin n) : List (Move n) → List (Move n)
  | .U i :: ms => .U i :: pushLower j ms
  | ms => .L j :: ms

theorem pushLower_spec {a b : ℕ} {j : Fin n} {ms : List (Move n)}
    (hj : b < col j ∧ col j ≤ a) (hm : Canonical false a (col j) ms) :
    Canonical false a b (pushLower j ms) ∧
      rowVector a b (pushLower j ms) = rowVector a b (.L j :: ms) := by
  induction ms generalizing a b with
  | nil => exact ⟨⟨by simp, hj, trivial⟩, rfl⟩
  | cons m ms ih =>
    cases m with
    | L i =>
      have ht : Canonical true a (col j) (.L i :: ms) := ⟨fun _ => rfl, hm.2⟩
      exact ⟨⟨by simp, hj, ht⟩, rfl⟩
    | M i =>
      have ht : Canonical true a (col j) (.M i :: ms) := ⟨fun _ => rfl, hm.2⟩
      exact ⟨⟨by simp, hj, ht⟩, rfl⟩
    | U i =>
      have hi : a < col i := hm.2.1
      have htail : Canonical false (col i) (col j) ms := hm.2.2
      obtain ⟨hcan, heq⟩ := ih (a := col i) (b := b) ⟨hj.1, hj.2.trans hi.le⟩ htail
      refine ⟨⟨by simp, hi, hcan⟩, ?_⟩
      change Pi.single ((.U i : Move n).endpoint) ((.U i : Move n).weight a b) +
        rowVector (col i) b (pushLower j ms) = _
      rw [heq]
      have hu : ∀ d : ℕ, (.U i : Move n).weight a d = (col i : ℝ) - a := by
        intro d
        simp only [Move.weight, Move.next]
        ring
      have hl : ∀ d : ℕ, (.L j : Move n).weight d b = (col j : ℝ) - b := by
        intro d
        simp only [Move.weight, Move.next]
        ring
      simp only [rowVector, Move.next, hu, hl]
      abel

def normalize : List (Move n) → List (Move n)
  | [] => []
  | .U i :: ms => .U i :: normalize ms
  | .M i :: ms => .M i :: normalize ms
  | .L i :: ms => pushLower i (normalize ms)

theorem normalize_spec {a b : ℕ} {ms : List (Move n)} (hs : Valid a b ms) :
    Canonical false a b (normalize ms) ∧ rowVector a b (normalize ms) = rowVector a b ms := by
  induction ms generalizing a b with
  | nil => exact ⟨trivial, rfl⟩
  | cons m ms ih =>
    have hh := ih hs.2
    cases m with
    | U i =>
      exact ⟨⟨by simp, hs.1, hh.1⟩, by simp only [normalize, rowVector, hh.2]⟩
    | M i =>
      exact ⟨⟨by simp, hs.1, hh.1⟩, by simp only [normalize, rowVector, hh.2]⟩
    | L i =>
      obtain ⟨hcan, hv⟩ := pushLower_spec hs.1 hh.1
      refine ⟨hcan, hv.trans ?_⟩
      change Pi.single _ _ + rowVector a (col i) (normalize ms) =
        Pi.single _ _ + rowVector a (col i) ms
      rw [show rowVector a (col i) (normalize ms) = rowVector a (col i) ms from hh.2]

private theorem support_rowVector {a b : ℕ} {ms : List (Move n)} (hba : b ≤ a) (hn : a ≤ n)
    (hms : Valid a b ms) (q : Grid n) :
    0 < rowVector a b ms q ↔ q ∈ ms.map Move.endpoint := by
  induction ms generalizing a b with
  | nil => simp [rowVector]
  | cons m ms ih =>
    have hb := Move.next_bounds hba hn hms.1
    simp only [rowVector, Pi.add_apply, Pi.single_apply, List.map_cons, List.mem_cons]
    by_cases hq : q = m.endpoint
    · rw [ite_eq_left hq]
      have hnon : 0 ≤ rowVector (m.next a b).1 (m.next a b).2 ms q := by
        rw [rowVector_eq_greedy hb.2.2.1 hb.2.2.2 hms.2]
        exact greedy_nonneg .. 
      have hp := add_pos_of_pos_of_nonneg (Move.weight_pos hba hms.1) hnon
      exact ⟨fun _ => Or.inl hq, fun _ => hp⟩
    · rw [ite_eq_right hq, zero_add]
      simpa only [hq, false_or] using ih hb.2.2.1 hb.2.2.2 hms.2

private theorem rowVector_head {a b : ℕ} {m : Move n} {ms : List (Move n)}
    (hba : b ≤ a) (hn : a ≤ n) (hs : Valid a b (m :: ms)) :
    rowVector a b (m :: ms) m.endpoint = m.weight a b := by
  have hh := Move.next_bounds hba hn hs.1
  have he : m.endpoint ∈ cells n (m.next a b).1 (m.next a b).2 := by
    rw [← Move.step_cells hba hs.1]
    exact Finset.mem_union_right _ (mem_down.mpr le_rfl)
  have hz : rowVector (m.next a b).1 (m.next a b).2 ms m.endpoint = 0 := by
    rw [rowVector_eq_greedy hh.2.2.1 hh.2.2.2 hs.2]
    exact greedy_zero_covered (cells_lower n hh.2.2.1) _ he
  simp [rowVector, hz]

private theorem endpoint_later {a b : ℕ} {ms : List (Move n)} (hba : b ≤ a) (hn : a ≤ n)
    (hs : Valid a b ms) {q : Grid n} (hq : q ∈ ms.map Move.endpoint) :
    q ∉ cells n a b :=
  strict_disjoint _ _ (valid_strict hba hn hs) q hq

private theorem upper_weight_bound {a b : ℕ} {ms : List (Move n)} (hba : b ≤ a) (hn : a ≤ n)
    (hs : Valid a b ms) (i : Fin n) (hi : (i, (0 : Fin 2)) ∈ ms.map Move.endpoint) :
    rowVector a b ms (i, 0) ≤ (col i : ℝ) - a := by
  induction ms generalizing a b with
  | nil => simp at hi
  | cons m ms ih =>
    have hh := Move.next_bounds hba hn hs.1
    by_cases hm : (i, (0 : Fin 2)) = m.endpoint
    · rw [hm, rowVector_head hba hn hs]
      cases m with
      | U j =>
        have hij := congrArg Prod.fst hm
        change i = j at hij
        subst j
        simp only [Move.weight, Move.next]
        linarith
      | L j | M j => cases (by simpa [Move.endpoint] using congrArg Prod.snd hm : (0 : Fin 2) = 1)
    · have ht : (i, (0 : Fin 2)) ∈ ms.map Move.endpoint :=
        (List.mem_cons.mp hi).resolve_left hm
      have hb := ih hh.2.2.1 hh.2.2.2 hs.2 ht
      have ha : (a : ℝ) ≤ ((m.next a b).1 : ℝ) := by exact_mod_cast hh.2.1
      simp only [rowVector, Pi.add_apply, Pi.single_apply, ite_eq_right hm, zero_add]
      linarith

private theorem upper_weight_strict {a b : ℕ} {ms : List (Move n)} {m : Move n}
    (hba : b ≤ a) (hn : a ≤ n) (hs : Canonical false a b (m :: ms))
    (hm : m.upperOnly = false) (i : Fin n)
    (hi : (i, (0 : Fin 2)) ∈ (m :: ms).map Move.endpoint) :
    rowVector a b (m :: ms) (i, 0) < (col i : ℝ) - a := by
  induction ms generalizing m a b with
  | nil =>
    cases m <;> simp [Move.upperOnly, Move.endpoint] at hm hi
  | cons k ms ih =>
    cases m with
    | U j => simp [Move.upperOnly] at hm
    | L j =>
      have hh := Move.next_bounds hba hn hs.2.1
      have hnext : Canonical true a (col j) (k :: ms) := hs.2.2
      have he : (i, (0 : Fin 2)) ≠ (Move.L j).endpoint := by simp [Move.endpoint]
      have ht := (List.mem_cons.mp hi).resolve_left he
      have hv := ih hh.2.2.1 hh.2.2.2 hnext.free (hnext.1 rfl) ht
      simpa only [rowVector, Move.next, Pi.add_apply, Pi.single_apply, ite_eq_right he, zero_add] using hv
    | M j =>
      have hlt : (a : ℝ) < (col j : ℝ) := by exact_mod_cast hs.2.1
      have he : (i, (0 : Fin 2)) ≠ (Move.M j).endpoint := by simp [Move.endpoint]
      have ht := (List.mem_cons.mp hi).resolve_left he
      have hv := upper_weight_bound (a := col j) (b := col j) le_rfl (col_le j)
        (Canonical.valid hs.2.2) i ht
      rw [rowVector]
      simp only [Move.next, Pi.add_apply, Pi.single_apply, ite_eq_right he, zero_add]
      linarith

private theorem head_eq_of_same_row {a b : ℕ} {m k : Move n} {ms ks : List (Move n)}
    (hb : b ≤ a) (hn : a ≤ n)
    (hm : Valid a b (m :: ms)) (hk : Valid a b (k :: ks))
    (he : rowVector a b (m :: ms) = rowVector a b (k :: ks))
    (hr : m.endpoint.2 = k.endpoint.2) : m = k := by
  have hm_in : m.endpoint ∈ (k :: ks).map Move.endpoint := by
    apply (support_rowVector hb hn hk _).mp
    rw [← he, rowVector_head hb hn hm]
    exact Move.weight_pos hb hm.1
  have hk_in : k.endpoint ∈ (m :: ms).map Move.endpoint := by
    apply (support_rowVector hb hn hm _).mp
    rw [he, rowVector_head hb hn hk]
    exact Move.weight_pos hb hk.1
  have he' : m.endpoint = k.endpoint := by
    by_contra hne
    have hv_m := Move.next_bounds hb hn hm.1
    have hv_k := Move.next_bounds hb hn hk.1
    have hlt_m := endpoint_later hv_k.2.2.1 hv_k.2.2.2 hk.2 ((List.mem_cons.mp hm_in).resolve_left hne)
    have hlt_k := endpoint_later hv_m.2.2.1 hv_m.2.2.2 hm.2 ((List.mem_cons.mp hk_in).resolve_left (Ne.symm hne))
    cases m <;> cases k <;>
      simp only [Move.endpoint, Move.next, mem_cells_upper, mem_cells_lower] at hlt_m hlt_k hr <;>
      first | contradiction | omega
  have hml := hm.1
  have hkl := hk.1
  cases m <;> cases k <;> simp [Move.endpoint] at he' ⊢ <;>
    simp only [Move.Legal] at hml hkl <;> rcases he' with rfl <;> omega

theorem canonical_rowVector_injective {a b : ℕ} {ms ks : List (Move n)}
    {phase₁ phase₂ : Bool} (hb : b ≤ a) (hn : a ≤ n)
    (hm : Canonical phase₁ a b ms) (hk : Canonical phase₂ a b ks)
    (he : rowVector a b ms = rowVector a b ks) : ms = ks := by
  induction ms generalizing ks phase₁ phase₂ a b with
  | nil =>
    cases ks with
    | nil => rfl
    | cons k ks =>
      have hp := Move.weight_pos hb hk.2.1
      rw [← rowVector_head hb hn hk.valid, ← he] at hp
      exact (lt_irrefl _ hp).elim
  | cons m ms ih =>
    cases ks with
    | nil =>
      have hp := Move.weight_pos hb hm.2.1
      rw [← rowVector_head hb hn hm.valid, he] at hp
      exact (lt_irrefl _ hp).elim
    | cons k ks =>
      have incompatible (i : Fin n) (p : Move n) (r s : List (Move n))
          (h₁ : Canonical false a b (.U i :: r)) (h₂ : Canonical false a b (p :: s))
          (hP : p.upperOnly = false)
          (hv : rowVector a b (.U i :: r) = rowVector a b (p :: s)) : False := by
        have hval : rowVector a b (.U i :: r) (i, 0) = (col i : ℝ) - a := by
          change rowVector a b (.U i :: r) (Move.U i).endpoint = _
          rw [rowVector_head hb hn h₁.valid]
          simp only [Move.weight, Move.next]
          ring
        have hpos := Move.weight_pos hb h₁.2.1
        rw [← rowVector_head hb hn h₁.valid, hv] at hpos
        have hmem := (support_rowVector hb hn h₂.valid (i, 0)).mp hpos
        have hlt := upper_weight_strict hb hn h₂ hP i hmem
        rw [← hv, hval] at hlt
        exact (lt_irrefl _ hlt)
      have hr : m.endpoint.2 = k.endpoint.2 := by
        cases m <;> cases k <;> first
        | rfl
        | exact (incompatible _ _ _ _ hm.free hk.free rfl he).elim
        | exact (incompatible _ _ _ _ hk.free hm.free rfl he.symm).elim
      have hmk := head_eq_of_same_row hb hn hm.valid hk.valid he hr
      subst k
      have hh := Move.next_bounds hb hn hm.2.1
      exact congrArg (m :: ·) (ih hh.2.2.1 hh.2.2.2 hm.2.2 hk.2.2 (add_left_cancel he))

theorem rowVector_extreme {ms : List (Move n)} (hm : Valid 0 0 ms) :
    rowVector 0 0 ms ∈ (Q : Set (Grid n → ℝ)).extremePoints ℝ := by
  rw [rowVector_eq_greedy le_rfl (Nat.zero_le n) hm, cells_zero]
  apply strict_greedy_extreme
  simpa using valid_strict le_rfl (Nat.zero_le n) hm

theorem extreme_iff_unique_canonical {x : Grid n → ℝ} :
    x ∈ (Q : Set (Grid n → ℝ)).extremePoints ℝ ↔
      ∃! ms : List (Move n), Canonical false 0 0 ms ∧ rowVector 0 0 ms = x := by
  constructor
  · intro hx
    obtain ⟨ps, hs, he⟩ := extreme_has_strict_chain hx
    have hs' : Strict (cells n 0 0) ps := by simpa using hs
    let ms := movesOf 0 0 ps
    obtain ⟨hm, hmap⟩ := movesOf_spec le_rfl (Nat.zero_le n) hs'
    have hv := rowVector_eq_greedy le_rfl (Nat.zero_le n) hm
    rw [cells_zero, hmap, he] at hv
    obtain ⟨hc, hnorm⟩ := normalize_spec hm
    refine ⟨normalize ms, ⟨hc, hnorm.trans hv⟩, fun ks hk => ?_⟩
    exact canonical_rowVector_injective le_rfl (Nat.zero_le n) hk.1 hc
      (hk.2.trans (hnorm.trans hv).symm)
  · rintro ⟨ms, ⟨hm, rfl⟩, _⟩
    exact rowVector_extreme hm.valid

end ClarkeDavisHigashitani
