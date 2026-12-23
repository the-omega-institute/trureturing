/- GID: D5/S3/Combinatorics/Graph/EdgeColouring/Walecki
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/EdgeColouring/Walecki
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Walecki cycles and their antipodal transitions in an odd complete graph. -/

import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-! The Walecki construction on a distinguished row and a cyclic set of finite rows. -/

namespace Walecki

open SimpleGraph

/-- The distinguished row is `none`. -/
abbrev Row (n : ℕ) := Option (ZMod (2 * n))

variable {n : ℕ} [NeZero n]

private def zigzag (n j : ℕ) : ℕ :=
  if j % 2 = 0 then j / 2 else 2 * n - (j / 2 + 1)

private def unzigzag (n x : ℕ) : ℕ :=
  if x < n then 2 * x else 2 * (2 * n - x) - 1

private def zigzagEquiv (n : ℕ) : Fin (2 * n) ≃ Fin (2 * n) where
  toFun j := ⟨zigzag n j.val, by
    have := j.isLt
    unfold zigzag
    split <;> omega⟩
  invFun x := ⟨unzigzag n x.val, by
    have := x.isLt
    unfold unzigzag
    split <;> omega⟩
  left_inv j := by
    apply Fin.ext
    change unzigzag n (zigzag n j.val) = j.val
    have := j.isLt
    unfold zigzag
    split <;> unfold unzigzag <;> split <;> omega
  right_inv x := by
    apply Fin.ext
    change zigzag n (unzigzag n x.val) = x.val
    have := x.isLt
    unfold unzigzag
    split <;> unfold zigzag <;> split <;> omega

/-- Cycle `i` visits the distinguished row first, then the translates by `i` of
`0, -1, 1, -2, …` modulo `2 * n`. Consecutive positions are taken cyclically. -/
def rowCycle (i : Fin n) : Fin (2 * n + 1) ≃ Row n :=
  (finSuccEquiv (2 * n)).trans <| Equiv.optionCongr <|
    (zigzagEquiv n).trans <| (ZMod.finEquiv (2 * n)).toEquiv.trans <|
      Equiv.addRight (i.val : ZMod (2 * n))

private theorem finEquiv_apply {m : ℕ} [NeZero m] (j : Fin m) :
    ZMod.finEquiv m j = (j.val : ZMod m) := by
  cases m with
  | zero => exact Fin.elim0 j
  | succ m =>
    apply ZMod.val_injective (m + 1)
    rw [ZMod.val_natCast_of_lt j.isLt]
    rfl

@[simp] theorem rowCycle_zero (i : Fin n) : rowCycle i 0 = none := by
  simp [rowCycle]

private theorem rowCycle_succ (i : Fin n) (j : Fin (2 * n)) :
    rowCycle i j.succ = some ((zigzag n j.val : ZMod (2 * n)) + i.val) := by
  simp [rowCycle, zigzagEquiv, finEquiv_apply]

private theorem rowCycle_at (i : Fin n) (p : Fin (2 * n + 1)) (hp : 0 < p.val) :
    rowCycle i p = some ((zigzag n (p.val - 1) : ZMod (2 * n)) + i.val) := by
  let j : Fin (2 * n) := ⟨p.val - 1, by have := p.isLt; omega⟩
  have hj : j.succ = p := Fin.ext (by change p.val - 1 + 1 = p.val; omega)
  simpa only [← hj, Fin.val_succ, Nat.add_sub_cancel] using rowCycle_succ i j

private theorem next_val (p : Fin (2 * n + 1)) :
    (p + 1).val = if p.val < 2 * n then p.val + 1 else 0 := by
  have hn := NeZero.pos n
  have hp := p.isLt
  rw [Fin.val_add_eq_ite, Fin.val_one', Nat.mod_eq_of_lt (show 1 < 2 * n + 1 by omega)]
  split <;> split <;> omega

private theorem next_ne (p : Fin (2 * n + 1)) : p + 1 ≠ p := by
  have hn := NeZero.pos n
  intro h
  have hv := congrArg Fin.val h
  rw [next_val] at hv
  split at hv <;> omega

/-- The unordered edge at a position in a Walecki cycle, including the closing transition. -/
def rowEdge (i : Fin n) (p : Fin (2 * n + 1)) : (⊤ : SimpleGraph (Row n)).edgeSet :=
  ⟨s(rowCycle i p, rowCycle i (p + 1)),
    by
      change (⊤ : SimpleGraph (Row n)).Adj _ _
      exact (top_adj _ _).mpr (fun h => next_ne p ((rowCycle i).injective h.symm))⟩

private def edgeIndex : Row n → Row n → ℕ
  | some a, some b => ((a + b).val + 1) / 2 % n
  | some a, none | none, some a => a.val % n
  | none, none => 0

omit [NeZero n] in
private theorem edgeIndex_comm (a b : Row n) : edgeIndex a b = edgeIndex b a := by
  cases a <;> cases b <;> simp [edgeIndex, add_comm]

omit [NeZero n] in
private theorem zigzag_neighbor_sum (p : ℕ) (hp : 0 < p) (hl : p < 2 * n) :
    zigzag n (p - 1) + zigzag n p = if p % 2 = 0 then 2 * n else 2 * n - 1 := by
  unfold zigzag
  split <;> split <;> omega

private theorem edgeIndex_cycle (i : Fin n) (p : Fin (2 * n + 1)) :
    edgeIndex (rowCycle i p) (rowCycle i (p + 1)) = i.val := by
  have hn := NeZero.pos n
  have hi := i.isLt
  have hp := p.isLt
  by_cases hz : p.val = 0
  · have hp0 : p = 0 := Fin.ext hz
    have hnext : (p + 1).val = 1 := by rw [next_val, hz]; simp [hn]
    have hfirst : rowCycle i p = none := hp0 ▸ rowCycle_zero i
    rw [hfirst, rowCycle_at i (p + 1) (by omega), hnext]
    simp [edgeIndex, zigzag, ZMod.val_natCast_of_lt (show i.val < 2 * n by omega),
      Nat.mod_eq_of_lt hi]
  by_cases hl : p.val = 2 * n
  · have hnext : p + 1 = 0 := Fin.ext (by rw [next_val, hl]; simp)
    rw [rowCycle_at i p (by omega), hnext, rowCycle_zero, hl]
    have hzlast : zigzag n (2 * n - 1) = n := by
      unfold zigzag
      split <;> omega
    rw [hzlast]
    simp only [edgeIndex, ← Nat.cast_add,
      ZMod.val_natCast_of_lt (show n + i.val < 2 * n by omega)]
    simpa [Nat.add_mod_left] using Nat.mod_eq_of_lt hi
  have hnext : (p + 1).val = p.val + 1 := by rw [next_val, ite_eq_left (by omega)]
  rw [rowCycle_at i p (by omega), rowCycle_at i _ (by omega), hnext,
    Nat.add_sub_cancel]
  have hsum :
      (zigzag n (p.val - 1) : ZMod (2 * n)) + i.val + (zigzag n p.val + i.val) =
        (↑(zigzag n (p.val - 1) + zigzag n p.val) : ZMod (2 * n)) + ↑(i.val + i.val) := by
    push_cast
    ac_rfl
  simp only [edgeIndex]
  rw [hsum, zigzag_neighbor_sum _ (by omega) (by omega)]
  split
  · rw [ZMod.natCast_self, zero_add, ZMod.val_natCast_of_lt (show i.val + i.val < 2 * n by omega)]
    have : (i.val + i.val + 1) / 2 = i.val := by omega
    rw [this, Nat.mod_eq_of_lt hi]
  · by_cases hi0 : i.val = 0
    · simp only [hi0, add_zero, Nat.cast_zero]
      rw [ZMod.val_natCast_of_lt (show 2 * n - 1 < 2 * n by omega)]
      have : (2 * n - 1 + 1) / 2 = n := by omega
      rw [this, Nat.mod_self]
    · have hcast : (↑(2 * n - 1) : ZMod (2 * n)) + ↑(i.val + i.val) =
          (↑(i.val + i.val - 1) : ZMod (2 * n)) := by
        rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff']
        have h : 2 * n - 1 + (i.val + i.val) = 2 * n + (i.val + i.val - 1) := by omega
        rw [h, Nat.add_mod_left]
      rw [hcast, ZMod.val_natCast_of_lt (show i.val + i.val - 1 < 2 * n by omega)]
      have : (i.val + i.val - 1 + 1) / 2 = i.val := by omega
      rw [this, Nat.mod_eq_of_lt hi]

private theorem rowEdge_injective :
    Function.Injective (fun t : Fin n × Fin (2 * n + 1) => rowEdge t.1 t.2) := by
  rintro ⟨i, p⟩ ⟨j, q⟩ h
  have he := Sym2.eq_iff.mp (congrArg Subtype.val h)
  have hij : i = j := Fin.ext (by
    rw [← edgeIndex_cycle i p, ← edgeIndex_cycle j q]
    rcases he with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ha, hb]
    · rw [ha, hb, edgeIndex_comm])
  subst j
  congr 1
  rcases he with ⟨ha, _⟩ | ⟨ha, hb⟩
  · exact (rowCycle i).injective ha
  · have hn := NeZero.pos n
    have hp := p.isLt
    have hq := q.isLt
    have ha' := congrArg Fin.val ((rowCycle i).injective ha)
    have hb' := congrArg Fin.val ((rowCycle i).injective hb)
    rw [next_val] at ha' hb'
    split at ha' <;> split at hb' <;> omega

/-- Every unordered edge of the complete row graph occurs at exactly one cycle and
one position. This includes both classes of edges incident with the distinguished row. -/
theorem rowEdge_existsUnique (e : (⊤ : SimpleGraph (Row n)).edgeSet) :
    ∃! t : Fin n × Fin (2 * n + 1), rowEdge t.1 t.2 = e := by
  classical
  let f : Fin n × Fin (2 * n + 1) → (⊤ : SimpleGraph (Row n)).edgeSet :=
    fun t => rowEdge t.1 t.2
  have hcard : Fintype.card (Fin n × Fin (2 * n + 1)) =
      Fintype.card (⊤ : SimpleGraph (Row n)).edgeSet := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, card_edgeSet,
      card_edgeFinset_top_eq_card_choose_two, Fintype.card_option, ZMod.card,
      Nat.choose_two_right, Nat.add_sub_cancel,
      show (2 * n + 1) * (2 * n) = 2 * (n * (2 * n + 1)) by ac_rfl,
      Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  have hf := (Fintype.bijective_iff_injective_and_card f).mpr ⟨rowEdge_injective, hcard⟩
  obtain ⟨t, ht⟩ := hf.surjective e
  exact ⟨t, ht, fun _ hs => hf.injective (hs.trans ht.symm)⟩

/-- Translation by half the finite-row modulus. -/
def antipode (a : ZMod (2 * n)) : ZMod (2 * n) := a + (n : ZMod (2 * n))

omit [NeZero n] in
private theorem antipode_involutive : Function.Involutive (antipode (n := n)) := by
  intro a
  have h : (n : ZMod (2 * n)) + n = 0 := by
    rw [← Nat.cast_add, ← two_mul]
    exact ZMod.natCast_self _
  simp [antipode, add_assoc, h]

private theorem antipode_ne (a : ZMod (2 * n)) : antipode a ≠ a := by
  have hn := NeZero.pos n
  have hval : (n : ZMod (2 * n)).val = n := ZMod.val_natCast_of_lt (by omega)
  intro h
  have hz : (n : ZMod (2 * n)) = 0 := add_left_cancel (h.trans (add_zero a).symm)
  rw [hz, ZMod.val_zero] at hval
  omega

/-- The finite rows are paired at distance half the modulus, leaving `none` unmatched. -/
def antipodalMatching (n : ℕ) [NeZero n] : (⊤ : SimpleGraph (Row n)).Subgraph where
  verts := {x | x ≠ none}
  Adj
    | some a, some b => antipode a = b
    | _, _ => False
  adj_sub := by
    rintro (_ | a) (_ | b) h <;> try exact False.elim h
    exact (top_adj _ _).mpr (fun hab => antipode_ne a (h.trans (Option.some.inj hab).symm))
  edge_vert := by
    rintro (_ | a) (_ | b) h <;> try exact False.elim h
    exact Option.some_ne_none _
  symm.symm := by
    rintro (_ | a) (_ | b) h <;> try exact False.elim h
    exact (congrArg antipode h).symm.trans (antipode_involutive a)

/-- The actual unordered pairs in the matching are the antipodal finite-row pairs. -/
theorem mem_antipodalMatching_iff (e : Sym2 (Row n)) :
    e ∈ (antipodalMatching n).edgeSet ↔
      ∃ a : ZMod (2 * n), e = s(some a, some (antipode a)) := by
  induction e using Sym2.ind with
  | h x y =>
    constructor
    · cases x <;> cases y <;> intro h <;> try exact False.elim h
      exact ⟨_, congrArg (fun b => s(some _, some b)) (Eq.symm h)⟩
    · rintro ⟨a, ha⟩
      rw [ha]
      rfl

/-- Each finite row has exactly one neighbor in the matching. The support consists of
all the rows other than the distinguished row. -/
theorem antipodalMatching_isMatching : (antipodalMatching n).IsMatching := by
  intro x hx
  cases x with
  | none => exact (hx rfl).elim
  | some a =>
    refine ⟨some (antipode a), rfl, ?_⟩
    rintro (_ | b) h
    · cases h
    · exact congrArg some (show b = antipode a from Eq.symm h)

/-- The matching is perfect on the subtype of finite rows. -/
theorem antipodalMatching_isPerfectMatching :
    (⊤ : (antipodalMatching n).coe.Subgraph).IsPerfectMatching := by
  apply Subgraph.isPerfectMatching_iff.mpr
  intro x
  obtain ⟨y, hy, hy_unique⟩ := antipodalMatching_isMatching (n := n) x.property
  refine ⟨⟨y, (antipodalMatching n).edge_vert ((antipodalMatching n).adj_symm hy)⟩, hy, ?_⟩
  intro z hz
  exact Subtype.ext (hy_unique z.val hz)

/-- The transition at this position is the selected edge, oriented by the cycle order. -/
def selectedPosition (n : ℕ) : Fin (2 * n + 1) := ⟨n, by omega⟩

omit [NeZero n] in
private theorem zigzag_gap (p : ℕ) (hp : 0 < p) (hl : p < 2 * n) :
    if p % 2 = 0 then zigzag n p + (2 * n - p) = zigzag n (p - 1)
    else zigzag n (p - 1) + (2 * n - p) = zigzag n p := by
  unfold zigzag
  split <;> split <;> omega

private theorem antipode_iff_gap (i : Fin n) {a b d : ℕ}
    (hd : d < 2 * n) (hab : a + d = b) :
    antipode ((a : ZMod (2 * n)) + (i.val : ZMod (2 * n))) =
      (b : ZMod (2 * n)) + (i.val : ZMod (2 * n)) ↔ d = n := by
  subst b
  unfold antipode
  rw [Nat.cast_add, add_right_comm (a : ZMod (2 * n)) _ (n : ZMod (2 * n)),
    add_right_cancel_iff, add_left_cancel_iff, ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt (show n < 2 * n by have := NeZero.pos n; omega),
    Nat.mod_eq_of_lt hd, eq_comm]

/-- Exactly the middle transition of each Walecki cycle belongs to the matching. -/
theorem rowEdge_mem_antipodalMatching_iff (i : Fin n) (p : Fin (2 * n + 1)) :
    (rowEdge i p).val ∈ (antipodalMatching n).edgeSet ↔ p = selectedPosition n := by
  have hn := NeZero.pos n
  have hp := p.isLt
  change (antipodalMatching n).Adj (rowCycle i p) (rowCycle i (p + 1)) ↔ _
  have hmid : p = selectedPosition n ↔ p.val = n := Fin.ext_iff
  rw [hmid]
  by_cases hz : p.val = 0
  · have hfirst : rowCycle i p = none := (Fin.ext hz : p = 0) ▸ rowCycle_zero i
    have hnext : (p + 1).val = 1 := by rw [next_val, hz]; simp [hn]
    rw [hfirst, rowCycle_at i (p + 1) (by omega)]
    change False ↔ p.val = n
    exact ⟨False.elim, fun h => (Nat.ne_of_gt hn) (h.symm.trans hz)⟩
  by_cases hl : p.val = 2 * n
  · have hnext : p + 1 = 0 := Fin.ext (by rw [next_val, hl]; simp)
    rw [hnext, rowCycle_zero, rowCycle_at i p (by omega)]
    change False ↔ p.val = n
    exact ⟨False.elim, fun h => (show 2 * n ≠ n by omega) (hl.symm.trans h)⟩
  have hnext : (p + 1).val = p.val + 1 := by rw [next_val, ite_eq_left (by omega)]
  rw [rowCycle_at i p (by omega), rowCycle_at i _ (by omega), hnext, Nat.add_sub_cancel]
  have hgap := zigzag_gap p.val (by omega) (by omega : p.val < 2 * n)
  have hd : 2 * n - p.val < 2 * n := by omega
  have he : 2 * n - p.val = n ↔ p.val = n := by omega
  split at hgap
  · rw [(antipodalMatching n).adj_comm]
    exact (antipode_iff_gap i hd hgap).trans he
  · exact (antipode_iff_gap i hd hgap).trans he

/-- The selected unordered pair of cycle `i` is the translate of `⌊n/2⌋`
together with its antipode. -/
theorem selectedRowEdge (i : Fin n) :
    (rowEdge i (selectedPosition n)).val =
      s(some ((n / 2 : ℕ) + (i.val : ZMod (2 * n))),
        some (antipode ((n / 2 : ℕ) + (i.val : ZMod (2 * n))))) := by
  have hn := NeZero.pos n
  have hnext : (selectedPosition n + 1).val = n + 1 := by
    rw [next_val]
    change (if n < 2 * n then n + 1 else 0) = n + 1
    rw [ite_eq_left (by omega)]
  change s(rowCycle i (selectedPosition n), rowCycle i (selectedPosition n + 1)) = _
  rw [rowCycle_at i (selectedPosition n) (by simpa [selectedPosition] using hn),
    rowCycle_at i (selectedPosition n + 1) (by omega), hnext, Nat.add_sub_cancel]
  simp only [selectedPosition]
  have ha : (↑(n + n / 2) : ZMod (2 * n)) + (i.val : ZMod (2 * n)) =
      antipode ((↑(n / 2) : ZMod (2 * n)) + (i.val : ZMod (2 * n))) := by
    simp only [antipode, Nat.cast_add]
    ac_rfl
  apply Sym2.eq_iff.mpr
  by_cases h : n % 2 = 0
  · have hfirst : zigzag n (n - 1) = n + n / 2 := by unfold zigzag; split <;> omega
    have hsecond : zigzag n n = n / 2 := by simp [zigzag, h]
    rw [hfirst, hsecond]
    exact Or.inr ⟨congrArg some ha, rfl⟩
  · have hfirst : zigzag n (n - 1) = n / 2 := by unfold zigzag; split <;> omega
    have hsecond : zigzag n n = n + n / 2 := by unfold zigzag; split <;> omega
    rw [hfirst, hsecond]
    exact Or.inl ⟨rfl, congrArg some ha⟩

end Walecki
