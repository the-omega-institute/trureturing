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

end Walecki
