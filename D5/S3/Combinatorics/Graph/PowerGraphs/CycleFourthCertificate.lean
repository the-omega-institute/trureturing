/- GID: D5/S3/Combinatorics/Graph/PowerGraphs/CycleFourthCertificate
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/PowerGraphs/CycleFourthCertificate
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.Data.Fintype.Fin]
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/PowerGraphs/CycleFourthIsoperimetry.classification; instance=D5/S3/Combinatorics/Graph/PowerGraphs/CycleFourthCertificate.certificate
   digest: Excludes low-cost split runs in cyclic binary words with four-bit history. -/

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Abel
import Lean.Elab.Tactic.Omega

/-! # A finite certificate for the fourth-power cycle deficit -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.PowerGraphs.CycleFourthCertificate

abbrev Word := Fin 16

private def digit (b : Bool) : Nat :=
  if b then 1 else 0

private theorem digit_eq_toNat (b : Bool) : digit b = b.toNat := by
  cases b <;> rfl

private def bit (w : Word) (i : Nat) : Nat :=
  (w.val / 2 ^ i) % 2

-- The oldest bit is most significant.
private def shift (w : Word) (b : Bool) : Word :=
  ⟨(2 * w.val + digit b) % 16, Nat.mod_lt _ (by decide)⟩

private def charge (w : Word) (b : Bool) : Nat :=
  if b then 4 - (bit w 0 + bit w 1 + bit w 2 + bit w 3) else 0

private def rise (w : Word) (b : Bool) : Nat :=
  if b && (bit w 0 == 0) then 1 else 0

structure State where
  word : Word
  cost : Nat
  len : Nat
  zeros : Nat
  ones : Nat
  rises : Nat
  deriving DecidableEq

def start (s : Word) : State :=
  ⟨s, 0, 0, 0, 0, 0⟩

private def advance (p : State) (b : Bool) : State :=
  ⟨shift p.word b, p.cost + charge p.word b, p.len + 1,
    p.zeros + digit (!b), p.ones + digit b, p.rises + rise p.word b⟩

-- The counters count only the appended inputs. The seed supplies history.
def run (p : State) : List Bool → State
  | [] => p
  | b :: bs => run (advance p b) bs

private def cap (p : State) : State :=
  ⟨p.word, p.cost, min 11 p.len, min 5 p.zeros, min 5 p.ones, min 2 p.rises⟩

private theorem cap_add (k n d : Nat) :
    min k (min k n + d) = min k (n + d) := by
  by_cases h : k ≤ n
  · rw [Nat.min_eq_left h, Nat.min_eq_left (show k ≤ k + d by omega),
      Nat.min_eq_left (show k ≤ n + d by omega)]
  · rw [Nat.min_eq_right (show n ≤ k by omega)]

private theorem cap_advance (p : State) (b : Bool) :
    cap (advance (cap p) b) = cap (advance p b) := by
  cases p
  simp [cap, advance, cap_add]

private def trailingZeros (w : Word) : Nat :=
  if bit w 0 = 1 then 0
  else if bit w 1 = 1 then 1
  else if bit w 2 = 1 then 2
  else if bit w 3 = 1 then 3
  else 4

private theorem wordProgress : ∀ w : Word, trailingZeros w ≤ 4 ∧
    ∀ b : Bool,
      trailingZeros w ≤ 2 * charge w b + trailingZeros (shift w b) ∧
      (shift w b ≠ w →
        trailingZeros w < 2 * charge w b + trailingZeros (shift w b)) := by
  decide

private def rank (p : State) : Nat :=
  47 - (2 * p.cost + trailingZeros p.word + p.len + p.zeros + p.ones + p.rises)

private theorem cap_mono (k n d : Nat) :
    min k n ≤ min k (n + d) :=
  Nat.le_min.mpr ⟨Nat.min_le_left _ _, (Nat.min_le_right _ _).trans (by omega)⟩

private theorem rank_decreases (p : State) (b : Bool)
    (hne : cap (advance p b) ≠ cap p)
    (hbudget : (advance p b).cost ≤ 10) :
    rank (cap (advance p b)) < rank (cap p) := by
  rcases p with ⟨w, c, n, z, o, r⟩
  have ht := (wordProgress (shift w b)).1
  obtain ⟨hwle, hwlt⟩ := (wordProgress w).2 b
  have hn := cap_mono 11 n 1
  have hz := cap_mono 5 z (digit (!b))
  have ho := cap_mono 5 o (digit b)
  have hr := cap_mono 2 r (rise w b)
  have hn' := Nat.min_le_left 11 (n + 1)
  have hz' := Nat.min_le_left 5 (z + digit (!b))
  have ho' := Nat.min_le_left 5 (o + digit b)
  have hr' := Nat.min_le_left 2 (r + rise w b)
  simp only [rank, cap, advance] at hbudget ⊢
  by_cases hw : shift w b = w
  · have hchange : ¬ (c + charge w b = c ∧ min 11 (n + 1) = min 11 n ∧
        min 5 (z + digit (!b)) = min 5 z ∧ min 5 (o + digit b) = min 5 o ∧
        min 2 (r + rise w b) = min 2 r) := by
      rintro ⟨hc, hn, hz, ho, hr⟩
      exact hne (by simp only [cap, advance, hw, hc, hn, hz, ho, hr])
    rw [hw] at ht ⊢
    omega (config := { splitMinMax := false })
  · have hstrict := hwlt hw
    omega (config := { splitMinMax := false })

-- Row s gives lower bounds on the additional cost to return to s.
private def returnBounds : Array (Array Nat) := #[
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[4, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[4, 0, 0, 2, 3, 3, 2, 2, 3, 0, 3, 2, 2, 3, 2, 2],
  #[7, 3, 5, 0, 5, 5, 4, 4, 6, 2, 5, 4, 4, 5, 4, 4],
  #[4, 0, 0, 2, 0, 0, 2, 1, 3, 0, 0, 2, 2, 0, 1, 1],
  #[7, 3, 3, 4, 6, 0, 4, 3, 6, 3, 2, 4, 5, 2, 3, 3],
  #[7, 3, 5, 0, 5, 2, 0, 2, 6, 2, 4, 0, 4, 1, 2, 2],
  #[9, 5, 6, 2, 7, 3, 4, 0, 8, 4, 5, 1, 6, 2, 3, 3],
  #[4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[7, 3, 3, 2, 3, 3, 2, 2, 6, 0, 3, 2, 2, 3, 2, 2],
  #[7, 3, 3, 2, 6, 0, 2, 1, 6, 3, 0, 2, 5, 0, 1, 1],
  #[9, 5, 5, 3, 8, 2, 3, 2, 8, 5, 4, 0, 7, 1, 2, 2],
  #[7, 3, 5, 0, 5, 2, 0, 0, 6, 2, 4, 0, 0, 1, 0, 0],
  #[9, 5, 7, 2, 7, 4, 2, 1, 8, 4, 6, 2, 6, 0, 1, 1],
  #[9, 5, 6, 2, 7, 3, 4, 0, 8, 4, 5, 1, 6, 2, 0, 0],
  #[10, 6, 7, 3, 8, 4, 5, 1, 9, 5, 6, 2, 7, 3, 4, 0]
]

private def dist (s w : Word) : Nat :=
  (returnBounds.getD s.val #[]).getD w.val 0

private theorem dist_spec : ∀ s : Word, dist s s = 0 ∧
    ∀ (w : Word) (b : Bool), dist s w ≤ charge w b + dist s (shift w b) := by
  decide +kernel

private theorem return_cost (s : Word) (p : State) (bs : List Bool)
    (hclosed : (run p bs).word = s) :
    p.cost + dist s p.word ≤ (run p bs).cost := by
  induction bs generalizing p with
  | nil =>
      change p.word = s at hclosed
      simp [run, hclosed, (dist_spec s).1]
  | cons b bs ih =>
      change (run (advance p b) bs).word = s at hclosed
      have htail := ih (advance p b) hclosed
      change p.cost + charge p.word b + dist s (shift p.word b) ≤
        (run (advance p b) bs).cost at htail
      have hedge := (dist_spec s).2 p.word b
      change p.cost + dist s p.word ≤ (run (advance p b) bs).cost
      omega

private def accepts (s : Word) (p : State) : Prop :=
  p.word = s ∧ p.len = 11 ∧ p.zeros = 5 ∧ p.ones = 5 ∧ p.rises = 2

private instance (s : Word) (p : State) : Decidable (accepts s p) := by
  unfold accepts
  infer_instance

private def skip (s : Word) (p q : State) : Prop :=
  q = p ∨ 10 < q.cost + dist s q.word

private instance (s : Word) (p q : State) : Decidable (skip s p q) := by
  unfold skip
  infer_instance

private def safe (s : Word) : Nat → State → Bool
  | 0, _ => false
  | fuel + 1, p =>
      if accepts s p then false
      else
        let visit := fun b : Bool =>
          let q := cap (advance p b)
          if skip s p q then true else safe s fuel q
        visit false && visit true

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- Kernel reduction explores the bounded tree from all sixteen seeds.
private theorem certificate :
    ∀ s : Word, safe s 48 (cap (start s)) = true := by
  decide +kernel

private theorem safe_sound (s : Word) (bs : List Bool) (p : State) (fuel : Nat)
    (hfuel : rank (cap p) < fuel) (hsafe : safe s fuel (cap p) = true)
    (hclosed : (run p bs).word = s) (hcost : (run p bs).cost ≤ 10) :
    ¬ accepts s (cap (run p bs)) := by
  induction bs generalizing p fuel with
  | nil =>
      intro ha
      change accepts s (cap p) at ha
      cases fuel with
      | zero => simp [safe] at hsafe
      | succ f => simp [safe, ha] at hsafe
  | cons b bs ih =>
      let q := advance p b
      change (run q bs).word = s at hclosed
      change (run q bs).cost ≤ 10 at hcost
      change ¬ accepts s (cap (run q bs))
      by_cases hsame : cap q = cap p
      · exact ih q fuel (by rwa [hsame]) (by rwa [hsame]) hclosed hcost
      · cases fuel with
        | zero => simp [safe] at hsafe
        | succ f =>
            have hhere : ¬ accepts s (cap p) := by
              intro ha
              simp [safe, ha] at hsafe
            have hbranches := hsafe
            simp only [safe, ite_eq_right hhere, Bool.and_eq_true_iff] at hbranches
            have hbranch :
                (if skip s (cap p) (cap q) then true else safe s f (cap q)) =
                  true := by
              change (if skip s (cap p) (cap (advance p b)) then true
                else safe s f (cap (advance p b))) = true
              rw [← cap_advance p b]
              cases b
              · exact hbranches.1
              · exact hbranches.2
            have hbound := (return_cost s q bs hclosed).trans hcost
            have hskip : ¬ skip s (cap p) (cap q) := by
              unfold skip
              change ¬ (cap q = cap p ∨ 10 < q.cost + dist s q.word)
              exact fun h => h.elim hsame (fun hover => (Nat.not_lt_of_ge hbound) hover)
            have hnext : safe s f (cap q) = true := by
              simpa only [ite_eq_right hskip] using hbranch
            have hqcost : q.cost ≤ 10 := by omega
            have hrank : rank (cap q) < rank (cap p) := rank_decreases p b hsame hqcost
            exact ih q f (by omega) hnext hclosed hcost

/-- A closed walk of length at least eleven, with at least five inputs of each
color and two rises, cannot have cost at most ten. -/
theorem closedWalk_not_cost_le_ten (s : Word) (bs : List Bool)
    (hclosed : (run (start s) bs).word = s)
    (hlen : 11 ≤ (run (start s) bs).len)
    (hzeros : 5 ≤ (run (start s) bs).zeros)
    (hones : 5 ≤ (run (start s) bs).ones)
    (hrises : 2 ≤ (run (start s) bs).rises) :
    ¬ (run (start s) bs).cost ≤ 10 := by
  intro hcost
  have hfuel : rank (cap (start s)) < 48 := by
    unfold rank
    omega
  exact safe_sound s bs (start s) 48 hfuel (certificate s) hclosed hcost
    ⟨hclosed, Nat.min_eq_left hlen, Nat.min_eq_left hzeros,
      Nat.min_eq_left hones, Nat.min_eq_left hrises⟩


open scoped BigOperators Fin.NatCast

private def encode (a b c d : Bool) : Word :=
  shift (shift (shift (shift 0 a) b) c) d

private theorem encode_step : ∀ a b c d e : Bool,
    shift (encode a b c d) e = encode b c d e := by decide

private theorem encode_charge : ∀ a b c d e : Bool,
    charge (encode a b c d) e =
      digit (e && !d) + digit (e && !c) + digit (e && !b) + digit (e && !a) := by
  decide

private theorem encode_rise : ∀ a b c d e : Bool,
    rise (encode a b c d) e = digit (e && !d) := by decide

private def history {n : Nat} [NeZero n] (w : Fin n → Bool) (i : Fin n) : Word :=
  encode (w (i - 4)) (w (i - 3)) (w (i - 2)) (w (i - 1))

private theorem advance_history {n : Nat} [NeZero n] (w : Fin n → Bool) (i : Fin n) :
    shift (history w i) (w i) = history w (i + 1) := by
  rw [history, encode_step, history]
  have h₄ : i + 1 - 4 = i - 3 := by
    rw [show (4 : Fin n) = 1 + 3 from Nat.cast_add 1 3]
    abel
  have h₃ : i + 1 - 3 = i - 2 := by
    rw [show (3 : Fin n) = 1 + 2 from Nat.cast_add 1 2]
    abel
  have h₂ : i + 1 - 2 = i - 1 := by
    rw [show (2 : Fin n) = 1 + 1 from Nat.cast_add 1 1]
    abel
  rw [h₄, h₃, h₂, add_sub_cancel_right]

/-- One unit for each of the four preceding cyclic positions colored zero
when the current position is colored one. -/
def cyclicCharge {n : Nat} [NeZero n] (w : Fin n → Bool) (i : Fin n) : Nat :=
  (w i && !w (i - 1)).toNat + (w i && !w (i - 2)).toNat +
    (w i && !w (i - 3)).toNat + (w i && !w (i - 4)).toNat

private def inputs {n : Nat} [NeZero n] (w : Fin n → Bool) : Nat → List Bool
  | 0 => []
  | j + 1 => inputs w j ++ [w (j : Fin n)]

private theorem run_append (p : State) (xs ys : List Bool) :
    run p (xs ++ ys) = run (run p xs) ys := by
  induction xs generalizing p with
  | nil => rfl
  | cons b bs ih => exact ih (advance p b)

private theorem run_prefix {n : Nat} [NeZero n] (w : Fin n → Bool) (j : Nat) :
    let p := run (start (history w 0)) (inputs w j)
    p.word = history w (j : Fin n) ∧ p.len = j ∧
      p.zeros = ∑ k ∈ Finset.range j, digit (!w (k : Fin n)) ∧
      p.ones = ∑ k ∈ Finset.range j, digit (w (k : Fin n)) ∧
      p.rises = ∑ k ∈ Finset.range j,
        digit (w (k : Fin n) && !w ((k : Fin n) - 1)) ∧
      p.cost = ∑ k ∈ Finset.range j, cyclicCharge w (k : Fin n) := by
  induction j with
  | zero => simp [run, start, inputs]
  | succ j ih =>
    dsimp only at ih ⊢
    obtain ⟨hword, hlen, hzeros, hones, hrises, hcost⟩ := ih
    rw [inputs, run_append]
    simp only [run, advance, hword, hlen, hzeros, hones, hrises, hcost,
      Finset.sum_range_succ, Nat.cast_add, Nat.cast_one, advance_history]
    simp [history, encode_rise, encode_charge, cyclicCharge, digit_eq_toNat]

private theorem sum_cast_range {n : Nat} [NeZero n] (f : Fin n → Nat) :
    (∑ j ∈ Finset.range n, f (j : Fin n)) = ∑ i : Fin n, f i := by
  rw [Finset.sum_fin_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j hj
  rw [dif_pos (Finset.mem_range.mp hj)]
  congr 1
  apply Fin.ext
  rw [Fin.val_natCast]
  exact Nat.mod_eq_of_lt (Finset.mem_range.mp hj)

/-- A cyclic word with two rises and at least five positions of each color
has total charge at least eleven when its length is at least eleven. -/
theorem cyclic_not_charge_le_ten {n : Nat} (w : Fin (n + 1) → Bool)
    (hlen : 11 ≤ n + 1)
    (hzeros : 5 ≤ ∑ i : Fin (n + 1), (!w i).toNat)
    (hones : 5 ≤ ∑ i : Fin (n + 1), (w i).toNat)
    (hrises : 2 ≤ ∑ i : Fin (n + 1), (w i && !w (i - 1)).toNat) :
    ¬ (∑ i : Fin (n + 1), cyclicCharge w i) ≤ 10 := by
  obtain ⟨hword, hlength, hz, ho, hr, hc⟩ := run_prefix w (n + 1)
  rw [show (↑(n + 1 : Nat) : Fin (n + 1)) = 0 by simp] at hword
  simp only [digit_eq_toNat] at hz ho hr
  rw [sum_cast_range (fun i => (!w i).toNat)] at hz
  rw [sum_cast_range (fun i => (w i).toNat)] at ho
  rw [sum_cast_range (fun i => (w i && !w (i - 1)).toNat)] at hr
  rw [sum_cast_range (cyclicCharge w)] at hc
  intro hcost
  refine closedWalk_not_cost_le_ten (history w 0) (inputs w (n + 1)) hword ?_ ?_ ?_ ?_ ?_
  · rw [hlength]
    exact hlen
  · rw [hz]
    exact hzeros
  · rw [ho]
    exact hones
  · rw [hr]
    exact hrises
  · rw [hc]
    exact hcost

end D5.S3.Combinatorics.Graph.PowerGraphs.CycleFourthCertificate
