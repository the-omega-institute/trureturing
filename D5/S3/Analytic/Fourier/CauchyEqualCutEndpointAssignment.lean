/- GID: D5/S3/Analytic/Fourier/CauchyEqualCutEndpointAssignment
   generality: G
   mirror-B: D5/B/S3/Analytic/Fourier/CauchyEqualCutEndpointAssignment
   mirror-E: none(waiver:symbolic-proof-no-numeric-artifact)
   anchors: []
   utility: none
   digest: Exact finite endpoint assignment and closed aperture exponent at the equal Cauchy cut. -/

import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.Ring

/-! # Finite endpoint assignments at the equal Cauchy cut

The channel indices enumerate L, U, O at each successive denominator level.
The two side costs restore the outer aperture degree of each offset.
See Books #10442, equations (5) and (22).
-/

set_option autoImplicit false

namespace D5.S3.Analytic.Fourier.CauchyEqualCutEndpointAssignment

open Finset

/-- The denominator level of a channel. -/
def level (i : ℕ) : ℕ := i / 3

/-- The reduced slopes at level m are 2m, 2m, and 2m+1 in channel order. -/
def reducedSlope (i : ℕ) : ℕ := (2 * i) / 3

/-- The aperture degree of a term for a single channel selection and two assignments.
Both permutations send the offset index to a position in the selected channel list. -/
def assignmentCost {n : ℕ} (channels rows cols : Fin n → ℕ)
    (rowPerm colPerm : Equiv.Perm (Fin n)) : ℕ :=
  2 * (∑ i, level (channels i)) +
    (∑ i, rows i * (1 + reducedSlope (channels (rowPerm i)))) +
    (∑ i, cols i * (1 + reducedSlope (channels (colPerm i))))

/-- Excess above the initial offset lists on the two sides. -/
def offsetExcess {n : ℕ} (rows cols : Fin n → ℕ) : ℕ :=
  ∑ i, (rows i - i.val + (cols i - i.val))

/-- The excess sum of selected levels over the canonical prefix. -/
def levelExcess {n : ℕ} (channels : Fin n → ℕ) : ℕ :=
  (∑ i, level (channels i)) - ∑ i : Fin n, level i.val

/-- The closed aperture exponent, indexed by the rank modulo three. -/
def apertureExponent (n : ℕ) : ℕ :=
  let j := n / 3
  if n % 3 = 0 then 3 * j * (j + 1) * (2 * j - 1)
  else if n % 3 = 1 then j * (6 * j ^ 2 + 9 * j + 1)
  else 6 * j ^ 3 + 15 * j ^ 2 + 9 * j + 2

private def prefixCost (n : ℕ) : ℕ :=
  2 * ∑ i ∈ range n, (level i + (n - 1 - i) * (1 + reducedSlope i))

private def slopeSum (n : ℕ) : ℕ :=
  ∑ i ∈ range n, reducedSlope i

private theorem slopeSum_succ (n : ℕ) :
    slopeSum (n + 1) = slopeSum n + reducedSlope n := by
  exact sum_range_succ reducedSlope n

private theorem prefixCost_succ (n : ℕ) :
    prefixCost (n + 1) = prefixCost n + 2 * (level n + n + slopeSum n) := by
  unfold prefixCost
  rw [sum_range_succ]
  have hsum : (∑ i ∈ range n, (level i + (n + 1 - 1 - i) * (1 + reducedSlope i))) =
      (∑ i ∈ range n, (level i + (n - 1 - i) * (1 + reducedSlope i))) +
      (n + slopeSum n) := by
    calc
      _ = ∑ i ∈ range n, ((level i + (n - 1 - i) * (1 + reducedSlope i)) +
          (1 + reducedSlope i)) := by
        apply sum_congr rfl
        intro i hi
        have hil := mem_range.mp hi
        have hstep : n + 1 - 1 - i = (n - 1 - i) + 1 := by omega
        rw [hstep, add_mul, one_mul, add_assoc]
      _ = _ := by simp [slopeSum, sum_add_distrib]
  rw [hsum]
  simp only [Nat.add_sub_cancel, Nat.sub_self, zero_mul, add_zero]
  omega

private theorem slopeSum_triple (j : ℕ) :
    slopeSum (3 * j) + 2 * j = 3 * j ^ 2 := by
  induction j with
  | zero => simp [slopeSum]
  | succ j ih =>
    have e0 : reducedSlope (3 * j) = 2 * j := by unfold reducedSlope; omega
    have e1 : reducedSlope (3 * j + 1) = 2 * j := by unfold reducedSlope; omega
    have e2 : reducedSlope (3 * j + 2) = 2 * j + 1 := by unfold reducedSlope; omega
    have hn : 3 * (j + 1) = 3 * j + 1 + 1 + 1 := by omega
    rw [hn, slopeSum_succ, slopeSum_succ, slopeSum_succ, e0, e1, e2]
    calc
      _ = (slopeSum (3 * j) + 2 * j) + (6 * j + 3) := by ring
      _ = _ := by rw [ih]; ring

private theorem prefixCost_step (j s : ℕ) (hs : s < 3) :
    prefixCost (3 * j + s + 1) =
      prefixCost (3 * j + s) + (6 * j ^ 2 + 4 * j + 4 * j * s + 2 * s) := by
  rw [prefixCost_succ]
  have hlevel : level (3 * j + s) = j := by unfold level; omega
  have hslope : slopeSum (3 * j + s) + 2 * j = 3 * j ^ 2 + 2 * j * s := by
    have e0 : reducedSlope (3 * j) = 2 * j := by unfold reducedSlope; omega
    have e1 : reducedSlope (3 * j + 1) = 2 * j := by unfold reducedSlope; omega
    have h := slopeSum_triple j
    have hc : s = 0 ∨ s = 1 ∨ s = 2 := by omega
    rcases hc with rfl | rfl | rfl
    · simpa using h
    · rw [slopeSum_succ, e0]
      omega
    · change slopeSum (3 * j + 1 + 1) + 2 * j = _
      rw [slopeSum_succ, slopeSum_succ, e0, e1]
      rw [Nat.mul_comm (2 * j) 2]
      omega
  rw [hlevel]
  rw [Nat.mul_add, Nat.mul_add]
  have hm : 2 * (2 * j * s) = 4 * j * s := by ring
  omega

private theorem prefixCost_triple (j : ℕ) :
    prefixCost (3 * j) + 3 * j = 6 * j ^ 3 + 3 * j ^ 2 := by
  induction j with
  | zero => simp [prefixCost]
  | succ j ih =>
    have hn : 3 * (j + 1) = 3 * j + 2 + 1 := by omega
    rw [hn, prefixCost_step j 2 (by decide)]
    change prefixCost (3 * j + 1 + 1) + _ + _ = _
    rw [prefixCost_step j 1 (by decide)]
    change prefixCost (3 * j + 0 + 1) + _ + _ + _ = _
    rw [prefixCost_step j 0 (by decide), Nat.add_zero (3 * j)]
    calc
      _ = (prefixCost (3 * j) + 3 * j) + (18 * j ^ 2 + 24 * j + 9) := by ring
      _ = _ := by rw [ih]; ring

private theorem prefixCost_closed (n : ℕ) : prefixCost n = apertureExponent n := by
  let j := n / 3
  let s := n % 3
  have hn : n = 3 * j + s := by dsimp [j, s]; omega
  have hs : s = 0 ∨ s = 1 ∨ s = 2 := by dsimp [s]; omega
  have hb := prefixCost_triple j
  change prefixCost n =
    (if s = 0 then 3 * j * (j + 1) * (2 * j - 1)
     else if s = 1 then j * (6 * j ^ 2 + 9 * j + 1)
     else 6 * j ^ 3 + 15 * j ^ 2 + 9 * j + 2)
  rcases hs with hs | hs | hs
  · rw [ite_eq_left hs, hn, hs, Nat.add_zero]
    obtain rfl | j := j
    · simp [prefixCost]
    · have he : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
      rw [he]
      have hpoly : 3 * (j + 1) * (j + 1 + 1) * (2 * j + 1) + 3 * (j + 1) =
          6 * (j + 1) ^ 3 + 3 * (j + 1) ^ 2 := by ring
      omega
  · rw [ite_eq_right (by omega), ite_eq_left hs, hn, hs]
    change prefixCost (3 * j + 0 + 1) = _
    rw [prefixCost_step j 0 (by decide), Nat.add_zero (3 * j)]
    have hpoly : j * (6 * j ^ 2 + 9 * j + 1) + 3 * j =
        (6 * j ^ 3 + 3 * j ^ 2) + (6 * j ^ 2 + 4 * j) := by ring
    omega
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), hn, hs]
    change prefixCost (3 * j + 1 + 1) = _
    rw [prefixCost_step j 1 (by decide)]
    change prefixCost (3 * j + 0 + 1) + _ = _
    rw [prefixCost_step j 0 (by decide), Nat.add_zero (3 * j)]
    have hpoly : (6 * j ^ 3 + 15 * j ^ 2 + 9 * j + 2) + 3 * j =
        (6 * j ^ 3 + 3 * j ^ 2) + (6 * j ^ 2 + 4 * j) +
        (6 * j ^ 2 + 4 * j + 4 * j * 1 + 2 * 1) := by ring
    omega

private theorem initial_le {n : ℕ} {a : Fin n → ℕ} (ha : StrictMono a) (i : Fin n) :
    i.val ≤ a i := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have h := ha (Fin.castSucc_lt_succ (i := i))
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih h)

private theorem prefixCost_eq_assignment (n : ℕ) :
    prefixCost n = assignmentCost (n := n) Fin.val Fin.val Fin.val Fin.revPerm Fin.revPerm := by
  unfold prefixCost assignmentCost
  rw [← Fin.sum_univ_eq_sum_range, sum_add_distrib, mul_add]
  have hrev :
      (∑ i : Fin n, i.val * (1 + reducedSlope (Fin.revPerm i).val)) =
      ∑ i : Fin n, (n - 1 - i.val) * (1 + reducedSlope i.val) := by
    calc
      _ = ∑ i : Fin n, (Fin.revPerm i).val * (1 + reducedSlope
          (Fin.revPerm (Fin.revPerm i)).val) := (Equiv.sum_comp Fin.revPerm _).symm
      _ = _ := by
        apply sum_congr rfl
        intro i _
        simp only [Fin.revPerm_apply, Fin.rev_rev]
        congr 1
        change n - (i.val + 1) = n - 1 - i.val
        omega
  rw [hrev]
  omega

/-- For fixed strictly increasing channels and offsets, reversal simultaneously minimizes both
side costs in (22). The global lower bound includes the offset excess and twice the excess
of selected levels. The canonical prefix and initial offsets attain the closed exponent (5). -/
theorem endpoint_assignment_minimum (n : ℕ) :
    (∀ (channels rows cols : Fin n → ℕ),
      StrictMono channels → StrictMono rows → StrictMono cols →
      apertureExponent n + offsetExcess rows cols + 2 * levelExcess channels ≤
          assignmentCost channels rows cols Fin.revPerm Fin.revPerm ∧
        ∀ rowPerm colPerm : Equiv.Perm (Fin n),
          assignmentCost channels rows cols Fin.revPerm Fin.revPerm ≤
            assignmentCost channels rows cols rowPerm colPerm) ∧
    assignmentCost (n := n) Fin.val Fin.val Fin.val Fin.revPerm Fin.revPerm =
      apertureExponent n := by
  have hm : Monotone level := fun _ _ h => Nat.div_le_div_right h
  have hg : Monotone reducedSlope := fun _ _ h =>
    Nat.div_le_div_right (Nat.mul_le_mul_left 2 h)
  have hcanonical : assignmentCost (n := n) Fin.val Fin.val Fin.val Fin.revPerm Fin.revPerm =
      apertureExponent n := (prefixCost_eq_assignment n).symm.trans (prefixCost_closed n)
  refine ⟨?_, hcanonical⟩
  intro channels rows cols hchannels hrows hcols
  let weight (i : Fin n) := 1 + reducedSlope (channels (Fin.revPerm i))
  have hweight : Antitone weight := by
    intro i j hij
    exact Nat.add_le_add_left (hg (hchannels.monotone (Fin.rev_le_rev.mpr hij))) 1
  constructor
  · have hlevels : (∑ i : Fin n, level i.val) ≤ ∑ i, level (channels i) :=
      sum_le_sum fun i _ => hm (initial_le hchannels i)
    have hside (offsets : Fin n → ℕ) (hs : StrictMono offsets) :
        (∑ i : Fin n, i.val * (1 + reducedSlope (Fin.revPerm i).val)) +
          (∑ i : Fin n, (offsets i - i.val)) ≤ ∑ i : Fin n, offsets i * weight i := by
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro i _
      have hi := initial_le hs i
      have hw := Nat.add_le_add_left (hg (initial_le hchannels (Fin.revPerm i))) 1
      have hpos : 1 ≤ weight i := Nat.le_add_right 1 _
      have hextra : offsets i - i.val ≤ (offsets i - i.val) * weight i := by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left (offsets i - i.val) hpos
      calc
        _ ≤ i.val * weight i + (offsets i - i.val) * weight i :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hw) hextra
        _ = _ := by rw [← add_mul, Nat.add_comm i.val, Nat.sub_add_cancel hi]
    have hrow := hside rows hrows
    have hcol := hside cols hcols
    rw [← hcanonical]
    unfold assignmentCost offsetExcess levelExcess
    rw [sum_add_distrib]
    change 2 * (∑ i : Fin n, level i.val) + _ + _ + _ + _ ≤
      2 * (∑ i : Fin n, level (channels i)) +
        (∑ i : Fin n, rows i * weight i) + ∑ i : Fin n, cols i * weight i
    omega
  · intro rowPerm colPerm
    have hside (offsets : Fin n → ℕ) (ho : StrictMono offsets) (σ : Equiv.Perm (Fin n)) :
        (∑ i : Fin n, offsets i * weight i) ≤
          ∑ i : Fin n, offsets i * (1 + reducedSlope (channels (σ i))) := by
      have ha : AntivaryOn offsets weight (↑(univ : Finset (Fin n))) :=
        (ho.monotone.monotoneOn _).antivaryOn (hweight.antitoneOn _)
      have h := ha.sum_mul_le_sum_mul_comp_perm (σ := σ.trans Fin.revPerm)
        (by simp)
      simpa [weight] using h
    exact Nat.add_le_add (Nat.add_le_add_left (hside rows hrows rowPerm) _)
      (hside cols hcols colPerm)

end D5.S3.Analytic.Fourier.CauchyEqualCutEndpointAssignment
