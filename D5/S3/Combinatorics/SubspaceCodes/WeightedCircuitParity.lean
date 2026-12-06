/- GID: D5/S3/Combinatorics/SubspaceCodes/WeightedCircuitParity
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SubspaceCodes/WeightedCircuitParity
   mirror-E: none(waiver:symbolic-weighted-parity-rank-bound)
   anchors: []
   utility: none
   digest: Rank-restricted antichain bounds for weighted circuit Walsh response and deletion loss. -/

import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace D5.S3.Combinatorics.SubspaceCodes.WeightedCircuitParity
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def tent (s x : R) : R := max (s - |x|) 0

private theorem foldAbs (x t : R) (ht : 0 ≤ t) :
    |x+t|+|x-t| = 2*|x|+2*tent t x := by
  unfold tent
  rcases le_or_gt 0 x with hx | hx
  · by_cases h : t ≤ x
    · rw [abs_of_nonneg (by linarith : 0 ≤ x+t), abs_of_nonneg (by linarith : 0 ≤ x-t),
          abs_of_nonneg hx, max_eq_right (by linarith : t-x ≤ 0)]
      ring
    · rw [abs_of_nonneg (by linarith : 0 ≤ x+t), abs_of_nonpos (by linarith : x-t ≤ 0),
          abs_of_nonneg hx, max_eq_left (by linarith : 0 ≤ t-x)]
      ring
  · by_cases h : t ≤ -x
    · rw [abs_of_nonpos (by linarith : x+t ≤ 0), abs_of_nonpos (by linarith : x-t ≤ 0),
          abs_of_neg hx, max_eq_right (by linarith : t - -x ≤ 0)]
      ring
    · rw [abs_of_nonneg (by linarith : 0 ≤ x+t), abs_of_nonpos (by linarith : x-t ≤ 0),
          abs_of_neg hx, max_eq_left (by linarith : 0 ≤ t - -x)]
      ring

/-- Average over the last two independent signs, with their product inserted. -/
def pairParity (a b x : R) : R :=
  (|x+(a+b)|+|x-(a+b)|-|x+(a-b)|-|x-(a-b)|)/4

theorem pairParity_tents (a b x : R) (hb : 0 ≤ b) (hab : b ≤ a) :
    pairParity a b x = (tent (a+b) x - tent (a-b) x)/2 := by
  unfold pairParity
  have hp := foldAbs x (a+b) (by linarith)
  have hm := foldAbs x (a-b) (by linarith)
  linarith

theorem pairParity_trapezoid (a b x : R) (hb : 0 ≤ b) (hab : b ≤ a) :
    pairParity a b x = min b (tent (a+b) x / 2) := by
  rw [pairParity_tents a b x hb hab]
  unfold tent
  by_cases h : |x| ≤ a-b
  · rw [max_eq_left (by linarith : 0 ≤ a+b-|x|),
        max_eq_left (by linarith : 0 ≤ a-b-|x|),
        min_eq_left (by linarith : b ≤ (a+b-|x|)/2)]
    ring
  · rw [max_eq_right (by linarith : a-b-|x| ≤ 0)]
    by_cases h' : |x| ≤ a+b
    · rw [max_eq_left (by linarith : 0 ≤ a+b-|x|),
          min_eq_right (by linarith : (a+b-|x|)/2 ≤ b)]
      ring
    · rw [max_eq_right (by linarith : a+b-|x| ≤ 0),
          min_eq_right (by linarith : 0/2 ≤ b)]
      ring

theorem pairParity_bound (a b x : R) (hb : 0 ≤ b) (hab : b ≤ a) :
    0 ≤ pairParity a b x ∧ pairParity a b x ≤ b := by
  rw [pairParity_trapezoid a b x hb hab]
  exact ⟨le_min hb (div_nonneg (le_max_right _ _) (by norm_num)), min_le_left _ _⟩

/-- A chain's nonzero responses cannot be two steps apart. -/
theorem pairParity_separated (a b x y : R) (hb : 0 ≤ b) (hab : b ≤ a)
    (hsep : 4*a ≤ y-x) : pairParity a b x = 0 ∨ pairParity a b y = 0 := by
  rw [pairParity_trapezoid a b x hb hab, pairParity_trapezoid a b y hb hab]
  by_cases hx : a+b ≤ |x|
  · left
    unfold tent
    rw [max_eq_right (by linarith : a+b-|x| ≤ 0)]
    simpa using (min_eq_right hb : min b 0 = 0)
  · right
    have hxlt := lt_of_not_ge hx
    have hy : a+b ≤ |y| := by
      have hx' := neg_abs_le x
      have hy' := le_abs_self y
      linarith [hxlt]
    unfold tent
    rw [max_eq_right (by linarith : a+b-|y| ≤ 0)]
    simpa using (min_eq_right hb : min b 0 = 0)

/-- Equal unit weights make the kernel a delta on the even lattice. -/
theorem equalUnit_evenKnot (k : ℤ) :
    pairParity 1 1 (2*(k : R)) = if k = 0 then 1 else 0 := by
  rw [pairParity_trapezoid _ _ _ (by norm_num) (by norm_num)]
  unfold tent
  by_cases hk : k = 0
  · simp [hk]
  · rw [ite_eq_right (fun h => (hk h).elim), abs_mul, abs_of_pos (by norm_num : (0:R) < 2)]
    have hk' : (1 : R) ≤ |(k : R)| := by
      rcases lt_or_gt_of_ne hk with h | h
      · have h' : (k : R) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
        rw [abs_of_nonpos (by linarith)]
        linarith
      · have h' : (1 : R) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
        rw [abs_of_nonneg (by linarith)]
        linarith
    rw [max_eq_right (by linarith : 1+1-2*|(k:R)| ≤ 0)]
    norm_num

/-- For a single sign, inserting a larger independent weight cannot reduce the score.
    Common factor two omitted. -/
theorem independentPair_weightMono (x a b : R) (ha : 0 ≤ a) (hab : a ≤ b) :
    |x+a|+|x-a| ≤ |x+b|+|x-b| := by
  rw [foldAbs x a ha, foldAbs x b (ha.trans hab)]
  have h : tent a x ≤ tent b x := max_le_max (by linarith) le_rfl
  linarith

/-- The finite signed expectation on even lattice shifts is exactly a signed level mass. -/
theorem signedEvenKnot_sum {ι : Type*} (S : Finset ι) (p : ι → R)
    (k : ι → ℤ) (j : ℤ) :
    (∑ i ∈ S, p i * pairParity 1 1 (2*((j+k i : ℤ) : R))) =
    ∑ i ∈ S, if j + k i = 0 then p i else 0 := by
  apply Finset.sum_congr rfl
  intro i _
  rw [equalUnit_evenKnot]
  split <;> simp

/-- Minimum-label independent score loss after averaging the second-smallest sign. -/
def discardTent (a b x : R) : R := tent b (|x| - a) / 2

theorem discardTent_actual (a b x : R) (hb : 0 ≤ b) (hab : b ≤ a) :
    (|x+a+b|+|x+a-b|+|x-a+b|+|x-a-b|)/4 -
      (|x+a|+|x-a|)/2 = discardTent a b x := by
  have hp := foldAbs (x+a) b hb
  have hm := foldAbs (x-a) b hb
  have hfold : (|x+a+b|+|x+a-b|+|x-a+b|+|x-a-b|)/4 -
      (|x+a|+|x-a|)/2 = (tent b (x+a) + tent b (x-a))/2 := by linarith
  rw [hfold]
  unfold discardTent tent
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg (by linarith : 0 ≤ x+a),
        max_eq_right (by linarith : b-(x+a) ≤ 0), zero_add]
  · rw [abs_of_nonpos hx, abs_of_nonpos (by linarith : x-a ≤ 0),
        max_eq_right (by linarith : b- -(x-a) ≤ 0), add_zero]
    congr 2
    rw [show -x-a = -(x+a) by ring, abs_neg]

theorem discardTent_constraints (a b x : R) (hb : 0 ≤ b) (hab : b ≤ a) :
    0 ≤ discardTent a b x ∧ discardTent a b x ≤ pairParity a b x ∧
      pairParity a b x + discardTent a b x ≤ b := by
  rw [pairParity_trapezoid a b x hb hab]
  unfold discardTent tent
  by_cases lo : |x| ≤ a-b
  · rw [abs_of_nonpos (by linarith : |x|-a ≤ 0),
        max_eq_right (by linarith : b- -(|x|-a) ≤ 0),
        max_eq_left (by linarith : 0 ≤ a+b-|x|),
        min_eq_left (by linarith : b ≤ (a+b-|x|)/2)]
    constructor <;> try linarith
    exact ⟨by linarith, by linarith⟩
  · by_cases hi : a+b ≤ |x|
    · rw [abs_of_nonneg (by linarith : 0 ≤ |x|-a),
          max_eq_right (by linarith : b-(|x|-a) ≤ 0),
          max_eq_right (by linarith : a+b-|x| ≤ 0),
          min_eq_right (by linarith : 0/2 ≤ b)]
      exact ⟨by linarith, by linarith, by linarith⟩
    · rw [max_eq_left (by linarith : 0 ≤ a+b-|x|),
          min_eq_right (by linarith : (a+b-|x|)/2 ≤ b)]
      by_cases mid : |x| ≤ a
      · rw [abs_of_nonpos (by linarith : |x|-a ≤ 0),
            max_eq_left (by linarith : 0 ≤ b- -(|x|-a))]
        exact ⟨by linarith, by linarith, by linarith⟩
      · rw [abs_of_nonneg (by linarith : 0 ≤ |x|-a),
            max_eq_left (by linarith : 0 ≤ b-(|x|-a))]
        exact ⟨by linarith, by linarith, by linarith⟩

/-- Sharp penalty clipping once the odd-parity bound on `-D+d` is established. -/
theorem penalizedDiscard_bound (D d p B : R) (hd : 0 ≤ d)
    (h : -D+d ≤ B) :
    - min B ((B+p)/2) ≤ max D (-d-p) := by
  have h₁ : D ≤ max D (-d-p) := le_max_left _ _
  have h₂ : -d-p ≤ max D (-d-p) := le_max_right _ _
  rcases le_total B ((B+p)/2) with h' | h'
  · rw [min_eq_left h']
    linarith
  · rw [min_eq_right h']
    linarith

/-- The local saturation line when the two minimum weights equal b. -/
theorem equalPair_saturation (b t : R) (ht : 0 ≤ t) (hb : t ≤ b) :
    pairParity b b t = b-t/2 ∧ discardTent b b t = t/2 := by
  rw [pairParity_trapezoid _ _ _ (by linarith) le_rfl]
  unfold discardTent tent
  rw [abs_of_nonneg ht, abs_of_nonpos (by linarith : t-b ≤ 0),
      max_eq_left (by linarith : 0 ≤ b+b-t),
      max_eq_left (by linarith : 0 ≤ b- -(t-b)),
      min_eq_right (by linarith : (b+b-t)/2 ≤ b)]
  exact ⟨by ring, by ring⟩

/-- LYM on an arbitrary rank-restricted family. The rank cap can be the
maximum binomial coefficient among just the even or just the odd ranks. -/
theorem rankCap_card {ι : Type*} [Fintype ι] {S : Finset (Finset ι)} (M : ℕ)
    (hS : IsAntichain (· ⊆ ·) (S : Set (Finset ι)))
    (hM : ∀ U ∈ S, (Fintype.card ι).choose U.card ≤ M) : S.card ≤ M := by
  have hLYM := Finset.lubell_yamamoto_meshalkin_inequality_sum_inv_choose (𝕜 := ℚ) hS
  have hw : ∀ U ∈ S, (1 : ℚ) ≤ M * ((Fintype.card ι).choose U.card : ℚ)⁻¹ := by
    intro U hU
    have hp : (0 : ℚ) < (Fintype.card ι).choose U.card := by
      exact_mod_cast Nat.choose_pos U.card_le_univ
    rw [← div_eq_mul_inv, le_div_iff₀ hp, one_mul]
    exact_mod_cast hM U hU
  have hsum : (S.card : ℚ) ≤ M := calc
    _ = ∑ U ∈ S, (1 : ℚ) := by simp
    _ ≤ ∑ U ∈ S, M * ((Fintype.card ι).choose U.card : ℚ)⁻¹ :=
      Finset.sum_le_sum hw
    _ = M * ∑ U ∈ S, ((Fintype.card ι).choose U.card : ℚ)⁻¹ :=
      (Finset.mul_sum ..).symm
    _ ≤ M * 1 := mul_le_mul_of_nonneg_left hLYM (by positivity)
    _ = _ := mul_one _
  exact_mod_cast hsum

/-- Active comparable subsets with the same parity cannot coexist at separation 4a. -/
theorem separatedActive_antichain {ι : Type*} [DecidableEq ι]
    (a b : R) (hb : 0 ≤ b) (hab : b ≤ a) (s : Finset (Finset ι))
    (x : Finset ι → R) (w : ι → R)
    (hw : ∀ i, a ≤ w i)
    (hx : ∀ U V, U ⊆ V → x V - x U = ∑ i ∈ V \ U, (2 * w i))
    (p : ℕ) :
    IsAntichain (· ⊆ ·) ((s.filter fun U => U.card % 2 = p ∧
      0 < pairParity a b (x U)) : Set (Finset ι)) := by
  classical
  intro U hU V hV hne hsub
  have hU' := (Finset.mem_filter.mp hU).2
  have hV' := (Finset.mem_filter.mp hV).2
  have hlt : U.card < V.card := Finset.card_lt_card (ssubset_of_subset_of_ne hsub hne)
  have hcnt : 2 ≤ (V \ U).card := by
    rw [Finset.card_sdiff_of_subset hsub]
    omega
  have hsep : 4*a ≤ x V - x U := by
    rw [hx U V hsub]
    calc
      4*a ≤ ((V \ U).card : R) * (2*a) := by
        have hc : (2 : R) ≤ (V \ U).card := by exact_mod_cast hcnt
        nlinarith [mul_nonneg (sub_nonneg.mpr hc) (show 0 ≤ a by linarith)]
      _ = ∑ i ∈ V \ U, (2*a) := by simp [nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ => by linarith [hw i]
  rcases pairParity_separated a b _ _ hb hab hsep with h | h
  · linarith [hU'.2]
  · linarith [hV'.2]

/-- Finite parity-Walsh sum with minimum-label loss included.
    Instantiate s with all residual subsets and divide by the cube size. -/
theorem parityDiscard_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : R) (hb : 0 ≤ b) (hab : b ≤ a) (s : Finset (Finset ι))
    (x : Finset ι → R) (w : ι → R)
    (hw : ∀ i, a ≤ w i)
    (hx : ∀ U V, U ⊆ V → x V - x U = ∑ i ∈ V \ U, (2 * w i))
    (p M : ℕ)
    (hM : ∀ U ∈ s, U.card % 2 = p → (Fintype.card ι).choose U.card ≤ M) :
    (∑ U ∈ s, ((if U.card % 2 = p then pairParity a b (x U)
      else -pairParity a b (x U)) + discardTent a b (x U))) ≤ (M : R)*b := by
  let active := s.filter fun U => U.card % 2 = p ∧ 0 < pairParity a b (x U)
  have hc : active.card ≤ M := rankCap_card M
    (separatedActive_antichain a b hb hab s x w hw hx p) fun U hU =>
    hM U (Finset.mem_filter.mp hU).1 (Finset.mem_filter.mp hU).2.1
  calc
    _ ≤ ∑ U ∈ s, if U.card % 2 = p ∧ 0 < pairParity a b (x U) then b else 0 := by
      apply Finset.sum_le_sum
      intro U _
      have h := discardTent_constraints a b (x U) hb hab
      have h' := pairParity_bound a b (x U) hb hab
      by_cases hp : U.card % 2 = p
      · by_cases hk : 0 < pairParity a b (x U)
        · simp [hp, hk, h.2.2]
        · simp only [hp, hk, true_and, ite_false, ite_true]
          linarith [h.2.1]
      · simp only [hp, false_and, ite_false]
        linarith [h.2.1]
    _ = (active.card : R)*b := by
      rw [← Finset.sum_filter]
      simp [active, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hb

/-- The residual argument for the subset with positively signed coordinates. -/
def signedShift {ι : Type*} [Fintype ι] (t : R) (w : ι → R)
    (U : Finset ι) : R := t - (∑ i, w i) + ∑ i ∈ U, 2*w i

/-- Same-parity rank controls the shifted Walsh coefficient plus independent
deletion loss for an unequal-weight sign cube. The coefficient and loss have
common normalization `2 ^ Fintype.card ι`, omitted on both sides. -/
theorem weightedCubeParityDiscard {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b t : R) (hb : 0 ≤ b) (hab : b ≤ a) (w : ι → R)
    (hw : ∀ i, a ≤ w i) (p M : ℕ)
    (hM : ∀ k ≤ Fintype.card ι, k % 2 = p → (Fintype.card ι).choose k ≤ M) :
    (∑ U : Finset ι, ((if U.card % 2 = p then pairParity a b (signedShift t w U)
      else -pairParity a b (signedShift t w U)) +
      discardTent a b (signedShift t w U))) ≤ (M : R)*b := by
  apply parityDiscard_bound a b hb hab Finset.univ (signedShift t w) w hw
  · intro U V hsub
    have h := Finset.sum_sdiff hsub (f := fun i => 2*w i)
    unfold signedShift
    linarith
  · intro U _ hU
    exact hM U.card U.card_le_univ hU


end D5.S3.Combinatorics.SubspaceCodes.WeightedCircuitParity
