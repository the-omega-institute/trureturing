/- GID: D5/S3/Analytic/Convexity/CenteredBoxGap
   generality: G
   mirror-B: D5/B/S3/Analytic/Convexity/CenteredBoxGap
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Exact attained centered gaps for two separated coordinate boxes. -/

import Mathlib.Analysis.Convex.Combination
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact strict and non-strict bounds for a centered comparison on two coordinate boxes. -/

set_option autoImplicit false

open Finset Set
open scoped BigOperators

namespace D5.S3.Analytic.Convexity.CenteredBoxGap

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The interval at the distinguished coordinate is the upper interval. -/
def InBox (i : I) (a b c d : ℝ) (x : I → ℝ) : Prop :=
  ∀ t, x t ∈ if t = i then Set.Icc c d else Set.Icc a b

/-- The difference of the two unnormalized centered inner products. -/
noncomputable def gap (x y z : I → ℝ) : ℝ :=
  ∑ t, ((Fintype.card I : ℝ) * x t - ∑ s, x s) * (y t - z t)

/-- The scalar value for a corner with (L) lower endpoints off the two distinguished axes. -/
noncomputable def candidate (n : ℕ) (w g e p : ℝ) (L : ℕ) : ℝ :=
  ((n : ℝ) * g - (n - 2 : ℕ) * w) * p - 2 * L * w ^ 2 -
    (e + (2 * (((n - 2) - L : ℕ) : ℝ) + 1) * w) * max 0 (L * w - p)

private def corners (i : I) (w g e : ℝ) : Set (I → ℝ) :=
  Set.univ.pi fun t => if t = i then {g, g + e} else {-w, 0}

private theorem box_mem_hull {i : I} {w g e : ℝ} (hw : 0 ≤ w) (he : 0 ≤ e)
    {x : I → ℝ} (hx : InBox i (-w) 0 g (g + e) x) :
    x ∈ convexHull ℝ (corners i w g e) := by
  apply mem_convexHull_pi
  intro t _
  have ht := hx t
  by_cases hi : t = i
  · rw [ite_eq_left hi, convexHull_pair, segment_eq_Icc (by linarith)]
    simpa [hi] using ht
  · rw [ite_eq_right hi, convexHull_pair, segment_eq_Icc (by linarith)]
    simpa [hi] using ht

private noncomputable def asLinear (y z : I → ℝ) : (I → ℝ) →ₗ[ℝ] ℝ where
  toFun x := gap x y z
  map_add' x x' := by
    simp only [gap, Pi.add_apply, Finset.sum_add_distrib, mul_add,
      add_sub_add_comm, add_mul]
  map_smul' r x := by
    simp only [gap, Pi.smul_apply, smul_eq_mul, mul_left_comm (Fintype.card I : ℝ),
      ← Finset.mul_sum, ← mul_sub, mul_assoc, RingHom.id_apply]

private theorem hull_lower_bound {i : I} {w g e r : ℝ} (hw : 0 ≤ w) (he : 0 ≤ e)
    {x y z : I → ℝ} (hx : InBox i (-w) 0 g (g + e) x)
    (hc : ∀ u ∈ corners i w g e, r ≤ gap u y z) : r ≤ gap x y z := by
  have hm : asLinear y z x ∈ asLinear y z '' convexHull ℝ (corners i w g e) :=
    ⟨x, box_mem_hull hw he hx, rfl⟩
  rw [LinearMap.image_convexHull] at hm
  exact convexHull_min (by rintro _ ⟨u, hu, rfl⟩; exact hc u hu) (convex_Ici r) hm

omit [DecidableEq I] in
private theorem gap_shift (b : ℝ) (x y z : I → ℝ) :
    gap (fun t => x t + b) (fun t => y t + b) (fun t => z t + b) = gap x y z := by
  unfold gap
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

omit [Fintype I] in
private theorem box_shift (b : ℝ) {i : I} {w g e : ℝ} {x : I → ℝ} :
    InBox i (b - w) b (b + g) (b + (g + e)) x ↔
      InBox i (-w) 0 g (g + e) (fun t => x t - b) := by
  unfold InBox
  constructor <;> intro h t <;> have ht := h t <;> by_cases hi : t = i <;>
    simp only [hi, ite_true, ite_false, Set.mem_Icc] at ht ⊢ <;>
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

private noncomputable def weight (x : I → ℝ) (t : I) : ℝ :=
  (Fintype.card I : ℝ) * x t - ∑ s, x s

private noncomputable def rowMin (i j : I) (w g e v : ℝ) (t : I) : ℝ :=
  if t = i then g * v
  else if t = j then -g * v - (w + e) * max 0 v
  else -w * |v|

omit [Fintype I] in
private theorem row_bounds {i j : I} (hij : i ≠ j) {w g e : ℝ}
    {y z : I → ℝ} (hy : InBox i (-w) 0 g (g + e) y)
    (hz : InBox j (-w) 0 g (g + e) z) (t : I) (v : ℝ)
    (hvi : t = i → 0 ≤ v) : rowMin i j w g e v t ≤ v * (y t - z t) := by
  have hyt := hy t
  have hzt := hz t
  by_cases hti : t = i
  · subst t
    simp [hij] at hyt hzt
    rw [rowMin, ite_eq_left rfl, mul_comm g]
    exact mul_le_mul_of_nonneg_left (by linarith [hyt.1, hzt.2]) (hvi rfl)
  · by_cases htj : t = j
    · subst t
      simp [Ne.symm hij] at hyt hzt
      rw [rowMin, ite_eq_right (Ne.symm hij), ite_eq_left rfl]
      by_cases hv : 0 ≤ v
      · rw [max_eq_right hv]
        have hb := mul_le_mul_of_nonneg_left
          (show -w - (g + e) ≤ y j - z j by linarith [hyt.1, hzt.2]) hv
        linarith [show -g * v - (w + e) * v = v * (-w - (g + e)) by ring]
      · have hv' := le_of_not_ge hv
        rw [max_eq_left hv']
        have hb := mul_le_mul_of_nonpos_left
          (show y j - z j ≤ -g by linarith [hyt.2, hzt.1]) hv'
        simpa only [mul_zero, sub_zero, mul_comm v] using hb
    · simp only [hti, htj, ite_false, Set.mem_Icc] at hyt hzt
      rw [rowMin, ite_eq_right hti, ite_eq_right htj]
      by_cases hv : 0 ≤ v
      · rw [abs_of_nonneg hv, mul_comm (-w)]
        exact mul_le_mul_of_nonneg_left (by linarith [hyt.1, hzt.2]) hv
      · have hv' := le_of_not_ge hv
        rw [abs_of_nonpos hv']
        have hb := mul_le_mul_of_nonpos_left
          (show y t - z t ≤ w by linarith [hyt.2, hzt.1]) hv'
        calc
          -w * -v = v * w := by ring
          _ ≤ _ := hb

private theorem special_weight_nonneg {i : I} {w g e : ℝ} (hg : 0 ≤ g)
    {x : I → ℝ} (hx : InBox i (-w) 0 g (g + e) x) : 0 ≤ weight x i := by
  have hi := (hx i)
  rw [ite_eq_left rfl] at hi
  have hsum : ∑ t, x t ≤ ∑ _ : I, x i := by
    apply Finset.sum_le_sum
    intro t _
    by_cases ht : t = i
    · simp [ht]
    · have hlow := hx t
      rw [ite_eq_right ht] at hlow
      exact hlow.2.trans (hg.trans hi.1)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  exact sub_nonneg.mpr hsum

private theorem gap_ge_rowMin {i j : I} (hij : i ≠ j) {w g e : ℝ} (hg : 0 ≤ g)
    {x y z : I → ℝ} (hx : InBox i (-w) 0 g (g + e) x)
    (hy : InBox i (-w) 0 g (g + e) y) (hz : InBox j (-w) 0 g (g + e) z) :
    (∑ t, rowMin i j w g e (weight x t) t) ≤ gap x y z := by
  exact Finset.sum_le_sum fun t _ =>
    row_bounds hij hy hz t (weight x t) fun ht => ht ▸ special_weight_nonneg hg hx

private theorem rowMin_attained {i j : I} (hij : i ≠ j) {w g e : ℝ}
    (hw : 0 ≤ w) (he : 0 ≤ e) (x : I → ℝ) :
    ∃ y z : I → ℝ, InBox i (-w) 0 g (g + e) y ∧ InBox j (-w) 0 g (g + e) z ∧
      gap x y z = ∑ t, rowMin i j w g e (weight x t) t := by
  let y t := if t = i then g else if 0 ≤ weight x t then -w else 0
  let z t := if t = i then 0 else if t = j then
    (if 0 ≤ weight x t then g + e else g)
    else if 0 ≤ weight x t then 0 else -w
  refine ⟨y, z, ?_, ?_, ?_⟩
  · intro t
    by_cases hti : t = i
    · simpa [y, hti] using (show g ≤ g + e by linarith)
    · simp only [y, hti, ite_false, Set.mem_Icc]
      split_ifs <;> exact ⟨by linarith, by linarith⟩
  · intro t
    by_cases hti : t = i
    · subst t
      simp [z, hij, hw]
    · by_cases htj : t = j
      · subst t
        by_cases hv : 0 ≤ weight x j <;> simp [z, Ne.symm hij, hv, he]
      · simp only [z, hti, htj, ite_false, Set.mem_Icc]
        split_ifs <;> exact ⟨by linarith, by linarith⟩
  · unfold gap
    apply Finset.sum_congr rfl
    intro t _
    change weight x t * (y t - z t) = rowMin i j w g e (weight x t) t
    by_cases hti : t = i
    · simp [y, z, rowMin, hti, mul_comm]
    · by_cases htj : t = j
      · subst t
        by_cases hv : 0 ≤ weight x j
        · simp [y, z, rowMin, Ne.symm hij, hv]
          ring
        · simp [y, z, rowMin, Ne.symm hij, hv, max_eq_left (le_of_not_ge hv)]
          ring
      · by_cases hv : 0 ≤ weight x t
        · simp [y, z, rowMin, hti, htj, hv, abs_of_nonneg hv, mul_comm]
        · simp only [y, z, rowMin, hti, htj, hv, ite_false, abs_of_nonpos (le_of_not_ge hv)]
          ring

/-- The coordinates other than the two distinguished indices. -/
private def rest (i j : I) : Finset I := (Finset.univ.erase i).erase j

private theorem mem_rest {i j t : I} : t ∈ rest i j ↔ t ≠ i ∧ t ≠ j := by
  simp [rest, and_comm]

private theorem card_rest {i j : I} (hij : i ≠ j) :
    (rest i j).card = Fintype.card I - 2 := by
  unfold rest
  rw [Finset.card_erase_of_mem (by simp [Ne.symm hij]), Finset.card_erase_of_mem (mem_univ i)]
  rfl

private theorem sum_rest {i j : I} (hij : i ≠ j) (f : I → ℝ) :
    (∑ t ∈ rest i j, f t) + f j + f i = ∑ t, f t := by
  rw [rest, Finset.sum_erase_add _ _ (by simp [Ne.symm hij]), Finset.sum_erase_add _ _ (mem_univ i)]

omit [Fintype I] [DecidableEq I] in
private theorem cardinal_two {i j : I} (hij : i ≠ j) [Fintype I] :
    2 ≤ Fintype.card I := Fintype.one_lt_card_iff_nontrivial.mpr ⟨⟨i, j, hij⟩⟩

omit [Fintype I] in
private theorem corner_mem_box {i : I} {w g e : ℝ} (hw : 0 ≤ w) (he : 0 ≤ e)
    {x : I → ℝ} (hx : x ∈ corners i w g e) : InBox i (-w) 0 g (g + e) x := by
  intro t
  have ht := Set.mem_pi.mp hx t (Set.mem_univ t)
  by_cases hi : t = i
  · rw [ite_eq_left hi] at ht ⊢
    rcases (show x t = g ∨ x t = g + e by simpa using ht) with h | h <;> simp [h, he]
  · rw [ite_eq_right hi] at ht ⊢
    rcases (show x t = -w ∨ x t = 0 by simpa using ht) with h | h <;> simp [h, hw]

/-- The centered weight at input zero. -/
private noncomputable def zeroWeight (w p u : ℝ) (L : ℕ) : ℝ := L * w - p - u

private noncomputable def cornerValue (n L : ℕ) (w g e p u : ℝ) : ℝ :=
  let v := zeroWeight w p u L
  let jWeight := (n : ℝ) * u + v
  (n : ℝ) * g * (p - u) -
    w * ((L : ℝ) * ((n : ℝ) * w - v) + (((n - 2) - L : ℕ) : ℝ) * |v|) -
    (w + e) * max 0 jWeight

private theorem corner_formula {i j : I} (hij : i ≠ j) {x : I → ℝ}
    {w g e p u : ℝ} (hw : 0 ≤ w) (hp : 0 ≤ p) (hu : -w ≤ u)
    (hxi : x i = p) (hxj : x j = u) {A : Finset I} (hA : A ⊆ rest i j)
    (hlo : ∀ t ∈ A, x t = -w) (hhi : ∀ t ∈ rest i j \ A, x t = 0) :
    (∑ t, rowMin i j w g e (weight x t) t) =
      cornerValue (Fintype.card I) A.card w g e p u := by
  have hsumLow : (∑ t ∈ A, x t) = (A.card : ℝ) * (-w) :=
    (Finset.sum_congr rfl hlo).trans (by simp [nsmul_eq_mul])
  have hsumHigh : (∑ t ∈ rest i j \ A, x t) = 0 := Finset.sum_eq_zero hhi
  have hsumRest := Finset.sum_sdiff hA (f := x)
  have hsum := sum_rest hij x
  rw [hsumHigh, hsumLow, zero_add] at hsumRest
  rw [← hsumRest, hxi, hxj] at hsum
  have hweight (t : I) :
      weight x t = (Fintype.card I : ℝ) * x t + zeroWeight w p u A.card := by
    rw [weight, ← hsum, zeroWeight]
    ring
  have hcard := Finset.card_le_card hA
  rw [card_rest hij] at hcard
  have hneg : (Fintype.card I : ℝ) * (-w) + zeroWeight w p u A.card ≤ 0 := by
    have hc : A.card + 2 ≤ Fintype.card I := by
      have := cardinal_two hij
      omega
    have hc' : (A.card : ℝ) + 2 ≤ Fintype.card I := by exact_mod_cast hc
    have hm := mul_le_mul_of_nonneg_right hc' hw
    unfold zeroWeight
    linarith
  let f t := rowMin i j w g e (weight x t) t
  change (∑ t, f t) = _
  have hflo : (∑ t ∈ A, f t) =
      (A.card : ℝ) * (-w * ((Fintype.card I : ℝ) * w - zeroWeight w p u A.card)) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun t ht => ?_
    obtain ⟨hti, htj⟩ := mem_rest.mp (hA ht)
    simp only [f, rowMin, ite_eq_right hti, ite_eq_right htj, hweight, hlo t ht, abs_of_nonpos hneg]
    ring
  have hfhi : (∑ t ∈ rest i j \ A, f t) =
      ((((Fintype.card I - 2) - A.card : ℕ) : ℝ)) *
        (-w * |zeroWeight w p u A.card|) := by
    rw [← card_rest hij, ← Finset.card_sdiff_of_subset hA, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun t ht => ?_
    obtain ⟨hti, htj⟩ := mem_rest.mp (Finset.mem_sdiff.mp ht).1
    simp [f, rowMin, hti, htj, hweight, hhi t ht]
  have hfi : f i = g * ((Fintype.card I : ℝ) * p + zeroWeight w p u A.card) := by
    simp [f, rowMin, hweight, hxi]
  have hfj : f j = -g * ((Fintype.card I : ℝ) * u + zeroWeight w p u A.card) -
      (w + e) * max 0 ((Fintype.card I : ℝ) * u + zeroWeight w p u A.card) := by
    simp [f, rowMin, Ne.symm hij, hweight, hxj]
  rw [← sum_rest hij f, ← Finset.sum_sdiff hA, hflo, hfhi, hfi, hfj, cornerValue]
  ring

private theorem candidate_eq_corner {n L : ℕ} (hn : 2 ≤ n) (hL : L ≤ n - 2)
    {w g e p : ℝ} : candidate n w g e p L = cornerValue n L w g e p 0 := by
  have hv : ((n - 2 - L : ℕ) : ℝ) = (n : ℝ) - 2 - L := by
    rw [Nat.cast_sub hL, Nat.cast_sub hn]
    norm_num
  rw [candidate, cornerValue, zeroWeight, Nat.cast_sub hn, hv]
  simp only [Nat.cast_ofNat, sub_zero, mul_zero, zero_add]
  by_cases h : 0 ≤ (L : ℝ) * w - p
  · rw [abs_of_nonneg h, max_eq_right h]
    ring
  · have h' := le_of_not_ge h
    rw [abs_of_nonpos h', max_eq_left h']
    ring


private theorem corner_low_dominated {n L : ℕ} (hn : 2 ≤ n) (hL : L ≤ n - 2)
    {w g e p : ℝ} (hw : 0 ≤ w) (hg : 0 ≤ g) (he : 0 ≤ e) (hp : 0 ≤ p) :
    ∃ M ≤ n - 2, candidate n w g e p M ≤ cornerValue n L w g e p (-w) := by
  let v := zeroWeight w p (-w) L
  have hL' : (L : ℝ) + 1 ≤ n := by
    exact_mod_cast (show L + 1 ≤ n by omega)
  have hv : v ≤ (n : ℝ) * w := by
    have hh := mul_le_mul_of_nonneg_right hL' hw
    dsimp [v, zeroWeight]
    linarith
  have hneg : (n : ℝ) * (-w) + v ≤ 0 := by linarith
  have hnw : 0 ≤ (n : ℝ) * w := mul_nonneg (Nat.cast_nonneg n) hw
  have hngw : 0 ≤ (n : ℝ) * g * w := by positivity
  by_cases h : L < n - 2
  · have hM : L + 1 ≤ n - 2 := h
    refine ⟨L + 1, hM, ?_⟩
    rw [candidate_eq_corner hn hM]
    have hs : zeroWeight w p 0 (L + 1) = v := by
      dsimp [v, zeroWeight]
      push_cast
      ring
    have hc : ((n - 2 - (L + 1) : ℕ) : ℝ) = ((n - 2 - L : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub hM, Nat.cast_sub hL, Nat.cast_add, Nat.cast_one]
      ring
    have hd : cornerValue n L w g e p (-w) - cornerValue n (L + 1) w g e p 0 =
        (n : ℝ) * g * w + w * ((n : ℝ) * w - v - |v|) + (w + e) * max 0 v := by
      simp only [cornerValue, hs, hc, ← show v = zeroWeight w p (-w) L from rfl,
        max_eq_left hneg, mul_zero, zero_add, sub_zero, Nat.cast_add, Nat.cast_one]
      ring
    apply sub_nonneg.mp
    rw [hd]
    by_cases hsign : 0 ≤ v
    · rw [abs_of_nonneg hsign, max_eq_right hsign]
      have h₁ := mul_nonneg hw (sub_nonneg.mpr hv)
      have h₂ := mul_nonneg he hsign
      nlinarith only [hngw, h₁, h₂]
    · have hsign' := le_of_not_ge hsign
      rw [abs_of_nonpos hsign', max_eq_left hsign']
      simpa using add_nonneg hngw (mul_nonneg hw hnw)
  · have hL_eq : L = n - 2 := le_antisymm hL (le_of_not_gt h)
    refine ⟨L, hL, ?_⟩
    rw [candidate_eq_corner hn hL]
    have hs : zeroWeight w p 0 L = v - w := by
      dsimp [v, zeroWeight]
      ring
    have hd : cornerValue n L w g e p (-w) - cornerValue n L w g e p 0 =
        (n : ℝ) * g * w + w * (L : ℝ) * w + (w + e) * max 0 (v - w) := by
      have hzero : n - 2 - L = 0 := Nat.sub_eq_zero_of_le (le_of_not_gt h)
      simp only [cornerValue, hs, hzero, ← show v = zeroWeight w p (-w) L from rfl,
        max_eq_left hneg, Nat.cast_zero, zero_mul, mul_zero, zero_add, add_zero, sub_zero]
      ring
    exact sub_nonneg.mp (hd ▸ (show
      0 ≤ (n : ℝ) * g * w + w * (L : ℝ) * w + (w + e) * max 0 (v - w) by positivity))

private theorem corner_bound {i j : I} (hij : i ≠ j) {w g e r : ℝ}
    (hw : 0 ≤ w) (hg : 0 ≤ g) (he : 0 ≤ e)
    (hr : ∀ p ∈ ({g, g + e} : Set ℝ), ∀ L ≤ Fintype.card I - 2,
      r ≤ candidate (Fintype.card I) w g e p L)
    {x y z : I → ℝ} (hx : x ∈ corners i w g e)
    (hy : InBox i (-w) 0 g (g + e) y) (hz : InBox j (-w) 0 g (g + e) z) :
    r ≤ gap x y z := by
  have hmin := gap_ge_rowMin hij hg (corner_mem_box hw he hx) hy hz
  have hi : x i ∈ ({g, g + e} : Set ℝ) := by
    simpa using Set.mem_pi.mp hx i (Set.mem_univ i)
  have hp : 0 ≤ x i := by
    rcases (show x i = g ∨ x i = g + e by simpa using hi) with hi' | hi'
    · simpa [hi'] using hg
    · rw [hi']
      exact add_nonneg hg he
  let A := (rest i j).filter (fun t => x t = -w)
  have hA : A ⊆ rest i j := Finset.filter_subset _ _
  have hAlo : ∀ t ∈ A, x t = -w := fun _ ht => (Finset.mem_filter.mp ht).2
  have hAhi : ∀ t ∈ rest i j \ A, x t = 0 := by
    intro t ht
    obtain ⟨ht, hnt⟩ := Finset.mem_sdiff.mp ht
    have hti := (mem_rest.mp ht).1
    have ht' := Set.mem_pi.mp hx t (Set.mem_univ t)
    rw [ite_eq_right hti] at ht'
    rcases (show x t = -w ∨ x t = 0 by simpa using ht') with hlo | hhi
    · exact (hnt (Finset.mem_filter.mpr ⟨ht, hlo⟩)).elim
    · exact hhi
  have hL : A.card ≤ Fintype.card I - 2 := by
    rw [← card_rest hij]
    exact Finset.card_le_card hA
  have hnj := Set.mem_pi.mp hx j (Set.mem_univ j)
  rw [ite_eq_right (Ne.symm hij)] at hnj
  rcases (show x j = -w ∨ x j = 0 by simpa using hnj) with hlo | hhi
  · have hform := corner_formula hij (g := g) (e := e) hw hp (le_refl (-w)) rfl hlo hA hAlo hAhi (x := x)
    obtain ⟨M, hM, hc⟩ := corner_low_dominated (cardinal_two hij) hL hw hg he hp
    rw [hform] at hmin
    exact (hr _ hi _ hM).trans (hc.trans hmin)
  · have hform := corner_formula hij (g := g) (e := e) hw hp (neg_nonpos.mpr hw) rfl hhi hA hAlo hAhi (x := x)
    rw [hform, ← candidate_eq_corner (cardinal_two hij) hL] at hmin
    exact (hr _ hi _ hL).trans hmin

private theorem normalized_attainment {i j : I} (hij : i ≠ j) {w g e p : ℝ}
    (hw : 0 ≤ w) (hg : 0 ≤ g) (he : 0 ≤ e) (hp : p ∈ ({g, g + e} : Set ℝ))
    {L : ℕ} (hL : L ≤ Fintype.card I - 2) :
    ∃ x y z : I → ℝ, InBox i (-w) 0 g (g + e) x ∧ InBox i (-w) 0 g (g + e) y ∧
      InBox j (-w) 0 g (g + e) z ∧ x j = 0 ∧ gap x y z = candidate (Fintype.card I) w g e p L := by
  have hL' : L ≤ (rest i j).card := (card_rest hij).symm ▸ hL
  obtain ⟨A, hA, hAc⟩ := Finset.exists_subset_card_eq hL'
  let x t := if t = i then p else if t ∈ A then -w else 0
  have hxico : x ∈ corners i w g e := by
    apply Set.mem_pi.mpr
    intro t _
    by_cases hti : t = i
    · simpa [x, hti] using hp
    · by_cases htA : t ∈ A <;> simp [x, hti, htA]
  have hxj : x j = 0 := by
    have hnj : j ∉ A := fun hj => (mem_rest.mp (hA hj)).2 rfl
    simp [x, Ne.symm hij, hnj]
  have hlow : ∀ t ∈ A, x t = -w := by
    intro t ht
    simp [x, (mem_rest.mp (hA ht)).1, ht]
  have hhigh : ∀ t ∈ rest i j \ A, x t = 0 := by
    intro t ht
    obtain ⟨ht, hn⟩ := Finset.mem_sdiff.mp ht
    simp [x, (mem_rest.mp ht).1, hn]
  have hp' : 0 ≤ p := by
    rcases (show p = g ∨ p = g + e by simpa using hp) with h | h
    · exact h.symm ▸ hg
    · exact h.symm ▸ add_nonneg hg he
  obtain ⟨y, z, hy, hz, hval⟩ := rowMin_attained hij hw he x (g := g)
  refine ⟨x, y, z, corner_mem_box hw he hxico, hy, hz, hxj, ?_⟩
  rw [hval, corner_formula hij hw hp' (neg_nonpos.mpr hw) (by simp [x]) hxj hA hlow hhigh,
    hAc, ← candidate_eq_corner (cardinal_two hij) hL]


/-- A uniform lower bound is equivalent to a lower bound on all scalar candidates.
Every candidate is realized with the competing coordinate at the top of its lower interval. -/
theorem lower_bound_and_attainment {i j : I} (hij : i ≠ j) {a b c d r : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    let w := b - a
    let g := c - b
    let e := d - c
    ((∀ p ∈ ({g, g + e} : Set ℝ), ∀ L ≤ Fintype.card I - 2,
      ∃ x y z : I → ℝ, InBox i a b c d x ∧ InBox i a b c d y ∧
        InBox j a b c d z ∧ x j = b ∧ gap x y z = candidate (Fintype.card I) w g e p L)) ∧
    ((∀ x y z : I → ℝ, InBox i a b c d x → InBox i a b c d y →
      InBox j a b c d z → r ≤ gap x y z) ↔
      ∀ p ∈ ({g, g + e} : Set ℝ), ∀ L ≤ Fintype.card I - 2,
        r ≤ candidate (Fintype.card I) w g e p L) := by
  dsimp only
  let w := b - a
  let g := c - b
  let e := d - c
  have hw : 0 ≤ w := sub_nonneg.mpr hab
  have hg : 0 ≤ g := sub_nonneg.mpr hbc
  have he : 0 ≤ e := sub_nonneg.mpr hcd
  have hshift {t : I} {x : I → ℝ} : InBox t a b c d x ↔
      InBox t (-w) 0 g (g + e) (fun k => x k - b) := by
    simpa only [show b - w = a by dsimp [w]; ring,
      show b + g = c by dsimp [g]; ring, show b + (g + e) = d by dsimp [g, e]; ring]
      using (box_shift b (i := t) (w := w) (g := g) (e := e) (x := x))
  have attain (p : ℝ) (hp : p ∈ ({g, g + e} : Set ℝ)) (L : ℕ) (hL : L ≤ Fintype.card I - 2) :
      ∃ x y z : I → ℝ, InBox i a b c d x ∧ InBox i a b c d y ∧
        InBox j a b c d z ∧ x j = b ∧ gap x y z = candidate (Fintype.card I) w g e p L := by
    obtain ⟨x, y, z, hx, hy, hz, hxj, hv⟩ := normalized_attainment hij hw hg he hp hL
    exact ⟨_, _, _, hshift.mpr (by simpa using hx), hshift.mpr (by simpa using hy),
      hshift.mpr (by simpa using hz), by simp [hxj], (gap_shift b x y z).trans hv⟩
  refine ⟨attain, ⟨?_, ?_⟩⟩
  · intro h p hp L hL
    obtain ⟨x, y, z, hx, hy, hz, _, hv⟩ := attain p hp L hL
    exact hv ▸ h x y z hx hy hz
  · intro h x y z hx hy hz
    have hnorm := hull_lower_bound hw he (hshift.mp hx)
      (fun _ hcorner => corner_bound hij hw hg he h hcorner (hshift.mp hy) (hshift.mp hz))
    have hf := gap_shift (-b) x y z
    rw [sub_eq_add_neg] at *
    exact hf ▸ hnorm


/-- The endpoint's minimizing count, selected by an integer nearest to the quadratic vertex. -/
def OptimalCount (n : ℕ) (w e p : ℝ) (L : ℕ) : Prop :=
  L ≤ n - 2 ∧
    if (n - 2 : ℕ) * w ≤ p then L = n - 2
    else ∀ K ≤ n - 2,
      |(L : ℝ) - (2 * p + e + (2 * ((n - 2 : ℕ) : ℝ) + 3) * w) / (4 * w)| ≤
      |(K : ℝ) - (2 * p + e + (2 * ((n - 2 : ℕ) : ℝ) + 3) * w) / (4 * w)|

private theorem optimal_count_exists (n : ℕ) (w e p : ℝ) :
    ∃ L, OptimalCount n w e p L := by
  by_cases h : (n - 2 : ℕ) * w ≤ p
  · exact ⟨n - 2, le_rfl, by simp [h]⟩
  · let f (L : ℕ) :=
      |(L : ℝ) - (2 * p + e + (2 * ((n - 2 : ℕ) : ℝ) + 3) * w) / (4 * w)|
    have hn : (Finset.range (n - 2 + 1)).Nonempty := ⟨0, by simp⟩
    obtain ⟨L, hL, hopt⟩ := Finset.exists_min_image _ f hn
    refine ⟨L, Nat.lt_succ_iff.mp (mem_range.mp hL), ?_⟩
    rw [ite_eq_right h]
    intro K hK
    exact hopt K (mem_range.mpr (Nat.lt_succ_iff.mpr hK))

private theorem optimal_count_min {n L : ℕ} {w g e p : ℝ}
    (hw : 0 ≤ w) (he : 0 ≤ e) (hp : 0 ≤ p) (hL : OptimalCount n w e p L)
    {K : ℕ} (hK : K ≤ n - 2) :
    candidate n w g e p L ≤ candidate n w g e p K := by
  let m : ℕ := n - 2
  let A (k : ℝ) := ((n : ℝ) * g - m * w) * p - 2 * k * w ^ 2
  let B (k : ℝ) := A k - (e + (2 * (m - k) + 1) * w) * (k * w - p)
  have hA {a b : ℕ} (hab : a ≤ b) : A b ≤ A a := by
    dsimp only [A]
    have hreal : (a : ℝ) ≤ b := by exact_mod_cast hab
    have hmul := mul_le_mul_of_nonneg_right hreal (sq_nonneg w)
    linarith
  have hform {k : ℕ} (hk : k ≤ m) : candidate n w g e p k = min (A k) (B k) := by
    change A k - (e + (2 * ((m - k : ℕ) : ℝ) + 1) * w) * max 0 ((k : ℝ) * w - p) = _
    have hnonneg : 0 ≤ e + (2 * ((m - k : ℕ) : ℝ) + 1) * w := by positivity
    unfold B
    rw [← Nat.cast_sub hk]
    by_cases hs : 0 ≤ (k : ℝ) * w - p
    · rw [max_eq_right hs, min_eq_right]
      exact sub_le_self _ (mul_nonneg hnonneg hs)
    · have hs' := le_of_not_ge hs
      rw [max_eq_left hs', mul_zero, sub_zero, min_eq_left]
      simpa only [sub_zero] using sub_le_sub_left (mul_nonpos_of_nonneg_of_nonpos hnonneg hs') (A k)
  by_cases ht : (m : ℝ) * w ≤ p
  · have hLm : L = m := by
      have hh := hL.2
      rw [ite_eq_left ht] at hh
      exact hh
    have hpos {k : ℕ} (hk : k ≤ m) : candidate n w g e p k = A k := by
      have hreal : (k : ℝ) ≤ m := by exact_mod_cast hk
      have hs : (k : ℝ) * w - p ≤ 0 :=
        sub_nonpos.mpr ((mul_le_mul_of_nonneg_right hreal hw).trans ht)
      change A k - _ * max 0 ((k : ℝ) * w - p) = _
      rw [max_eq_left hs, mul_zero, sub_zero]
    rw [hLm, hpos le_rfl, hpos hK]
    exact hA hK
  · have hpos : 0 < w := by
      by_contra! hh
      have hm := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m : (0 : ℝ) ≤ m) hh
      exact ht (hm.trans hp)
    let t : ℝ := (2 * p + e + (2 * (m : ℝ) + 3) * w) / (4 * w)
    have hdist {k : ℕ} (hk : k ≤ m) : |(L : ℝ) - t| ≤ |(k : ℝ) - t| := by
      have hh := hL.2
      rw [ite_eq_right ht] at hh
      exact hh k hk
    have hB {k : ℕ} (hk : k ≤ m) : B L ≤ B k := by
      have hsq := (sq_le_sq₀ (abs_nonneg ((L : ℝ) - t)) (abs_nonneg ((k : ℝ) - t))).2 (hdist hk)
      rw [sq_abs, sq_abs] at hsq
      have hid : B L - B k = 2 * w ^ 2 * (((L : ℝ) - t) ^ 2 - ((k : ℝ) - t) ^ 2) := by
        dsimp [B, A, t]
        field_simp [ne_of_gt hpos]
        ring
      have hprod := mul_nonpos_of_nonneg_of_nonpos
        (show 0 ≤ 2 * w ^ 2 by positivity) (sub_nonpos.mpr hsq)
      exact sub_nonpos.mp (hid ▸ hprod)
    have hBm : B m ≤ A m := by
      simp only [B, sub_self, mul_zero, zero_add, one_mul]
      exact sub_le_self _ (mul_nonneg (add_nonneg he hw) (sub_nonneg.mpr (le_of_not_ge ht)))
    rw [hform hL.1, hform hK]
    exact (min_le_right _ _).trans
      (le_min ((hB (k := m) le_rfl).trans (hBm.trans (hA hK))) (hB hK))

private theorem candidate_mono {n K : ℕ} {w g e a b : ℝ}
    (hw : 0 ≤ w) (he : 0 ≤ e) (hscale : 0 ≤ (n : ℝ) * g - (n - 2 : ℕ) * w)
    (hab : a ≤ b) : candidate n w g e a K ≤ candidate n w g e b K := by
  unfold candidate
  have hb := mul_le_mul_of_nonneg_left hab hscale
  have ha := max_le_max_left (0 : ℝ) (sub_le_sub_left hab ((K : ℝ) * w))
  have hc : 0 ≤ e + (2 * ((n - 2 - K : ℕ) : ℝ) + 1) * w := by positivity
  have hh := mul_le_mul_of_nonneg_left ha hc
  exact sub_le_sub (sub_le_sub_right hb _) hh

/-- The exact minimum uses the nearest counts at the two high endpoints.
Its positivity is decided by the lower high endpoint alone. -/
theorem sharp_minimum {i j : I} (hij : i ≠ j) {a b c d r : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    let n := Fintype.card I
    let w := b - a
    let g := c - b
    let e := d - c
    (∃ L H : ℕ, OptimalCount n w e g L ∧ OptimalCount n w e (g + e) H) ∧
    ∀ L H : ℕ, OptimalCount n w e g L → OptimalCount n w e (g + e) H →
      let first := candidate n w g e g L
      let minimum := min first (candidate n w g e (g + e) H)
      (∃ x y z : I → ℝ, InBox i a b c d x ∧ InBox i a b c d y ∧
        InBox j a b c d z ∧ x j = b ∧ gap x y z = minimum) ∧
      (∀ x y z : I → ℝ, InBox i a b c d x → InBox i a b c d y →
        InBox j a b c d z → minimum ≤ gap x y z) ∧
      ((∀ x y z : I → ℝ, InBox i a b c d x → InBox i a b c d y →
        InBox j a b c d z → r < gap x y z) ↔ r < minimum) ∧
      (0 < minimum ↔ 0 < first) := by
  dsimp only
  let n := Fintype.card I
  let w := b - a
  let g := c - b
  let e := d - c
  have hw : 0 ≤ w := sub_nonneg.mpr hab
  have hg : 0 ≤ g := sub_nonneg.mpr hbc
  have he : 0 ≤ e := sub_nonneg.mpr hcd
  constructor
  · obtain ⟨L, hL⟩ := optimal_count_exists n w e g
    obtain ⟨H, hH⟩ := optimal_count_exists n w e (g + e)
    exact ⟨L, H, hL, hH⟩
  intro L H hL hH
  let first := candidate n w g e g L
  let second := candidate n w g e (g + e) H
  let minimum := min first second
  have hfirst {K : ℕ} (hK : K ≤ n - 2) : first ≤ candidate n w g e g K :=
    optimal_count_min hw he hg hL hK
  have hsecond {K : ℕ} (hK : K ≤ n - 2) : second ≤ candidate n w g e (g + e) K :=
    optimal_count_min hw he (add_nonneg hg he) hH hK
  have attains := (lower_bound_and_attainment (r := minimum) hij hab hbc hcd).1
  have bounds := (lower_bound_and_attainment (r := minimum) hij hab hbc hcd).2
  have hmin_attain : ∃ x y z : I → ℝ, InBox i a b c d x ∧ InBox i a b c d y ∧
      InBox j a b c d z ∧ x j = b ∧ gap x y z = minimum := by
    by_cases h : first ≤ second
    · dsimp only [minimum]
      rw [min_eq_left h]
      exact attains g (Set.mem_insert g _) L hL.1
    · dsimp only [minimum]
      rw [min_eq_right (le_of_not_ge h)]
      exact attains (g + e) (Set.mem_insert_of_mem _ (Set.mem_singleton _)) H hH.1
  have hmin_bound := bounds.2 (by
    intro p hp K hK
    change p ∈ ({g, g + e} : Set ℝ) at hp
    rcases (show p = g ∨ p = g + e by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hp) with h | h
    · rw [h]
      exact (min_le_left first second).trans (hfirst hK)
    · rw [h]
      exact (min_le_right first second).trans (hsecond hK))
  refine ⟨hmin_attain, hmin_bound, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro hr
    obtain ⟨x, y, z, hx, hy, hz, _, hf⟩ := hmin_attain
    change r < minimum
    rw [← hf]
    exact hr x y z hx hy hz
  · intro hr x y z hx hy hz
    exact hr.trans_le (hmin_bound x y z hx hy hz)
  · exact fun hm => hm.trans_le (min_le_left first second)
  · intro hf
    have hzero : first ≤ candidate n w g e g 0 := hfirst (Nat.zero_le _)
    have hscale : 0 ≤ (n : ℝ) * g - (n - 2 : ℕ) * w := by
      change 0 < first at hf
      unfold candidate at hzero
      rw [Nat.cast_zero, zero_mul, zero_sub, max_eq_left (neg_nonpos.mpr hg)] at hzero
      ring_nf at hzero
      by_contra! hneg
      have hprod := mul_nonpos_of_nonpos_of_nonneg hneg.le hg
      linarith only [hf, hzero, hprod]
    have hterm : first ≤ second :=
      (hfirst hH.1).trans (candidate_mono hw he hscale (by linarith))
    exact lt_min hf (hf.trans_le hterm)

end D5.S3.Analytic.Convexity.CenteredBoxGap
