/- GID: D5/S3/Geometry/SimplexSections/KnotDecision
   generality: G
   mirror-B: D5/B/S3/Geometry/SimplexSections/KnotDecision
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/Geometry/SimplexSections/KnotDecision.knot_decision; result=D5/S3/Geometry/SimplexSections/KnotDecision.knot_decision
   digest: The signs of a truncated-power derivative at ordered simplex heights locate its unique maximum. -/

module

import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Order.Fin.Tuple
import Mathlib.Topology.Algebra.Polynomial

/-! # The location of a truncated-power maximum -/

@[expose] public noncomputable section

namespace D5.S3.Geometry.SimplexSections.KnotDecision

open Set Finset Polynomial

/-- The denominator at a knot in the Lagrange formula. -/
def denominator {n : ℕ} (c : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  ∏ j ∈ univ.erase i, (c i - c j)

/-- The signed left-truncated-power sum. The section profile uses exponent `n - 1`
and its normalized derivative uses exponent `n - 2`. -/
def profile {n : ℕ} (c : Fin (n + 1) → ℝ) (p : ℕ) (x : ℝ) : ℝ :=
  (-1 : ℝ) ^ n * ∑ i, max (x - c i) 0 ^ p / denominator c i

/-- Evaluate the signed sum at a knot using only terms from earlier knots. -/
def knotScore {n : ℕ} (c : Fin (n + 1) → ℝ) (p : ℕ) (j : Fin (n + 1)) : ℝ :=
  (-1 : ℝ) ^ n * ∑ i ∈ univ.filter (· < j), (c j - c i) ^ p / denominator c i

private theorem profile_at_knot {n p : ℕ} {c : Fin (n + 1) → ℝ}
    (hc : StrictMono c) (hp : p ≠ 0) (j : Fin (n + 1)) :
    profile c p (c j) = knotScore c p j := by
  unfold profile knotScore
  rw [sum_filter]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i < j
  · simp [hi, max_eq_left (sub_nonneg.mpr (hc hi).le)]
  · simp [hi, max_eq_right (sub_nonpos.mpr (hc.monotone (le_of_not_gt hi))), zero_pow hp]

private theorem hasDerivAt_truncated_power (a x : ℝ) (p : ℕ) :
    HasDerivAt (fun t => max (t - a) 0 ^ (p + 2))
      ((↑(p + 2) : ℝ) * max (x - a) 0 ^ (p + 1)) x := by
  have pol : HasDerivAt (fun t : ℝ => (t - a) ^ (p + 2))
      ((↑(p + 2) : ℝ) * (x - a) ^ (p + 1)) x := by
    simpa only [id_eq, mul_one, show p + 2 - 1 = p + 1 by omega] using
      ((hasDerivAt_id x).sub_const a).fun_pow (p + 2)
  rcases lt_trichotomy x a with h | rfl | h
  · have he : (fun t : ℝ => max (t - a) 0 ^ (p + 2)) =ᶠ[nhds x] fun _ => 0 := by
      filter_upwards [gt_mem_nhds h] with t ht
      simp [max_eq_right (sub_nonpos.mpr ht.le)]
    simpa [max_eq_right (sub_nonpos.mpr h.le)] using
      (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq he
  · simp only [sub_self, max_self, zero_pow (Nat.succ_ne_zero p), mul_zero]
    have hleft : HasDerivWithinAt (fun t => max (t - x) 0 ^ (p + 2)) 0 (Iic x) x := by
      refine (hasDerivWithinAt_const x (Iic x) (0 : ℝ)).congr (fun t ht => ?_) (by simp)
      simp [max_eq_right (sub_nonpos.mpr (mem_Iic.mp ht))]
    have hright : HasDerivWithinAt (fun t => max (t - x) 0 ^ (p + 2)) 0 (Ici x) x := by
      have hp : HasDerivAt (fun t : ℝ => (t - x) ^ (p + 2)) 0 x := by simpa using pol
      refine hp.hasDerivWithinAt.congr (fun t ht => ?_) (by simp)
      rw [max_eq_left (sub_nonneg.mpr (mem_Ici.mp ht))]
    simpa [Iic_union_Ici] using hleft.union hright
  · rw [max_eq_left (sub_nonneg.mpr h.le)]
    apply pol.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with t ht
    rw [max_eq_left (sub_nonneg.mpr ht.le)]

private theorem profile_hasDerivAt {n : ℕ} (c : Fin (n + 1) → ℝ)
    (p : ℕ) (x : ℝ) :
    HasDerivAt (profile c (p + 2)) ((↑(p + 2) : ℝ) * profile c (p + 1) x) x := by
  unfold profile
  have h := (HasDerivAt.fun_sum (u := (univ : Finset (Fin (n + 1)))) fun i _ =>
    (hasDerivAt_truncated_power (c i) x p).div_const (denominator c i)).const_mul
      ((-1 : ℝ) ^ n)
  simpa only [mul_div_assoc, ← mul_sum, mul_left_comm ((-1 : ℝ) ^ n)] using h

private theorem profile_continuous {n : ℕ} (c : Fin (n + 1) → ℝ) (p : ℕ) :
    Continuous (profile c p) := by
  unfold profile
  apply continuous_const.mul
  exact continuous_finsetSum _ fun i _ =>
    (((continuous_id.sub continuous_const).max continuous_const).pow p).div_const _

private theorem full_power_sum_zero {n : ℕ} {c : Fin (n + 1) → ℝ}
    (hc : StrictMono c) {p : ℕ} (hp : p < n) (x : ℝ) :
    ∑ i, (x - c i) ^ p / denominator c i = 0 := by
  let P : ℝ[X] := (C x - X) ^ p
  have hP : P.natDegree ≤ p := by
    calc
      _ ≤ p * (C x - (X : ℝ[X])).natDegree := natDegree_pow_le
      _ ≤ p * 1 := Nat.mul_le_mul_left _ (natDegree_sub_le_of_le
        ((natDegree_C x).trans_le (Nat.zero_le 1)) (by rw [natDegree_X]))
      _ = p := Nat.mul_one _
  have hh : P.degree < ↑(#(univ : Finset (Fin (n + 1)))) := by
    calc
      P.degree ≤ ↑P.natDegree := degree_le_natDegree
      _ < _ := by
        rw [card_univ, Fintype.card_fin]
        exact WithBot.coe_lt_coe.mpr (hP.trans_lt (hp.trans (Nat.lt_succ_self n)))
  have hcoeff : P.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (hP.trans_lt hp)
  have h := Lagrange.coeff_eq_sum (s := univ) hc.injective.injOn hh
  simpa [P, denominator, hcoeff, show n + 1 - 1 = n by omega] using h.symm

private theorem profile_eq_right {n : ℕ} {c : Fin (n + 1) → ℝ}
    (hc : StrictMono c) {p : ℕ} (hp0 : p ≠ 0) (hp : p < n) (x : ℝ) :
    profile c p x =
      -((-1 : ℝ) ^ n * (-1 : ℝ) ^ p) *
        ∑ i, max (c i - x) 0 ^ p / denominator c i := by
  have hsum : ∑ i, (x - c i) ^ p / denominator c i =
      (∑ i, max (x - c i) 0 ^ p / denominator c i) +
        (-1 : ℝ) ^ p * ∑ i, max (c i - x) 0 ^ p / denominator c i := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rcases le_total (c i) x with hi | hi
    · simp [max_eq_left (sub_nonneg.mpr hi), max_eq_right (sub_nonpos.mpr hi), zero_pow hp0]
    · rw [max_eq_right (sub_nonpos.mpr hi), max_eq_left (sub_nonneg.mpr hi),
        zero_pow hp0, zero_div, zero_add, ← mul_div_assoc, ← mul_pow]
      congr 2
      ring
  have hzero := full_power_sum_zero hc hp x
  rw [hsum] at hzero
  unfold profile
  rw [eq_neg_of_add_eq_zero_left hzero]
  ring

private theorem profile_eq_zero_of_le_first {n p : ℕ} {c : Fin (n + 1) → ℝ}
    (hc : StrictMono c) (hp : p ≠ 0) {x : ℝ} (hx : x ≤ c 0) : profile c p x = 0 := by
  unfold profile
  rw [sum_eq_zero, mul_zero]
  intro i _
  simp [max_eq_right (sub_nonpos.mpr (hx.trans (hc.monotone (Fin.zero_le i)))), zero_pow hp]

private theorem profile_eq_zero_of_last_le {n p : ℕ} {c : Fin (n + 1) → ℝ}
    (hc : StrictMono c) (hp : p < n) {x : ℝ} (hx : c (Fin.last n) ≤ x) :
    profile c p x = 0 := by
  unfold profile
  have he : ∀ i, max (x - c i) 0 = x - c i := fun i =>
    max_eq_left (sub_nonneg.mpr ((hc.monotone (Fin.le_last i)).trans hx))
  simp only [he, full_power_sum_zero hc hp x, mul_zero]

private theorem profile_left {m p : ℕ} {c : Fin (m + 4) → ℝ}
    (hc : StrictMono c) (hp : p ≠ 0) {x : ℝ} (hx : x ≤ c 1) :
    profile c p x = (-1 : ℝ) ^ (m + 3) *
      (max (x - c 0) 0 ^ p / denominator c 0) := by
  unfold profile
  congr 1
  refine sum_eq_single 0 (fun i _ hi => ?_) (by simp)
  have hi' : (1 : Fin (m + 4)) ≤ i := by
    have := Fin.pos_iff_ne_zero.mpr hi
    exact this
  simp [max_eq_right (sub_nonpos.mpr (hx.trans (hc.monotone hi'))), zero_pow hp]

private theorem profile_right {m p : ℕ} {c : Fin (m + 4) → ℝ}
    (hc : StrictMono c) (hp : p ≠ 0) (hp' : p < m + 3) {x : ℝ}
    (hx : c (Fin.castSucc (Fin.last (m + 2))) ≤ x) :
    profile c p x = -((-1 : ℝ) ^ (m + 3) * (-1 : ℝ) ^ p) *
      (max (c (Fin.last (m + 3)) - x) 0 ^ p / denominator c (Fin.last (m + 3))) := by
  rw [profile_eq_right hc hp hp']
  congr 1
  refine sum_eq_single (Fin.last (m + 3)) (fun i _ hi => ?_) (by simp)
  have hi' : i ≤ Fin.castSucc (Fin.last (m + 2)) := by
    have h := lt_of_le_of_ne (Fin.le_last i) hi
    simpa [Fin.le_iff_val_le_val, Fin.lt_def] using Nat.le_of_lt_succ h
  simp [max_eq_right (sub_nonpos.mpr ((hc.monotone hi').trans hx)), zero_pow hp]

private theorem left_weight_pos {n : ℕ} {c : Fin (n + 1) → ℝ} (hc : StrictMono c) :
    0 < (-1 : ℝ) ^ n / denominator c 0 := by
  let s : Finset (Fin (n + 1)) := univ.erase 0
  have hcard : s.card = n := by simp [s]
  have hs : 0 < ∏ j ∈ s, (c j - c 0) := by
    refine prod_pos fun j hj => sub_pos.mpr (hc (Fin.pos_iff_ne_zero.mpr ?_))
    exact (mem_erase.mp hj).1
  have hd : denominator c 0 = (-1 : ℝ) ^ n * ∏ j ∈ s, (c j - c 0) := by
    unfold denominator
    change (∏ j ∈ s, (c 0 - c j)) = _
    simp_rw [show ∀ j, c 0 - c j = (-1 : ℝ) * (c j - c 0) by intro j; ring]
    rw [prod_mul_distrib, prod_const, hcard]
  rw [hd, div_mul_eq_div_div, div_self (pow_ne_zero _ (by norm_num))]
  exact one_div_pos.mpr hs

private theorem right_denom_pos {n : ℕ} {c : Fin (n + 1) → ℝ} (hc : StrictMono c) :
    0 < denominator c (Fin.last n) := by
  refine prod_pos fun i hi => sub_pos.mpr (hc (lt_of_le_of_ne (Fin.le_last i) ?_))
  exact (mem_erase.mp hi).1

private theorem left_sign {m : ℕ} {c : Fin (m + 4) → ℝ} (hc : StrictMono c)
    {x : ℝ} (h₀ : c 0 < x) (h₁ : x ≤ c 1) : 0 < profile c (m + 1) x := by
  rw [profile_left hc (by omega) h₁, max_eq_left (sub_nonneg.mpr h₀.le)]
  rw [mul_div_left_comm]
  exact mul_pos (pow_pos (sub_pos.mpr h₀) _) (left_weight_pos hc)

private theorem right_sign {m : ℕ} {c : Fin (m + 4) → ℝ} (hc : StrictMono c)
    {x : ℝ} (h₀ : c (Fin.castSucc (Fin.last (m + 2))) ≤ x)
    (h₁ : x < c (Fin.last (m + 3))) : profile c (m + 1) x < 0 := by
  rw [profile_right hc (by omega) (by omega) h₀, max_eq_left (sub_nonneg.mpr h₁.le)]
  have hpow : (-1 : ℝ) ^ (m + 3) * (-1 : ℝ) ^ (m + 1) = 1 := by
    rw [← pow_add, show m + 3 + (m + 1) = 2 * (m + 2) by omega, pow_mul]
    norm_num
  rw [hpow, neg_one_mul]
  exact neg_neg_of_pos (div_pos (pow_pos (sub_pos.mpr h₁) _) (right_denom_pos hc))


private theorem gap_point_injective {N : ℕ} {c : Fin (N + 1) → ℝ} (hc : StrictMono c)
    {s : Finset (Fin N)} {r : s → ℝ}
    (hr : ∀ j : s, r j ∈ Ioo (c j.val.castSucc) (c j.val.succ)) : Function.Injective r := by
  intro i j hij
  apply Subtype.ext
  rcases lt_trichotomy i.val j.val with h | h | h
  · have hle : i.val.succ ≤ j.val.castSucc := Nat.succ_le_of_lt h
    exact ((hr i).2.trans_le ((hc.monotone hle).trans (hr j).1.le)).ne hij |>.elim
  · exact h
  · have hle : j.val.succ ≤ i.val.castSucc := Nat.succ_le_of_lt h
    exact ((hr j).2.trans_le ((hc.monotone hle).trans (hr i).1.le)).ne hij.symm |>.elim

-- The interpolant of the step data has full degree. A lower degree would give
-- too many derivative roots from the gaps where the step data agree.
private theorem prefix_weight_ne_zero {N : ℕ} {c : Fin (N + 1) → ℝ} (hc : StrictMono c)
    (j : Fin N) : (∑ i ∈ univ.filter (· ≤ j.castSucc), (denominator c i)⁻¹) ≠ 0 := by
  classical
  let v (i : Fin (N + 1)) : ℝ := if i ≤ j.castSucc then 1 else 0
  let P := Lagrange.interpolate univ c v
  have hdeg : P.degree < ↑(#(univ : Finset (Fin (N + 1)))) :=
    Lagrange.degree_interpolate_lt v hc.injective.injOn
  have he (i) : P.eval (c i) = v i :=
    Lagrange.eval_interpolate_at_node v hc.injective.injOn (mem_univ i)
  have hcoeff : P.coeff N = ∑ i ∈ univ.filter (· ≤ j.castSucc), (denominator c i)⁻¹ := by
    have h := Lagrange.coeff_eq_sum hc.injective.injOn hdeg
    rw [card_univ, Fintype.card_fin, Nat.add_sub_cancel] at h
    simpa only [he, v, denominator, sum_filter, ite_div, one_div, zero_div] using h
  have hl : P.eval (c j.castSucc) = 1 := by simp [he, v]
  have hu : P.eval (c j.succ) = 0 := by simp [he, v, Fin.le_def]
  have hP' : P.derivative ≠ 0 := by
    intro h
    have hconst := eq_C_of_derivative_eq_zero h
    rw [hconst, eval_C] at hl hu
    exact one_ne_zero (hl.symm.trans hu)
  have hP : P ≠ 0 := by
    intro h
    simp [h] at hl
  have hn : P.natDegree < N + 1 := by
    rw [card_univ, Fintype.card_fin] at hdeg
    exact (natDegree_lt_iff_degree_lt hP).mpr hdeg
  intro hzero
  have hPn : P.natDegree < N := by
    apply lt_of_le_of_ne (Nat.le_of_lt_succ hn)
    intro heq
    exact (leadingCoeff_ne_zero.mpr hP) (by rw [leadingCoeff, heq, hcoeff, hzero])
  let s := (univ : Finset (Fin N)).erase j
  have hR (k : s) : ∃ r ∈ Ioo (c k.val.castSucc) (c k.val.succ),
      P.derivative.eval r = 0 := by
    have hkj : k.val ≠ j := (mem_erase.mp k.property).1
    have heq : v k.val.castSucc = v k.val.succ := by
      rcases lt_or_gt_of_ne hkj with h | h
      · have h₁ : k.val.castSucc ≤ j.castSucc := (le_of_lt h : k.val ≤ j)
        have h₂ : k.val.succ ≤ j.castSucc := Nat.succ_le_of_lt h
        simp [v, h₁, h₂]
      · have h₁ : ¬k.val.castSucc ≤ j.castSucc := (not_le.mpr h : ¬ k.val ≤ j)
        have h₂ : ¬k.val.succ ≤ j.castSucc := by
          change ¬ k.val.val + 1 ≤ j.val
          exact fun hle => h₁ ((Nat.le_succ _).trans hle)
        simp [v, h₁, h₂]
    exact exists_hasDerivAt_eq_zero (hc (by simp [Fin.lt_def]))
      P.continuous.continuousOn (by rw [he, he, heq]) (fun x _ => P.hasDerivAt x)
  choose r hr hr0 using hR
  let roots := P.derivative.roots.toFinset
  have hcard : s.card ≤ roots.card := by
    apply card_le_card_of_injective (f := fun k => ⟨r k, ?_⟩)
    · exact fun i j hij => gap_point_injective hc hr (congrArg Subtype.val hij)
    · exact Multiset.mem_toFinset.mpr ((mem_roots hP').mpr (hr0 k))
  have hs : s.card = N - 1 := by simp [s]
  have hbound : roots.card ≤ P.derivative.natDegree :=
    (Multiset.toFinset_card_le P.derivative.roots).trans (card_roots' _)
  have hder := natDegree_derivative_lt (derivative_ne_zero.mp hP')
  omega

private theorem profile_one_affine {N : ℕ} {c : Fin (N + 1) → ℝ} (hc : StrictMono c)
    (j : Fin N) {x y : ℝ} (hx : x ∈ Icc (c j.castSucc) (c j.succ))
    (hy : y ∈ Icc (c j.castSucc) (c j.succ)) :
    profile c 1 y - profile c 1 x =
      (-1 : ℝ) ^ N * ((y - x) * ∑ i ∈ univ.filter (· ≤ j.castSucc), (denominator c i)⁻¹) := by
  unfold profile
  rw [← mul_sub, ← sum_sub_distrib]
  congr 1
  rw [mul_sum, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ≤ j.castSucc
  · rw [ite_eq_left hi, pow_one, pow_one,
      max_eq_left (sub_nonneg.mpr ((hc.monotone hi).trans hy.1)),
      max_eq_left (sub_nonneg.mpr ((hc.monotone hi).trans hx.1)), ← sub_div, div_eq_mul_inv]
    ring
  · have hji : j.succ ≤ i := Nat.succ_le_of_lt (lt_of_not_ge hi)
    rw [ite_eq_right hi, pow_one, pow_one,
      max_eq_right (sub_nonpos.mpr (hy.2.trans (hc.monotone hji))),
      max_eq_right (sub_nonpos.mpr (hx.2.trans (hc.monotone hji))), sub_self]

private theorem profile_one_injOn {N : ℕ} {c : Fin (N + 1) → ℝ} (hc : StrictMono c) (j : Fin N) :
    Set.InjOn (profile c 1) (Icc (c j.castSucc) (c j.succ)) := by
  intro x hx y hy he
  have h := profile_one_affine hc j hx hy
  rw [he, sub_self] at h
  rcases mul_eq_zero.mp h.symm with h₁ | h₁
  · exact (pow_ne_zero _ (by norm_num) h₁).elim
  rcases mul_eq_zero.mp h₁ with h₂ | h₂
  · exact (sub_eq_zero.mp h₂).symm
  · exact (prefix_weight_ne_zero hc j h₂).elim

-- Map each zero to the last knot at or to its left. The first and final
-- cells have no interior zeros, since their exterior endpoint is already zero.
private theorem profile_one_zero_bound {m k : ℕ} {c : Fin (m + 4) → ℝ} (hc : StrictMono c)
    {r : Fin k → ℝ} (hr : Function.Injective r)
    (hs : ∀ i, r i ∈ Ioo (c 0) (c (Fin.last (m + 3))) ∧ profile c 1 (r i) = 0) :
    k ≤ m + 1 := by
  classical
  have hcell (i : Fin k) : ∃ j : Fin (m + 3), j.val ≠ 0 ∧ j.val < m + 2 ∧
      r i ∈ Icc (c j.castSucc) (c j.succ) := by
    obtain ⟨hx, hzero⟩ := hs i
    let s := univ.filter fun l => c l ≤ r i
    have hs' : s.Nonempty := ⟨0, by simp [s, hx.1.le]⟩
    let l := s.max' hs'
    have hl : c l ≤ r i := (mem_filter.mp (s.max'_mem hs')).2
    have hlt : l.val < m + 3 := by
      have hn : l ≠ Fin.last (m + 3) := fun he => hx.2.not_ge (he ▸ hl)
      exact lt_of_le_of_ne (Nat.le_of_lt_succ l.isLt) (fun h => hn (Fin.ext h))
    let j : Fin (m + 3) := ⟨l.val, hlt⟩
    have hj : j.castSucc = l := Fin.ext rfl
    have hupper : r i < c j.succ := by
      by_contra! h
      have hle : j.succ ≤ l := s.le_max' _ (by simp [s, h])
      rw [← hj] at hle
      simp [Fin.le_def] at hle
    have hmem : r i ∈ Icc (c j.castSucc) (c j.succ) := ⟨hj ▸ hl, hupper.le⟩
    refine ⟨j, ?_, ?_, hmem⟩
    · intro hz
      have he : j.castSucc = 0 := Fin.ext hz
      have hfirst : c 0 ∈ Icc (c j.castSucc) (c j.succ) := by
        rw [he]
        exact ⟨le_rfl, hc.monotone (Fin.zero_le _)⟩
      have h := profile_one_injOn hc j hmem hfirst
        (hzero.trans (profile_eq_zero_of_le_first hc one_ne_zero le_rfl).symm)
      exact hx.1.ne h.symm
    · by_contra! h
      have he : j.succ = Fin.last (m + 3) := Fin.ext (by
        change j.val + 1 = m + 3
        have := j.isLt
        omega)
      have hlast : c (Fin.last (m + 3)) ∈ Icc (c j.castSucc) (c j.succ) := by
        rw [← he]
        exact ⟨hc.monotone (by simp [Fin.le_def]), le_rfl⟩
      have h' := profile_one_injOn hc j hmem hlast
        (hzero.trans (profile_eq_zero_of_last_le hc (by omega) le_rfl).symm)
      exact hx.2.ne h'
  choose j hj₀ hj₁ hj using hcell
  let g (i : Fin k) : Fin (m + 1) := ⟨(j i).val - 1, by have := hj₁ i; omega⟩
  have hg : Function.Injective g := by
    intro i i' he
    have hval := congrArg Fin.val he
    change (j i).val - 1 = (j i').val - 1 at hval
    have hj' : j i = j i' := Fin.ext (by have := hj₀ i; have := hj₀ i'; omega)
    apply hr
    exact profile_one_injOn hc (j i) (hj i) (hj' ▸ hj i') ((hs i).2.trans (hs i').2.symm)
  simpa using Fintype.card_le_of_injective g hg

private theorem rolle_step {k : ℕ} {f g : ℝ → ℝ} {a b : ℝ}
    (hfc : Continuous f) (hfg : ∀ x, HasDerivAt f (g x) x) (ha : f a = 0) (hb : f b = 0)
    {r : Fin (k + 1) → ℝ} (hr : StrictMono r)
    (hs : ∀ i, r i ∈ Ioo a b ∧ f (r i) = 0) :
    ∃ s : Fin (k + 2) → ℝ, StrictMono s ∧ ∀ i, s i ∈ Ioo a b ∧ g (s i) = 0 := by
  let q : Fin (k + 3) → ℝ := Fin.snoc (Fin.cons (α := fun _ => ℝ) a r) b
  have hcast (i : Fin (k + 2)) : q i.castSucc = Fin.cons (α := fun _ => ℝ) a r i := by
    simp only [q, Fin.snoc_castSucc]
  have hlast : q (Fin.last (k + 2)) = b := by simp only [q, Fin.snoc_last]
  have hqc : StrictMono (Fin.cons (α := fun _ => ℝ) a r) := Fin.strictMono_cons.mpr ⟨fun i => (hs i).1.1, hr⟩
  have hq : StrictMono q := by
    intro i j hij
    induction j using Fin.lastCases with
    | last =>
      have hi : i ≠ Fin.last (k + 2) := hij.ne
      obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr hi
      rw [hcast, hlast]
      induction i using Fin.cases with
      | zero => exact ((hs 0).1.1).trans (hs 0).1.2
      | succ i => exact (hs i).1.2
    | cast j =>
      have hi : i ≠ Fin.last (k + 2) := (hij.trans_le (Fin.le_last _)).ne
      obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr hi
      rw [hcast, hcast]
      exact hqc (show i < j from hij)
  have hzero (i) : f (q i) = 0 := by
    induction i using Fin.lastCases with
    | last => rw [hlast, hb]
    | cast i =>
      rw [hcast]
      induction i using Fin.cases with
      | zero => exact ha
      | succ i => exact (hs i).2
  have hR (i : Fin (k + 2)) : ∃ x ∈ Ioo (q i.castSucc) (q i.succ), g x = 0 :=
    exists_hasDerivAt_eq_zero (hq (by simp [Fin.lt_def])) hfc.continuousOn
      ((hzero _).trans (hzero _).symm) (fun x _ => hfg x)
  choose s hs' hs0 using hR
  have hqa : q 0 = a := by simp [q]
  have hqb : q (Fin.last (k + 2)) = b := by simp [q]
  refine ⟨s, ?_, fun i => ⟨⟨?_, ?_⟩, hs0 i⟩⟩
  · intro i j h
    exact (hs' i).2.trans_le
      ((hq.monotone (show i.succ ≤ j.castSucc from Nat.succ_le_of_lt h)).trans (hs' j).1.le)
  · rw [← hqa]
    exact (hq.monotone (Fin.zero_le _)).trans_lt (hs' i).1
  · rw [← hqb]
    exact (hs' i).2.trans_le (hq.monotone (Fin.le_last _))

private theorem profile_iterate_rolle {m : ℕ} {c : Fin (m + 4) → ℝ} (hc : StrictMono c)
    {p k : ℕ} (hp : p + 1 < m + 3) (r : Fin (k + 1) → ℝ) (hr : StrictMono r)
    (hz : ∀ i, r i ∈ Ioo (c 0) (c (Fin.last (m + 3))) ∧ profile c (p + 1) (r i) = 0) :
    ∃ s : Fin (k + 1 + p) → ℝ, StrictMono s ∧
      ∀ i, s i ∈ Ioo (c 0) (c (Fin.last (m + 3))) ∧ profile c 1 (s i) = 0 := by
  induction p generalizing k with
  | zero => exact ⟨r, hr, hz⟩
  | succ p ih =>
    obtain ⟨s, hmono, hs⟩ := rolle_step (profile_continuous c (p + 2))
      (profile_hasDerivAt c p) (profile_eq_zero_of_le_first hc (by omega) le_rfl)
      (profile_eq_zero_of_last_le hc hp le_rfl) hr hz
    have hs' (i) : s i ∈ Ioo (c 0) (c (Fin.last (m + 3))) ∧ profile c (p + 1) (s i) = 0 :=
      ⟨(hs i).1, (mul_eq_zero.mp (hs i).2).resolve_left (by positivity)⟩
    rw [show k + 1 + (p + 1) = k + 2 + p by omega]
    exact ih (by omega) s hmono hs'

private theorem profile_unique_zero {m : ℕ} {c : Fin (m + 4) → ℝ} (hc : StrictMono c) :
    ∃! z ∈ Ioo (c 0) (c (Fin.last (m + 3))), profile c (m + 1) z = 0 := by
  let k : Fin (m + 4) := (Fin.last (m + 2)).castSucc
  have h₀ : c 0 < c 1 := hc (by simp)
  have h₁ : c 1 < c k := hc (by simp [k, Fin.lt_def])
  have h₂ : c k < c (Fin.last (m + 3)) := hc (by simp [k, Fin.lt_def])
  have ha := left_sign hc h₀ le_rfl
  have hb := right_sign hc le_rfl h₂
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' h₁.le
    (profile_continuous c (m + 1)).continuousOn (show 0 ∈ Set.Icc _ _ from ⟨hb.le, ha.le⟩)
  have hzi : z ∈ Ioo (c 0) (c (Fin.last (m + 3))) :=
    ⟨h₀.trans_le hz.1, hz.2.trans_lt h₂⟩
  have not_two {x y : ℝ} (hxy : x < y)
      (hx : x ∈ Ioo (c 0) (c (Fin.last (m + 3))) ∧ profile c (m + 1) x = 0)
      (hy : y ∈ Ioo (c 0) (c (Fin.last (m + 3))) ∧ profile c (m + 1) y = 0) : False := by
    let r : Fin 2 → ℝ := Fin.cons x (fun _ => y)
    have hr : StrictMono r := Fin.strictMono_cons.mpr ⟨fun _ => hxy, fun i j h =>
      (h.ne (Subsingleton.elim i j)).elim⟩
    have hs (i : Fin 2) : r i ∈ Ioo (c 0) (c (Fin.last (m + 3))) ∧
        profile c (m + 1) (r i) = 0 := by
      induction i using Fin.cases with
      | zero => exact hx
      | succ i => exact hy
    obtain ⟨s, hsm, hsz⟩ := profile_iterate_rolle hc (by omega) r hr hs
    have hbound := profile_one_zero_bound hc hsm.injective hsz
    omega
  refine ⟨z, ⟨hzi, hz0⟩, fun x hx => ?_⟩
  rcases lt_trichotomy x z with h | h | h
  · exact (not_two h hx ⟨hzi, hz0⟩).elim
  · exact h
  · exact (not_two h ⟨hzi, hz0⟩ hx).elim

private theorem interior_signs {m : ℕ} {c : Fin (m + 4) → ℝ} (hc : StrictMono c)
    {z : ℝ} (hz : z ∈ Ioo (c 0) (c (Fin.last (m + 3))))
    (hzero : profile c (m + 1) z = 0)
    (huniq : ∀ x ∈ Ioo (c 0) (c (Fin.last (m + 3))), profile c (m + 1) x = 0 → x = z) :
    ∀ x ∈ Ioo (c 0) (c (Fin.last (m + 3))),
      (0 < profile c (m + 1) x ↔ x < z) ∧
      (profile c (m + 1) x = 0 ↔ x = z) ∧
      (profile c (m + 1) x < 0 ↔ z < x) := by
  let f := profile c (m + 1)
  have hcont : Continuous f := profile_continuous c _
  intro x hx
  have hleft (h : x < z) : 0 < f x := by
    by_cases h₁ : x ≤ c 1
    · exact left_sign hc hx.1 h₁
    have ha : 0 < f (c 1) := left_sign hc (hc (by simp)) le_rfl
    by_contra! hfx
    obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc' (le_of_lt (lt_of_not_ge h₁))
      hcont.continuousOn (show 0 ∈ Icc (f x) (f (c 1)) from ⟨hfx, ha.le⟩)
    have h01 : c 0 < c 1 := hc (by simp)
    exact (hy.2.trans_lt h).ne (huniq y ⟨h01.trans_le hy.1,
      hy.2.trans_lt hx.2⟩ hy0)
  have hright (h : z < x) : f x < 0 := by
    let k : Fin (m + 4) := (Fin.last (m + 2)).castSucc
    have hk : c k < c (Fin.last (m + 3)) := hc (by simp [k, Fin.lt_def])
    by_cases h₁ : c k ≤ x
    · exact right_sign hc h₁ hx.2
    have hb : f (c k) < 0 := right_sign hc le_rfl hk
    by_contra! hfx
    obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc' (le_of_lt (lt_of_not_ge h₁))
      hcont.continuousOn (show 0 ∈ Icc (f (c k)) (f x) from ⟨hb.le, hfx⟩)
    exact (h.trans_le hy.1).ne (huniq y ⟨hx.1.trans_le hy.1, hy.2.trans_lt hk⟩ hy0).symm
  refine ⟨⟨fun hp => ?_, hleft⟩, ⟨huniq x hx, fun e => e ▸ hzero⟩, ⟨fun hn => ?_, hright⟩⟩
  · rcases lt_trichotomy x z with h | rfl | h
    · exact h
    · exact (hp.ne' hzero).elim
    · exact (hp.asymm (hright h)).elim
  · rcases lt_trichotomy z x with h | rfl | h
    · exact h
    · exact (hn.ne hzero).elim
    · exact (hn.asymm (hleft h)).elim

private theorem bracket {N : ℕ} {c : Fin (N + 1) → ℝ} (hc : StrictMono c)
    {z : ℝ} (hz : z ∈ Ioo (c 0) (c (Fin.last N))) (hn : ∀ i, c i ≠ z) :
    ∃! j : Fin N, c j.castSucc < z ∧ z < c j.succ := by
  classical
  let s := univ.filter fun i => c i < z
  have hs : s.Nonempty := ⟨0, by simp [s, hz.1]⟩
  let i := s.max' hs
  have hi : c i < z := (mem_filter.mp (s.max'_mem hs)).2
  have hil : i.val < N := by
    have hne : i ≠ Fin.last N := fun h => hz.2.not_gt (h ▸ hi)
    exact lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) (fun h => hne (Fin.ext h))
  let j : Fin N := ⟨i.val, hil⟩
  have hj : j.castSucc = i := Fin.ext rfl
  have hjr : z < c j.succ := by
    by_contra! h
    have hm : j.succ ∈ s := by
      simp [s, lt_of_le_of_ne h (hn _)]
    have hm' : j.succ ≤ i := s.le_max' _ hm
    rw [← hj] at hm'
    simp [Fin.le_def] at hm'
  refine ⟨j, ⟨hj ▸ hi, hjr⟩, ?_⟩
  intro k hk
  rcases lt_trichotomy k j with h | h | h
  · have hkj : k.succ ≤ j.castSucc := by
      exact Nat.succ_le_of_lt h
    exact (hk.2.not_ge ((hc.monotone hkj).trans (hj ▸ hi).le)).elim
  · exact h
  · have hjk : j.succ ≤ k.castSucc := by
      exact Nat.succ_le_of_lt h
    exact (hjr.not_ge ((hc.monotone hjk).trans hk.1.le)).elim

private theorem global_maximum {m : ℕ} {c : Fin (m + 4) → ℝ} (hc : StrictMono c)
    {z : ℝ} (hz : z ∈ Ioo (c 0) (c (Fin.last (m + 3))))
    (hpos : ∀ x ∈ Ioo (c 0) z, 0 < profile c (m + 1) x)
    (hneg : ∀ x ∈ Ioo z (c (Fin.last (m + 3))), profile c (m + 1) x < 0) :
    ∀ x : ℝ, x ≠ z → profile c (m + 2) x < profile c (m + 2) z := by
  have hinc : StrictMonoOn (profile c (m + 2)) (Icc (c 0) z) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (profile_continuous c _).continuousOn
    rw [interior_Icc]
    intro x hx
    rw [(profile_hasDerivAt c m x).deriv]
    exact mul_pos (by positivity) (hpos x hx)
  have hdec : StrictAntiOn (profile c (m + 2)) (Icc z (c (Fin.last (m + 3)))) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (profile_continuous c _).continuousOn
    rw [interior_Icc]
    intro x hx
    rw [(profile_hasDerivAt c m x).deriv]
    exact mul_neg_of_pos_of_neg (by positivity) (hneg x hx)
  have hleft := hinc (left_mem_Icc.mpr hz.1.le) (right_mem_Icc.mpr hz.1.le) hz.1
  intro x hx
  rcases le_or_gt x (c 0) with h | h
  · rw [profile_eq_zero_of_le_first hc (by omega) h,
      ← profile_eq_zero_of_le_first hc (by omega : m + 2 ≠ 0) le_rfl]
    exact hleft
  rcases le_or_gt (c (Fin.last (m + 3))) x with h' | h'
  · rw [profile_eq_zero_of_last_le hc (by omega) h',
      ← profile_eq_zero_of_le_first hc (by omega : m + 2 ≠ 0) le_rfl]
    exact hleft
  rcases lt_or_gt_of_ne hx with h'' | h''
  · exact hinc ⟨h.le, h''.le⟩ (right_mem_Icc.mpr hz.1.le) h''
  · exact hdec (left_mem_Icc.mpr hz.2.le) ⟨h''.le, h'.le⟩ h''

/-- The normalized derivative has one interior zero, the strict global maximizer.
At the knots, the scores decide an exact hit or a unique adjacent positive-to-negative pair. -/
theorem knot_decision {m : ℕ} {c : Fin (m + 4) → ℝ} (hc : StrictMono c) :
    (∀ x, HasDerivAt (profile c (m + 2)) ((↑(m + 2) : ℝ) * profile c (m + 1) x) x) ∧
    (∀ j, profile c (m + 1) (c j) = knotScore c (m + 1) j) ∧
    ∃ z ∈ Ioo (c 1) (c (Fin.last (m + 2)).castSucc),
      (∀ x : ℝ, x ≠ z → profile c (m + 2) x < profile c (m + 2) z) ∧
      (∀ x ∈ Ioo (c 0) (c (Fin.last (m + 3))),
        (0 < profile c (m + 1) x ↔ x < z) ∧
        (profile c (m + 1) x = 0 ↔ x = z) ∧
        (profile c (m + 1) x < 0 ↔ z < x)) ∧
      ((∃! i : Fin (m + 4), i ≠ 0 ∧ i ≠ Fin.last (m + 3) ∧ knotScore c (m + 1) i = 0) ∨
        (∃! j : Fin (m + 3), 0 < knotScore c (m + 1) j.castSucc ∧
          knotScore c (m + 1) j.succ < 0)) := by
  refine ⟨profile_hasDerivAt c m, profile_at_knot hc (by omega), ?_⟩
  obtain ⟨z, ⟨hz, hzero⟩, hunique⟩ := profile_unique_zero hc
  have hs := interior_signs hc hz hzero (fun x hx he => hunique x ⟨hx, he⟩)
  let k : Fin (m + 4) := (Fin.last (m + 2)).castSucc
  have h1 : c 1 ∈ Ioo (c 0) (c (Fin.last (m + 3))) := by
    exact ⟨hc (by simp), hc (by simp [Fin.lt_def])⟩
  have hk : c k ∈ Ioo (c 0) (c (Fin.last (m + 3))) := by
    exact ⟨hc (by simp [k, Fin.lt_def]), hc (by simp [k, Fin.lt_def])⟩
  refine ⟨z, ⟨(hs _ h1).1.mp (left_sign hc h1.1 le_rfl),
    (hs _ hk).2.2.mp (right_sign hc le_rfl hk.2)⟩,
    global_maximum hc hz (fun x hx => (hs x ⟨hx.1, hx.2.trans hz.2⟩).1.mpr hx.2)
      (fun x hx => (hs x ⟨hz.1.trans hx.1, hx.2⟩).2.2.mpr hx.1), hs, ?_⟩
  have hmem (i : Fin (m + 4)) (h₀ : i ≠ 0) (h₁ : i ≠ Fin.last (m + 3)) :
      c i ∈ Ioo (c 0) (c (Fin.last (m + 3))) :=
    ⟨hc (Fin.pos_iff_ne_zero.mpr h₀), hc (lt_of_le_of_ne (Fin.le_last _) h₁)⟩
  simp_rw [← profile_at_knot hc (by omega : m + 1 ≠ 0)]
  by_cases he : ∃ i, c i = z
  · obtain ⟨i, hi⟩ := he
    have hi0 : i ≠ 0 := fun e => hz.1.ne (e ▸ hi)
    have hil : i ≠ Fin.last (m + 3) := fun e => hz.2.ne' (e ▸ hi)
    left
    refine ⟨i, ⟨hi0, hil, (hs _ (hmem i hi0 hil)).2.1.mpr hi⟩, ?_⟩
    rintro j ⟨hj0, hjl, hj⟩
    exact hc.injective (((hs _ (hmem j hj0 hjl)).2.1.mp hj).trans hi.symm)
  · push Not at he
    right
    obtain ⟨j, hj, hu⟩ := bracket hc hz he
    have hleft (i : Fin (m + 3)) : c i.castSucc < c (Fin.last (m + 3)) :=
      hc (by simp [Fin.lt_def])
    have hright (i : Fin (m + 3)) : c 0 < c i.succ := hc (by simp [Fin.lt_def])
    have hequiv (i : Fin (m + 3)) :
        (0 < profile c (m + 1) (c i.castSucc) ∧ profile c (m + 1) (c i.succ) < 0) ↔
          (c i.castSucc < z ∧ z < c i.succ) := by
      by_cases h₀ : i.castSucc = 0
      · have hsuc : i.succ = 1 := by
          apply Fin.ext
          have hval := congrArg Fin.val h₀
          change i.val = 0 at hval
          simp [hval]
        have hz₁ : c i.succ < z := hsuc ▸ (hs _ h1).1.mp (left_sign hc h1.1 le_rfl)
        simp [h₀, profile_eq_zero_of_le_first hc (by omega : m + 1 ≠ 0) le_rfl, hz₁.not_gt]
      by_cases h₁ : i.succ = Fin.last (m + 3)
      · have hcast : i.castSucc = k := by
          apply Fin.ext
          have hval := congrArg Fin.val h₁
          change i.val + 1 = m + 3 at hval
          change i.val = m + 2
          omega
        have hkz : z < c i.castSucc := hcast ▸ (hs _ hk).2.2.mp (right_sign hc le_rfl hk.2)
        simp [h₁, profile_eq_zero_of_last_le hc (by omega : m + 1 < m + 3) le_rfl, hkz.not_gt]
      rw [(hs _ ⟨hc (Fin.pos_iff_ne_zero.mpr h₀), hleft i⟩).1,
        (hs _ ⟨hright i, hc (lt_of_le_of_ne (Fin.le_last _) h₁)⟩).2.2]
    exact ⟨j, (hequiv j).mpr hj, fun i hi => hu i ((hequiv i).mp hi)⟩

end D5.S3.Geometry.SimplexSections.KnotDecision
