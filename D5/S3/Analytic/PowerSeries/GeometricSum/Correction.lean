/- GID: D5/S3/Analytic/PowerSeries/GeometricSum/Correction
   generality: G
   mirror-B: D5/B/S3/Analytic/PowerSeries/GeometricSum/Correction
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: DeSalvo signed approximation and its exact leading coefficient. -/

import D5.S3.Analytic.PowerSeries.GeometricSum.Approximation

set_option autoImplicit false
set_option relaxedAutoImplicit false

open PowerSeries Finset Set
open scoped PowerSeries BigOperators Interval

open D5.S3.Analytic.PowerSeries.GeometricSum.Approximation
namespace D5.S3.Analytic.PowerSeries.GeometricSum.Correction

noncomputable section
private theorem ordinary_leading_error {c : ℕ} (hc : 0 < c) {y : Fin c → ℝ}
    (hy : ∀ j, 0 ≤ y j) (hy' : ∀ j, y j < 1) :
    |tv (countLaw y) (nb c (mean y)) -
      (spread y 2 / (2 * (1 - mean y)^2)) *
        tv (shiftedNB c (mean y)) (nb c (mean y))| ≤ sharperBound hc y := by
  have hw := mean_nonneg hy
  have ⟨j, hj⟩ := max_attained hc y
  have hw' : mean y < 1 := (mean_le hc (le_maximum hc y)).trans_lt (hj ▸ hy' j)
  have hq := countLaw_probability hy hy'
  have hp := nb_probability c hw hw'
  have ha := (corrected_mass (y := y) hw hw').1
  have h1 := tv_triangle hq.1 ha hp.1
  have h2 := tv_triangle ha hq.1 hp.1
  rw [tv_symm (nb c (mean y) + correction y) (countLaw y)] at h2
  rw [← correction_tv (y := y)]
  apply abs_le.mpr
  have h := (corrected_bounds hc hy hy').trans (min_le_right _ _)
  exact ⟨by linarith, by linarith⟩


private theorem nb_coeff (c n : ℕ) (hc : 0 < c) (w : ℝ) :
    coeff n (nb c w) = ((n + c - 1).choose n : ℝ) * (1 - w)^c * w^n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  have hchoose : (n + (d + 1) - 1).choose n = (d + n).choose d := by
    rw [show n + (d + 1) - 1 = d + n by omega]
    exact (Nat.choose_symm_add (a := d) (b := n)).symm
  rw [nb, geomLaw, mul_pow, ← map_pow, coeff_C_mul, geom_eq_rescale, ← map_pow,
    mk_one_pow_eq_mk_choose_add, coeff_rescale, coeff_mk, hchoose]
  ring

private theorem shiftedNB_coeff (c n : ℕ) (w : ℝ) :
    coeff (n + 2) (shiftedNB c w) = ((n + c + 1).choose n : ℝ) * (1 - w)^(c+2) * w^n := by
  rw [shiftedNB, mul_comm, coeff_mul_X_pow, nb_coeff _ _ (by omega)]
  congr 3

private theorem shifted_zero_one (c : ℕ) (w : ℝ) {n : ℕ} (hn : n < 2) :
    coeff n (shiftedNB c w) = 0 := by
  rw [shiftedNB, mul_comm, coeff_mul_X_pow', ite_eq_right (by omega)]

private theorem choose_gap_two (c n : ℕ) :
    (n+c+1).choose n * (c*(c+1)) = (n+c+1).choose (n+2) * ((n+2)*(n+1)) := by
  have h1 := Nat.choose_succ_right_eq (n+c+1) n
  have h2 := Nat.choose_succ_right_eq (n+c+1) (n+1)
  rw [show n+c+1-n = c+1 by omega] at h1
  rw [show n+c+1-(n+1) = c by omega, show n+1+1=n+2 by omega] at h2
  calc
    _ = ((n+c+1).choose n * (c+1)) * c := by ring
    _ = ((n+c+1).choose (n+1) * (n+1)) * c := by rw [h1]
    _ = ((n+c+1).choose (n+1) * c) * (n+1) := by ring
    _ = _ := by rw [← h2]; ring

private theorem shifted_ratio (c : ℕ) (hc : 0 < c) {w : ℝ} (hw : 0 < w) (hw' : w < 1)
    (n : ℕ) :
    coeff n (shiftedNB c w) =
      coeff n (nb c w) * ((n : ℝ)*((n : ℝ)-1)*(1-w)^2 / ((c : ℝ)*((c : ℝ)+1)*w^2)) := by
  by_cases hn : n < 2
  · rw [shifted_zero_one c w hn]
    interval_cases n <;> norm_num
  obtain ⟨k, rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
  rw [shiftedNB_coeff, nb_coeff _ _ hc, show k+2+c-1 = k+c+1 by omega, pow_add w, pow_add (1-w)]
  have hc0 : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  have hcp : (c : ℝ) + 1 ≠ 0 := by positivity
  have hg : ((k+c+1).choose k : ℝ) * ((c : ℝ)*((c : ℝ)+1)) =
      ((k+c+1).choose (k+2) : ℝ) * (((k:ℝ)+2)*((k:ℝ)+1)) := by
    exact_mod_cast choose_gap_two c k
  push_cast
  field_simp [hw.ne', hc0, hcp]
  linear_combination hg

private theorem nb_coeff_pos (c : ℕ) (hc : 0 < c) {w : ℝ} (hw : 0 < w) (hw' : w < 1)
    (n : ℕ) : 0 < coeff n (nb c w) := by
  rw [nb_coeff _ _ hc]
  have h : 0 < (n+c-1).choose n := Nat.choose_pos (by omega)
  positivity

def crossingInequality (c : ℕ) (w : ℝ) (n : ℕ) : Prop :=
  2 ≤ n ∧ (c : ℝ)*((c : ℝ)+1)*w^2 ≤ (n : ℝ)*((n : ℝ)-1)*(1-w)^2

private theorem crossing_exists (c : ℕ) {w : ℝ} (hw' : w < 1) :
    ∃ n, crossingInequality c w n := by
  let A := (c : ℝ)*((c : ℝ)+1)*w^2
  let D := (1-w)^2
  have hD : 0 < D := sq_pos_of_pos (sub_pos.mpr hw')
  obtain ⟨n, hn⟩ := exists_nat_gt (A/D)
  refine ⟨n+2, by omega, ?_⟩
  have hn' := ((div_lt_iff₀ hD).mp hn).le
  have hmono : (n : ℝ) ≤ ((n:ℝ)+2)*((n:ℝ)+1) := by nlinarith [sq_nonneg (n:ℝ)]
  have := mul_le_mul_of_nonneg_right hmono hD.le
  simp only [Nat.cast_add, Nat.cast_ofNat]
  change A ≤ ((n:ℝ)+2)*((n:ℝ)+2-1)*D
  calc
    A ≤ (n : ℝ)*D := hn'
    _ ≤ _ := by convert this using 1; ring

open scoped Classical

def crossing (c : ℕ) {w : ℝ} (hw' : w < 1) : ℕ :=
  Nat.find (crossing_exists c hw')

private theorem crossing_spec (c : ℕ) {w : ℝ} (hw' : w < 1) :
    crossingInequality c w (crossing c hw') := Nat.find_spec (crossing_exists c hw')

private theorem crossing_sign (c : ℕ) (hc : 0 < c) {w : ℝ} (hw : 0 < w) (hw' : w < 1) (n : ℕ) :
    (n < crossing c hw' → coeff n (shiftedNB c w) < coeff n (nb c w)) ∧
    (crossing c hw' ≤ n → coeff n (nb c w) ≤ coeff n (shiftedNB c w)) := by
  have hP := nb_coeff_pos c hc hw hw' n
  have hA : 0 < (c : ℝ)*((c : ℝ)+1)*w^2 := by positivity
  rw [shifted_ratio c hc hw hw' n]
  constructor
  · intro hn
    have hlt : (n : ℝ)*((n : ℝ)-1)*(1-w)^2 < (c : ℝ)*((c : ℝ)+1)*w^2 := by
      by_cases h2 : n < 2
      · interval_cases n <;> simpa using hA
      · by_contra! h
        have hh : crossingInequality c w n := ⟨by omega,h⟩
        exact (not_le_of_gt hn) (Nat.find_min' _ hh)
    have hb : (n : ℝ)*((n : ℝ)-1)*(1-w)^2 / ((c : ℝ)*((c : ℝ)+1)*w^2) < 1 := by
      rw [div_lt_iff₀ hA, one_mul]
      exact hlt
    simpa only [mul_one] using mul_lt_mul_of_pos_left hb hP
  · intro hn
    have hspec := crossing_spec c hw'
    have hmN : 1 ≤ crossing c hw' := (by decide : 1 ≤ 2).trans hspec.1
    have hm : (1 : ℝ) ≤ (crossing c hw' : ℝ) := by exact_mod_cast hmN
    have hmn : (crossing c hw' : ℝ) ≤ n := by exact_mod_cast hn
    have hmono : (crossing c hw' : ℝ)*((crossing c hw' : ℝ)-1) ≤ (n : ℝ)*((n : ℝ)-1) :=
      mul_le_mul hmn (sub_le_sub_right hmn 1) (sub_nonneg.mpr hm) (by positivity)
    have hb : 1 ≤ (n : ℝ)*((n : ℝ)-1)*(1-w)^2 / ((c : ℝ)*((c : ℝ)+1)*w^2) := by
      rw [le_div_iff₀ hA, one_mul]
      exact hspec.2.trans (mul_le_mul_of_nonneg_right hmono (sq_nonneg _))
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hb hP.le

def tailMass (p : Series) (m : ℕ) : ℝ := ∑' n, coeff (n+m) p

private theorem crossing_tail (c : ℕ) (hc : 0 < c) {w : ℝ} (hw : 0 < w) (hw' : w < 1) :
    tv (shiftedNB c w) (nb c w) =
      tailMass (shiftedNB c w) (crossing c hw') - tailMass (nb c w) (crossing c hw') ∧
    0 < tv (shiftedNB c w) (nb c w) := by
  let p := nb c w
  let t := shiftedNB c w
  let m := crossing c hw'
  let e : ℕ → ℝ := fun n => coeff n t - coeff n p
  have hp := nb_probability c hw.le hw'
  have ht := shiftedNB_probability c hw.le hw'
  have hes : Summable e := (summable_coeff ht.1).sub (summable_coeff hp.1)
  have hea : Summable (fun n => |e n|) := by
    simpa only [absolutelySummable, map_sub, e] using abs_sub ht.1 hp.1
  have h0 : (∑' n, e n) = 0 := by
    dsimp only [e]
    rw [(summable_coeff ht.1).tsum_sub (summable_coeff hp.1)]
    change mass t - mass p = 0
    rw [ht.2.1, hp.2.1, sub_self]
  have hsignBelow (n : ℕ) (hn : n ∈ range m) : |e n| = -e n := by
    exact abs_of_neg (sub_neg.mpr ((crossing_sign c hc hw hw' n).1 (Finset.mem_range.mp hn)))
  have hsignAbove (n : ℕ) : |e (n+m)| = e (n+m) := by
    exact abs_of_nonneg (sub_nonneg.mpr ((crossing_sign c hc hw hw' _).2 (by omega)))
  have htail : (∑' n, e (n+m)) = tailMass t m - tailMass p m := by
    exact ((summable_nat_add_iff m).mpr (summable_coeff ht.1)).tsum_sub
      ((summable_nat_add_iff m).mpr (summable_coeff hp.1))
  have hsplit := hes.sum_add_tsum_nat_add m
  have hasplit := hea.sum_add_tsum_nat_add m
  rw [h0] at hsplit
  have hsum : (∑ n ∈ range m, |e n|) = -(∑ n ∈ range m, e n) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl hsignBelow
  rw [hsum, tsum_congr hsignAbove] at hasplit
  have hm : 0 < m := by
    have hspec : crossingInequality c w m := crossing_spec c hw'
    exact lt_of_lt_of_le (by decide : 0 < 2) hspec.1
  have hpos : 0 < |e 0| := abs_pos.mpr (ne_of_lt (sub_neg.mpr ((crossing_sign c hc hw hw' 0).1 hm)))
  have hpos' := hpos.trans_le (hea.le_tsum 0 (fun n _ => abs_nonneg _))
  change (∑' n, |e n|) / 2 = _ ∧ 0 < (∑' n, |e n|) / 2
  exact ⟨by linarith, by positivity⟩

def leadingCoefficient (c : ℕ) {w : ℝ} (hw' : w < 1) : ℝ :=
  (tailMass (shiftedNB c w) (crossing c hw') - tailMass (nb c w) (crossing c hw')) /
    (2*(1-w)^2)

theorem leading_error {c : ℕ} (hc : 0 < c) {y : Fin c → ℝ}
    (hy : ∀ j, 0 < y j) (hy' : ∀ j, y j < 1) (hw : 0 < mean y) (hw' : mean y < 1) :
    0 < leadingCoefficient c hw' ∧
    |tv (countLaw y) (nb c (mean y)) - spread y 2 * leadingCoefficient c hw'| ≤
      sharperBound hc y := by
  have h := crossing_tail c hc hw hw'
  unfold leadingCoefficient
  rw [← h.1]
  refine ⟨div_pos h.2 (by positivity), ?_⟩
  have hb := ordinary_leading_error hc (fun j => (hy j).le) hy'
  convert hb using 2
  ring


def maxDeviation {c : ℕ} (hc : 0 < c) (y : Fin c → ℝ) : ℝ :=
  maximum hc (fun j => |y j - mean y|)

private theorem normalized_remainder {c : ℕ} (hc : 0 < c) {y : Fin c → ℝ}
    (hw' : mean y < 1) (hS : 0 < spread y 2)
    (hh : maxDeviation hc y ≤ (1 - mean y)/2) :
    sharperBound hc y / spread y 2 ≤
      maxDeviation hc y / (3 * ((1 - mean y)/2)^3) +
        (c : ℝ) * maxDeviation hc y ^ 2 / (4 * ((1 - mean y)/2)^4) := by
  let h := maxDeviation hc y
  let δ := (1 - mean y)/2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hl (j : Fin c) : |y j - mean y| ≤ h := le_maximum hc (fun k => |y k - mean y|) j
  have hM : δ ≤ 1 - maximum hc y := by
    obtain ⟨j, hj⟩ := max_attained hc y
    have hj' := (le_abs_self (y j - mean y)).trans ((hl j).trans hh)
    rw [hj] at hj'
    dsimp only [δ]
    linarith
  have hS3 : spread y 3 ≤ h * spread y 2 := by
    rw [spread, spread, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right (hl j) (by positivity)
  have hS2 : spread y 2 ≤ (c : ℝ) * h^2 := by
    unfold spread
    simpa [nsmul_eq_mul] using
      (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin c)))
        (fun j _ => pow_le_pow_left₀ (abs_nonneg _) (hl j) 2))
  have hS3pos : 0 ≤ spread y 3 := Finset.sum_nonneg fun j _ => by positivity
  have hcub : 0 < 3 * δ^3 := by positivity
  have hquart : 0 < 4 * δ^4 := by positivity
  have hden3 : 3 * δ^3 ≤ 3 * (1 - maximum hc y)^3 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le hM 3) (by norm_num)
  have hden4 : 4 * δ^4 ≤ 4 * (1 - maximum hc y)^4 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le hM 4) (by norm_num)
  have hfirst := div_le_div_of_nonneg_left hS3pos hcub hden3
  have hsecond := div_le_div_of_nonneg_left (sq_nonneg (spread y 2)) hquart hden4
  have H := div_le_div_of_nonneg_right (add_le_add hfirst hsecond) hS.le
  change sharperBound hc y / spread y 2 ≤
      (spread y 3 / (3 * δ^3) + spread y 2 ^ 2 / (4 * δ^4)) / spread y 2 at H
  refine H.trans ?_
  rw [add_div]
  have e1 : (h * spread y 2 / (3 * δ^3)) / spread y 2 = h / (3 * δ^3) := by
    field_simp
  have e2 : (spread y 2 ^ 2 / (4 * δ^4)) / spread y 2 = spread y 2 / (4 * δ^4) := by
    field_simp
  rw [e2]
  refine add_le_add ?_ (div_le_div_of_nonneg_right hS2 hquart.le)
  rw [← e1]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hS3 hcub.le) hS.le

open Filter
open scoped Topology

theorem leading_limit {ι : Type*} (l : Filter ι) {c : ℕ} (hc : 2 ≤ c)
    {w : ℝ} (hw : 0 < w) (hw' : w < 1) (y : ι → Fin c → ℝ)
    (hvalid : ∀ᶠ i in l, mean (y i) = w ∧ (∀ j, 0 < y i j ∧ y i j < 1) ∧ 0 < spread (y i) 2)
    (hh : Tendsto (fun i => maxDeviation (by omega : 0 < c) (y i)) l (𝓝 0)) :
    Tendsto (fun i => tv (countLaw (y i)) (nb c w) / spread (y i) 2) l
      (𝓝 (leadingCoefficient c hw')) := by
  let δ := (1-w)/2
  let f := fun i => maxDeviation (by omega : 0 < c) (y i)
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hg : Tendsto (fun i => f i / (3 * δ^3) + (c : ℝ) * f i ^ 2 / (4*δ^4)) l (𝓝 0) := by
    have h1 := hh.div_const (3*δ^3)
    have hconst : Tendsto (fun _ : ι => (c : ℝ)) l (𝓝 (c : ℝ)) := tendsto_const_nhds
    have h2 := (hconst.mul (hh.pow 2)).div_const (4*δ^4)
    simpa using h1.add h2
  have hevent : ∀ᶠ i in l, f i ≤ δ := (hh.eventually_lt_const hδ).mono fun _ h => h.le
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun i => dist_nonneg) _ hg
  filter_upwards [hvalid, hevent] with i hi hiδ
  rcases hi with ⟨hm, hy, hS⟩
  have hw0 : 0 < mean (y i) := hm.symm ▸ hw
  have hw1 : mean (y i) < 1 := hm.symm ▸ hw'
  have hdev : maxDeviation (by omega : 0 < c) (y i) ≤ (1 - mean (y i))/2 := by
    rw [hm]
    exact hiδ
  have hb := (leading_error (by omega : 0 < c) (fun j => (hy j).1) (fun j => (hy j).2) hw0 hw1).2
  have heq : leadingCoefficient c hw1 = leadingCoefficient c hw' := by
    cases hm
    rfl
  rw [heq, hm] at hb
  have hmB := normalized_remainder (by omega : 0 < c) hw1 hS hdev
  have hB : sharperBound (by omega : 0 < c) (y i) / spread (y i) 2 ≤
     f i / (3 * δ^3) + (c:ℝ)*f i^2/(4*δ^4) := by
    simpa only [hm, f, δ] using hmB
  rw [Real.dist_eq]
  refine (le_of_eq ?_).trans ((div_le_div_of_nonneg_right hb hS.le).trans hB)
  have hd : |tv (countLaw (y i)) (nb c w) - spread (y i) 2 * leadingCoefficient c hw'| /
      spread (y i) 2 =
      |(tv (countLaw (y i)) (nb c w) - spread (y i) 2 * leadingCoefficient c hw') /
        spread (y i) 2| := by rw [abs_div, abs_of_pos hS]
  rw [hd]
  congr 1
  field_simp


/-- The pointwise version of DeSalvo's question and the registered leading error. -/
def claim : Prop :=
  ∀ (c : ℕ) (hc : 0 < c) (y : Fin c → ℝ) (_ : ∀ j, 0 < y j) (_ : ∀ j, y j < 1),
    ∃ hw' : mean y < 1,
      tv (countLaw y) (nb c (mean y) + correction y) ≤
        min ((9 / (2 * (1 - mean y)^2)) * spread y 2) (sharperBound hc y) ∧
      0 < leadingCoefficient c hw' ∧
      |tv (countLaw y) (nb c (mean y)) - spread y 2 * leadingCoefficient c hw'| ≤
        sharperBound hc y

theorem result : claim := by
  intro c hc y hy hy'
  have hw : 0 < mean y := by
    unfold mean
    refine div_pos (Finset.sum_pos (fun j _ => hy j) ?_) (Nat.cast_pos.mpr hc)
    exact ⟨⟨0, hc⟩, Finset.mem_univ _⟩
  obtain ⟨j, hj⟩ := max_attained hc y
  have hw' := (mean_le hc (le_maximum hc y)).trans_lt (hj ▸ hy' j)
  exact ⟨hw', corrected_bounds hc (fun j => (hy j).le) hy', leading_error hc hy hy' hw hw'⟩

end

end D5.S3.Analytic.PowerSeries.GeometricSum.Correction
