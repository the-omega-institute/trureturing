/- GID: D5/S3/Geometry/Metric/DiskCentroid
   generality: G
   mirror-B: D5/B/S3/Geometry/Metric/DiskCentroid
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp selected-chord bounds relative to the arithmetic centroid of disk tuples. -/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-! Selected chords and the arithmetic centroid, with multiplicities retained. -/

public section

open scoped BigOperators ComplexConjugate

namespace D5.Geometry.DiskCentroid

/-- The complex quadratic expression associated with a selected pair. -/
noncomputable def spectralPair (x y : ℂ) : ℂ :=
  x * conj y - (((‖x‖ ^ 2 + ‖y‖ ^ 2) / 2 : ℝ) : ℂ)

/-- The dimension-dependent optimal coefficient. -/
noncomputable def coefficient (n : ℕ) : ℝ :=
  if n ≤ 6 then (n : ℝ) ^ 2 / (4 * (n - 1))
  else 4 * (n - 2 : ℝ) ^ 2 / n ^ 2

private theorem projection_bound {ι : Type*} [Fintype ι]
    (y : ι → ℝ) (i j : ι) (hij : i ≠ j) {r : ℝ}
    (hy : ∀ k, |y k| ≤ r) (heq : y i = y j) :
    |Fintype.balance y i| ≤
      ((Fintype.card ι : ℝ) - 2) / Fintype.card ι * (r + |y i|) := by
  classical
  let s := (Finset.univ.erase i).erase j
  have hi : i ∈ (Finset.univ : Finset ι) := Finset.mem_univ _
  have hj : j ∈ (Finset.univ.erase i : Finset ι) := by simp [hij.symm]
  have hn : 2 ≤ Fintype.card ι := Fintype.one_lt_card_iff.mpr ⟨i, j, hij⟩
  have hn0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast (by omega : 0 < Fintype.card ι)
  have hcard : (s.card : ℝ) = (Fintype.card ι : ℝ) - 2 := by
    have hnat : s.card + 2 = Fintype.card ι := by
      dsimp [s]
      rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem hi, Finset.card_univ]
      omega
    have hc : (s.card : ℝ) + 2 = Fintype.card ι := by exact_mod_cast hnat
    linarith
  have hsum : ∑ k, y k = 2 * y i + ∑ k ∈ s, y k := by
    have h₁ := Finset.sum_erase_add (s := Finset.univ) y hi
    have h₂ := Finset.sum_erase_add (s := Finset.univ.erase i) y hj
    dsimp [s]
    linarith
  have hs : |∑ k ∈ s, y k| ≤ ((Fintype.card ι : ℝ) - 2) * r := by
    calc
      |∑ k ∈ s, y k| ≤ ∑ k ∈ s, |y k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ s, r := Finset.sum_le_sum (fun k _ => hy k)
      _ = _ := by simp [hcard]
  have hn2 : (0 : ℝ) ≤ (Fintype.card ι : ℝ) - 2 := by
    have hc : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
    linarith
  rw [Fintype.balance_apply, Fintype.expect_eq_sum_div_card, hsum]
  have hid : y i - (2 * y i + ∑ k ∈ s, y k) / Fintype.card ι =
      (((Fintype.card ι : ℝ) - 2) * y i - ∑ k ∈ s, y k) / Fintype.card ι := by
    field_simp
    ring
  rw [hid, abs_div, abs_of_pos hn0]
  apply (div_le_iff₀ hn0).mpr
  calc
    |((Fintype.card ι : ℝ) - 2) * y i - ∑ k ∈ s, y k| ≤
        |((Fintype.card ι : ℝ) - 2) * y i| + |∑ k ∈ s, y k| := abs_sub _ _
    _ ≤ ((Fintype.card ι : ℝ) - 2) * |y i| +
        ((Fintype.card ι : ℝ) - 2) * r := by
      rw [abs_mul, abs_of_nonneg hn2]
      linarith
    _ = _ := by field_simp; ring

private theorem pair_coordinates (x y : ℂ) (h : x.im = y.im) :
    ‖spectralPair x y‖ ^ 2 =
      ‖x - y‖ ^ 2 * (((x.re - y.re) / 2) ^ 2 + x.im ^ 2) := by
  simp only [spectralPair, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im]
  rw [h]
  ring

private theorem quadratic_small {k r t : ℝ} (hk : k ^ 2 < 1) :
    r ^ 2 - t ^ 2 + k ^ 2 * (r + t) ^ 2 ≤ r ^ 2 / (1 - k ^ 2) := by
  apply (le_div_iff₀ (by linarith : 0 < 1 - k ^ 2)).mpr
  nlinarith [sq_nonneg ((1 - k ^ 2) * t - k ^ 2 * r)]

private theorem quadratic_large {k r t : ℝ} (hk : 1 / 2 ≤ k ^ 2)
    (hr : 0 ≤ r) (ht : 0 ≤ t) (htr : t ≤ r) :
    r ^ 2 - t ^ 2 + k ^ 2 * (r + t) ^ 2 ≤ 4 * k ^ 2 * r ^ 2 := by
  have h₁ : 0 ≤ (2 * k ^ 2 - 1) * (r ^ 2 - t ^ 2) :=
    mul_nonneg (by linarith) (by nlinarith)
  have h₂ := mul_nonneg (sq_nonneg k) (sq_nonneg (r - t))
  nlinarith

private theorem quadratic_large_strict {k r t : ℝ} (hk : 1 / 2 < k ^ 2)
    (hr : 0 < r) (ht : 0 ≤ t) (htr : t < r) :
    r ^ 2 - t ^ 2 + k ^ 2 * (r + t) ^ 2 < 4 * k ^ 2 * r ^ 2 := by
  have h₁ : 0 < (2 * k ^ 2 - 1) * (r ^ 2 - t ^ 2) :=
    mul_pos (by linarith) (by nlinarith)
  have h₂ := mul_nonneg (sq_nonneg k) (sq_nonneg (r - t))
  nlinarith

private theorem coefficient_bound (n : ℕ) (hn : 2 ≤ n) {r t : ℝ}
    (hr : 0 ≤ r) (ht : 0 ≤ t) (htr : t ≤ r) :
    r ^ 2 - t ^ 2 + (((n : ℝ) - 2) / n) ^ 2 * (r + t) ^ 2 ≤
      coefficient n * r ^ 2 := by
  have hm : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hm0 : (0 : ℝ) < n := by linarith
  have hk : (((n : ℝ) - 2) / n) ^ 2 < 1 := by
    rw [div_pow, div_lt_one (sq_pos_of_pos hm0)]
    nlinarith
  unfold coefficient
  split_ifs with h
  · have hc : 1 / (1 - (((n : ℝ) - 2) / n) ^ 2) =
        (n : ℝ) ^ 2 / (4 * ((n : ℝ) - 1)) := by
      apply (div_eq_div_iff (by linarith : 1 - (((n : ℝ) - 2) / n) ^ 2 ≠ 0)
        (ne_of_gt (by linarith : 0 < 4 * ((n : ℝ) - 1)))).mpr
      field_simp
      ring
    calc
      _ ≤ r ^ 2 / (1 - (((n : ℝ) - 2) / n) ^ 2) := quadratic_small hk
      _ = (n : ℝ) ^ 2 / (4 * ((n : ℝ) - 1)) * r ^ 2 := by
        calc
          _ = (1 / (1 - (((n : ℝ) - 2) / n) ^ 2)) * r ^ 2 := by ring
          _ = _ := by rw [hc]
  · have hm7 : (7 : ℝ) ≤ n := by exact_mod_cast (by omega : 7 ≤ n)
    have hhalf : (1 / 2 : ℝ) ≤ (((n : ℝ) - 2) / n) ^ 2 := by
      rw [div_pow, le_div_iff₀ (sq_pos_of_pos hm0)]
      nlinarith [sq_nonneg ((n : ℝ) - 7)]
    simpa only [div_pow, div_mul_eq_mul_div, mul_div_assoc] using
      (quadratic_large hhalf hr ht htr)

private theorem coefficient_strict (n : ℕ) (hn : 7 ≤ n) {r t : ℝ}
    (hr : 0 < r) (ht : 0 ≤ t) (htr : t < r) :
    r ^ 2 - t ^ 2 + (((n : ℝ) - 2) / n) ^ 2 * (r + t) ^ 2 <
      coefficient n * r ^ 2 := by
  have hm : (7 : ℝ) ≤ n := by exact_mod_cast hn
  have hm0 : (0 : ℝ) < n := by linarith
  have hhalf : (1 / 2 : ℝ) < (((n : ℝ) - 2) / n) ^ 2 := by
    rw [div_pow, lt_div_iff₀ (sq_pos_of_pos hm0)]
    nlinarith [sq_nonneg ((n : ℝ) - 7)]
  simpa only [coefficient, ite_eq_right (by omega : ¬ n ≤ 6), div_pow,
    div_mul_eq_mul_div, mul_div_assoc] using
    (quadratic_large_strict hhalf hr ht htr)

private theorem spectral_rotate (u x y : ℂ) (hu : ‖u‖ = 1) :
    spectralPair (u * x) (u * y) = spectralPair x y := by
  have huc : u * conj u = 1 := by simpa [hu] using Complex.mul_conj' u
  simp only [spectralPair, norm_mul, hu, one_mul, map_mul]
  congr 1
  calc
    u * x * (conj u * conj y) = (u * conj u) * (x * conj y) := by ring
    _ = x * conj y := by rw [huc, one_mul]

private theorem balance_rotate {ι : Type*} [Fintype ι] [Nonempty ι]
    (z : ι → ℂ) (c u : ℂ) (i : ι) :
    Fintype.balance (fun k => u * (z k - c)) i = u * Fintype.balance z i := by
  simp only [Fintype.balance_apply, Fintype.expect_eq_sum_div_card,
    mul_sub, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  simp only [← Finset.mul_sum]
  have hn : (Fintype.card ι : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  field_simp
  ring

private theorem horizontal_estimate {ι : Type*} [Fintype ι]
    (w : ι → ℂ) (i j : ι) (hij : i ≠ j) {r : ℝ}
    (hr : 0 ≤ r) (hw : ∀ k, ‖w k‖ ≤ r) (heq : (w i).im = (w j).im) :
    let a := ((w i).re - (w j).re) / 2
    let t := |(w i).im|
    let b := (Fintype.balance w i).im
    a ^ 2 + t ^ 2 ≤ r ^ 2 ∧
    |b| ≤ ((Fintype.card ι : ℝ) - 2) / Fintype.card ι * (r + t) := by
  dsimp
  constructor
  · have hi := hw i
    have hj := hw j
    have hsi : ‖w i‖ ^ 2 ≤ r ^ 2 := sq_le_sq₀ (norm_nonneg _) hr |>.mpr hi
    have hsj : ‖w j‖ ^ 2 ≤ r ^ 2 := sq_le_sq₀ (norm_nonneg _) hr |>.mpr hj
    simp only [Complex.sq_norm, Complex.normSq_apply, ← sq] at hsi hsj
    rw [← heq] at hsj
    nlinarith [sq_nonneg ((w i).re + (w j).re), sq_abs (w i).im]
  · rw [Complex.im_balance]
    exact projection_bound (fun k => (w k).im) i j hij
      (fun k => (Complex.abs_im_le_norm (w k)).trans (hw k)) heq

/-- Every selected pair of a finite disk tuple obeys the sharp bound after arithmetic centering.
The indices and values may coincide, and the radius may vanish.
For dimension at least seven, positive radius and distinct selected values give strictness. -/
theorem disk_centroid_bound {ι : Type*} [Fintype ι]
    (hn : 2 ≤ Fintype.card ι) (z : ι → ℂ) (c : ℂ) (r : ℝ)
    (hr : 0 ≤ r) (hz : ∀ k, ‖z k - c‖ ≤ r) (i j : ι) :
    ‖spectralPair (Fintype.balance z i) (Fintype.balance z j)‖ ^ 2 ≤
      coefficient (Fintype.card ι) * r ^ 2 * ‖z i - z j‖ ^ 2 ∧
    (7 ≤ Fintype.card ι → 0 < r → z i ≠ z j →
      ‖spectralPair (Fintype.balance z i) (Fintype.balance z j)‖ ^ 2 <
        coefficient (Fintype.card ι) * r ^ 2 * ‖z i - z j‖ ^ 2) := by
  classical
  let : Nonempty ι := ⟨i⟩
  obtain ⟨u, hu, hud⟩ := Complex.exists_norm_eq_mul_self (z i - z j)
  let w : ι → ℂ := fun k => u * (z k - c)
  have hw : ∀ k, ‖w k‖ ≤ r := by
    intro k
    simpa [w, norm_mul, hu] using hz k
  have heq : (w i).im = (w j).im := by
    have hd := congrArg Complex.im hud
    simp only [Complex.ofReal_im] at hd
    dsimp [w]
    simp only [mul_sub, Complex.sub_im] at hd ⊢
    linarith
  have hbal : ∀ k, Fintype.balance w k = u * Fintype.balance z k :=
    fun k => balance_rotate z c u k
  have hdif : Fintype.balance w i - Fintype.balance w j = u * (z i - z j) := by
    simp only [Fintype.balance_apply, sub_sub_sub_cancel_right, w]
    ring
  have hbn : ‖Fintype.balance w i - Fintype.balance w j‖ = ‖z i - z j‖ := by
    rw [hdif, norm_mul, hu, one_mul]
  have hbim : (Fintype.balance w i).im = (Fintype.balance w j).im := by
    simp only [Fintype.balance_apply, Complex.sub_im]
    rw [heq]
  have hcoord := pair_coordinates (Fintype.balance w i) (Fintype.balance w j) hbim
  have hare : (Fintype.balance w i).re - (Fintype.balance w j).re =
      (w i).re - (w j).re := by simp [Fintype.balance_apply]
  rw [hbn, hare] at hcoord
  have hspec : spectralPair (Fintype.balance w i) (Fintype.balance w j) =
      spectralPair (Fintype.balance z i) (Fintype.balance z j) := by
    rw [hbal, hbal, spectral_rotate u _ _ hu]
  rw [hspec] at hcoord
  by_cases hij : i = j
  · subst j
    constructor
    · simpa only [sub_self, norm_zero, zero_pow (by omega : 2 ≠ 0),
        mul_zero, zero_mul] using le_of_eq hcoord
    · intro _ _ hne
      exact (hne rfl).elim
  have hh := horizontal_estimate w i j hij hr hw heq
  have ht : |(w i).im| ≤ r := (Complex.abs_im_le_norm _).trans (hw i)
  have hk : 0 ≤ ((Fintype.card ι : ℝ) - 2) / Fintype.card ι := by
    have hc : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
    positivity
  have hb : (Fintype.balance w i).im ^ 2 ≤
      (((Fintype.card ι : ℝ) - 2) / Fintype.card ι) ^ 2 * (r + |(w i).im|) ^ 2 := by
    have h := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hk (by positivity))).mpr hh.2
    simpa only [sq_abs, mul_pow] using h
  have hc := coefficient_bound (Fintype.card ι) hn hr (abs_nonneg (w i).im) ht
  have hf : (((w i).re - (w j).re) / 2) ^ 2 + (Fintype.balance w i).im ^ 2 ≤
      coefficient (Fintype.card ι) * r ^ 2 := by nlinarith [hh.1]
  constructor
  · rw [hcoord]
    nlinarith [mul_nonneg (sq_nonneg ‖z i - z j‖) (sub_nonneg.mpr hf)]
  · intro hn7 hrpos hne
    have hp : 0 < ‖z i - z j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hwd : w i - w j = u * (z i - z j) := by dsimp [w]; ring
    have hreal : (w i).re - (w j).re = ‖z i - z j‖ := by
      rw [← Complex.sub_re, hwd, ← hud, Complex.ofReal_re]
    have ha : 0 < (((w i).re - (w j).re) / 2) ^ 2 := by rw [hreal]; positivity
    have htr : |(w i).im| < r := by nlinarith [hh.1]
    have hcs := coefficient_strict (Fintype.card ι) hn7 hrpos (abs_nonneg _) htr
    have hfs : (((w i).re - (w j).re) / 2) ^ 2 + (Fintype.balance w i).im ^ 2 <
        coefficient (Fintype.card ι) * r ^ 2 := by nlinarith [hh.1]
    rw [hcoord]
    nlinarith [mul_pos (sq_pos_of_pos hp) (sub_pos.mpr hfs)]

private noncomputable def extremalTuple (m : ℕ) (t : ℝ) : Fin (m + 2) → ℂ :=
  Fin.cons (Real.sqrt (1 - t ^ 2) + Complex.I * (t : ℂ))
    (Fin.cons (-Real.sqrt (1 - t ^ 2) + Complex.I * (t : ℂ)) (fun _ => -Complex.I))

private theorem extremal_profile (m : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) :
    (∀ i, ‖extremalTuple m t i‖ ≤ 1) ∧
    extremalTuple m t 0 ≠ extremalTuple m t 1 ∧
    ‖spectralPair (Fintype.balance (extremalTuple m t) 0)
      (Fintype.balance (extremalTuple m t) 1)‖ ^ 2 =
      ‖extremalTuple m t 0 - extremalTuple m t 1‖ ^ 2 *
        (1 - t ^ 2 + ((m : ℝ) / (m + 2)) ^ 2 * (1 + t) ^ 2) := by
  have ht2 : 0 < 1 - t ^ 2 := by nlinarith
  have ha := Real.sq_sqrt ht2.le
  have hap := Real.sqrt_pos.mpr ht2
  have hi : (1 : Fin (m + 2)) = (0 : Fin (m + 1)).succ := rfl
  have he0 : extremalTuple m t 0 = Real.sqrt (1 - t ^ 2) + Complex.I * (t : ℂ) := rfl
  have he1 : extremalTuple m t 1 = -Real.sqrt (1 - t ^ 2) + Complex.I * (t : ℂ) := by
    rw [hi]; rfl
  have hre0 : (extremalTuple m t 0).re = Real.sqrt (1 - t ^ 2) := by simp [he0]
  have hre1 : (extremalTuple m t 1).re = -Real.sqrt (1 - t ^ 2) := by simp [he1]
  have him0 : (extremalTuple m t 0).im = t := by simp [he0]
  have him1 : (extremalTuple m t 1).im = t := by simp [he1]
  have hnorm (x : ℝ) (hx : x ^ 2 = 1 - t ^ 2) : ‖(x : ℂ) + Complex.I * t‖ ≤ 1 := by
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    nlinarith
  have hs : (∑ i, extremalTuple m t i).im = 2 * t - m := by
    simp only [extremalTuple, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    simp [Complex.add_im, Complex.mul_im]
    ring
  have hbim : (Fintype.balance (extremalTuple m t) 0).im =
      (Fintype.balance (extremalTuple m t) 1).im := by
    simp only [Fintype.balance_apply, Complex.sub_im, him0, him1]
  have hcoord := pair_coordinates _ _ hbim
  have hdiff : Fintype.balance (extremalTuple m t) 0 -
      Fintype.balance (extremalTuple m t) 1 = extremalTuple m t 0 - extremalTuple m t 1 := by
    simp [Fintype.balance_apply]
  have hreal : (Fintype.balance (extremalTuple m t) 0).re -
      (Fintype.balance (extremalTuple m t) 1).re = 2 * Real.sqrt (1 - t ^ 2) := by
    simp only [Fintype.balance_apply, Complex.sub_re, hre0, hre1]
    ring
  have hb : (Fintype.balance (extremalTuple m t) 0).im = (m : ℝ) / (m + 2) * (1 + t) := by
    rw [Fintype.balance_apply, Complex.sub_im, him0,
      Fintype.expect_eq_sum_div_card, Fintype.card_fin, Complex.div_natCast_im, hs]
    push_cast
    field_simp
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
    · exact hnorm _ ha
    · have hh := hnorm (-Real.sqrt (1 - t ^ 2)) (by simpa only [neg_sq] using ha)
      simpa [extremalTuple] using hh
    · simp [extremalTuple]
  · intro he
    have hh := congrArg Complex.re he
    rw [hre0, hre1] at hh
    linarith
  · rw [hdiff, hreal, hb] at hcoord
    convert hcoord using 1; nlinarith [ha]

/-- The coefficient is attained in dimensions two through six. In every larger
 dimension every smaller coefficient fails for a unit disk tuple and a distinct pair. -/
theorem disk_centroid_sharpness (n : ℕ) (hn : 2 ≤ n) :
    (n ≤ 6 → ∃ w : Fin n → ℂ, (∀ i, ‖w i‖ ≤ 1) ∧
      ∃ i j, w i ≠ w j ∧
        ‖spectralPair (Fintype.balance w i) (Fintype.balance w j)‖ ^ 2 =
          coefficient n * ‖w i - w j‖ ^ 2) ∧
    (7 ≤ n → ∀ B : ℝ, B < coefficient n → ∃ w : Fin n → ℂ,
      (∀ i, ‖w i‖ ≤ 1) ∧ ∃ i j, w i ≠ w j ∧
        B * ‖w i - w j‖ ^ 2 <
          ‖spectralPair (Fintype.balance w i) (Fintype.balance w j)‖ ^ 2) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
  have hn' : n = m + 2 := by omega
  clear hm
  subst n
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hm1 : (0 : ℝ) < m + 1 := by positivity
  have hm2 : (0 : ℝ) < m + 2 := by positivity
  constructor
  · intro hsmall
    have hm4 : m ≤ 4 := by omega
    have hm4r : (m : ℝ) ≤ 4 := by exact_mod_cast hm4
    let t : ℝ := (m : ℝ) ^ 2 / (4 * (m + 1))
    have ht : 0 ≤ t := by dsimp [t]; positivity
    have ht1 : t < 1 := by
      dsimp [t]
      apply (div_lt_one (by positivity : 0 < 4 * ((m : ℝ) + 1))).mpr
      nlinarith [mul_nonneg hm0 (sub_nonneg.mpr hm4r)]
    have heval : 1 - t ^ 2 + ((m : ℝ) / (m + 2)) ^ 2 * (1 + t) ^ 2 =
        coefficient (m + 2) := by
      rw [coefficient, ite_eq_left hsmall]
      dsimp [t]
      push_cast
      field_simp
      ring_nf
      field_simp
      ring
    have hp := extremal_profile m ht ht1
    refine ⟨extremalTuple m t, hp.1, 0, 1, hp.2.1, ?_⟩
    rw [hp.2.2, heval, mul_comm]
  · intro hlarge B hB
    let k : ℝ := (m : ℝ) / (m + 2)
    have hk0 : 0 ≤ k := by dsimp [k]; positivity
    have hk1 : k ≤ 1 := by
      dsimp [k]
      apply (div_le_one hm2).mpr
      linarith
    have hks : k ^ 2 ≤ 1 := by nlinarith
    have hc : coefficient (m + 2) = 4 * k ^ 2 := by
      rw [coefficient, ite_eq_right (by omega : ¬ m + 2 ≤ 6)]
      dsimp [k]
      simp only [Nat.cast_add, Nat.cast_ofNat, add_sub_cancel_right, div_pow]
      ring
    rw [hc] at hB
    let d : ℝ := min (1 / 2) ((4 * k ^ 2 - B) / 8)
    have hd : 0 < d := lt_min (by norm_num) (div_pos (by linarith) (by norm_num))
    have hdhalf : d ≤ 1 / 2 := min_le_left _ _
    have hdb : d ≤ (4 * k ^ 2 - B) / 8 := min_le_right _ _
    have ht : 0 ≤ 1 - d := by linarith
    have ht1 : 1 - d < 1 := by linarith
    have hkd : k ^ 2 * d ≤ d := by nlinarith [mul_nonneg (by linarith : 0 ≤ 1-k^2) hd.le]
    have hkd2 : (1 - k ^ 2) * d ^ 2 ≤ d ^ 2 := by
      nlinarith [mul_nonneg (sq_nonneg k) (sq_nonneg d)]
    have hq : B < 1 - (1 - d) ^ 2 + k ^ 2 * (1 + (1 - d)) ^ 2 := by
      nlinarith [sq_nonneg d]
    have hp := extremal_profile m ht ht1
    refine ⟨extremalTuple m (1-d), hp.1, 0, 1, hp.2.1, ?_⟩
    rw [hp.2.2]
    have hpos : 0 < ‖extremalTuple m (1-d) 0 - extremalTuple m (1-d) 1‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hp.2.1))
    dsimp [k] at hq
    nlinarith [mul_pos hpos (sub_pos.mpr hq)]

/-- info: 'D5.Geometry.DiskCentroid.disk_centroid_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms disk_centroid_bound
/-- info: 'D5.Geometry.DiskCentroid.disk_centroid_sharpness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms disk_centroid_sharpness

end D5.Geometry.DiskCentroid
