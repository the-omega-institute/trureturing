/- GID: D5/S3/Analytic/MomentMinors/MultibandExactSine
   generality: I
   mirror-B: D5/B/S3/Analytic/MomentMinors/MultibandExactSine
   mirror-E: none(waiver:multiband-exact-sine)
   anchors: []
   utility: none
   digest: Exact sine lag weights sharpen the finite-probe symbol bound for every higher band. -/
import D5.S3.Analytic.MomentMinors.MultibandSymbolLowerBound
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-! # Exact sine weights for the multiband symbol -/

namespace D5.S3.Analytic.MomentMinors.MultibandExactSine

open Finset Matrix MeasureTheory
open scoped BigOperators ComplexConjugate ComplexOrder RealInnerProductSpace
open MultibandProbePositivity
open MultibandSymbolLowerBound
open ThreeBandProbePositivity (normalization)

noncomputable section

private theorem sine_product_sum (n j : ℕ) (hj : j < n) :
    let θ := Real.pi / ((n : ℝ) + 1)
    2 * (∑ i ∈ range (n - j),
      Real.sin (((i : ℝ) + 1) * θ) * Real.sin (((i : ℝ) + 1 + j) * θ)) =
      ((n - j : ℕ) : ℝ) * Real.cos ((j : ℝ) * θ) +
        Real.sin (((j : ℝ) + 1) * θ) / Real.sin θ := by
  dsimp only
  set θ := Real.pi / ((n : ℝ) + 1) with hθ
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hdiv : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hπ : ((n : ℝ) + 1) * θ = Real.pi := by
    rw [hθ]
    field_simp
  have hθpos : 0 < θ := by rw [hθ]; positivity
  have hθlt : θ < Real.pi := by
    rw [hθ]
    exact div_lt_self Real.pi_pos (by linarith)
  have hspositive : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθpos hθlt
  have hcast : ((n - j : ℕ) : ℝ) = (n : ℝ) - j := Nat.cast_sub hj.le
  have hhalf : 2 * θ / 2 = θ := by ring
  have hleft : ((n - j : ℕ) : ℝ) * (2 * θ) / 2 =
      Real.pi - ((j : ℝ) + 1) * θ := by rw [hcast, ← hπ]; ring
  have hcenter : (((n - j : ℕ) : ℝ) - 1) * (2 * θ) / 2 +
      ((j : ℝ) + 2) * θ = Real.pi := by rw [hcast, ← hπ]; ring
  have hcos :
      (∑ i ∈ range (n - j), Real.cos ((2 * θ) * i + ((j : ℝ) + 2) * θ)) =
        -Real.sin (((j : ℝ) + 1) * θ) / Real.sin θ := by
    have h := Real.sin_mul_sum_cos (n - j) (2 * θ) (((j : ℝ) + 2) * θ)
    rw [hhalf, hleft, hcenter, Real.sin_pi_sub, Real.cos_pi, mul_neg_one] at h
    apply (eq_div_iff hspositive.ne').2
    simpa only [mul_comm] using h
  rw [Finset.mul_sum]
  calc
    (∑ i ∈ range (n - j), 2 * (Real.sin (((i : ℝ) + 1) * θ) *
        Real.sin (((i : ℝ) + 1 + j) * θ))) =
        ∑ i ∈ range (n - j),
          (Real.cos ((j : ℝ) * θ) - Real.cos ((2 * θ) * i + ((j : ℝ) + 2) * θ)) := by
      apply Finset.sum_congr rfl
      intro i _
      have h := Real.cos_sub (((i : ℝ) + 1 + j) * θ) (((i : ℝ) + 1) * θ)
      have h' := Real.cos_add (((i : ℝ) + 1 + j) * θ) (((i : ℝ) + 1) * θ)
      rw [show ((i : ℝ) + 1 + j) * θ - ((i : ℝ) + 1) * θ = (j : ℝ) * θ by ring] at h
      rw [show ((i : ℝ) + 1 + j) * θ + ((i : ℝ) + 1) * θ =
        (2 * θ) * i + ((j : ℝ) + 2) * θ by ring] at h'
      linear_combination h' - h
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hcos]
      ring

private theorem strict_iterate_displacement
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E ≃ₗᵢ[ℝ] E) (v : E) (hne : T (T v - v) ≠ T v - v)
    (j : ℕ) :
    ‖((T^[j + 2]) v) - v‖ < ((j : ℝ) + 2) * ‖T v - v‖ := by
  let d := T v - v
  have htwo : ‖T (T v) - v‖ < 2 * ‖d‖ := by
    have heq : T (T v) - v = T d + d := by
      rw [show T d = T (T v) - T v by rw [show d = T v - v by rfl, map_sub]]
      dsimp [d]
      abel
    have hpara := parallelogram_law_with_norm ℝ (T d) d
    rw [T.norm_map] at hpara
    have hpos : 0 < ‖T d - d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    rw [heq]
    have hsq : ‖T d + d‖ ^ 2 < (2 * ‖d‖) ^ 2 := by
      nlinarith only [hpara, sq_pos_of_pos hpos]
    exact (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  induction j with
  | zero => simpa [Function.iterate_succ_apply', d] using htwo
  | succ j ih =>
    rw [show j + 1 + 2 = j + 2 + 1 by omega, Function.iterate_succ_apply']
    calc
      ‖T ((T^[j + 2]) v) - v‖ ≤ ‖((T^[j + 2]) v) - v‖ + ‖T v - v‖ := by
        have heq : T ((T^[j + 2]) v) - v = T (((T^[j + 2]) v) - v) + (T v - v) := by
          rw [map_sub]
          abel
        rw [heq]
        simpa only [T.norm_map] using norm_add_le (T (((T^[j + 2]) v) - v)) (T v - v)
      _ < _ := by
        push_cast
        linarith only [ih]

private theorem sine_lag_sum (n j : ℕ) :
    lag (sineWave n) j = ∑ i ∈ range (n - j),
      Real.sin (((i : ℝ) + 1) * (Real.pi / ((n : ℝ) + 1))) *
        Real.sin (((i : ℝ) + 1 + j) * (Real.pi / ((n : ℝ) + 1))) := by
  let θ := Real.pi / ((n : ℝ) + 1)
  let f (i : ℕ) := Real.sin (((i : ℝ) + 1) * θ) *
    Real.sin (((i : ℝ) + 1 + j) * θ)
  change lag (sineWave n) j = ∑ i ∈ range (n - j), f i
  calc
    _ = ∑ i : Fin n, if i.val < n - j then f i.val else 0 := by
      unfold lag
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : i.val + j < n
      · have h' : i.val < n - j := by omega
        simp only [dite_eq_left h, ite_eq_left h', f, sineWave, θ, Nat.cast_add]
        congr 2
        ring
      · have h' : ¬ i.val < n - j := by omega
        simp [h, h']
    _ = ∑ i ∈ range n, if i < n - j then f i else 0 := Fin.sum_univ_eq_sum_range (fun i => if i < n - j then f i else 0) n
    _ = _ := by
      rw [← Finset.sum_filter]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      omega

private theorem sine_mass (n : ℕ) (hn : 0 < n) :
    (∑ i : Fin n, sineWave n i ^ 2) = ((n : ℝ) + 1) / 2 := by
  have hp := sine_product_sum n 0 hn
  dsimp only at hp
  have hs : Real.sin (Real.pi / ((n : ℝ) + 1)) ≠ 0 := by
    apply (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
    exact div_lt_self Real.pi_pos (by exact_mod_cast (show 1 < n + 1 by omega))
  have hLag : lag (sineWave n) 0 = ∑ i : Fin n, sineWave n i ^ 2 := by
    unfold lag
    apply Finset.sum_congr rfl
    intro i _
    simp [i.isLt, pow_two]
  rw [sine_lag_sum] at hLag
  simp only [Nat.sub_zero, Nat.cast_zero, add_zero, zero_mul, Real.cos_zero, mul_one, zero_add, one_mul,
    div_self hs] at hp hLag
  linarith only [hp, hLag]

/-- For `j < n`, the normalized finite sine vector paired with its zero-extended lag. -/
def sineLagWeight (n j : ℕ) : ℝ :=
  let θ := Real.pi / ((n : ℝ) + 1)
  (((n - j : ℕ) : ℝ) * Real.cos ((j : ℝ) * θ) +
    Real.sin (((j : ℝ) + 1) * θ) / Real.sin θ) / ((n : ℝ) + 1)

private def unitSine (n : ℕ) (i : Fin n) : ℝ :=
  (Real.sqrt (((n : ℝ) + 1) / 2))⁻¹ * sineWave n i

private theorem unitSine_mass (n : ℕ) (hn : 0 < n) :
    (∑ i : Fin n, unitSine n i ^ 2) = 1 := by
  simp only [unitSine, mul_pow, ← Finset.mul_sum, sine_mass n hn, inv_pow,
    Real.sq_sqrt (by positivity : 0 ≤ ((n : ℝ) + 1) / 2)]
  exact inv_mul_cancel₀ (by positivity)

private theorem unitSine_lag (n j : ℕ) (hj : j < n) :
    lag (unitSine n) j = sineLagWeight n j := by
  let r := (Real.sqrt (((n : ℝ) + 1) / 2))⁻¹
  change lag (fun i => r * sineWave n i) j = _
  have hscale : lag (fun i => r * sineWave n i) j = r ^ 2 * lag (sineWave n) j := by
    unfold lag
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i.val + j < n
    · simp [hi]
      ring
    · simp [hi]
  have hp := sine_product_sum n j hj
  rw [hscale, sine_lag_sum]
  unfold sineLagWeight
  dsimp only at hp ⊢
  rw [← hp]
  have hdenom : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hr : r ^ 2 = 2 / ((n : ℝ) + 1) := by
    dsimp only [r]
    rw [inv_pow, Real.sq_sqrt (by positivity)]
    field_simp
  rw [hr]
  ring

private theorem unitSine_first_pos (n : ℕ) (hn : 0 < n) :
    0 < unitSine n ⟨0, hn⟩ := by
  have hs : 0 < Real.sin (Real.pi / ((n : ℝ) + 1)) := by
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    exact div_lt_self Real.pi_pos (by exact_mod_cast (show 1 < n + 1 by omega))
  have hr : 0 < (Real.sqrt (((n : ℝ) + 1) / 2))⁻¹ := by positivity
  simpa [unitSine, sineWave] using mul_pos hr hs

private theorem sine_displacement_changes (n : ℕ) (hn : 2 ≤ n) [NeZero (n + n)] :
    let w : EuclideanSpace ℝ (Fin (n + n)) := pad (unitSine n)
    let T := rotate (1 : Fin (n + n))
    T (T w - w) ≠ T w - w := by
  dsimp only
  let w : EuclideanSpace ℝ (Fin (n + n)) := pad (unitSine n)
  let T := rotate (1 : Fin (n + n))
  change T (T w - w) ≠ T w - w
  let i : Fin (n + n) := ⟨n + n - 2, by omega⟩
  have hi : i.val = n + n - 2 := rfl
  have hone : (1 : Fin (n + n)).val = 1 := by
    change 1 % (n + n) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have h1 : (i + 1).val = n + n - 1 := by
    change (i.val + (1 : Fin (n + n)).val) % (n + n) = _
    rw [hi, hone, Nat.mod_eq_of_lt (by omega)]
    omega
  have h2 : (i + 1 + 1).val = 0 := by
    change ((i + 1).val + (1 : Fin (n + n)).val) % (n + n) = _
    rw [h1, hone, show n + n - 1 + 1 = n + n by omega, Nat.mod_self]
  have h0zero : w.ofLp i = 0 := by
    simp [w, pad, show ¬ i.val < n by omega]
  have h1zero : w.ofLp (i + 1) = 0 := by
    simp [w, pad, show ¬ (i + 1).val < n by omega]
  have h2pos : 0 < w.ofLp (i + 1 + 1) := by
    simpa [w, pad, h2, show 0 < n by omega] using unitSine_first_pos n (by omega)
  intro he
  have hcoord := congrArg (fun x : EuclideanSpace ℝ (Fin (n + n)) => x.ofLp i) he
  change (rotate 1 (rotate 1 w - w)).ofLp i = (rotate 1 w - w).ofLp i at hcoord
  simp only [rotate_apply, WithLp.ofLp_sub, Pi.sub_apply, h0zero, h1zero, sub_zero,
    sub_self] at hcoord
  exact h2pos.ne' hcoord

private theorem sine_displacement_sq (n j : ℕ) (hj : j < n) [NeZero (n + n)] :
    let w : EuclideanSpace ℝ (Fin (n + n)) := pad (unitSine n)
    let T := rotate (1 : Fin (n + n))
    ‖((T^[j]) w) - w‖ ^ 2 = 2 * (1 - sineLagWeight n j) := by
  dsimp only
  let w : EuclideanSpace ℝ (Fin (n + n)) := pad (unitSine n)
  let T := rotate (1 : Fin (n + n))
  change ‖((T^[j]) w) - w‖ ^ 2 = _
  have hmass : ‖w‖ ^ 2 = 1 := (padded_norm_sq _).trans (unitSine_mass _ (by omega))
  have hn : ‖w‖ = 1 := by nlinarith only [hmass, norm_nonneg w]
  have hiter (k : ℕ) : ‖(T^[k]) w‖ = ‖w‖ := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', T.norm_map, ih]
  have hinner : ⟪w, (T^[j]) w⟫ = sineLagWeight n j := by
    rw [show w = (pad (unitSine n) : EuclideanSpace ℝ (Fin (n + n))) by rfl,
      show T = rotate (1 : Fin (n + n)) by rfl, padded_lag _ _ hj, ← unitSine_lag n j hj]
    rfl
  rw [norm_sub_sq_real, hiter, hn, real_inner_comm, hinner]
  ring

private theorem sineLagWeight_one (n : ℕ) (hn : 0 < n) :
    sineLagWeight n 1 = Real.cos (Real.pi / ((n : ℝ) + 1)) := by
  unfold sineLagWeight
  dsimp only [Nat.cast_one, one_mul]
  set θ := Real.pi / ((n : ℝ) + 1) with hθ
  have hs : Real.sin θ ≠ 0 := by
    apply (Real.sin_pos_of_pos_of_lt_pi (by rw [hθ]; positivity) ?_).ne'
    rw [hθ]
    exact div_lt_self Real.pi_pos (by exact_mod_cast (show 1 < n + 1 by omega))
  norm_num only [show (1 : ℝ) + 1 = 2 by norm_num]
  rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one, Real.sin_two_mul]
  field_simp
  ring

private theorem sine_deficit_nonneg (n j : ℕ) (hj : j < n) :
    0 ≤ 1 - sineLagWeight n j := by
  have : NeZero (n + n) := ⟨by omega⟩
  have hs := sine_displacement_sq n j hj
  nlinarith only [hs, sq_nonneg
    ‖(((rotate (1 : Fin (n + n)))^[j]) (pad (unitSine n))) - pad (unitSine n)‖]

private theorem sine_deficit_strict (n j : ℕ) (hj : j < n) (h2 : 2 ≤ j) :
    1 - sineLagWeight n j < (j : ℝ) ^ 2 * (1 - Real.cos (Real.pi / ((n : ℝ) + 1))) := by
  have : NeZero (n + n) := ⟨by omega⟩
  let w : EuclideanSpace ℝ (Fin (n + n)) := pad (unitSine n)
  let T := rotate (1 : Fin (n + n))
  have hne : T (T w - w) ≠ T w - w := sine_displacement_changes n (by omega)
  have h := strict_iterate_displacement T w hne (j - 2)
  have hj' : j - 2 + 2 = j := by omega
  have hcast : ((j - 2 : ℕ) : ℝ) + 2 = j := by
    rw [Nat.cast_sub h2, Nat.cast_ofNat]
    ring
  rw [hj', hcast] at h
  have hpos : 0 ≤ (j : ℝ) * ‖T w - w‖ := by positivity
  have hsq := (sq_lt_sq₀ (norm_nonneg _) hpos).mpr h
  have hs : ‖((T^[j]) w) - w‖ ^ 2 = 2 * (1 - sineLagWeight n j) :=
    sine_displacement_sq n j hj
  have hs1 : ‖T w - w‖ ^ 2 = 2 * (1 - sineLagWeight n 1) := by
    simpa only [Function.iterate_one] using sine_displacement_sq n 1 (by omega)
  rw [mul_pow, hs, hs1, sineLagWeight_one n (by omega)] at hsq
  linarith only [hsq]

/-- Exact sine lag weights give a lower bound on the full multiband symbol. -/
theorem symbol_lower_exact {n q : ℕ} (hnq : q < n) {u : ℝ → ℂ}
    (hu : MemLp u 2 volume) (hU : 0 < normalization u)
    {L w b : ℝ} (hL : 0 < L) (hw : w < L)
    (hsupp : ∀ᵐ x : ℝ, x ∉ Set.Icc b (b + w) → u x = 0)
    (a : ℤ → ℂ) (ha : ∀ d, (q : ℤ) < |d| → a d = 0)
    (hc : ∀ d, a (-d) = conj (a d))
    (hPSD : ∀ t : Fin n → ℝ, (gram u L q a t).PosSemidef) (z : ℂ) (hz : ‖z‖ = 1) :
    -2 * (∑ j ∈ Finset.Icc 1 q, (1 - sineLagWeight n j) * ‖a j‖) ≤
      (a 0).re + 2 * ∑ j ∈ Finset.Icc 1 q, (a j * z ^ j).re := by
  have hn : 0 < n := by omega
  let p (i : Fin n) : ℤ := i.val
  have hmono : StrictMono p := by
    intro i j hij
    change (i.val : ℤ) < (j.val : ℤ)
    exact_mod_cast (show i.val < j.val from hij)
  have hgap (i j : Fin n) (hij : j.val = i.val + 1) : p j - p i ≤ (q : ℤ) + 1 := by
    dsimp [p]
    omega
  have hsection : (sectionMatrix a p).PosSemidef :=
    (all_probes_posSemidef_iff_bounded_patterns hn hu hU hL hw hsupp q a ha hc).mp hPSD
      p rfl hmono hgap
  have hweighted := weighted_lags_nonneg q a ha hc z hz (unitSine n) (unitSine_mass n hn) hsection
  have hpsum :
      (∑ j ∈ Finset.Icc 1 q, lag (unitSine n) j * (a j * z ^ j).re) =
        ∑ j ∈ Finset.Icc 1 q, sineLagWeight n j * (a j * z ^ j).re := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [unitSine_lag n j ((Finset.mem_Icc.mp hj).2.trans_lt hnq)]
  rw [hpsum] at hweighted
  have hterm (j : ℕ) (hj : j ∈ Finset.Icc 1 q) :
      -((1 - sineLagWeight n j) * ‖a j‖) ≤
        (1 - sineLagWeight n j) * (a j * z ^ j).re := by
    rw [← mul_neg]
    apply mul_le_mul_of_nonneg_left ?_ (sine_deficit_nonneg n j ((Finset.mem_Icc.mp hj).2.trans_lt hnq))
    have hnorm : ‖a j * z ^ j‖ = ‖a j‖ := by rw [norm_mul, norm_pow, hz, one_pow, mul_one]
    rw [← hnorm]
    exact (abs_le.mp (Complex.abs_re_le_norm _)).1
  have hsum := Finset.sum_le_sum hterm
  have hsplit :
      (∑ j ∈ Finset.Icc 1 q, (1 - sineLagWeight n j) * (a j * z ^ j).re) =
        (∑ j ∈ Finset.Icc 1 q, (a j * z ^ j).re) -
          ∑ j ∈ Finset.Icc 1 q, sineLagWeight n j * (a j * z ^ j).re := by
    simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib]
  rw [Finset.sum_neg_distrib, hsplit] at hsum
  linarith only [hweighted, hsum]

/-- The exact error is smaller precisely when some higher band is present. -/
theorem exact_error_comparison {n q : ℕ} (hnq : q < n) (a : ℤ → ℂ) :
    let exactError := 2 * ∑ j ∈ Finset.Icc 1 q, (1 - sineLagWeight n j) * ‖a j‖
    let quadraticError :=
      2 * (1 - Real.cos (Real.pi / ((n : ℝ) + 1))) * ∑ j ∈ Finset.Icc 1 q, (j : ℝ)^2 * ‖a j‖
    0 ≤ exactError ∧ exactError ≤ quadraticError ∧
      (exactError < quadraticError ↔ ∃ j ∈ Finset.Icc 2 q, a j ≠ 0) := by
  dsimp only
  let δ := 1 - Real.cos (Real.pi / ((n : ℝ) + 1))
  have hb (j : ℕ) (hj : j ∈ Finset.Icc 1 q) :
      1 - sineLagWeight n j ≤ (j : ℝ) ^ 2 * δ := by
    have hj' : j < n := (Finset.mem_Icc.mp hj).2.trans_lt hnq
    by_cases h : j = 1
    · subst j
      rw [sineLagWeight_one n (by omega)]
      simp [δ]
    · exact (sine_deficit_strict n j hj' (by have := (Finset.mem_Icc.mp hj).1; omega)).le
  have hterm (j : ℕ) (hj : j ∈ Finset.Icc 1 q) :
      (1 - sineLagWeight n j) * ‖a j‖ ≤ δ * ((j : ℝ)^2 * ‖a j‖) := by
    calc
      _ ≤ ((j : ℝ)^2 * δ) * ‖a j‖ := mul_le_mul_of_nonneg_right (hb j hj) (norm_nonneg _)
      _ = _ := by ring
  constructor
  · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun j hj =>
      mul_nonneg (sine_deficit_nonneg n j ((Finset.mem_Icc.mp hj).2.trans_lt hnq)) (norm_nonneg _))
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum] at hsum
  change _ ∧ (_ < (2 * δ) * _ ↔ _)
  constructor
  · change _ ≤ (2 * δ) * _
    linarith only [hsum]
  constructor
  · intro hlt
    by_contra hno
    have heq : (∑ j ∈ Finset.Icc 1 q, (1 - sineLagWeight n j) * ‖a j‖) =
        ∑ j ∈ Finset.Icc 1 q, δ * ((j : ℝ)^2 * ‖a j‖) := by
      apply Finset.sum_congr rfl
      intro j hj
      by_cases h : j = 1
      · subst j
        rw [sineLagWeight_one n (by omega)]
        simp [δ]
      · have hj2 : j ∈ Finset.Icc 2 q := by
          have := (Finset.mem_Icc.mp hj).1
          exact Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hj).2⟩
        have ha0 : a j = 0 := by
          by_contra ha0
          exact hno ⟨j, hj2, ha0⟩
        simp [ha0]
    rw [← Finset.mul_sum] at heq
    linarith only [heq, hlt]
  · rintro ⟨j, hj, haj⟩
    have hj' := Finset.mem_Icc.mp hj
    have hstrict : (1 - sineLagWeight n j) * ‖a j‖ <
        δ * ((j : ℝ)^2 * ‖a j‖) := by
      calc
        _ < ((j : ℝ)^2 * δ) * ‖a j‖ :=
          mul_lt_mul_of_pos_right (sine_deficit_strict n j (hj'.2.trans_lt hnq) hj'.1) (norm_pos_iff.mpr haj)
        _ = _ := by ring
    have hsumlt := Finset.sum_lt_sum hterm ⟨j, Finset.mem_Icc.mpr ⟨by omega, hj'.2⟩, hstrict⟩
    rw [← Finset.mul_sum] at hsumlt
    linarith only [hsumlt]

end

end D5.S3.Analytic.MomentMinors.MultibandExactSine
