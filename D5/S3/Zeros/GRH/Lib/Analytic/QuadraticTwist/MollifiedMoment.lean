/- GID: D5/S3/Zeros/GRH/Lib/Analytic/QuadraticTwist/MollifiedMoment
   generality: G
   mirror-B: D5/B/S3/Zeros/GRH/Lib/Analytic/QuadraticTwist/MollifiedMoment
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The retained Gaussian polynomial moment for mollified primitive quadratic twists. -/

import D5.S3.Arith.Divisors.DivisorSubpower
import D5.S3.Zeros.GRH.Lib.Analytic.DirichletTheta.RetainedMellin
import D5.S3.Zeros.GRH.Lib.Analytic.QuadraticTwist.DirichletPolynomialMoment
import D5.S3.Zeros.GRH.Lib.Analytic.QuadraticTwist.DualThetaRemainder
import D5.S3.Zeros.GRH.Lib.Analytic.QuadraticTwist.SquareResonanceTail

/-! # The mollified quadratic-twist moment -/

set_option autoImplicit false

open ArithmeticFunction Moebius Finset MeasureTheory NumberTheorySymbols DirichletCharacter
open Set hiding Ioc mem_Ioc mem_insert

namespace QuadraticTwist

private noncomputable def retainedWeight (j : Fin 2) (s : ℂ) (r : ℝ) : ℂ :=
  ∫ t in Set.Ioi r, (t : ℂ) ^ (s - 1) * (gaussianMonomial j t : ℂ)

private noncomputable def coefficient (U N : ℕ) (H : ℕ → ℂ) (l : ℕ) : ℂ :=
  ∑ p ∈ l.divisorsAntidiagonal.filter (fun p ↦ p.1 ≤ U ∧ p.2 ≤ N),
    (μ p.1 : ℂ) * H p.2

/-- The quadratic twist of `ψ` by a prime in the dyadic block. -/
noncomputable def blockCharacter {f X : ℕ} (ψ : DirichletCharacter ℂ f)
    (d : thetaTwistPrimeBlock f X) : DirichletCharacter ℂ (f * d.1) :=
  @quadTwist f ψ d.1 ⟨(Finset.mem_filter.mp d.2).2.1⟩

/-- The level of a twist by a prime in the dyadic block is nonzero. -/
theorem blockLevelNeZero {f X : ℕ} [NeZero f] (d : thetaTwistPrimeBlock f X) :
    NeZero (f * d.1) :=
  ⟨Nat.mul_ne_zero (NeZero.ne f) (Finset.mem_filter.mp d.2).2.1.ne_zero⟩

attribute [local instance] blockLevelNeZero

/-- The Möbius Dirichlet polynomial of length `U` for `χ`. -/
noncomputable def mollifier {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) (U : ℕ) : ℂ :=
  ∑ m ∈ Ioc 0 U, (μ m : ℂ) * χ m * (m : ℂ) ^ (-s)

private theorem norm_moebius_complex_le (m : ℕ) : ‖(μ m : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_intCast, ← Int.cast_abs]
  exact_mod_cast abs_moebius_le_one (n := m)

private theorem norm_nat_cpow_neg (s : ℂ) {n : ℕ} (hn : 0 < n) :
    ‖(n : ℂ) ^ (-s)‖ = (n : ℝ) ^ (-s.re) := by
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hn),
    Complex.neg_re]

private theorem retained_majorant (j : Fin 2) {b : ℝ} (hb : 0 < b) :
    ∃ C > (0 : ℝ), ∀ {s : ℂ}, 1 / 2 ≤ s.re → s.re ≤ b → ∀ {r : ℝ}, 0 ≤ r →
      ‖retainedWeight j s r‖ ≤ C := by
  let g (t : ℝ) := 3 * (Real.exp (-t) * t ^ ((1 / 2 : ℝ) - 1) +
    Real.exp (-t) * t ^ (b - 1))
  have hg : IntegrableOn g (Set.Ioi 0) :=
    ((Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 1 / 2)).add
      (Real.GammaIntegral_convergent hb)).const_mul 3
  have hg₀ {t : ℝ} (ht : t ∈ Set.Ioi (0 : ℝ)) : 0 ≤ g t := by
    have ht₀ : 0 < t := ht
    dsimp [g]
    positivity
  refine ⟨1 + ∫ t in Set.Ioi 0, g t, by
    have hgn : 0 ≤ ∫ t in Set.Ioi 0, g t :=
      setIntegral_nonneg measurableSet_Ioi (fun _ ht ↦ hg₀ ht)
    linarith, ?_⟩
  intro s hs hs' r hr
  have hsubset : Set.Ioi r ⊆ Set.Ioi 0 := Ioi_subset_Ioi hr
  have hpoint (t : ℝ) (ht : t ∈ Set.Ioi r) :
      ‖(t : ℂ) ^ (s - 1) * (gaussianMonomial j t : ℂ)‖ ≤ g t := by
    have ht₀ : 0 < t := hr.trans_lt ht
    have hexp : Real.exp (-t) ^ 2 ≤ Real.exp (-t) := by
      rw [pow_two]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (Real.exp_le_one_iff.mpr (by linarith : -t ≤ 0)) (Real.exp_nonneg (-t))
    have hpow : t ^ (s.re - 1) ≤ t ^ ((1 / 2 : ℝ) - 1) + t ^ (b - 1) := by
      rcases le_total 1 t with h | h
      · exact (Real.rpow_le_rpow_of_exponent_le h (by linarith)).trans
          (le_add_of_nonneg_left (by positivity))
      · exact (Real.rpow_le_rpow_of_exponent_ge ht₀ h (by linarith)).trans
          (le_add_of_nonneg_right (by positivity))
    rw [norm_mul, Complex.norm_real, Complex.norm_cpow_eq_rpow_re_of_pos ht₀,
      Complex.sub_re, Complex.one_re]
    calc
      _ ≤ t ^ (s.re - 1) * (3 * Real.exp (-t)) :=
        mul_le_mul_of_nonneg_left ((norm_gaussianMonomial_le ht₀.le).trans (by gcongr))
          (by positivity)
      _ ≤ (t ^ ((1 / 2 : ℝ) - 1) + t ^ (b - 1)) * (3 * Real.exp (-t)) :=
        mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = g t := by dsimp [g]; ring
  calc
    _ ≤ ∫ t in Set.Ioi r, g t := norm_integral_le_of_norm_le (hg.mono_set hsubset)
      (ae_restrict_of_forall_mem measurableSet_Ioi hpoint)
    _ ≤ ∫ t in Set.Ioi 0, g t :=
      setIntegral_mono_set hg (ae_restrict_of_forall_mem measurableSet_Ioi (fun _ ht ↦ hg₀ ht))
        (Filter.Eventually.of_forall hsubset)
    _ ≤ _ := by linarith

private theorem norm_coefficient_le {U N : ℕ} {H : ℕ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hH : ∀ n, ‖H n‖ ≤ C) (l : ℕ) :
    ‖coefficient U N H l‖ ≤ C * (l.divisors.card : ℝ) := by
  classical
  let P := l.divisorsAntidiagonal.filter (fun p ↦ p.1 ≤ U ∧ p.2 ≤ N)
  have hc : P.card ≤ l.divisors.card := by
    calc
      _ ≤ l.divisorsAntidiagonal.card := Finset.card_filter_le _ _
      _ = _ := by rw [← Nat.map_div_right_divisors, Finset.card_map]
  calc
    _ ≤ ∑ _ ∈ P, C := by
      apply norm_sum_le_of_le
      intro p _
      rw [norm_mul]
      exact (mul_le_mul (norm_moebius_complex_le _) (hH _) (norm_nonneg _) zero_le_one).trans_eq
        (one_mul C)
    _ = C * (P.card : ℝ) := by simp [mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hc) hC

private theorem multiply_retained {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ)
    (U N : ℕ) (H : ℕ → ℂ) :
    (∑ n ∈ Ioc 0 N, χ n * (n : ℂ) ^ (-s) * H n) * mollifier χ s U =
      ∑ l ∈ Ioc 0 (U * N), χ l * (l : ℂ) ^ (-s) * coefficient U N H l := by
  classical
  let P := (Ioc 0 U) ×ˢ (Ioc 0 N)
  let mulIndex (p : ℕ × ℕ) := p.1 * p.2
  have hm {p : ℕ × ℕ} (hp : p ∈ P) : mulIndex p ∈ Ioc 0 (U * N) := by
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hp
    exact Finset.mem_Ioc.mpr ⟨Nat.mul_pos (mem_Ioc.mp h₁).1 (mem_Ioc.mp h₂).1,
      Nat.mul_le_mul (mem_Ioc.mp h₁).2 (mem_Ioc.mp h₂).2⟩
  let g (p : ℕ × ℕ) := χ p.1 * (p.1 : ℂ) ^ (-s) *
    (χ p.2 * (p.2 : ℂ) ^ (-s)) * ((μ p.1 : ℂ) * H p.2)
  calc
    _ = ∑ p ∈ P, g p := by
      rw [mul_comm, mollifier, sum_mul, Finset.sum_product]
      apply sum_congr rfl
      intro m _
      rw [mul_sum]
      exact sum_congr rfl fun n _ ↦ by dsimp [g]; ring
    _ = ∑ l ∈ Ioc 0 (U * N), ∑ p ∈ P.filter (fun p ↦ mulIndex p = l), g p :=
      (sum_fiberwise_of_maps_to (fun _ hp ↦ hm hp) g).symm
    _ = _ := by
      apply sum_congr rfl
      intro l hl
      have hl₀ := (mem_Ioc.mp hl).1
      have hf : P.filter (fun p ↦ mulIndex p = l) =
          l.divisorsAntidiagonal.filter (fun p ↦ p.1 ≤ U ∧ p.2 ≤ N) := by
        ext p
        simp only [P, mulIndex, mem_filter, mem_product, mem_Ioc, Nat.mem_divisorsAntidiagonal]
        constructor
        · rintro ⟨⟨⟨_, h₁⟩, ⟨_, h₂⟩⟩, h⟩
          exact ⟨⟨h, hl₀.ne'⟩, h₁, h₂⟩
        · rintro ⟨⟨h, _⟩, h₁, h₂⟩
          exact ⟨⟨⟨Nat.pos_of_ne_zero (by intro he; simp_all), h₁⟩,
            ⟨Nat.pos_of_ne_zero (by intro he; simp_all), h₂⟩⟩, h⟩
      rw [hf, coefficient, mul_sum]
      apply sum_congr rfl
      intro p hp
      have he := (Nat.mem_divisorsAntidiagonal.mp (mem_filter.mp hp).1).1
      dsimp [g]
      rw [← he]
      simp only [Nat.cast_mul, map_mul, Complex.natCast_mul_natCast_cpow]
      ring

private theorem sum_rpow_le {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1) {B : ℕ} (hB : 1 ≤ B) :
    ∑ n ∈ Ioc 0 B, (n : ℝ) ^ (-c) ≤ (B : ℝ) ^ (1 - c) / (1 - c) := by
  have hsplit : Ioc 0 B = insert 1 (Ioc 1 B) := by
    ext n
    simp only [mem_Ioc, mem_insert]
    omega
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hanti : AntitoneOn (fun t : ℝ ↦ t ^ (-c)) (Set.Icc 1 (B : ℝ)) :=
    fun _ hu _ _ huv ↦
      Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hu.1) huv (neg_nonpos.mpr hc)
  have hanti' : AntitoneOn (fun t : ℝ ↦ t ^ (-c)) (Set.Icc ((1 : ℕ) : ℝ) (B : ℝ)) := by
    simpa only [Nat.cast_one] using hanti
  have h := hanti'.sum_le_integral_Ico hB
  rw [Nat.cast_one] at h
  have hshift : (∑ n ∈ Ioc 1 B, (n : ℝ) ^ (-c)) =
      ∑ i ∈ Ico 1 B, ((i + 1 : ℕ) : ℝ) ^ (-c) := by
    symm
    refine Finset.sum_nbij' (fun i ↦ i + 1) (fun n ↦ n - 1) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · simp only [Finset.mem_Ico, Finset.mem_Ioc]
      omega
    · simp only [Finset.mem_Ico, Finset.mem_Ioc]
      omega
    · intro i _
      omega
    · intro n hn
      have := (Finset.mem_Ioc.mp hn).1
      omega
  rw [hsplit, sum_insert (by simp), Nat.cast_one, Real.one_rpow, hshift]
  calc
    _ ≤ 1 + ∫ t in (1 : ℝ)..(B : ℝ), t ^ (-c) := add_le_add_right h _
    _ ≤ _ := by
      rw [integral_rpow (Or.inl (by linarith)), Real.one_rpow, show -c + 1 = 1 - c by ring]
      apply (le_div_iff₀ (sub_pos.mpr hc')).mpr
      field_simp
      linarith

private theorem jacobi_tail_moment {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 8) :
    ∃ R > (0 : ℝ), ∀ {X U B : ℕ}, 0 < X → 0 < U → 1 ≤ B →
      ∀ {A : ℝ}, 0 ≤ A → ∀ u : ℕ → ℂ,
        (∀ n ∈ Ioc U B, ‖u n‖ ≤ A * (n : ℝ) ^ (-(1 / 2 + 15 * a / 16))) →
        (∑ d ∈ Ioc X (2 * X), ‖∑ n ∈ Ioc U B, u n * (J(-(d : ℤ) | n) : ℂ)‖ ^ 2) /
          (X : ℝ) ≤ A ^ 2 * (R * (U : ℝ) ^ (-(3 * a / 2)) +
            4 * (1 + (a / 16)⁻¹) / (1 - 7 * a / 8) ^ 2 *
              (B : ℝ) ^ (2 - 7 * a / 4) / X) := by
  classical
  let σ : ℝ := 1 / 2 + 15 * a / 16
  let δ : ℝ := a / 16
  let c : ℝ := 7 * a / 8
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hc' : c < 1 := by dsimp [c]; linarith
  obtain ⟨R, hR, hres⟩ := sum_squareResonance_rpow_tail_le (σ := σ) (γ := 3 * a / 2)
    (by positivity) (by dsimp [σ]; linarith)
  refine ⟨R, hR, ?_⟩
  intro X U B hX hU hB A hA u hu
  let S := Ioc U B
  let resonance (p : ℕ × ℕ) := IsSquare (p.1 * p.2) ∨ IsSquare (2 * (p.1 * p.2))
  have hx : 0 < (X : ℝ) := by exact_mod_cast hX
  have hp {n : ℕ} (hn : n ∈ S) : 0 < n := hU.trans (mem_Ioc.mp hn).1
  have hprod (p : ℕ × ℕ) (h : p ∈ S ×ˢ S) :
      ‖u p.1 * u p.2‖ ≤ A ^ 2 * (↑(p.1 * p.2) : ℝ) ^ (-σ) := by
    rw [norm_mul, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
    exact (mul_le_mul (hu _ (mem_product.mp h).1) (hu _ (mem_product.mp h).2)
      (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hdiag :
      (∑ p ∈ (S ×ˢ S).filter resonance, ‖u p.1 * u p.2‖) ≤
        A ^ 2 * (R * (U : ℝ) ^ (-(3 * a / 2))) := by
    calc
      _ ≤ ∑ p ∈ (S ×ˢ S).filter resonance, A ^ 2 * (↑(p.1 * p.2) : ℝ) ^ (-σ) :=
        sum_le_sum fun p h ↦ hprod p (mem_filter.mp h).1
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left
          (hres U (by exact_mod_cast hU) S (fun n hn ↦ by exact_mod_cast (mem_Ioc.mp hn).1.le))
          (sq_nonneg _)
  let w (n : ℕ) := (n : ℝ) ^ (-c)
  have hoff (p : ℕ × ℕ) (h : p ∈ S ×ˢ S) :
      Real.sqrt (↑(p.1 * p.2) : ℝ) * (1 + Real.log (↑(p.1 * p.2) : ℝ)) * ‖u p.1 * u p.2‖
        ≤ A ^ 2 * (1 + δ⁻¹) * (w p.1 * w p.2) := by
    let k := p.1 * p.2
    have hk₀' : 0 < k := Nat.mul_pos (hp (mem_product.mp h).1) (hp (mem_product.mp h).2)
    have hk : (1 : ℝ) ≤ k := by exact_mod_cast hk₀'
    have hk₀ : 0 < (k : ℝ) := zero_lt_one.trans_le hk
    have hlog : 1 + Real.log (k : ℝ) ≤ (1 + δ⁻¹) * (k : ℝ) ^ δ := by
      rw [add_mul, one_mul, mul_comm δ⁻¹, ← div_eq_mul_inv]
      exact add_le_add (Real.one_le_rpow hk hδ.le) (Real.log_natCast_le_rpow_div k hδ)
    change Real.sqrt (k : ℝ) * (1 + Real.log (k : ℝ)) * ‖u p.1 * u p.2‖ ≤ _
    rw [Real.sqrt_eq_rpow]
    calc
      _ ≤ (k : ℝ) ^ (1 / 2 : ℝ) * ((1 + δ⁻¹) * (k : ℝ) ^ δ) *
          (A ^ 2 * (k : ℝ) ^ (-σ)) := by
        have := Real.log_nonneg hk
        gcongr
        exact hprod p h
      _ = A ^ 2 * (1 + δ⁻¹) * ((k : ℝ) ^ (1 / 2 : ℝ) * (k : ℝ) ^ δ *
          (k : ℝ) ^ (-σ)) := by ring
      _ = _ := by
        rw [← Real.rpow_add hk₀, ← Real.rpow_add hk₀,
          show 1 / 2 + δ + -σ = -c by dsimp [δ, σ, c]; ring]
        simp [k, w, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  have hsum : (∑ n ∈ S, w n) ≤ (B : ℝ) ^ (1 - c) / (1 - c) :=
    (sum_le_sum_of_subset_of_nonneg (fun _ hn ↦ mem_Ioc.mpr ⟨hp hn, (mem_Ioc.mp hn).2⟩)
      (fun _ _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans (sum_rpow_le hc hc' hB)
  have hsq : ((∑ n ∈ S, w n) ^ 2) ≤ (B : ℝ) ^ (2 - 7 * a / 4) / (1 - c) ^ 2 := by
    calc
      _ ≤ ((B : ℝ) ^ (1 - c) / (1 - c)) ^ 2 := by gcongr
      _ = _ := by
        rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg B)]
        congr 2
        push_cast
        dsimp [c]
        ring
  have hnonres :
      (∑ p ∈ (S ×ˢ S).filter (fun p ↦ ¬resonance p),
          Real.sqrt (↑(p.1 * p.2) : ℝ) * (1 + Real.log (↑(p.1 * p.2) : ℝ)) * ‖u p.1 * u p.2‖)
        ≤ A ^ 2 * (1 + δ⁻¹) * ((B : ℝ) ^ (2 - 7 * a / 4) / (1 - c) ^ 2) := by
    calc
      _ ≤ ∑ p ∈ (S ×ˢ S).filter (fun p ↦ ¬resonance p), A ^ 2 * (1 + δ⁻¹) * (w p.1 * w p.2) :=
        sum_le_sum fun p h ↦ hoff p (mem_filter.mp h).1
      _ ≤ ∑ p ∈ S ×ˢ S, A ^ 2 * (1 + δ⁻¹) * (w p.1 * w p.2) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ ↦ by positivity)
      _ = A ^ 2 * (1 + δ⁻¹) * (∑ n ∈ S, w n) ^ 2 := by
        rw [← mul_sum, Finset.sum_product]
        simp only [← Finset.mul_sum]
        rw [← Finset.sum_mul]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by positivity)
  apply (div_le_iff₀ hx).mpr
  refine (sum_sq_jacobiPolynomial_le S (fun _ ↦ hp) u X).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left hdiag hx.le)
    (mul_le_mul_of_nonneg_left hnonres (by norm_num))).trans_eq ?_
  dsimp [δ, c]
  field_simp

private theorem floor_half {y : ℝ} (hy : 1 ≤ y) :
    y / 2 ≤ (⌊y⌋₊ : ℝ) := by
  have h := Nat.lt_floor_add_one y
  have h₁ : (1 : ℝ) ≤ (⌊y⌋₊ : ℝ) := by
    exact_mod_cast (Nat.le_floor (by simpa only [Nat.cast_one] using hy) : 1 ≤ ⌊y⌋₊)
  linarith

private theorem block_tail_moment {f : ℕ} (ψ : DirichletCharacter ℂ f)
    {a b : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 8) (hb : 0 < b) (j : Fin 2) :
    ∃ C > (0 : ℝ), ∀ {X : ℕ}, 2 ≤ X → ∀ {s : ℂ}, 1 / 2 + a ≤ s.re → s.re ≤ b →
      let T := Real.sqrt (2 * (f : ℝ) * (X : ℝ))
      let U := ⌊(X : ℝ) ^ (a / 3)⌋₊
      let N := ⌊(X : ℝ) ^ (1 / 2 + a / 16)⌋₊
      let H (n : ℕ) := retainedWeight j s ((n : ℝ) / T)
      (∑ d ∈ (thetaTwistPrimeBlock f X).attach, ‖∑ l ∈ Ioc U (U * N),
        blockCharacter ψ d l * (l : ℂ) ^ (-s) * coefficient U N H l‖ ^ 2) /
          (X : ℝ) ≤ C * (X : ℝ) ^ (-(a ^ 2 / 2)) := by
  classical
  obtain ⟨G, hG, hg⟩ := retained_majorant j hb
  obtain ⟨D, hD, hd⟩ := D5.S3.Arith.Divisors.DivisorSubpower.card_divisors_subpower
    (a / 16) (by positivity)
  obtain ⟨R, hR, hr⟩ := jacobi_tail_moment ha ha'
  let V := 4 * (1 + (a / 16)⁻¹) / (1 - 7 * a / 8) ^ 2
  have hV : 0 ≤ V := by dsimp [V]; positivity
  refine ⟨(G * D) ^ 2 * (R * (2 : ℝ) ^ (3 * a / 2) + V), by positivity, ?_⟩
  intro X hX s hs hs' T U N H
  have hx₁ : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hx : 0 < (X : ℝ) := zero_lt_one.trans_le hx₁
  have hU₁ : 1 ≤ (X : ℝ) ^ (a / 3) := Real.one_le_rpow hx₁ (by positivity)
  have hN₁ : 1 ≤ (X : ℝ) ^ (1 / 2 + a / 16) := Real.one_le_rpow hx₁ (by positivity)
  have hU : 1 ≤ U := Nat.le_floor (by simpa only [Nat.cast_one] using hU₁)
  have hN : 1 ≤ N := Nat.le_floor (by simpa only [Nat.cast_one] using hN₁)
  have hU' : (U : ℝ) ≤ (X : ℝ) ^ (a / 3) := Nat.floor_le (by positivity)
  have hN' : (N : ℝ) ≤ (X : ℝ) ^ (1 / 2 + a / 16) := Nat.floor_le (by positivity)
  let u (l : ℕ) := ψ l * (l : ℂ) ^ (-s) * coefficient U N H l
  have hu (l : ℕ) (hl : l ∈ Ioc U (U * N)) :
      ‖u l‖ ≤ (G * D) * (l : ℝ) ^ (-(1 / 2 + 15 * a / 16)) := by
    have hl₀ : 0 < l := Nat.zero_lt_of_lt (mem_Ioc.mp hl).1
    have hl₁ : (1 : ℝ) ≤ l := by exact_mod_cast hl₀
    have hl' : 0 < (l : ℝ) := by exact_mod_cast hl₀
    have hcoeff := norm_coefficient_le (U := U) (N := N) hG.le
      (fun n ↦ hg (by linarith : 1 / 2 ≤ s.re) hs' (show 0 ≤ (n : ℝ) / T by positivity)) l
    have hψnorm : ‖ψ l‖ ≤ 1 := by simp
    dsimp [u]
    rw [norm_mul, norm_mul, norm_nat_cpow_neg s hl₀]
    calc
      _ ≤ 1 * (l : ℝ) ^ (-(1 / 2 + a)) * (G * (D * (l : ℝ) ^ (a / 16))) :=
        mul_le_mul
          (mul_le_mul hψnorm (Real.rpow_le_rpow_of_exponent_le hl₁ (by linarith))
            (by positivity) zero_le_one)
          (hcoeff.trans (mul_le_mul_of_nonneg_left (hd l hl₀.ne') hG.le))
          (norm_nonneg _) (by positivity)
      _ = _ := by
        rw [show 1 * (l : ℝ) ^ (-(1 / 2 + a)) * (G * (D * (l : ℝ) ^ (a / 16))) =
            (G * D) * ((l : ℝ) ^ (-(1 / 2 + a)) * (l : ℝ) ^ (a / 16)) by ring,
          ← Real.rpow_add hl', show -(1 / 2 + a) + a / 16 = -(1 / 2 + 15 * a / 16) by ring]
  have hprime :
      (∑ d ∈ (thetaTwistPrimeBlock f X).attach, ‖∑ l ∈ Ioc U (U * N),
        blockCharacter ψ d l * (l : ℂ) ^ (-s) * coefficient U N H l‖ ^ 2) ≤
      ∑ d ∈ Ioc X (2 * X), ‖∑ l ∈ Ioc U (U * N), u l * (J(-(d : ℤ) | l) : ℂ)‖ ^ 2 := by
    calc
      _ = ∑ d ∈ (thetaTwistPrimeBlock f X).attach,
          ‖∑ l ∈ Ioc U (U * N), u l * (J(-(d.1 : ℤ) | l) : ℂ)‖ ^ 2 := by
        apply sum_congr rfl
        intro d _
        congr 2
        apply sum_congr rfl
        intro l hl
        have hd := (Finset.mem_filter.mp d.2).2
        let : Fact d.1.Prime := ⟨hd.1⟩
        change quadTwist ψ d.1 l * _ * _ = _
        rw [quadTwist_eq_jacobi_of_mod_eight ψ hd.2.1 l (by have := (mem_Ioc.mp hl).1; omega)]
        dsimp [u]
        ring
      _ ≤ _ := by
        let v (d : ℕ) := ‖∑ l ∈ Ioc U (U * N), u l * (J(-(d : ℤ) | l) : ℂ)‖ ^ 2
        change (∑ d ∈ (thetaTwistPrimeBlock f X).attach, v d.1) ≤ ∑ d ∈ Ioc X (2 * X), v d
        exact (sum_attach _ v).le.trans
          (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ ↦ sq_nonneg _))
  have hB : (↑(U * N) : ℝ) ≤ (X : ℝ) ^ (1 / 2 + 19 * a / 48) := by
    rw [Nat.cast_mul, show 1 / 2 + 19 * a / 48 = a / 3 + (1 / 2 + a / 16) by ring,
      Real.rpow_add hx]
    exact mul_le_mul hU' hN' (by positivity) (by positivity)
  have hres : (U : ℝ) ^ (-(3 * a / 2)) ≤
      (2 : ℝ) ^ (3 * a / 2) * (X : ℝ) ^ (-(a ^ 2 / 2)) := by
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) (floor_half hU₁) (by linarith)).trans_eq ?_
    rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul hx.le,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
    congr 2
    ring
  have hoff : (↑(U * N) : ℝ) ^ (2 - 7 * a / 4) / X ≤ (X : ℝ) ^ (-(a ^ 2 / 2)) := by
    calc
      _ ≤ ((X : ℝ) ^ (1 / 2 + 19 * a / 48)) ^ (2 - 7 * a / 4) / X :=
        div_le_div_of_nonneg_right (Real.rpow_le_rpow (by positivity) hB (by linarith)) hx.le
      _ = (X : ℝ) ^ (-a / 12 - 133 * a ^ 2 / 192) := by
        rw [← Real.rpow_mul hx.le, ← Real.rpow_sub_one hx.ne']
        congr 1
        ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx₁ (by nlinarith [sq_nonneg a])
  have hm := hr (show 0 < X by omega) (show 0 < U by omega) (Nat.mul_pos hU hN)
    (by positivity) u hu
  refine (div_le_div_of_nonneg_right hprime hx.le).trans (hm.trans ?_)
  change (G * D) ^ 2 * (R * (U : ℝ) ^ (-(3 * a / 2)) +
    V * (↑(U * N) : ℝ) ^ (2 - 7 * a / 4) / X) ≤ _
  calc
    _ ≤ (G * D) ^ 2 * (R * ((2 : ℝ) ^ (3 * a / 2) * (X : ℝ) ^ (-(a ^ 2 / 2))) +
        V * (X : ℝ) ^ (-(a ^ 2 / 2))) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hres hR.le)
          (by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hoff hV)) (sq_nonneg _)
    _ = _ := by ring

private theorem mellin_split {F : ℝ → ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hF : IntegrableOn F (Set.Ioi 0)) :
    (∫ t in Set.Ioi 0, F t) =
      (∫ t in Set.Ioc 0 r, F t) + (∫ t in Set.Ioi r, F t) := by
  have h := setIntegral_sdiff measurableSet_Ioi hF (Set.Ioi_subset_Ioi hr)
  rwa [Set.Ioi_sdiff_Ioi, eq_sub_iff_add_eq, eq_comm] at h

private theorem integrable_mellin_exp {F : ℝ → ℂ} {s : ℂ} {D : ℝ} (hs : 0 < s.re)
    (hm : AEStronglyMeasurable F) (hF : ∀ t > 0, ‖F t‖ ≤ D * Real.exp (-t)) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * F t) (Set.Ioi 0) := by
  refine ((Real.GammaIntegral_convergent hs).const_mul D).mono' ?_ ?_
  · have hcont : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1)) (Set.Ioi 0) := by
      intro t ht
      exact (Complex.continuousAt_ofReal_cpow_const t (s - 1)
        (Or.inr (show 0 < t from ht).ne')).continuousWithinAt
    exact (hcont.aestronglyMeasurable measurableSet_Ioi).mul hm.restrict
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_
    have ht₀ : 0 < t := ht
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht₀, Complex.sub_re, Complex.one_re]
    exact (mul_le_mul_of_nonneg_left (hF t ht₀) (by positivity)).trans_eq (by ring)

private theorem retained_sub_gaussianMellin (j : Fin 2) {s : ℂ} (hs : 0 < s.re)
    {r : ℝ} (hr : 0 < r) :
    ‖retainedWeight j s r - gaussianMellin j s‖ ≤ 3 * r ^ s.re / s.re := by
  have hg (t : ℝ) (ht : 0 < t) : ‖(gaussianMonomial j t : ℂ)‖ ≤ 3 * Real.exp (-t) := by
    rw [Complex.norm_real]
    refine (norm_gaussianMonomial_le ht.le).trans ?_
    have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le)
    rw [pow_two]
    nlinarith [mul_nonneg (Real.exp_nonneg (-t)) (sub_nonneg.mpr he)]
  have hInt := integrable_mellin_exp hs (F := fun t ↦ (gaussianMonomial j t : ℂ))
    (by fun_prop [gaussianMonomial]) hg
  have hEq : gaussianMellin j s =
      (∫ t in Set.Ioc 0 r, (t : ℂ) ^ (s - 1) * (gaussianMonomial j t : ℂ)) +
      retainedWeight j s r := by
    exact mellin_split hr.le hInt
  have hRpow : IntervalIntegrable (fun t : ℝ ↦ t ^ (s.re - 1)) volume 0 r :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  rw [hEq, show ∀ x y : ℂ, y - (x + y) = -x by intros; ring, norm_neg]
  calc
    _ ≤ ∫ t in Set.Ioc 0 r, 3 * t ^ (s.re - 1) := by
      refine norm_integral_le_of_norm_le
        (((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).mp hRpow).const_mul 3) ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht.1, Complex.sub_re, Complex.one_re,
        mul_comm 3]
      have hexp : 3 * Real.exp (-t) ≤ 3 :=
        (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1.le))
          (by norm_num : (0 : ℝ) ≤ 3)).trans_eq (mul_one _)
      exact mul_le_mul_of_nonneg_left ((hg t ht.1).trans hexp) (Real.rpow_nonneg ht.1.le _)
    _ = _ := by
      rw [integral_const_mul, ← intervalIntegral.integral_of_le hr.le,
        integral_rpow (Or.inl (by linarith)), sub_add_cancel,
        Real.zero_rpow hs.ne', sub_zero, mul_div_assoc]

private theorem coefficient_head {U N l : ℕ} (hl : 0 < l) (hU : l ≤ U) (hN : l ≤ N)
    (H : ℕ → ℂ) (G : ℂ) :
    coefficient U N H l - (if l = 1 then G else 0) =
      ∑ p ∈ l.divisorsAntidiagonal, (μ p.1 : ℂ) * (H p.2 - G) := by
  classical
  have hfilter : l.divisorsAntidiagonal.filter (fun p ↦ p.1 ≤ U ∧ p.2 ≤ N) =
      l.divisorsAntidiagonal := by
    apply filter_eq_self.mpr
    intro p hp
    have h := (Nat.mem_divisorsAntidiagonal.mp hp).1
    exact ⟨(Nat.le_of_dvd hl ⟨p.2, h.symm⟩).trans hU,
      (Nat.le_of_dvd hl ⟨p.1, by rw [mul_comm, h]⟩).trans hN⟩
  have hμ : ∑ p ∈ l.divisorsAntidiagonal, (μ p.1 : ℂ) = if l = 1 then 1 else 0 := by
    rw [Nat.sum_divisorsAntidiagonal (fun m _ ↦ (μ m : ℂ))]
    simp_rw [← ArithmeticFunction.intCoe_apply (R := ℂ)]
    rw [← coe_mul_zeta_apply, coe_moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
  rw [coefficient, hfilter]
  simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hμ]
  split <;> simp_all

private theorem norm_cancelled_head {q : ℕ} (χ : DirichletCharacter ℂ q) (j : Fin 2)
    {s : ℂ} (hs : 1 / 2 ≤ s.re) {T : ℝ} (hT : 0 < T)
    {U N : ℕ} (hU : 1 ≤ U) (hUN : U ≤ N) :
    let H (n : ℕ) := retainedWeight j s ((n : ℝ) / T)
    ‖(∑ l ∈ Ioc 0 U, χ l * (l : ℂ) ^ (-s) * coefficient U N H l) -
        gaussianMellin j s‖ ≤ 6 * T ^ (-s.re) * (U : ℝ) ^ 2 := by
  classical
  intro H
  have hs₀ : 0 < s.re := by linarith
  let g (l : ℕ) := χ l * (l : ℂ) ^ (-s)
  have hsum : (∑ l ∈ Ioc 0 U, g l * (if l = 1 then gaussianMellin j s else 0)) =
      gaussianMellin j s := by
    rw [sum_eq_single 1]
    · simp [g]
    · intro l _ hl
      simp [hl]
    · simp [mem_Ioc, hU]
  change ‖(∑ l ∈ Ioc 0 U, g l * coefficient U N H l) - gaussianMellin j s‖ ≤ _
  rw [← hsum, ← sum_sub_distrib]
  simp_rw [← mul_sub]
  calc
    _ ≤ ∑ l ∈ Ioc 0 U, 6 * T ^ (-s.re) * (l.divisors.card : ℝ) := by
      apply norm_sum_le_of_le
      intro l hl
      have hl₀ := (mem_Ioc.mp hl).1
      have hl' : 0 < (l : ℝ) := by exact_mod_cast hl₀
      have hcoeff := coefficient_head hl₀ (mem_Ioc.mp hl).2 ((mem_Ioc.mp hl).2.trans hUN)
        H (gaussianMellin j s)
      have hbound : ‖coefficient U N H l - (if l = 1 then gaussianMellin j s else 0)‖ ≤
          (l.divisors.card : ℝ) * (6 * ((l : ℝ) / T) ^ s.re) := by
        have hcard : l.divisorsAntidiagonal.card = l.divisors.card := by
          rw [← Nat.map_div_right_divisors, card_map]
        rw [hcoeff, ← hcard]
        refine (norm_sum_le_of_le _ (n := fun _ ↦ 6 * ((l : ℝ) / T) ^ s.re) ?_).trans_eq ?_
        · intro p hp
          have hn := Nat.right_ne_zero_of_mem_divisorsAntidiagonal hp
          have hn' : 0 < (p.2 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
          have hdvd : p.2 ∣ l := ⟨p.1, by rw [mul_comm, (Nat.mem_divisorsAntidiagonal.mp hp).1]⟩
          have hnl : (p.2 : ℝ) ≤ l := by exact_mod_cast Nat.le_of_dvd hl₀ hdvd
          have hpow := Real.rpow_le_rpow (by positivity : 0 ≤ (p.2 : ℝ) / T)
            (div_le_div_of_nonneg_right hnl hT.le) hs₀.le
          rw [norm_mul]
          calc
            _ ≤ 1 * (3 * ((p.2 : ℝ) / T) ^ s.re / s.re) :=
              mul_le_mul (norm_moebius_complex_le _) (retained_sub_gaussianMellin j hs₀
                (div_pos hn' hT)) (norm_nonneg _) zero_le_one
            _ ≤ _ := by
              rw [one_mul]
              apply (div_le_iff₀ hs₀).mpr
              nlinarith [mul_nonneg (show 0 ≤ ((l : ℝ) / T) ^ s.re by positivity)
                (show 0 ≤ 6 * s.re - 3 by linarith)]
        · simp
      change ‖g l * _‖ ≤ _
      rw [norm_mul, show ‖g l‖ = ‖χ l‖ * ‖(l : ℂ) ^ (-s)‖ by simp [g]]
      rw [norm_nat_cpow_neg s hl₀]
      have hχ : ‖χ l‖ ≤ 1 := by simp
      calc
        _ ≤ 1 * (l : ℝ) ^ (-s.re) * ((l.divisors.card : ℝ) * (6 * ((l : ℝ) / T) ^ s.re)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hχ (by positivity)) hbound
            (norm_nonneg _) (by positivity)
        _ = _ := by
          rw [Real.div_rpow hl'.le hT.le, Real.rpow_neg hT.le]
          have he : (l : ℝ) ^ (-s.re) * (l : ℝ) ^ s.re = 1 := by
            rw [← Real.rpow_add hl', neg_add_cancel, Real.rpow_zero]
          rw [div_eq_mul_inv]
          calc
            _ = (6 * (T ^ s.re)⁻¹ * (l.divisors.card : ℝ)) *
                ((l : ℝ) ^ (-s.re) * (l : ℝ) ^ s.re) := by ring
            _ = _ := by rw [he, mul_one]
    _ ≤ ∑ _ ∈ Ioc 0 U, 6 * T ^ (-s.re) * (U : ℝ) := by
      exact sum_le_sum fun l hl ↦ mul_le_mul_of_nonneg_left
        (by exact_mod_cast (Nat.card_divisors_le_self l).trans (mem_Ioc.mp hl).2) (by positivity)
    _ = _ := by simp [Nat.card_Ioc]; ring

private theorem norm_mollifier_le {q : ℕ} (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 0 ≤ s.re) (U : ℕ) : ‖mollifier χ s U‖ ≤ (U : ℝ) := by
  calc
    _ ≤ ∑ _ ∈ Ioc 0 U, (1 : ℝ) := by
      apply norm_sum_le_of_le
      intro m hm
      have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast (mem_Ioc.mp hm).1
      rw [norm_mul, mul_comm (μ m : ℂ) (χ m), norm_nat_cpow_neg s (mem_Ioc.mp hm).1]
      exact (mul_le_mul (norm_mul_moebius_le_one χ m)
        ((Real.rpow_le_rpow_of_exponent_le hm₁ (neg_nonpos.mpr hs)).trans_eq (Real.rpow_zero _))
        (by positivity) zero_le_one).trans_eq (one_mul _)
    _ = _ := by simp [Nat.card_Ioc]

private theorem gaussian_truncation_bound {f : ℕ} [NeZero f] (j : Fin 2) {a b : ℝ}
    (ha : 0 < a) :
    ∃ C > (0 : ℝ), ∀ {X : ℕ}, 2 ≤ X → ∀ {s : ℂ}, 1 / 2 ≤ s.re → s.re ≤ b →
      ∀ c : ℕ → ℂ, (∀ n, ‖c n‖ ≤ 1) →
      let T := Real.sqrt (2 * (f : ℝ) * (X : ℝ))
      let N := ⌊(X : ℝ) ^ (1 / 2 + a / 16)⌋₊
      ‖(∫ t in Set.Ioi T⁻¹, (t : ℂ) ^ (s - 1) • gaussianTheta j c t) -
        ∑ n ∈ Ioc 0 N, c n * (n : ℂ) ^ (-s) * retainedWeight j s ((n : ℝ) / T)‖
          ≤ C * (X : ℝ) ^ (-7 / 4 : ℝ) := by
  let p := max (b + 1) (1 + 32 / a)
  have hp' : 1 + 32 / a ≤ p := le_max_right ..
  have hp : 1 < p := (lt_add_of_pos_right _ (by positivity)).trans_le hp'
  have hpa : 32 ≤ a * (p - 1) := by
    have h := (div_le_iff₀ ha).mp (show 32 / a ≤ p - 1 by linarith)
    nlinarith
  have hf : (1 : ℝ) ≤ f := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne f))
  let A : ℝ := 2 * (f : ℝ)
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hA0 : 0 < A := by dsimp [A]; positivity
  have hp1 := sub_pos.mpr hp
  refine ⟨3 * p ^ p * A ^ ((p - 1 / 2) / 2) * (2 : ℝ) ^ (p - 1) / (p - 1),
    by positivity, ?_⟩
  intro X hX s hs hs' c hc T N
  have hx₁ : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hx : 0 < (X : ℝ) := zero_lt_one.trans_le hx₁
  have hA : 1 ≤ A := by dsimp [A]; linarith
  have haX : 1 ≤ A * (X : ℝ) := one_le_mul_of_one_le_of_one_le hA hx₁
  have hT₁ : 1 ≤ T := by
    change 1 ≤ Real.sqrt (A * (X : ℝ))
    exact Real.one_le_sqrt.mpr haX
  have hT : 0 < T := zero_lt_one.trans_le hT₁
  have hpσ : 1 ≤ p - s.re := by linarith [le_max_left (b + 1) (1 + 32 / a)]
  have hN₁ : 1 ≤ (X : ℝ) ^ (1 / 2 + a / 16) := Real.one_le_rpow hx₁ (by positivity)
  have hN : 1 ≤ N := Nat.le_floor (by simpa only [Nat.cast_one] using hN₁)
  have hNpow : (N : ℝ) ^ (1 - p) ≤ (2 : ℝ) ^ (p - 1) *
      (X : ℝ) ^ ((1 / 2 + a / 16) * (1 - p)) := by
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) (floor_half hN₁) (by linarith)).trans_eq ?_
    rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul hx.le,
      show 1 - p = -(p - 1) by ring, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      div_inv_eq_mul, mul_comm]
  have hTpow : T ^ (p - s.re) ≤ A ^ ((p - 1 / 2) / 2) * (X : ℝ) ^ ((p - 1 / 2) / 2) := by
    refine (Real.rpow_le_rpow_of_exponent_le hT₁
      (show p - s.re ≤ p - 1 / 2 by linarith)).trans_eq ?_
    change (Real.sqrt (A * (X : ℝ))) ^ (p - 1 / 2) = _
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), Real.mul_rpow (by positivity) hx.le]
    ring_nf
  calc
    _ ≤ 3 * p ^ p * T ^ (p - s.re) * (N : ℝ) ^ (1 - p) / ((p - s.re) * (p - 1)) :=
      (hasSum_retained_mellin_gaussianTheta_and_tail_bound j c hc s hT hp (by linarith)).2 N hN
    _ ≤ 3 * p ^ p * (A ^ ((p - 1 / 2) / 2) * (X : ℝ) ^ ((p - 1 / 2) / 2)) *
        ((2 : ℝ) ^ (p - 1) * (X : ℝ) ^ ((1 / 2 + a / 16) * (1 - p))) / (p - 1) := by
      gcongr
      nlinarith [mul_nonneg (sub_nonneg.mpr hpσ) (sub_nonneg.mpr hp.le)]
    _ = (3 * p ^ p * A ^ ((p - 1 / 2) / 2) * (2 : ℝ) ^ (p - 1) / (p - 1)) *
        (X : ℝ) ^ (1 / 4 + a * (1 - p) / 16) := by
      rw [show 1 / 4 + a * (1 - p) / 16 = (p - 1 / 2) / 2 +
        (1 / 2 + a / 16) * (1 - p) by ring, Real.rpow_add hx]
      ring
    _ ≤ _ := by
      gcongr
      nlinarith

private noncomputable def moment {ι : Type*} (S : Finset ι) (X : ℕ) (F : ι → ℂ) : ℝ :=
  (∑ d ∈ S, ‖F d‖ ^ 2) / (X : ℝ)

private theorem moment_add_le {ι : Type*} (S : Finset ι) (X : ℕ) (F G : ι → ℂ) :
    moment S X (fun d ↦ F d + G d) ≤ 2 * (moment S X F + moment S X G) := by
  unfold moment
  rw [← add_div, ← mul_div_assoc, mul_add, mul_sum, mul_sum, ← sum_add_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum fun d _ ↦ ?_) (Nat.cast_nonneg _)
  have h := norm_add_le (F d) (G d)
  have h' : ‖F d + G d‖ ^ 2 ≤ (‖F d‖ + ‖G d‖) ^ 2 := by gcongr
  nlinarith [sq_nonneg (‖F d‖ - ‖G d‖)]

private theorem moment_uniform_le {ι : Type*} {S : Finset ι} {X : ℕ} (hX : 0 < X)
    (hcard : S.card ≤ X) {F : ι → ℂ} {A : ℝ} (_hA : 0 ≤ A)
    (hF : ∀ d ∈ S, ‖F d‖ ≤ A) :
    moment S X F ≤ A ^ 2 := by
  have hx : 0 < (X : ℝ) := by exact_mod_cast hX
  unfold moment
  apply (div_le_iff₀ hx).mpr
  calc
    _ ≤ ∑ _ ∈ S, A ^ 2 := sum_le_sum fun d hd ↦ by gcongr; exact hF d hd
    _ = (S.card : ℝ) * A ^ 2 := by simp
    _ ≤ A ^ 2 * (X : ℝ) := by
      rw [mul_comm (A ^ 2)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)

private theorem square_rpow_mul {x : ℝ} (hx : 0 ≤ x) (A e : ℝ) :
    (A * x ^ e) ^ 2 = A ^ 2 * x ^ (2 * e) := by
  rw [mul_pow, ← Real.rpow_natCast (x ^ e) 2, ← Real.rpow_mul hx]
  norm_num [mul_comm]

/-- The normalized second moment of the actual primitive quadratic-twist mollification on a
fixed compact subset of `Re s ≥ 1/2 + a`, with mollifier length `⌊X^(a/3)⌋₊`. -/
theorem sum_sq_mollified_quadTwist_div_le
    {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f) (hψ : ψ.IsPrimitive)
    (j : Fin 2) (hpar : ψ (-1) = -(-1) ^ j.1)
    {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 8)
    {K : Set ℂ} (hK : IsCompact K) (hstrip : ∀ s ∈ K, 1 / 2 + a ≤ s.re) :
    ∃ C > (0 : ℝ), ∀ X : ℕ, 2 ≤ X → ∀ s ∈ K,
      let U := ⌊(X : ℝ) ^ (a / 3)⌋₊
      (∑ d ∈ (thetaTwistPrimeBlock f X).attach,
        ‖(blockCharacter ψ d).LFunction s * mollifier (blockCharacter ψ d) s U - 1‖ ^ 2) /
          (X : ℝ) ≤ C * (X : ℝ) ^ (-(a ^ 2 / 2)) := by
  classical
  obtain ⟨b₀, hb₀⟩ := hK.bddAbove_image Complex.continuous_re.continuousOn
  let b := max b₀ 1
  have hb : 0 < b := zero_lt_one.trans_le (le_max_right ..)
  obtain ⟨c, hc, hG⟩ := exists_pos_le_norm_gaussianMellin (j := j) hK
    (fun s hs ↦ by linarith [hstrip s hs])
  obtain ⟨L, hL, hlow⟩ := sum_sq_quadTwist_gaussianTheta_below_div_le ψ hψ j hpar ha b
  obtain ⟨B, hB, htail⟩ := block_tail_moment ψ ha ha' hb j
  obtain ⟨F, hF, htrunc⟩ := gaussian_truncation_bound (f := f) j (b := b) ha
  refine ⟨4 * (L + F ^ 2 + 36 + B) / c ^ 2, by positivity, ?_⟩
  intro X hX s hs U
  let D := thetaTwistPrimeBlock f X
  let χ := blockCharacter ψ (X := X)
  let G := gaussianMellin j s
  let T := Real.sqrt (2 * (f : ℝ) * (X : ℝ))
  let N := ⌊(X : ℝ) ^ (1 / 2 + a / 16)⌋₊
  let H (n : ℕ) := retainedWeight j s ((n : ℝ) / T)
  let Q (d : D) := mollifier (χ d) s U
  let Low (d : D) := ∫ t in Set.Ioo 0 T⁻¹,
    (t : ℂ) ^ (s - 1) • gaussianTheta j (χ d ·) t
  let Ret (d : D) := ∫ t in Set.Ioi T⁻¹,
    (t : ℂ) ^ (s - 1) • gaussianTheta j (χ d ·) t
  let P (d : D) := ∑ n ∈ Ioc 0 N, χ d n * (n : ℂ) ^ (-s) * H n
  let W (d : D) (l : ℕ) := χ d l * (l : ℂ) ^ (-s) * coefficient U N H l
  let A₁ (d : D) := Low d * Q d
  let A₂ (d : D) := (Ret d - P d) * Q d
  let A₃ (d : D) := (∑ l ∈ Ioc 0 U, W d l) - G
  let A₄ (d : D) := ∑ l ∈ Ioc U (U * N), W d l
  let E (d : D) := (χ d).LFunction s * Q d - 1
  let R := (X : ℝ) ^ (-(a ^ 2 / 2))
  have hX₀ : 0 < X := by omega
  have hx₁ : (1 : ℝ) ≤ X := by exact_mod_cast hX₀
  have hx : 0 < (X : ℝ) := by exact_mod_cast hX₀
  have hf : (1 : ℝ) ≤ f := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne f))
  have hTX : (X : ℝ) ^ (1 / 2 : ℝ) ≤ T := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hT : 0 < T := (Real.rpow_pos_of_pos hx _).trans_le hTX
  have haσ := hstrip s hs
  have hs₀ : 0 < s.re := by linarith
  have hs' : s.re ≤ b := (hb₀ ⟨s, hs, rfl⟩).trans (le_max_left ..)
  have hU₁ : 1 ≤ (X : ℝ) ^ (a / 3) := Real.one_le_rpow hx₁ (by positivity)
  have hU : 1 ≤ U := Nat.le_floor (by simpa only [Nat.cast_one] using hU₁)
  have hUN : U ≤ N := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith))
  have hU' : (U : ℝ) ≤ (X : ℝ) ^ (a / 3) := Nat.floor_le (by positivity)
  have hcard : D.attach.card ≤ X := by
    rw [card_attach, ← show (Ioc X (2 * X)).card = X by rw [Nat.card_Ioc]; omega]
    exact card_le_card (filter_subset ..)
  have hQ (d : D) : ‖Q d‖ ≤ (X : ℝ) ^ (a / 3) := (norm_mollifier_le _ hs₀.le U).trans hU'
  have heq (d : D) : G * E d = (A₁ d + A₂ d) + (A₃ d + A₄ d) := by
    have hd := (Finset.mem_filter.mp d.2).2
    let : Fact d.1.Prime := ⟨hd.1⟩
    have hne : χ d ≠ 1 := quadTwist_ne_one ψ d.1 (by omega) hd.2.2
    have hpd : χ d (-1) = (-1) ^ j.1 := by
      change quadTwist ψ d.1 (-1) = _
      simpa (disch := omega) [hpar, legendreSym.at_neg_one, ↓ZMod.χ₄_nat_three_mod_four]
        using quadTwist_apply ψ d.1 (-1)
    have hInt := integrable_mellin_exp hs₀ (F := gaussianTheta j (χ d ·))
      (by fun_prop (disch := simp) [gaussianTheta, gaussianMonomial])
      (fun _ ht ↦ norm_gaussianTheta_char_le hne hpd ht)
    have hsplit := mellin_split (inv_nonneg.mpr hT.le) hInt
    rw [integral_Ioc_eq_integral_Ioo] at hsplit
    have hLsplit : G * (χ d).LFunction s = Low d + Ret d :=
      (mellin_gaussianTheta_char hne hpd hs₀).symm.trans hsplit
    have hProd : P d * Q d = (∑ l ∈ Ioc 0 U, W d l) + A₄ d := by
      have hdis : Disjoint (Ioc 0 U) (Ioc U (U * N)) := by
        rw [Finset.disjoint_left]
        exact fun _ h₁ h₂ ↦ (mem_Ioc.mp h₂).1.not_ge (mem_Ioc.mp h₁).2
      rw [multiply_retained (χ d) s U N H,
        ← Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) (by nlinarith : U ≤ U * N), sum_union hdis]
    dsimp only [E, A₁, A₂, A₃, A₄] at *
    calc
      _ = (Low d + Ret d) * Q d - G := by rw [mul_sub, ← mul_assoc, hLsplit, mul_one]
      _ = _ := by linear_combination hProd
  have h₁ : moment D.attach X A₁ ≤ L * R := by
    have hLow : moment D.attach X Low ≤ L * (X : ℝ) ^ (-3 * a / 4) :=
      hlow hX₀ haσ hs'
    calc
      _ ≤ ((X : ℝ) ^ (a / 3)) ^ 2 * moment D.attach X Low := by
        unfold moment
        rw [← mul_div_assoc, mul_sum]
        refine div_le_div_of_nonneg_right (sum_le_sum fun d _ ↦ ?_) hx.le
        dsimp only [A₁]
        rw [norm_mul, mul_pow, mul_comm (‖Low d‖ ^ 2)]
        gcongr
        exact hQ d
      _ ≤ ((X : ℝ) ^ (a / 3)) ^ 2 * (L * (X : ℝ) ^ (-3 * a / 4)) := by gcongr
      _ = L * (X : ℝ) ^ (-a / 12) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, mul_left_comm, ← Real.rpow_add hx]
        congr 2
        push_cast
        ring
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx₁ (by
          nlinarith [mul_nonneg ha.le (sub_nonneg.mpr ha')])) hL.le
  have h₂ : moment D.attach X A₂ ≤ F ^ 2 * R := by
    refine (moment_uniform_le hX₀ hcard
      (show 0 ≤ F * (X : ℝ) ^ (-7 / 4 + a / 3) by positivity) (fun d _ ↦ ?_)).trans ?_
    · dsimp only [A₂]
      rw [norm_mul]
      calc
        _ ≤ (F * (X : ℝ) ^ (-7 / 4 : ℝ)) * (X : ℝ) ^ (a / 3) :=
          mul_le_mul (htrunc hX (by linarith) hs' (χ d ·) (fun _ ↦ by simp))
            (hQ d) (norm_nonneg _) (by positivity)
        _ = _ := by rw [mul_assoc, ← Real.rpow_add hx]
    · rw [square_rpow_mul hx.le]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact Real.rpow_le_rpow_of_exponent_le hx₁ (by nlinarith [mul_nonneg ha.le (sub_nonneg.mpr ha')])
  have h₃ : moment D.attach X A₃ ≤ 36 * R := by
    refine (moment_uniform_le hX₀ hcard
      (show 0 ≤ 6 * (X : ℝ) ^ (-1 / 4 + a / 6) by positivity) (fun d _ ↦ ?_)).trans ?_
    · have hpow : T ^ (-s.re) ≤ (X : ℝ) ^ (-1 / 4 - a / 2) := by
        calc
          _ ≤ ((X : ℝ) ^ (1 / 2 : ℝ)) ^ (-s.re) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hTX (neg_nonpos.mpr hs₀.le)
          _ ≤ _ := by
            rw [← Real.rpow_mul hx.le]
            exact Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith)
      calc
        _ ≤ 6 * T ^ (-s.re) * (U : ℝ) ^ 2 := norm_cancelled_head (χ d) j (by linarith) hT hU hUN
        _ ≤ 6 * (X : ℝ) ^ (-1 / 4 - a / 2) * ((X : ℝ) ^ (a / 3)) ^ 2 := by gcongr
        _ = _ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, mul_assoc, ← Real.rpow_add hx]
          congr 2
          push_cast
          ring
    · rw [square_rpow_mul hx.le]
      norm_num
      exact Real.rpow_le_rpow_of_exponent_le hx₁ (by nlinarith [mul_nonneg ha.le (sub_nonneg.mpr ha')])
  have h₄ : moment D.attach X A₄ ≤ B * R := htail hX haσ hs'
  have hnum : moment D.attach X (fun d ↦ G * E d) ≤ 4 * (L + F ^ 2 + 36 + B) * R := by
    simp_rw [heq]
    refine (moment_add_le ..).trans ?_
    have hleft := (moment_add_le D.attach X A₁ A₂).trans
      (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by norm_num : (0 : ℝ) ≤ 2))
    have hright := (moment_add_le D.attach X A₃ A₄).trans
      (mul_le_mul_of_nonneg_left (add_le_add h₃ h₄) (by norm_num : (0 : ℝ) ≤ 2))
    linarith
  have hscale : moment D.attach X (fun d ↦ G * E d) = ‖G‖ ^ 2 * moment D.attach X E := by
    simp_rw [moment, norm_mul, mul_pow, ← mul_sum, mul_div_assoc]
  change moment D.attach X E ≤ _
  rw [hscale] at hnum
  have hEnn : 0 ≤ moment D.attach X E := by unfold moment; positivity
  have hbound : c ^ 2 * moment D.attach X E ≤ 4 * (L + F ^ 2 + 36 + B) * R :=
    (mul_le_mul_of_nonneg_right (by gcongr; exact hG s hs) hEnn).trans hnum
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < c ^ 2), mul_comm]
  exact hbound

end QuadraticTwist
