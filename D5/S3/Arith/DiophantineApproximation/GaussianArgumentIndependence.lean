/- GID: D5/S3/Arith/DiophantineApproximation/GaussianArgumentIndependence
   generality: G
   mirror-B: D5/B/S3/Arith/DiophantineApproximation/GaussianArgumentIndependence
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The number 1 and the numbers arg(z_j)/pi of Gaussian integers z_j are linearly independent over Q exactly when no nonzero integer vector e makes the fourth power of the product of z_j^{e_j} over e_j > 0 and conj(z_j)^{-e_j} over e_j < 0 a rational integer; for Gaussian primes this means that the norms are pairwise distinct primes congruent to 1 modulo 4. -/
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.NumberTheory.Niven
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.RingTheory.Localization.Module

set_option autoImplicit false

open scoped Real

namespace D5.S3.Arith.DiophantineApproximation.GaussianArgumentIndependence

/-! ### Fourth powers of Gaussian integers that are rational integers -/

private theorem im_pow_four (w : GaussianInt) :
    (w ^ 4).im = 4 * (w.re * w.im * (w.re ^ 2 - w.im ^ 2)) := by
  simp only [pow_succ, pow_zero, one_mul, Zsqrtd.re_mul, Zsqrtd.im_mul]
  ring

private theorem pow_four_eq_intCast_iff (w : GaussianInt) :
    (∃ n : ℤ, w ^ 4 = n) ↔ w.re * w.im * (w.re ^ 2 - w.im ^ 2) = 0 := by
  constructor
  · rintro ⟨n, h⟩
    have := im_pow_four w
    rw [h, Zsqrtd.im_intCast] at this
    omega
  · intro h
    exact ⟨(w ^ 4).re, Zsqrtd.ext (by simp) (by simp [im_pow_four, h])⟩

private theorem eq_zero_of_sq_eq_three_mul_sq {a b : ℤ} (h : a ^ 2 = 3 * b ^ 2) : b = 0 := by
  by_contra hb
  obtain ⟨k, rfl⟩ : b ∣ a := (Int.pow_dvd_pow_iff two_ne_zero).mp ⟨3, by rw [h]; ring⟩
  have hk : k ^ 2 = 3 := by
    have : b ^ 2 * (k ^ 2 - 3) = 0 := by linear_combination h
    have := (mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hb)
    omega
  have h₁ : k < 2 := by nlinarith
  have h₂ : -2 < k := by nlinarith
  interval_cases k <;> omega

/-- The argument of a nonzero Gaussian integer `w` is a rational multiple of `π` if and only if
`w ^ 4` is a rational integer. -/
private theorem arg_rational_iff {w : GaussianInt} (hw : w ≠ 0) :
    (∃ r : ℚ, Complex.arg w = r * π) ↔ ∃ n : ℤ, w ^ 4 = n := by
  have hw' : (w : ℂ) ≠ 0 := fun h => hw (GaussianInt.toComplex_eq_zero.mp h)
  have hN : (0 : ℝ) < ‖(w : ℂ)‖ := norm_pos_iff.mpr hw'
  have hc : ‖(w : ℂ)‖ * Real.cos (Complex.arg w) = w.re := by
    rw [Complex.norm_mul_cos_arg, GaussianInt.intCast_re]
  have hs : ‖(w : ℂ)‖ * Real.sin (Complex.arg w) = w.im := by
    rw [Complex.norm_mul_sin_arg, GaussianInt.intCast_im]
  have hsq : ‖(w : ℂ)‖ ^ 2 = (w.re : ℝ) ^ 2 + (w.im : ℝ) ^ 2 := by
    rw [← hc, ← hs]
    linear_combination -(‖(w : ℂ)‖ ^ 2) * Real.sin_sq_add_cos_sq (Complex.arg w)
  have hpos : (0 : ℝ) < (w.re : ℝ) ^ 2 + (w.im : ℝ) ^ 2 := hsq ▸ pow_pos hN 2
  rw [pow_four_eq_intCast_iff]
  constructor
  · rintro ⟨r, hr⟩
    have h2 : ((w.re : ℝ) ^ 2 + (w.im : ℝ) ^ 2) * Real.cos (2 * Complex.arg w)
        = (w.re : ℝ) ^ 2 - (w.im : ℝ) ^ 2 := by
      rw [Real.cos_two_mul', ← hsq, ← hc, ← hs]
      ring
    have hcos := niven (θ := 2 * Complex.arg w) ⟨2 * r, by rw [hr]; push_cast; ring⟩
      ⟨((w.re : ℚ) ^ 2 - (w.im : ℚ) ^ 2) / ((w.re : ℚ) ^ 2 + (w.im : ℚ) ^ 2), by
        push_cast
        rw [eq_div_iff hpos.ne', mul_comm]
        exact h2⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcos
    rcases hcos with h | h | h | h | h <;> rw [h] at h2
    · have : w.re ^ 2 = 0 := by exact_mod_cast (by linarith : (w.re : ℝ) ^ 2 = 0)
      simp [pow_eq_zero_iff two_ne_zero |>.mp this]
    · have : w.im ^ 2 = 3 * w.re ^ 2 := by
        exact_mod_cast (by linarith : (w.im : ℝ) ^ 2 = 3 * (w.re : ℝ) ^ 2)
      simp [eq_zero_of_sq_eq_three_mul_sq this]
    · have : w.re ^ 2 - w.im ^ 2 = 0 := by
        exact_mod_cast (by linarith : (w.re : ℝ) ^ 2 - (w.im : ℝ) ^ 2 = 0)
      simp [this]
    · have : w.re ^ 2 = 3 * w.im ^ 2 := by
        exact_mod_cast (by linarith : (w.re : ℝ) ^ 2 = 3 * (w.im : ℝ) ^ 2)
      simp [eq_zero_of_sq_eq_three_mul_sq this]
    · have : w.im ^ 2 = 0 := by exact_mod_cast (by linarith : (w.im : ℝ) ^ 2 = 0)
      simp [pow_eq_zero_iff two_ne_zero |>.mp this]
  · intro h
    have h4 : Real.sin (4 * Complex.arg w) = 0 := by
      have e : ‖(w : ℂ)‖ ^ 4 * Real.sin (4 * Complex.arg w)
          = 4 * ((w.re : ℝ) * w.im * ((w.re : ℝ) ^ 2 - (w.im : ℝ) ^ 2)) := by
        rw [show 4 * Complex.arg w = 2 * (2 * Complex.arg w) by ring, Real.sin_two_mul,
          Real.sin_two_mul, Real.cos_two_mul', ← hc, ← hs]
        ring
      rw [show (w.re : ℝ) * w.im * ((w.re : ℝ) ^ 2 - (w.im : ℝ) ^ 2) = 0 by exact_mod_cast h,
        mul_zero] at e
      exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero 4 hN.ne')
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp h4
    exact ⟨n / 4, by push_cast; linarith⟩

/-! ### The Gaussian integer attached to an integer vector -/

private noncomputable def conjProd {ι : Type*} (z : ι → GaussianInt) (e : ι →₀ ℤ) : GaussianInt :=
  e.prod fun j m => z j ^ m.toNat * star (z j) ^ (-m).toNat

private theorem factor_ne_zero {w : GaussianInt} (hw : w ≠ 0) (m : ℤ) :
    w ^ m.toNat * star w ^ (-m).toNat ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ hw) (pow_ne_zero _ (star_ne_zero.mpr hw))

private theorem conjProd_ne_zero {ι : Type*} {z : ι → GaussianInt} (hz : ∀ j, z j ≠ 0)
    (e : ι →₀ ℤ) : conjProd z e ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ => factor_ne_zero (hz j) _

private theorem arg_factor (w : GaussianInt) (m : ℤ) :
    (Complex.arg ((w ^ m.toNat * star w ^ (-m).toNat : GaussianInt) : ℂ) : Real.Angle)
      = ((m * Complex.arg w : ℝ) : Real.Angle) := by
  have h (m : ℤ) : ((m * Complex.arg w : ℝ) : Real.Angle) = m • (Complex.arg w : Real.Angle) := by
    rw [← zsmul_eq_mul, Real.Angle.coe_zsmul]
  rw [h]
  obtain ⟨k, rfl | rfl⟩ := m.eq_nat_or_neg <;> simp [Complex.arg_pow_coe_angle]

/-- The argument is additive modulo `2π`. -/
private theorem arg_conjProd {ι : Type*} {z : ι → GaussianInt} (hz : ∀ j, z j ≠ 0) (e : ι →₀ ℤ) :
    (Complex.arg (conjProd z e : ℂ) : Real.Angle)
      = ((e.sum fun j m => m * Complex.arg (z j) : ℝ) : Real.Angle) := by
  classical
  unfold conjProd Finsupp.prod Finsupp.sum
  induction e.support using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, GaussianInt.toComplex_mul,
      Complex.arg_mul_coe_angle, ih, arg_factor, Real.Angle.coe_add]
    · exact fun h => factor_ne_zero (hz j) _ (GaussianInt.toComplex_eq_zero.mp h)
    · exact fun h => Finset.prod_ne_zero_iff.mpr (fun i _ => factor_ne_zero (hz i) (e i))
        (GaussianInt.toComplex_eq_zero.mp h)

/-- An integer combination of the numbers `arg (z j) / π` is rational if and only if the fourth
power of the attached Gaussian integer is a rational integer. -/
private theorem combination_rational_iff {ι : Type*} {z : ι → GaussianInt} (hz : ∀ j, z j ≠ 0)
    (e : ι →₀ ℤ) :
    (∃ r : ℚ, Finsupp.linearCombination ℤ (fun j => Complex.arg (z j) / π) e = r) ↔
      ∃ n : ℤ, conjProd z e ^ 4 = n := by
  rw [← arg_rational_iff (conjProd_ne_zero hz e)]
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp (arg_conjProd hz e)
  have hsum : Finsupp.linearCombination ℤ (fun j => Complex.arg (z j) / π) e * π
      = e.sum fun j m => m * Complex.arg (z j) := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum_mul]
    refine Finsupp.sum_congr fun j _ => ?_
    rw [zsmul_eq_mul, mul_assoc, div_mul_cancel₀ _ Real.pi_ne_zero]
  rw [← hsum] at hk
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨r + 2 * k, by push_cast; rw [hr] at hk; linarith⟩
  · rintro ⟨r, hr⟩
    refine ⟨r - 2 * k, mul_right_cancel₀ Real.pi_ne_zero ?_⟩
    push_cast
    rw [hr] at hk
    linarith

/-- Clearing denominators: `1` and the family `x` are independent over `ℚ` if and only if no nonzero
integer combination of `x` is rational. -/
private theorem linearIndependent_one_iff {ι : Type*} (x : ι → ℝ) :
    LinearIndependent ℚ (fun o : Option ι => o.elim 1 x) ↔
      ¬ ∃ e : ι →₀ ℤ, e ≠ 0 ∧ ∃ r : ℚ, Finsupp.linearCombination ℤ x e = r := by
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ, linearIndependent_iff]
  constructor
  · rintro h ⟨e, he, r, hr⟩
    have key := h (Finsupp.single none (-r.num) + Finsupp.mapDomain some ((r.den : ℤ) • e)) (by
      rw [map_add, Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_single, map_smul]
      change -r.num • (1 : ℝ) + (r.den : ℤ) • Finsupp.linearCombination ℤ x e = 0
      have hd : ((r.den : ℤ) : ℝ) * (r : ℝ) = r.num := by exact_mod_cast r.den_mul_eq_num
      rw [hr, zsmul_eq_mul, zsmul_eq_mul, hd]
      push_cast
      ring)
    refine he (Finsupp.ext fun j => ?_)
    have := DFunLike.congr_fun key (some j)
    rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective (Option.some_injective ι)] at this
    simpa using this
  · intro h l hl
    rw [Finsupp.linearCombination_option] at hl
    change l none • (1 : ℝ) + Finsupp.linearCombination ℤ x l.some = 0 at hl
    have hs : l.some = 0 := by
      by_contra hne
      refine h ⟨l.some, hne, -l none, ?_⟩
      push_cast
      rw [zsmul_eq_mul, mul_one] at hl
      linarith
    rw [hs, map_zero, add_zero, zsmul_eq_mul, mul_one, Int.cast_eq_zero] at hl
    ext (_ | j)
    · exact hl
    · exact DFunLike.congr_fun hs j

/-- For Gaussian integers `z j`, the real numbers `1` and `arg (z j) / π` are linearly independent
over `ℚ` if and only if there is no nonzero integer vector `e` for which the fourth power of
`∏_{e j > 0} z j ^ e j * ∏_{e j < 0} conj (z j) ^ (-e j)` is a rational integer. The index type is
arbitrary and `e` has finite support. With `arg 0 = 0` no `z j` has to be nonzero: if some `z j` is
zero, both sides are false. -/
theorem linearIndependent_arg_div_pi_iff {ι : Type*} (z : ι → GaussianInt) :
    LinearIndependent ℚ (fun o : Option ι => o.elim (1 : ℝ) fun j => Complex.arg (z j) / π) ↔
      ¬ ∃ e : ι →₀ ℤ, e ≠ 0 ∧ ∃ n : ℤ,
        (e.prod fun j m => z j ^ m.toNat * star (z j) ^ (-m).toNat) ^ 4 = n := by
  by_cases hz : ∀ j, z j ≠ 0
  · rw [linearIndependent_one_iff]
    exact not_congr (exists_congr fun e => and_congr_right fun _ => combination_rational_iff hz e)
  · obtain ⟨j, hj⟩ := not_forall_not.mp hz
    refine iff_of_false (fun h => h.ne_zero (some j) (by simp [hj])) (not_not_intro ?_)
    exact ⟨Finsupp.single j 1, by simp, 0, by simp [Finsupp.prod_single_index, hj]⟩

/-! ### Gaussian primes -/

private theorem pow_four_eq_one {c : GaussianInt} (hc : c.norm = 1) : c ^ 4 = 1 := by
  rw [Zsqrtd.norm_def] at hc
  have h₁ : c.re ≤ 1 := by nlinarith [mul_self_nonneg c.im]
  have h₂ : -1 ≤ c.re := by nlinarith [mul_self_nonneg c.im]
  have h₃ : c.im ≤ 1 := by nlinarith [mul_self_nonneg c.re]
  have h₄ : -1 ≤ c.im := by nlinarith [mul_self_nonneg c.re]
  obtain ⟨a, b⟩ := c
  dsimp only at *
  interval_cases a <;> interval_cases b <;> first | omega | decide

/-- A Gaussian integer divided by another of the same norm has fourth power `1`. -/
private theorem pow_four_eq_of_dvd {a b : GaussianInt} (ha : a ≠ 0) (h : a ∣ b)
    (hn : a.norm = b.norm) : a ^ 4 = b ^ 4 := by
  obtain ⟨c, rfl⟩ := h
  have hc : c.norm = 1 := by
    rw [Zsqrtd.norm_mul] at hn
    have h0 : a.norm ≠ 0 := fun h => ha (GaussianInt.norm_eq_zero.mp h)
    exact mul_left_cancel₀ h0 (by rw [← hn, mul_one])
  rw [mul_pow, pow_four_eq_one hc, mul_one]

/-- The norm of a Gaussian prime is a rational prime `p`, or the prime is, up to a unit, a rational
integer. -/
private theorem norm_prime_or_pow_four {q : GaussianInt} (hq : Prime q) :
    (∃ p : ℕ, p.Prime ∧ q.norm = p) ∨ ∃ n : ℤ, q ^ 4 = n := by
  have hN : ((q.norm.natAbs : ℕ) : GaussianInt) = q * star q := by
    rw [← Zsqrtd.norm_eq_mul_conj, ← GaussianInt.abs_natCast_norm q]
    simp
  obtain ⟨p, hp, hqp⟩ : ∃ p : ℕ, p.Prime ∧ q ∣ (p : GaussianInt) := by
    have hd : q ∣ ((q.norm.natAbs.primeFactorsList.map (Nat.cast : ℕ → GaussianInt)).prod) := by
      rw [← Nat.cast_list_prod, Nat.prod_primeFactorsList, hN]
      · exact dvd_mul_right _ _
      · exact Int.natAbs_ne_zero.mpr fun h => hq.ne_zero (GaussianInt.norm_eq_zero.mp h)
    obtain ⟨a, ha, hqa⟩ := (Prime.dvd_prod_iff hq).mp hd
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    exact ⟨p, Nat.prime_of_mem_primeFactorsList hp, hqa⟩
  obtain ⟨c, hc⟩ := id hqp
  have hn : q.norm.natAbs * c.norm.natAbs = p ^ 2 := by
    rw [← Int.natAbs_mul, ← Zsqrtd.norm_mul, ← hc, Zsqrtd.norm_natCast, Int.natAbs_mul,
      Int.natAbs_natCast, sq]
  obtain ⟨i, hi, hqi⟩ := (Nat.dvd_prime_pow hp).mp ⟨_, hn.symm⟩
  interval_cases i
  · exact absurd (Zsqrtd.norm_eq_one_iff.mp (by simpa using hqi)) hq.not_isUnit
  · exact .inl ⟨p, hp, by rw [← GaussianInt.abs_natCast_norm q, hqi, pow_one]⟩
  · refine .inr ⟨(p : ℤ) ^ 4, ?_⟩
    rw [pow_four_eq_of_dvd hq.ne_zero hqp]
    · push_cast
      rfl
    · rw [← GaussianInt.abs_natCast_norm q, hqi, Zsqrtd.norm_natCast]
      push_cast
      ring

/-- A Gaussian integer whose norm is a prime congruent to `1` modulo `4` does not divide its
conjugate. -/
private theorem not_dvd_star {q : GaussianInt} {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (hn : q.norm = p) : ¬ q ∣ star q := by
  intro h
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [Zsqrtd.norm_zero] at hn
    exact hp.ne_zero (by exact_mod_cast hn.symm)
  have h4 : q ^ 4 = star q ^ 4 := pow_four_eq_of_dvd hq0 h (Zsqrtd.norm_conj q).symm
  have him : (q ^ 4).im = 0 := by
    have := congrArg Zsqrtd.im h4
    rw [← star_pow, Zsqrtd.im_star] at this
    omega
  rw [im_pow_four] at him
  rw [Zsqrtd.norm_def] at hn
  have hsq (a : ℤ) (ha : a * a = p) : False :=
    (Nat.prime_iff_prime_int.mp hp).not_isSquare ⟨a, ha.symm⟩
  rcases mul_eq_zero.mp ((mul_eq_zero.mp him).resolve_left (by norm_num)) with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact hsq q.im (by rw [h] at hn; linarith)
    · exact hsq q.re (by rw [h] at hn; linarith)
  · have : (p : ℤ) = 2 * (q.re * q.re) := by linarith
    omega

private theorem conjProd_pair {ι : Type*} (z : ι → GaussianInt) {i j : ι} (hij : i ≠ j) (b : ℤ) :
    conjProd z (Finsupp.single i 1 + Finsupp.single j b)
      = z i * (z j ^ b.toNat * star (z j) ^ (-b).toNat) := by
  classical
  unfold conjProd
  rw [Finsupp.prod_add_index_of_disjoint, Finsupp.prod_single_index (by simp),
    Finsupp.prod_single_index (by simp)]
  · simp
  · exact Finset.disjoint_of_subset_left Finsupp.support_single_subset
      (Finset.disjoint_of_subset_right Finsupp.support_single_subset (by simpa using hij))

private theorem conjProd_neg {ι : Type*} (z : ι → GaussianInt) (e : ι →₀ ℤ) :
    conjProd z (-e) = star (conjProd z e) := by
  unfold conjProd
  rw [Finsupp.prod_neg_index (by simp), Finsupp.prod, Finsupp.prod, star_prod]
  exact Finset.prod_congr rfl fun j _ => by
    rw [star_mul', star_pow, star_pow, star_star, neg_neg, mul_comm]

private theorem pair_ne_zero {ι : Type*} {i j : ι} (hij : i ≠ j) (b : ℤ) :
    Finsupp.single i (1 : ℤ) + Finsupp.single j b ≠ 0 := fun h => by
  have := DFunLike.congr_fun h i
  simp [hij.symm] at this

/-- Unique factorization: if the norms are distinct primes congruent to `1` modulo `4`, a relation
has no positive exponent, because the prime `q j` would divide both the product and its
conjugate. -/
private theorem not_pos_of_relation {ι : Type*} {q : ι → GaussianInt} (hq : ∀ j, Prime (q j))
    (hp : ∀ j, ∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ (q j).norm = p)
    (hinj : Function.Injective fun j => (q j).norm) {e : ι →₀ ℤ} {n : ℤ}
    (hn : conjProd q e ^ 4 = n) (j : ι) : ¬ 0 < e j := by
  intro hj
  have hd : q j ∣ conjProd q e :=
    (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _).trans
      (Finset.dvd_prod_of_mem (fun i => q i ^ (e i).toNat * star (q i) ^ (-e i).toNat)
        (Finsupp.mem_support_iff.mpr hj.ne'))
  have hs : star (conjProd q e) ^ 4 = conjProd q e ^ 4 := by
    rw [← star_pow, hn, star_intCast]
  have hd' : q j ∣ conjProd q (-e) := by
    rw [conjProd_neg]
    exact (hq j).dvd_of_dvd_pow (hs ▸ dvd_pow hd four_ne_zero)
  obtain ⟨i, -, hi⟩ := (Prime.dvd_finsetProd_iff (hq j) _).mp hd'
  obtain ⟨p, hpp, hp4, hpn⟩ := hp j
  have same {w : GaussianInt} (hw : w.norm = (q i).norm) (h : q j ∣ w) : j = i := by
    obtain ⟨r, hrp, -, hrn⟩ := hp i
    have hpr : (p : ℤ) ∣ r := by
      rw [← hpn, ← hrn, ← hw]
      exact map_dvd Zsqrtd.normMonoidHom h
    refine hinj ?_
    change (q j).norm = (q i).norm
    rw [hpn, hrn, (Nat.prime_dvd_prime_iff_eq hpp hrp).mp (Int.natCast_dvd_natCast.mp hpr)]
  rcases (hq j).dvd_or_dvd hi with h | h
  · obtain rfl := same rfl ((hq j).dvd_of_dvd_pow h)
    rw [Finsupp.neg_apply, Int.toNat_of_nonpos (by omega), pow_zero] at h
    exact (hq j).not_isUnit (isUnit_of_dvd_one h)
  · have h := (hq j).dvd_of_dvd_pow h
    obtain rfl := same (Zsqrtd.norm_conj _) h
    exact not_dvd_star hpp hp4 hpn h

private theorem mod_four_eq_one {w : GaussianInt} {p : ℕ} (hp : p.Prime) (hn : w.norm = p)
    (h : w.re * w.im * (w.re ^ 2 - w.im ^ 2) ≠ 0) : p % 4 = 1 := by
  rw [Zsqrtd.norm_def] at hn
  have sq_mod (a : ℤ) : ∃ k : ℤ, a * a = 4 * k ∨ a * a = 4 * k + 1 := by
    rcases Int.even_or_odd' a with ⟨k, rfl | rfl⟩
    · exact ⟨k * k, .inl (by ring)⟩
    · exact ⟨k * k + k, .inr (by ring)⟩
  have h2 : p ≠ 2 := by
    rintro rfl
    have h₁ : w.re ^ 2 ≤ 2 := by push_cast at hn; nlinarith [mul_self_nonneg w.im]
    have h₂ : w.im ^ 2 = 2 - w.re ^ 2 := by push_cast at hn; linarith
    have h₃ : w.re ≤ 1 := by nlinarith
    have h₄ : -1 ≤ w.re := by nlinarith
    rw [h₂] at h
    have h₅ : w.re ≠ 0 := fun h0 => h (by rw [h0]; ring)
    have : w.re = 1 ∨ w.re = -1 := by omega
    rcases this with h0 | h0 <;> exact h (by rw [h0]; ring)
  have hodd := hp.eq_two_or_odd.resolve_left h2
  obtain ⟨k, hk⟩ := sq_mod w.re
  obtain ⟨l, hl⟩ := sq_mod w.im
  have hn' : w.re * w.re + w.im * w.im = p := by linarith
  omega

/-- For Gaussian primes `q j`, the real numbers `1` and `arg (q j) / π` are linearly independent
over `ℚ` if and only if every norm is a rational prime congruent to `1` modulo `4` and the norms are
pairwise distinct. The index type is arbitrary. -/
theorem linearIndependent_arg_prime_div_pi_iff {ι : Type*} (q : ι → GaussianInt)
    (hq : ∀ j, Prime (q j)) :
    LinearIndependent ℚ (fun o : Option ι => o.elim (1 : ℝ) fun j => Complex.arg (q j) / π) ↔
      (∀ j, ∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ (q j).norm = p) ∧
        Function.Injective fun j => (q j).norm := by
  classical
  have hz j : q j ≠ 0 := (hq j).ne_zero
  rw [linearIndependent_arg_div_pi_iff q]
  change (¬ ∃ e : ι →₀ ℤ, e ≠ 0 ∧ ∃ n : ℤ, conjProd q e ^ 4 = n) ↔ _
  constructor
  · intro h
    refine ⟨fun j => ?_, fun i j (hij : (q i).norm = (q j).norm) => ?_⟩
    · have h4 : ¬ ∃ n : ℤ, q j ^ 4 = n := fun ⟨n, hn⟩ =>
        h ⟨Finsupp.single j 1, by simp, n, by
          rw [conjProd, Finsupp.prod_single_index (by simp)]
          simpa using hn⟩
      obtain ⟨p, hp, hn⟩ := (norm_prime_or_pow_four (hq j)).resolve_right h4
      exact ⟨p, hp, mod_four_eq_one hp hn (mt (pow_four_eq_intCast_iff _).mpr h4), hn⟩
    · by_contra hne
      have hN : q j ^ 4 * star (q j) ^ 4 = (((q j).norm ^ 4 : ℤ) : GaussianInt) := by
        rw [← mul_pow, ← Zsqrtd.norm_eq_mul_conj]
        push_cast
        rfl
      have hd : q i ∣ q j * star (q j) := by
        rw [← Zsqrtd.norm_eq_mul_conj, ← hij, Zsqrtd.norm_eq_mul_conj]
        exact dvd_mul_right _ _
      rcases (hq i).dvd_or_dvd hd with hd | hd
      · refine h ⟨_, pair_ne_zero hne (-1), (q j).norm ^ 4, ?_⟩
        rw [conjProd_pair q hne, mul_pow, pow_four_eq_of_dvd (hz i) hd hij, ← hN]
        simp
      · refine h ⟨_, pair_ne_zero hne 1, (q j).norm ^ 4, ?_⟩
        rw [conjProd_pair q hne, mul_pow,
          pow_four_eq_of_dvd (hz i) hd (hij.trans (Zsqrtd.norm_conj _).symm), ← hN, mul_comm]
        simp
  · rintro ⟨hp, hinj⟩ ⟨e, he, n, hn⟩
    refine he (Finsupp.ext fun j => le_antisymm ?_ ?_)
    · exact not_lt.mp (not_pos_of_relation hq hp hinj hn j)
    · have hn' : conjProd q (-e) ^ 4 = n := by
        rw [conjProd_neg, ← star_pow, hn, star_intCast]
      have := not_pos_of_relation hq hp hinj hn' j
      rw [Finsupp.neg_apply] at this
      simpa using this

end D5.S3.Arith.DiophantineApproximation.GaussianArgumentIndependence
