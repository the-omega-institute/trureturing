/- GID: D5/S3/Geometry/FixedCarrierGramRank/Upper
   generality: G
   mirror-B: D5/B/S3/Geometry/FixedCarrierGramRank/Upper
   mirror-E: none(waiver:exact-symbolic-construction)
   anchors: []
   utility: none
   digest: Classify rank-five rational readings with a common zero on the fixed carrier. -/

module

import OmegaBuild.Commands
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import D5.S3.Geometry.FixedCarrierGramRank.Rotation
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Star.Real
meta import Mathlib.Tactic.FieldSimp
meta import Mathlib.Tactic.FinCases
meta import Mathlib.Tactic.FunProp
meta import Mathlib.Tactic.Linarith
meta import Mathlib.Tactic.LinearCombination
meta import Mathlib.Tactic.NormNum
meta import Mathlib.Tactic.Positivity
meta import Mathlib.Tactic.Ring
meta import Mathlib.Tactic.Push

/-!
Omega original.

Rational kernels with a uniform finite Gram-rank budget and a ring-valued reflected Gram
identity. Rank-five witnesses on `ZMod 6 × ℤ` realize all three prescribed rational readings.
-/

compile_only_with_mathlib

set_option autoImplicit false

public section

namespace Omega.Geometry.FixedCarrierGramRank

open QuadraticAlgebra
open scoped BigOperators Matrix

/-- The fixed additive carrier for the three prescribed readings. -/
abbrev Carrier := ZMod 6 × ℤ

/-- A normalized, separating, translation-invariant rational kernel with values in `[0, 1]`.
Every finite sample has a positive semidefinite real Gram matrix of rank at most `bound`. -/
structure IsGramKernel {G : Type*} [Add G] (bound : ℕ) (K : G → G → ℚ) : Prop where
  symmetric : ∀ x y, K x y = K y x
  translate : ∀ x y h, K (x + h) (y + h) = K x y
  normalized : ∀ x, K x x = 1
  bounds : ∀ x y, 0 ≤ K x y ∧ K x y ≤ 1
  separates : ∀ x y, K x y = 1 → x = y
  psd : ∀ n (p : Fin n → G), (Matrix.of fun j k => (K (p j) (p k) : ℝ)).PosSemidef
  rank : ∀ n (p : Fin n → G), (Matrix.of fun j k => (K (p j) (p k) : ℝ)).rank ≤ bound

/-- A kernel as above which attains zero. -/
structure IsGramKernelWithZero {G : Type*} [Add G] (bound : ℕ) (K : G → G → ℚ)
    extends IsGramKernel bound K where
  attained_zero : ∃ x y, K x y = 0

/-- The Gram quadratic form on a finite sample. -/
@[expose] def gramQuadratic {G R : Type*} [AddCommMonoid R] [Mul R] {n : ℕ}
    (K : G → G → R) (p : Fin n → G) (a : Fin n → R) : R :=
  ∑ i, a i * ∑ j, K (p i) (p j) * a j

/-- On `0, g, h, g - h` with coefficients `1, -1, -c, c`, simultaneous translation
fixes the diagonal at `K 0 0`, and the off-diagonal contributions use both orientations. -/
theorem reflected_gram_quadratic {G : Type*} [AddCommGroup G] {R : Type*} [CommRing R]
    {K : G → G → R} (htrans : ∀ x y z, K (x + z) (y + z) = K x y)
    (g h : G) (c : R) :
    gramQuadratic K ![0, g, h, g - h] ![1, -1, -c, c] =
      2 * K 0 0 - (K 0 g + K g 0) - 2 * c * ((K 0 h - K g h) + (K h 0 - K h g)) +
        c ^ 2 * (2 * K 0 0 - (K 0 (g - h - h) + K (g - h - h) 0)) := by
  have diag (x : G) : K x x = K 0 0 := by simpa using htrans 0 0 x
  have shift (x : G) : h + (x - h) = x := by rw [add_comm, sub_add_cancel]
  have h₁ : K 0 (g - h) = K h g := by
    simpa [sub_eq_add_neg] using htrans h g (-h)
  have h₂ : K (g - h) 0 = K g h := by
    simpa [sub_eq_add_neg] using htrans g h (-h)
  have h₃ : K g (g - h) = K h 0 := by simpa [shift] using htrans h 0 (g - h)
  have h₄ : K (g - h) g = K 0 h := by simpa [shift] using htrans 0 h (g - h)
  have h₅ : K h (g - h) = K 0 (g - h - h) := by
    simpa [sub_eq_add_neg] using (htrans h (g - h) (-h)).symm
  have h₆ : K (g - h) h = K (g - h - h) 0 := by
    simpa [sub_eq_add_neg] using (htrans (g - h) h (-h)).symm
  simp only [gramQuadratic, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ, add_zero, diag, h₁, h₂, h₃, h₄, h₅, h₆]
  ring

/-- A normalized symmetric kernel satisfies the reflected contrast bound whenever its reflected
Gram form is nonnegative for every scalar coefficient on this four-point sample. -/
theorem reflected_contrast_bound {G : Type*} [AddCommGroup G]
    {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {K : G → G → R}
    (g h : G) (hsymm : ∀ x y, K x y = K y x)
    (htrans : ∀ x y z, K (x + z) (y + z) = K x y) (hnorm : K 0 0 = 1)
    (hpos : ∀ c : R, 0 ≤ gramQuadratic K ![0, g, h, g - h] ![1, -1, -c, c]) :
    (K 0 h - K g h) ^ 2 ≤ (1 - K 0 g) * (1 - K 0 (g - h - h)) := by
  let t := K 0 g
  let d := K 0 h - K g h
  let s := K 0 (g - h - h)
  have hpoly (c : R) : 0 ≤ (1 - s) * (c * c) + (-2 * d) * c + (1 - t) := by
    have hc := hpos c
    rw [reflected_gram_quadratic htrans, hnorm, hsymm g 0, hsymm h 0, hsymm h g,
      hsymm (g - h - h) 0] at hc
    change 0 ≤ 2 * 1 - (t + t) - 2 * c * (d + d) + c ^ 2 * (2 * 1 - (s + s)) at hc
    linarith only [hc]
  have hdisc := discrim_le_zero hpoly
  change d ^ 2 ≤ (1 - t) * (1 - s)
  unfold discrim at hdisc
  linarith only [hdisc]


private def tensorKernel (r : ℚ) (x y : Carrier) : ℚ :=
  (1 + cyclicRe (x.1 - y.1) * (angle r (x.2 - y.2)).re) / 2

@[simp] private theorem tensorKernel_self (r : ℚ) (x : Carrier) : tensorKernel r x x = 1 := by
  simp [tensorKernel, cyclicRe, re_one]

@[simp] private theorem tensorKernel_zero (r : ℚ) : tensorKernel r (3, 0) (0, 0) = 0 := by
  norm_num [tensorKernel, cyclicRe, re_one]

private theorem tensorKernel_translate (r : ℚ) (x y h : Carrier) :
    tensorKernel r (x + h) (y + h) = tensorKernel r x y := by
  simp [tensorKernel]

private theorem tensorKernel_symm (r : ℚ) (x y : Carrier) :
    tensorKernel r x y = tensorKernel r y x := by
  simp only [tensorKernel, cyclic_re_sub, angle_re_sub]
  ring

private theorem tensorKernel_bounds {r : ℚ} (hr : 0 ≤ 1 - r ^ 2) (x y : Carrier) :
    0 ≤ tensorKernel r x y ∧ tensorKernel r x y ≤ 1 := by
  have h : |cyclicRe (x.1 - y.1) * (angle r (x.2 - y.2)).re| ≤ 1 := by
    rw [abs_mul]
    calc
      _ ≤ 1 * |(angle r (x.2 - y.2)).re| :=
        mul_le_mul_of_nonneg_right (cyclic_bound _) (abs_nonneg _)
      _ ≤ 1 := by
        rw [one_mul]
        exact plane_re_bound hr (turn r ^ (x.2 - y.2))
  obtain ⟨hl, hu⟩ := abs_le.mp h
  unfold tensorKernel
  constructor <;> linarith only [hl, hu]

private theorem tensorKernel_separates {r : ℚ} (hr : Admissible r) {x y : Carrier}
    (h : tensorKernel r x y = 1) : x = y := by
  have hprod : cyclicRe (x.1 - y.1) * (angle r (x.2 - y.2)).re = 1 := by
    unfold tensorKernel at h
    linarith only [h]
  have hlag : x.2 - y.2 = 0 := by
    by_contra hn
    have habs := angle_re_strict hr hn
    have hle := mul_le_mul_of_nonneg_right (cyclic_bound (x.1 - y.1))
      (abs_nonneg ((angle r (x.2 - y.2)).re))
    rw [one_mul, ← abs_mul, hprod, abs_one] at hle
    exact (not_lt_of_ge hle) habs
  simp only [hlag, angle_zero, re_one, mul_one] at hprod
  exact Prod.ext (sub_eq_zero.mp ((cyclic_re_one _).mp hprod)) (sub_eq_zero.mp hlag)

/-- The stereographic parametrization preserves the Eisenstein norm. -/
private theorem conic_param (r : ℚ) :
    ((1 - 3 * r^2) / (1 + 3 * r^2))^2 + 3 * (2*r / (1 + 3 * r^2))^2 = 1 := by
  have h : (1 + 3 * r^2 : ℚ) ≠ 0 := ne_of_gt (by positivity)
  field_simp
  ring

/-- The rational phase parametrization meets every open subinterval of (-1,1). -/
private theorem conic_dense {l u : ℚ} (hl : -1 < l) (hu : u < 1) (hlu : l < u) :
    ∃ a b : ℚ, l < a ∧ a < u ∧ a^2 + 3*b^2 = 1 := by
  let f (r : ℝ) := (1 - 3*r^2) / (1 + 3*r^2)
  let midpoint : ℝ := ((l : ℝ) + (u : ℝ))/2
  have hl' : (-1 : ℝ) < l := by exact_mod_cast hl
  have hu' : (u : ℝ) < 1 := by exact_mod_cast hu
  have hlu' : (l : ℝ) < u := by exact_mod_cast hlu
  have hmidlo : -1 < midpoint := by dsimp [midpoint]; linarith
  have hmidhi : midpoint < 1 := by dsimp [midpoint]; linarith
  let r := √((1-midpoint)/(3*(1+midpoint)))
  have hplus : 0 < 1 + midpoint := by linarith
  have hden : 0 < 3*(1+midpoint) := by linarith
  have hr : r^2 = (1-midpoint)/(3*(1+midpoint)) := by
    exact Real.sq_sqrt (div_nonneg (by linarith) hden.le)
  have hf : f r = midpoint := by
    dsimp [f]
    have hpos : 0 < 1 + 3*r^2 := by positivity
    apply (div_eq_iff (ne_of_gt hpos)).mpr
    rw [hr]
    field_simp [hplus.ne']
    ring
  have hc : Continuous f := by
    unfold f
    exact (by fun_prop : Continuous (fun s : ℝ => 1 - 3*s^2)).div
      (by fun_prop) (fun s => ne_of_gt (by positivity))
  have hop : IsOpen {s : ℝ | (l : ℝ) < f s ∧ f s < (u : ℝ)} :=
    (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)
  have hrmem : r ∈ {s : ℝ | (l : ℝ) < f s ∧ f s < (u : ℝ)} := by
    change (l : ℝ) < f r ∧ f r < (u : ℝ)
    rw [hf]
    dsimp [midpoint]
    constructor <;> linarith
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hop r hrmem
  obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (show r-ε < r+ε by linarith)
  have hqmem := hsub (show (q : ℝ) ∈ Metric.ball r ε by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith)
  change (l : ℝ) < f (q : ℝ) ∧ f (q : ℝ) < (u : ℝ) at hqmem
  let a := (1-3*q^2)/(1+3*q^2)
  have ha : (a : ℝ) = f (q : ℝ) := by dsimp [a, f]; push_cast; rfl
  rw [← ha] at hqmem
  exact ⟨a, 2*q/(1+3*q^2), by exact_mod_cast hqmem.1, by exact_mod_cast hqmem.2, conic_param q⟩

private theorem conic_dense_avoiding (S : Finset ℚ) {l u : ℚ}
    (hl : -1 < l) (hu : u < 1) (hlu : l < u) :
    ∃ a b : ℚ, l < a ∧ a < u ∧ a ∉ S ∧ a^2 + 3*b^2 = 1 := by
  classical
  induction S using Finset.induction_on generalizing l u with
  | empty =>
    obtain ⟨a, b, hla, hau, hab⟩ := conic_dense hl hu hlu
    exact ⟨a, b, hla, hau, Finset.notMem_empty a, hab⟩
  | insert e S _ ih =>
    by_cases he : l < e
    · obtain ⟨a, b, hla, hau, hmem, hab⟩ :=
        ih hl ((min_le_left u e).trans_lt hu) (lt_min hlu he)
      exact ⟨a, b, hla, hau.trans_le (min_le_left u e),
        fun h => (Finset.mem_insert.mp h).elim (hau.trans_le (min_le_right u e)).ne hmem, hab⟩
    · obtain ⟨a, b, hla, hau, hmem, hab⟩ := ih hl hu hlu
      exact ⟨a, b, hla, hau,
        fun h => (Finset.mem_insert.mp h).elim ((le_of_not_gt he).trans_lt hla).ne' hmem, hab⟩

/-- The window for the real part of the phase is nonempty and contained in (-1,1). -/
private theorem strict_window {t d : ℚ} (ht : 0 < t) (hs : t + d ^ 2 < 1) :
    -1 < t / (1 - d) - 1 ∧ t / (1 - d) - 1 < 1 - t / (1 + d) ∧
      1 - t / (1 + d) < 1 := by
  have hlo : 0 < 1 - d := by nlinarith
  have hhi : 0 < 1 + d := by nlinarith
  refine ⟨by linarith [div_pos ht hlo], ?_, by linarith [div_pos ht hhi]⟩
  have heq : t / (1 - d) + t / (1 + d) = (2 * t) / (1 - d ^ 2) := by
    have hsq : 1 - d ^ 2 ≠ 0 := by linarith
    field_simp
    ring
  have hquot : (2 * t) / (1 - d ^ 2) < 2 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
  linarith

/-- A phase in the strict window gives three positive weights and both prescribed probe readings. -/
private theorem strict_weights {t d a : ℚ} (ht : 0 < t) (hd₁ : -1 < d) (hd₂ : d < 1)
    (ha₁ : t / (1 - d) - 1 < a) (ha₂ : a < 1 - t / (1 + d)) :
    ∃ w p m : ℚ, 0 < w ∧ 0 < p ∧ 0 < m ∧ w + p + m = 1 ∧
      w * (1 - a ^ 2) = t ∧ (1 + w * a + p - m) / 2 = (1 + d) / 2 ∧
      (1 - w * a - p + m) / 2 = (1 - d) / 2 := by
  have hlo : 0 < 1 + a := by linarith [div_pos ht (show 0 < 1 - d by linarith)]
  have hhi : 0 < 1 - a := by linarith [div_pos ht (show 0 < 1 + d by linarith)]
  have hfactor : (1 - a) * (1 + a) = 1 - a ^ 2 := by ring
  have hsquare : 0 < 1 - a ^ 2 := by rw [← hfactor]; exact mul_pos hhi hlo
  let w := t / (1 - a ^ 2)
  let p := (1 + d - w * (1 + a)) / 2
  let m := (1 - d - w * (1 - a)) / 2
  have hp : w * (1 + a) = t / (1 - a) := by
    dsimp [w]
    rw [← hfactor]
    field_simp
  have hm : w * (1 - a) = t / (1 + a) := by
    dsimp [w]
    rw [← hfactor]
    field_simp
  have hplus : t / (1 - a) < 1 + d := (div_lt_iff₀ hhi).mpr (by
    have h := (div_lt_iff₀ (show 0 < 1 + d by linarith)).mp
      (show t / (1 + d) < 1 - a by linarith)
    linarith [h])
  have hminus : t / (1 + a) < 1 - d := (div_lt_iff₀ hlo).mpr (by
    have h := (div_lt_iff₀ (show 0 < 1 - d by linarith)).mp
      (show t / (1 - d) < 1 + a by linarith)
    linarith [h])
  refine ⟨w, p, m, div_pos ht hsquare, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [p]; linarith
  · dsimp only [m]; linarith
  · dsimp only [p, m]; ring
  · dsimp [w]; field_simp
  · dsimp only [p, m]; ring
  · dsimp only [p, m]; ring

/-- All strict targets admit rational phase coordinates and positive weights
with any finite set of real parts excluded. -/
private theorem strict_phase_weights (S : Finset ℚ) {t d : ℚ} (ht : 0 < t) (hs : t + d ^ 2 < 1) :
    ∃ a b w p m : ℚ, a ∉ S ∧ a ^ 2 + 3 * b ^ 2 = 1 ∧ 0 < w ∧ 0 < p ∧ 0 < m ∧ w + p + m = 1 ∧
      w * (1 - a ^ 2) = t ∧ (1 + w * a + p - m) / 2 = (1 + d) / 2 ∧
      (1 - w * a - p + m) / 2 = (1 - d) / 2 := by
  obtain ⟨hlo, hwindow, hhi⟩ := strict_window ht hs
  obtain ⟨a, b, ha₁, ha₂, hmem, hunit⟩ := conic_dense_avoiding S hlo hhi hwindow
  have hd₁ : -1 < d := by nlinarith
  have hd₂ : d < 1 := by nlinarith
  obtain ⟨w, p, m, h⟩ := strict_weights ht hd₁ hd₂ ha₁ ha₂
  exact ⟨a, b, w, p, m, hmem, hunit, h⟩

private abbrev Eisenstein := Plane 3

private abbrev phase := rotation 3

/-- The order-six Eisenstein rotation at a cyclic coordinate. -/
@[expose] def cyclic (k : ZMod 6) : unitary (Plane 3) :=
  rotation 3 (cyclicRe k) (cyclicIm k) (by
    fin_cases k <;> norm_num [cyclicRe, cyclicIm])

private theorem cyclic_add (k l : ZMod 6) : cyclic (k + l) = cyclic k * cyclic l := by
  have h : ∀ k l : ZMod 6, (cyclic (k + l)).val = (cyclic k * cyclic l).val := by
    decide +kernel
  exact Subtype.ext (h k l)

/-- The product of the cyclic rotation and the integral power of the lag generator. -/
@[expose] def character (u : unitary (Plane 3)) (x : Carrier) : unitary (Plane 3) :=
  cyclic x.1 * u ^ x.2

private theorem character_add (u : unitary Eisenstein) (x y : Carrier) :
    character u (x + y) = character u x * character u y := by
  simp only [character, Prod.fst_add, Prod.snd_add, cyclic_add, zpow_add]
  ac_rfl

/-- Subtraction on the carrier is division of character values. -/
theorem character_sub (u : unitary (Plane 3)) (x y : Carrier) :
    character u (x - y) = character u x / character u y := by
  apply eq_div_iff_mul_eq'.mpr
  rw [← character_add, sub_add_cancel]

private theorem unit_re_bounds (u : unitary Eisenstein) : -1 ≤ u.val.re ∧ u.val.re ≤ 1 :=
  abs_le.mp (plane_re_bound (by norm_num) u)

private theorem unit_eq_one_of_re (u : unitary Eisenstein) (h : u.val.re = 1) : u = 1 := by
  have hi : u.val.im = 0 := by nlinarith [plane_norm u]
  apply Subtype.ext
  ext <;> simp [h, hi]

private theorem phase_infinite_order {a b : ℚ} (h : a ^ 2 + 3 * b ^ 2 = 1)
    (ha : Admissible a) : ¬ IsOfFinOrder (phase a b h) :=
  fun horder => ha.two_mul_not_integral (by
    obtain ⟨n, hn, hp⟩ := (Submonoid.isOfFinOrder_coe.mpr horder).exists_pow_eq_one
    have hi : IsIntegral ℤ (phase a b h).val := IsIntegral.of_pow hn (hp ▸ isIntegral_one)
    have ht := ((isIntegral_iff_trace_norm (A := ℤ) _).mp hi).1
    simpa only [QuadraticAlgebra.trace_def, zero_mul, add_zero, phase, rotation] using ht)

/-- The integer-power translates are injective exactly when the lag has infinite order
and distinct basepoints lie in distinct left cosets of its cyclic subgroup. -/
theorem injective_mul_zpow_iff {G : Type*} [Group G] {ι : Type*} [Nonempty ι]
    (f : ι → G) (u : G) :
    Function.Injective (fun p : ι × ℤ => f p.1 * u ^ p.2) ↔
      ¬ IsOfFinOrder u ∧ ∀ ⦃i j : ι⦄, i ≠ j → (f i)⁻¹ * f j ∉ Subgroup.zpowers u := by
  constructor
  · intro hinj
    refine ⟨injective_zpow_iff_not_isOfFinOrder.mp ?_, ?_⟩
    · obtain ⟨i⟩ := ‹Nonempty ι›
      intro n m h
      exact congrArg Prod.snd (hinj (a₁ := (i, n)) (a₂ := (i, m)) (congrArg (f i * ·) h))
    · intro i j hij hmem
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hmem
      have h : f i * u ^ n = f j * u ^ (0 : ℤ) := by simp [hn]
      exact hij (congrArg Prod.fst (hinj (a₁ := (i, n)) (a₂ := (j, 0)) h))
  · rintro ⟨hu, hcoset⟩ ⟨i, n⟩ ⟨j, m⟩ h
    change f i * u ^ n = f j * u ^ m at h
    have hij : i = j := by
      by_contra hne
      apply hcoset hne
      refine Subgroup.mem_zpowers_iff.mpr ⟨n - m, ?_⟩
      calc
        u ^ (n - m) = (f i)⁻¹ * ((f i * u ^ n) * (u ^ m)⁻¹) := by
          simp [zpow_sub, ← mul_assoc]
        _ = (f i)⁻¹ * f j := by rw [h, mul_inv_cancel_right]
    subst j
    exact Prod.ext rfl (injective_zpow_iff_not_isOfFinOrder.mpr hu (mul_left_cancel h))

private theorem injective_mul_zpow_iff_of_torsion_differences
    {G : Type*} [Group G] {ι : Type*} [Nonempty ι] {f : ι → G}
    (hf : Function.Injective f) (ht : ∀ i j, IsOfFinOrder ((f i)⁻¹ * f j)) (u : G) :
    Function.Injective (fun p : ι × ℤ => f p.1 * u ^ p.2) ↔ ¬ IsOfFinOrder u := by
  rw [injective_mul_zpow_iff]
  refine ⟨And.left, fun hu => ⟨hu, ?_⟩⟩
  intro i j hij hmem
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hmem
  obtain ⟨m, hm, hpow⟩ := isOfFinOrder_iff_zpow_eq_one.mp (ht i j)
  have hperiod : u ^ (n * m) = u ^ (0 : ℤ) := by rw [zpow_mul, hn, hpow, zpow_zero]
  have hn0 := (mul_eq_zero.mp (injective_zpow_iff_not_isOfFinOrder.mpr hu hperiod)).resolve_right hm
  exact hij (hf (inv_mul_eq_one.mp (by simpa [hn0] using hn.symm)))

/-- The carrier character is injective exactly when the lag generator has infinite order. -/
theorem character_faithful (u : unitary (Plane 3)) :
    Function.Injective (character u) ↔ ¬ IsOfFinOrder u := by
  have hc : ∀ k : ZMod 6, (cyclic k ^ (6 : ℕ)).val = 1 := by decide +kernel
  have hroot (k : ZMod 6) : cyclic k ^ (6 : ℕ) = 1 := Subtype.ext (hc k)
  have hdistinct : Function.Injective cyclic := by
    intro k l h
    have hzero : cyclic (k - l) = 1 := by
      apply mul_right_cancel (b := cyclic l)
      rw [← cyclic_add, sub_add_cancel, one_mul, h]
    have hre : cyclicRe (k - l) = 1 := congrArg (fun z : unitary Eisenstein => z.val.re) hzero
    exact sub_eq_zero.mp ((cyclic_re_one _).mp hre)
  refine injective_mul_zpow_iff_of_torsion_differences hdistinct (fun k l => ?_) u
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨6, by decide, by simp [mul_pow, inv_pow, hroot]⟩

private def cyclicSign (k : ZMod 6) : ℚ := (-1) ^ k.val

private theorem cyclicSign_add (k l : ZMod 6) :
    cyclicSign (k + l) = cyclicSign k * cyclicSign l := by
  have h : ∀ k l : ZMod 6, cyclicSign (k + l) = cyclicSign k * cyclicSign l := by
    decide +kernel
  exact h k l

private theorem cyclicSign_sq (k : ZMod 6) : cyclicSign k ^ 2 = 1 := by
  have h : ∀ k : ZMod 6, cyclicSign k ^ 2 = 1 := by decide +kernel
  exact h k

private def sign (lag : Bool) (x : Carrier) : ℚ :=
  cyclicSign x.1 * (-1) ^ (if lag then x.2 else 0)

private theorem sign_add (lag : Bool) (x y : Carrier) :
    sign lag (x + y) = sign lag x * sign lag y := by
  have hn : (-1 : ℚ) ≠ 0 := by norm_num
  cases lag
  · simp [sign, cyclicSign_add]
  · simp [sign, cyclicSign_add, zpow_add₀ hn]
    ac_rfl

private theorem sign_sq (lag : Bool) (x : Carrier) : sign lag x ^ 2 = 1 := by
  rw [sign, mul_pow, cyclicSign_sq, one_mul, ← zpow_natCast, ← zpow_mul]
  simp [mul_comm (if lag then x.2 else 0) (2 : ℤ), zpow_mul]

private theorem sign_sub (lag : Bool) (x y : Carrier) :
    sign lag (x - y) = sign lag x * sign lag y := by
  have h := sign_add lag (x - y) y
  rw [sub_add_cancel] at h
  calc
    sign lag (x - y) = sign lag (x - y) * (sign lag y)^2 := by rw [sign_sq, mul_one]
    _ = sign lag x * sign lag y := by rw [h, pow_two, mul_assoc]

private theorem sign_bounds (lag : Bool) (x : Carrier) :
    -1 ≤ sign lag x ∧ sign lag x ≤ 1 := by
  constructor <;> nlinarith [sign_sq lag x]

private theorem character_re_sub (u : unitary Eisenstein) (x y : Carrier) :
    (character u (x - y)).val.re =
      (character u x).val.re * (character u y).val.re +
        3 * (character u x).val.im * (character u y).val.im := by
  rw [character_sub]
  exact (plane_re_div (character u x) (character u y)).symm

private def weightedKernel (u : unitary Eisenstein) (w p m : ℚ) (x y : Carrier) : ℚ :=
  (1 + w * (character u (x - y)).val.re + p * sign false (x - y) + m * sign true (x - y)) / 2

private theorem weightedKernel_apply (u : unitary Eisenstein) (w p m : ℚ) (x y : Carrier) :
    weightedKernel u w p m x y =
      (1 + w * ((character u x).val.re * (character u y).val.re +
        3 * (character u x).val.im * (character u y).val.im) +
        p * (sign false x * sign false y) + m * (sign true x * sign true y)) / 2 := by
  simp only [weightedKernel, character_re_sub, sign_sub]

private theorem weightedKernel_symm (u : unitary Eisenstein) (w p m : ℚ) (x y : Carrier) :
    weightedKernel u w p m x y = weightedKernel u w p m y x := by
  simp only [weightedKernel_apply]
  ring

private theorem zero_overlap {u : unitary Eisenstein} (w p m : ℚ) (hw : w + p + m = 1) :
    weightedKernel u w p m 0 (3, 0) = 0 := by
  rw [weightedKernel_symm]
  unfold weightedKernel
  rw [sub_zero]
  have hc : (character u (3, 0)).val.re = -1 := by
    change (cyclic 3 * u ^ (0 : ℤ)).val.re = _
    rw [zpow_zero, mul_one]
    rfl
  rw [hc]
  norm_num [sign, cyclicSign, show (3 : ZMod 6).val = 3 from rfl]
  linarith only [hw]

private theorem posSemidef_rank_le_of_weighted_gram {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    (M : Matrix ι ι ℝ) (f : ι → κ → ℝ) (c : κ → ℝ) (hc : ∀ k, 0 ≤ c k)
    (h : ∀ i j, M i j = ∑ k, c k * f i k * f j k) :
    M.PosSemidef ∧ M.rank ≤ Fintype.card κ := by
  classical
  let F : Matrix ι κ ℝ := Matrix.of f
  let D := Matrix.diagonal c
  have hF : M = F * D * Fᵀ := by
    ext i j
    rw [h, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    change _ = f i k * c k * f j k
    ring
  rw [hF]
  exact ⟨by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.PosSemidef.diagonal hc).mul_mul_conjTranspose_same F,
    (Matrix.rank_mul_le_left _ _).trans
      ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width F))⟩

private theorem weightedKernel_gram_five (u : unitary Eisenstein) {w p m : ℚ}
    (hw : 0 ≤ w) (hp : 0 ≤ p) (hm : 0 ≤ m) {ι : Type*} [Fintype ι] (v : ι → Carrier) :
    let M := Matrix.of fun i j => (weightedKernel u w p m (v i) (v j) : ℝ)
    M.PosSemidef ∧ M.rank ≤ 5 := by
  have hw' : 0 ≤ (w : ℝ) := by exact_mod_cast hw
  have hp' : 0 ≤ (p : ℝ) := by exact_mod_cast hp
  have hm' : 0 ≤ (m : ℝ) := by exact_mod_cast hm
  simpa only [Fintype.card_fin] using posSemidef_rank_le_of_weighted_gram
    (Matrix.of fun i j => (weightedKernel u w p m (v i) (v j) : ℝ))
    (fun i => (![1, (character u (v i)).val.re, (character u (v i)).val.im,
      sign false (v i), sign true (v i)] : Fin 5 → ℝ))
    (![1 / 2, w / 2, 3 * w / 2, p / 2, m / 2] : Fin 5 → ℝ)
    (by
      intro k
      fin_cases k <;>
        simp only [one_div, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.mk_one, Fin.isValue,
          Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_one, Matrix.cons_val_zero] <;>
        positivity) (by
      intro i j
      simp [weightedKernel_apply, Fin.sum_univ_succ]
      ring)

private theorem tensorKernel_gram_five {r : ℚ} (hr : 0 ≤ 1 - r ^ 2)
    {ι : Type*} [Fintype ι] (v : ι → Carrier) :
    let M := Matrix.of fun i j => (tensorKernel r (v i) (v j) : ℝ)
    M.PosSemidef ∧ M.rank ≤ 5 := by
  have hq : 0 ≤ 1 - (r : ℝ) ^ 2 := by exact_mod_cast hr
  simpa only [Fintype.card_fin] using posSemidef_rank_le_of_weighted_gram
    (Matrix.of fun i j => (tensorKernel r (v i) (v j) : ℝ))
    (fun i => (![1,
      (cyclicRe (v i).1 : ℝ) * ((angle r (v i).2).re : ℝ),
      (cyclicRe (v i).1 : ℝ) * ((angle r (v i).2).im : ℝ),
      (cyclicIm (v i).1 : ℝ) * ((angle r (v i).2).re : ℝ),
      (cyclicIm (v i).1 : ℝ) * ((angle r (v i).2).im : ℝ)] : Fin 5 → ℝ))
    (![1 / 2, 1 / 2, (1 - (r : ℝ) ^ 2) / 2, 3 / 2,
      3 * (1 - (r : ℝ) ^ 2) / 2] : Fin 5 → ℝ)
    (by
      intro k
      fin_cases k <;>
        simp only [one_div, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.mk_one, Fin.isValue,
          Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_one, Matrix.cons_val_zero] <;>
        positivity) (by
      intro i j
      simp [tensorKernel, cyclic_re_sub, angle_re_sub, Fin.sum_univ_succ]
      ring)

private theorem weightedKernel_isGramKernelWithZero (u : unitary Eisenstein) (hu : ¬ IsOfFinOrder u)
    {w p m : ℚ} (hw : 0 < w) (hp : 0 ≤ p) (hm : 0 ≤ m) (hs : w + p + m = 1) :
    IsGramKernelWithZero 5 (weightedKernel u w p m) where
  symmetric := weightedKernel_symm u w p m
  translate x y z := by rw [weightedKernel, weightedKernel, add_sub_add_right_eq_sub]
  normalized x := by
    rw [weightedKernel_apply]
    have hn := plane_norm (character u x)
    have hp' := sign_sq false x
    have hm' := sign_sq true x
    rw [pow_two, pow_two] at hn
    rw [pow_two] at hp' hm'
    rw [show (character u x).val.re * (character u x).val.re +
      3 * (character u x).val.im * (character u x).val.im = 1 by linarith only [hn],
      hp', hm']
    linarith only [hs]
  bounds x y := by
    obtain ⟨hrlo, hrhi⟩ := unit_re_bounds (character u (x - y))
    obtain ⟨hplo, hphi⟩ := sign_bounds false (x - y)
    obtain ⟨hmlo, hmhi⟩ := sign_bounds true (x - y)
    unfold weightedKernel
    constructor
    · linarith only [hs, mul_le_mul_of_nonneg_left hrlo hw.le,
        mul_le_mul_of_nonneg_left hplo hp, mul_le_mul_of_nonneg_left hmlo hm]
    · linarith only [hs, mul_le_mul_of_nonneg_left hrhi hw.le,
        mul_le_mul_of_nonneg_left hphi hp, mul_le_mul_of_nonneg_left hmhi hm]
  separates x y h := by
    have hr : (character u (x - y)).val.re = 1 := by
      apply le_antisymm (unit_re_bounds _).2
      by_contra! hlt
      unfold weightedKernel at h
      linarith only [h, hs, mul_lt_mul_of_pos_left hlt hw,
        mul_le_mul_of_nonneg_left (sign_bounds false (x - y)).2 hp,
        mul_le_mul_of_nonneg_left (sign_bounds true (x - y)).2 hm]
    apply (character_faithful u).mpr hu
    have hχ := unit_eq_one_of_re _ hr
    rw [character_sub, div_eq_one] at hχ
    exact hχ
  attained_zero := ⟨0, (3, 0), zero_overlap w p m hs⟩
  psd _ v := (weightedKernel_gram_five u hw.le hp hm v).1
  rank _ v := (weightedKernel_gram_five u hw.le hp hm v).2

private def exceptions : Finset ℚ := {-1, -1 / 2, 0, 1 / 2, 1}

private theorem admissible_of_avoid {a b : ℚ} (h : a ^ 2 + 3 * b ^ 2 = 1)
    (ha : a ∉ exceptions) : Admissible a := by
  have hb := unit_re_bounds (phase a b h)
  change -1 ≤ a ∧ a ≤ 1 at hb
  simp only [exceptions, Finset.mem_insert, Finset.mem_singleton, not_or, one_div] at ha
  exact ⟨lt_of_le_of_ne hb.1 (Ne.symm ha.1), lt_of_le_of_ne hb.2 ha.2.2.2.2,
    ha.2.1, ha.2.2.1, by simpa [one_div] using ha.2.2.2.1⟩

private theorem phase_square_re {a b : ℚ} (h : a ^ 2 + 3 * b ^ 2 = 1) :
    ((phase a b h) ^ (2 : ℕ)).val.re = 2 * a ^ 2 - 1 := by
  rw [pow_two]
  change ((⟨a, b⟩ : Eisenstein) * ⟨a, b⟩).re = _
  simp
  linarith only [h]

private theorem phase_inv_re {a b : ℚ} (h : a ^ 2 + 3 * b ^ 2 = 1) :
    ((phase a b h)⁻¹).val.re = a := by
  change (star (⟨a, b⟩ : Eisenstein)).re = a
  simp

private theorem cyclic_zero_mul_re (u : unitary Eisenstein) :
    (cyclic 0 * u).val.re = u.val.re := by
  change (((⟨1, 0⟩ : Eisenstein) * u.val).re) = _
  simp

private theorem cyclic_three_mul_re (u : unitary Eisenstein) :
    (cyclic 3 * u).val.re = -u.val.re := by
  change (((⟨-1, 0⟩ : Eisenstein) * u.val).re) = _
  simp

private theorem probe_reading {a b : ℚ} (h : a ^ 2 + 3 * b ^ 2 = 1) (w p m : ℚ) :
    weightedKernel (phase a b h) w p m 0 (0, 1) = (1 + w * a + p - m) / 2 := by
  rw [weightedKernel_symm]
  unfold weightedKernel
  rw [show ((0, 1) : Carrier) - 0 = (0, 1) by simp]
  have hc : (character (phase a b h) (0, 1)).val.re = a := by
    change (cyclic 0 * (phase a b h) ^ (1 : ℤ)).val.re = _
    rw [zpow_one, cyclic_zero_mul_re]
    rfl
  rw [hc]
  norm_num [sign, cyclicSign]
  ring

private theorem standard_readings {a b : ℚ} (h : a ^ 2 + 3 * b ^ 2 = 1) (w p m : ℚ) :
    let K := weightedKernel (phase a b h) w p m
    K 0 (3, 2) = (1 + w * (1 - 2 * a^2) - p - m) / 2 ∧
      K 0 (0, 1) = (1 + w * a + p - m) / 2 ∧
      K (3, 2) (0, 1) = (1 - w * a - p + m) / 2 := by
  dsimp
  refine ⟨?_, probe_reading h w p m, ?_⟩
  · rw [weightedKernel_symm]
    unfold weightedKernel
    rw [sub_zero]
    have hc : (character (phase a b h) (3, 2)).val.re = 1 - 2 * a^2 := by
      change (cyclic 3 * (phase a b h) ^ (2 : ℤ)).val.re = _
      rw [cyclic_three_mul_re]
      change -((phase a b h) ^ (2 : ℕ)).val.re = _
      rw [phase_square_re]
      ring
    rw [hc]
    norm_num [sign, cyclicSign, show (3 : ZMod 6).val = 3 from rfl]
    ring
  · unfold weightedKernel
    rw [show ((3, 2) : Carrier) - (0, 1) = (3, 1) from rfl]
    have hc : (character (phase a b h) (3, 1)).val.re = -a := by
      change (cyclic 3 * (phase a b h) ^ (1 : ℤ)).val.re = _
      rw [zpow_one, cyclic_three_mul_re]
      rfl
    rw [hc]
    norm_num [sign, cyclicSign, show (3 : ZMod 6).val = 3 from rfl]
    ring

private theorem zero_probe_reading {a b : ℚ} (h : a ^ 2 + 3 * b ^ 2 = 1) (w p : ℚ) :
    weightedKernel (phase a b h) w p 0 (3, 0) (0, 1) = (1 - w * a - p) / 2 := by
  unfold weightedKernel
  rw [show ((3, 0) : Carrier) - (0, 1) = (3, -1) from rfl]
  have hc : (character (phase a b h) (3, -1)).val.re = -a := by
    change (cyclic 3 * (phase a b h) ^ (-1 : ℤ)).val.re = _
    rw [cyclic_three_mul_re, zpow_neg, zpow_one, phase_inv_re]
  rw [hc]
  norm_num [sign, cyclicSign, show (3 : ZMod 6).val = 3 from rfl]
  ring

private theorem fixed_phase_admissible : Admissible (1 / 7) := by norm_num [Admissible]

private abbrev fixedPhase := phase (1 / 7) (4 / 7) (by norm_num)

private theorem fixed_pure_kernel : IsGramKernelWithZero 5 (weightedKernel fixedPhase 1 0 0) :=
  weightedKernel_isGramKernelWithZero _ (phase_infinite_order _ fixed_phase_admissible)
    (by norm_num) le_rfl le_rfl (by norm_num)

/-- Both probe readings at coincidence, with one rational sign weight. -/
private theorem coincident_readings :
    ∃ K : Carrier → Carrier → ℚ, IsGramKernelWithZero 5 K ∧
      K 0 (3, 0) = 0 ∧ K 0 0 = 1 ∧ K 0 (0, 1) = 1 / 2 := by
  let K := weightedKernel fixedPhase (7 / 8) 0 (1 / 8)
  have h : IsGramKernelWithZero 5 K :=
    weightedKernel_isGramKernelWithZero _ (phase_infinite_order _ fixed_phase_admissible)
      (by norm_num) le_rfl (by norm_num) (by norm_num)
  refine ⟨K, h, zero_overlap _ _ _ (by norm_num), h.normalized 0, ?_⟩
  change weightedKernel fixedPhase (7 / 8) 0 (1 / 8) 0 (0, 1) = _
  rw [probe_reading]
  norm_num

private theorem horizontal_reading (u : unitary Eisenstein) (k l : ZMod 6) :
    weightedKernel u 1 0 0 (k, 0) (l, 0) = (1 + cyclicRe (k - l)) / 2 := by
  change (1 + 1 * (cyclic (k - l) * u ^ (0 : ℤ)).val.re + 0 * _ + 0 * _) / 2 = _
  simp [cyclic, rotation]

private theorem tensor_readings (d : ℚ) :
    tensorKernel d 0 (3, 2) = 1 - d ^ 2 ∧
      tensorKernel d 0 (0, 1) = (1 + d) / 2 ∧ tensorKernel d (3, 2) (0, 1) = (1 - d) / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [tensorKernel_symm]
    change (1 + cyclicRe (3 - 0) * (angle d (2 - 0)).re) / 2 = _
    rw [sub_zero, sub_zero, angle_two]
    norm_num [cyclicRe]
    ring
  · change (1 + cyclicRe (0 - 0) * (angle d (0 - 1)).re) / 2 = _
    rw [show (0 - 1 : ℤ) = -1 by norm_num, angle_neg_one]
    norm_num [cyclicRe]
  · change (1 + cyclicRe (3 - 0) * (angle d (2 - 1)).re) / 2 = _
    norm_num [cyclicRe]
    ring

/-- The tensor kernel realizes the three readings at saturation for an admissible parameter. -/
private theorem tensor_rank_five {d : ℚ} (hd : Admissible d) :
    IsGramKernelWithZero 5 (tensorKernel d) ∧ tensorKernel d 0 (3, 2) = 1 - d ^ 2 ∧
      tensorKernel d 0 (0, 1) = (1 + d) / 2 ∧ tensorKernel d (3, 2) (0, 1) = (1 - d) / 2 :=
  ⟨{ symmetric := tensorKernel_symm d
     translate := tensorKernel_translate d
     normalized := tensorKernel_self d
     bounds := tensorKernel_bounds (parameter_pos hd.1 hd.2.1).le
     separates := fun _ _ => tensorKernel_separates hd
     attained_zero := ⟨(3, 0), 0, tensorKernel_zero d⟩
     psd := fun _ v => (tensorKernel_gram_five (parameter_pos hd.1 hd.2.1).le v).1
     rank := fun _ v => (tensorKernel_gram_five (parameter_pos hd.1 hd.2.1).le v).2 },
    tensor_readings d⟩

/-- In the interior at zero overlap, one sign term suffices. -/
private theorem zero_overlap_readings {d : ℚ} (hdlo : -1 < d) (hdhi : d < 1) :
    ∃ K : Carrier → Carrier → ℚ, IsGramKernelWithZero 5 K ∧
      K 0 (3, 0) = 0 ∧ K 0 (0, 1) = (1 + d) / 2 ∧ K (3, 0) (0, 1) = (1 - d) / 2 := by
  obtain ⟨a, b, _, had, havoid, hunit⟩ :=
    conic_dense_avoiding exceptions (show -1 < (d - 1) / 2 by linarith) hdhi
      (show (d - 1) / 2 < d by linarith)
  let w := (1 - d) / (1 - a)
  have hden : 0 < 1 - a := by linarith
  have hw : 0 < w := div_pos (sub_pos.mpr hdhi) hden
  have hw' : w < 1 := (div_lt_one hden).mpr (by linarith)
  have heq : w * (1 - a) = 1 - d := (div_mul_cancel₀ _ hden.ne')
  have hsum : w + (1 - w) + 0 = 1 := by ring
  have hord := phase_infinite_order hunit (admissible_of_avoid hunit havoid)
  have hgood := weightedKernel_isGramKernelWithZero _ hord hw (sub_nonneg.mpr hw'.le) le_rfl hsum
  refine ⟨weightedKernel (phase a b hunit) w (1 - w) 0,
    hgood,
    zero_overlap _ _ _ hsum, ?_, ?_⟩
  · rw [probe_reading]
    linarith only [heq]
  · rw [zero_probe_reading]
    linarith only [heq]

private theorem pure_horizontal_readings :
    let K := weightedKernel fixedPhase 1 0 0
    K 0 (3, 0) = 0 ∧ K 0 (1, 0) = 3/4 ∧ K 0 (2, 0) = 1/4 ∧
    K 0 (5, 0) = 3/4 ∧ K (5, 0) (1, 0) = 1/4 ∧ K (1, 0) (2, 0) = 3/4 := by
  dsimp
  simp only [horizontal_reading]
  decide +kernel

/-- Nonzero strict interior targets use the full rational character mixture. -/
private theorem strict_rank_five {t d : ℚ} (ht : 0 < t) (hd : t + d ^ 2 < 1) :
    ∃ K : Carrier → Carrier → ℚ, IsGramKernelWithZero 5 K ∧
      K 0 (3, 0) = 0 ∧ K 0 (3, 2) = t ∧ K 0 (0, 1) = (1 + d) / 2 ∧
        K (3, 2) (0, 1) = (1 - d) / 2 := by
  obtain ⟨a, b, w, p, m, ha, hu, hw, hp, hm, hsum, ht', hplus, hminus⟩ :=
    strict_phase_weights exceptions ht hd
  obtain ⟨hoverlap, hprobe, hcross⟩ := standard_readings hu w p m
  refine ⟨weightedKernel (phase a b hu) w p m,
    weightedKernel_isGramKernelWithZero _ (phase_infinite_order hu (admissible_of_avoid hu ha))
      hw hp.le hm.le hsum, zero_overlap _ _ _ hsum, ?_, hprobe.trans hplus, hcross.trans hminus⟩
  rw [hoverlap]
  linear_combination ht' - hsum / 2

private theorem contrast_admissible {G : Type*} [AddCommGroup G] {K : G → G → ℚ}
    (g h : G) (hsymm : ∀ x y, K x y = K y x)
    (htrans : ∀ x y z, K (x + z) (y + z) = K x y)
    (hnorm : K 0 0 = 1) (hg : 0 ≤ K 0 g ∧ K 0 g ≤ 1)
    (hreflect : 0 ≤ K 0 (g - h - h))
    (hpsd : (Matrix.of fun i j : Fin 4 =>
      (K (![0, g, h, g - h] i) (![0, g, h, g - h] j) : ℝ)).PosSemidef) :
    0 ≤ K 0 g ∧ (K 0 h - K g h) ^ 2 ≤ 1 - K 0 g := by
  refine ⟨hg.1, (reflected_contrast_bound g h hsymm htrans hnorm ?_).trans ?_⟩
  swap
  · simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (sub_le_self 1 hreflect) (sub_nonneg.mpr hg.2)
  intro c
  let p : Fin 4 → G := ![0, g, h, g - h]
  let a : Fin 4 → ℚ := ![1, -1, -c, c]
  have hreal := hpsd.dotProduct_mulVec_nonneg (fun i => (a i : ℝ))
  have hcast : (gramQuadratic (R := ℚ) K p a : ℝ) = star (fun i => (a i : ℝ)) ⬝ᵥ
      ((Matrix.of fun i j => (K (p i) (p j) : ℝ)) *ᵥ fun i => (a i : ℝ)) := by
    simp [gramQuadratic, Matrix.mulVec, dotProduct, star_trivial]
  change 0 ≤ _ ⬝ᵥ ((Matrix.of fun i j => (K (p i) (p j) : ℝ)) *ᵥ _) at hreal
  rw [← hcast] at hreal
  exact_mod_cast hreal

/-- The three prescribed rational readings with real Gram rank at most five and common zero
`(3, 0)` occur exactly for nonnegative overlaps `t` and contrasts with `d² ≤ 1 - t`. -/
theorem uniform_rank_five {t d : ℚ} :
    (∃ K : Carrier → Carrier → ℚ, IsGramKernelWithZero 5 K ∧ K 0 (3, 0) = 0 ∧
      ∃ g h : Carrier, K 0 g = t ∧ K 0 h - K g h = d ∧
        K 0 h = (1 + d) / 2 ∧ K g h = (1 - d) / 2) ↔
    0 ≤ t ∧ d ^ 2 ≤ 1 - t := by
  refine ⟨?_, fun ⟨ht, hd⟩ => ?_⟩
  · rintro ⟨K, hK, _, g, h, ht, hd, _, _⟩
    rw [← ht, ← hd]
    exact contrast_admissible g h hK.symmetric hK.translate (hK.normalized 0)
      (hK.bounds 0 g) (hK.bounds 0 (g - h - h)).1 (hK.psd 4 _)
  have witness {K : Carrier → Carrier → ℚ} (hK : IsGramKernelWithZero 5 K)
      (hkzero : K 0 (3, 0) = 0) (g h : Carrier) (hg : K 0 g = t) (h₁ : K 0 h = (1 + d) / 2)
      (h₂ : K g h = (1 - d) / 2) :
      ∃ K : Carrier → Carrier → ℚ, IsGramKernelWithZero 5 K ∧ K 0 (3, 0) = 0 ∧
        ∃ g h : Carrier, K 0 g = t ∧ K 0 h - K g h = d ∧
          K 0 h = (1 + d) / 2 ∧ K g h = (1 - d) / 2 :=
    ⟨K, hK, hkzero, g, h, hg, by rw [h₁, h₂]; ring, h₁, h₂⟩
  have ht' : t ≤ 1 := by linarith only [hd, sq_nonneg d]
  rcases ht'.eq_or_lt with he | hlt
  · have hzero : d = 0 := by nlinarith only [hd, he]
    obtain ⟨K, hK, hkzero, hnorm, hprobe⟩ := coincident_readings
    exact witness hK hkzero 0 (0, 1) (hnorm.trans he.symm)
      (by simpa [hzero] using hprobe) (by simpa [hzero] using hprobe)
  obtain ⟨hz, hp, hm, hfive, hfp, hpm⟩ := pure_horizontal_readings
  rcases ht.eq_or_lt with hzero | hpos
  · have hdlo : -1 ≤ d := by nlinarith only [hd, ht]
    have hdhi : d ≤ 1 := by nlinarith only [hd, ht]
    rcases hdlo.eq_or_lt with he | hlo
    · exact witness fixed_pure_kernel hz (3, 0) (3, 0) (hz.trans hzero)
        (by rw [hz, ← he]; norm_num)
        (by rw [fixed_pure_kernel.normalized, ← he]; norm_num)
    rcases hdhi.eq_or_lt with he | hhi
    · exact witness fixed_pure_kernel hz (3, 0) 0 (hz.trans hzero)
        (by rw [fixed_pure_kernel.normalized, he]; norm_num)
        (by rw [fixed_pure_kernel.symmetric, hz, he]; norm_num)
    obtain ⟨K, hK, hg, h₁, h₂⟩ := zero_overlap_readings hlo hhi
    exact witness hK hg (3, 0) (0, 1) (hg.trans hzero) h₁ h₂
  rcases hd.eq_or_lt with he | hs
  · have htSat : t = 1 - d ^ 2 := by linarith only [he]
    by_cases hhalf : d = 1 / 2
    · have hval : t = 3 / 4 := by rw [htSat, hhalf]; norm_num
      exact witness fixed_pure_kernel hz (5, 0) (1, 0) (hfive.trans hval.symm)
        (by rw [hhalf]; norm_num; exact hp) (by rw [hhalf]; norm_num; exact hfp)
    by_cases hnhalf : d = -1 / 2
    · have hval : t = 3 / 4 := by rw [htSat, hnhalf]; norm_num
      exact witness fixed_pure_kernel hz (1, 0) (2, 0) (hp.trans hval.symm)
        (by rw [hnhalf]; norm_num; exact hm) (by rw [hnhalf]; norm_num; exact hpm)
    have had : Admissible d := by
      refine ⟨by nlinarith only [hd, hpos], by nlinarith only [hd, hpos], hnhalf, ?_, hhalf⟩
      intro hzero
      rw [hzero] at he
      norm_num at he
      linarith only [he, hlt]
    obtain ⟨hK, hg, h₁, h₂⟩ := tensor_rank_five had
    exact witness hK ((hK.symmetric _ _).trans (tensorKernel_zero d)) (3, 2) (0, 1)
      (hg.trans htSat.symm) h₁ h₂
  obtain ⟨K, hK, hkzero, hg, h₁, h₂⟩ := strict_rank_five (d := d) hpos (by linarith only [hs])
  exact witness hK hkzero (3, 2) (0, 1) hg h₁ h₂

end Omega.Geometry.FixedCarrierGramRank
