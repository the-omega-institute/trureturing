/- GID: D5/S3/QuantumContext/GaussianRationalFrameFunction
   generality: I
   mirror-B: D5/B/S3/QuantumContext/GaussianRationalFrameFunction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: An explicit frame function on the rays of the cube of the Gaussian rationals has the values zero, one third and two thirds and agrees with no complex matrix even on the seven nonzero vectors with coordinates zero and one. -/
import Mathlib.Algebra.QuadraticAlgebra.Discriminant
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! # A frame function on Gaussian rational rays that is not a quadratic form

The scalar field is `ℚ(i)`, with the form `⟨u, v⟩ = ∑ conj (u k) * v k`. The weight of a ray is
`1/3` unless the ray contains a Gaussian integer vector congruent to `(1, 1, 1)` modulo `3` whose
squared norm is `3` or `6` modulo `9`. In these two cases the weight is `2/3` and `0`. An
orthogonal triple contains either no ray of the two exceptional kinds or exactly one of each.
-/

set_option autoImplicit false

namespace D5.S3.QuantumContext.GaussianRationalFrameFunction

open Matrix

/-- The field `ℚ(i)`: pairs `⟨re, im⟩` of rational numbers with `i ^ 2 = -1`. Its `star` is
complex conjugation. -/
abbrev GaussianRational : Type := QuadraticAlgebra ℚ (-1) 0

/-- Some nonzero multiple of `v` is a vector of Gaussian integers `(1 + 3 a k) + (3 b k) i`, hence
congruent to `(1, 1, 1)` modulo `3`, whose squared norm is congruent to `r` modulo `9`. -/
def HasUnitMultiple (r : ℤ) (v : Fin 3 → GaussianRational) : Prop :=
  ∃ (c : GaussianRational) (a b : Fin 3 → ℤ), c ≠ 0 ∧
    (∀ k, c * v k = ⟨((1 + 3 * a k : ℤ) : ℚ), ((3 * b k : ℤ) : ℚ)⟩) ∧
    (9 : ℤ) ∣ (∑ k, ((1 + 3 * a k) ^ 2 + (3 * b k) ^ 2)) - r

open Classical in
/-- The weight of the ray through `v`: `2/3` if a multiple congruent to `(1, 1, 1)` modulo `3` has
squared norm `3` modulo `9`, `0` if one has squared norm `6` modulo `9`, and `1/3` otherwise. -/
noncomputable def rayWeight (v : Fin 3 → GaussianRational) : ℚ :=
  if HasUnitMultiple 3 v then 2 / 3 else if HasUnitMultiple 6 v then 0 else 1 / 3

/-- A multiple congruent to `(1, 1, 1)` modulo `3`, with the sum of the `a k` equal to `t` modulo
`3`. The squared norm is then `3 + 6 t` modulo `9`. -/
private def Residue (t : ZMod 3) (v : Fin 3 → GaussianRational) : Prop :=
  ∃ (c : GaussianRational) (a b : Fin 3 → ℤ), c ≠ 0 ∧
    (∀ k, c * v k = ⟨((1 + 3 * a k : ℤ) : ℚ), ((3 * b k : ℤ) : ℚ)⟩) ∧
    ((a 0 + a 1 + a 2 : ℤ) : ZMod 3) = t

/-- `-1` is not a rational square, so `ℚ(i)` is a field. -/
private instance : Fact (¬ IsSquare (-1 : ℚ)) :=
  ⟨fun ⟨r, hr⟩ => by nlinarith [mul_self_nonneg r]⟩

private theorem three_dvd_iff (n : ℤ) : (n : ZMod 3) = 0 ↔ (3 : ℤ) ∣ n := by
  exact_mod_cast ZMod.intCast_zmod_eq_zero_iff_dvd n 3

private theorem hasUnitMultiple_three (v : Fin 3 → GaussianRational) :
    HasUnitMultiple 3 v ↔ Residue 0 v := by
  refine exists_congr fun c => exists_congr fun a => exists_congr fun b =>
    and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [three_dvd_iff, Fin.sum_univ_three]
  ring_nf
  omega

private theorem hasUnitMultiple_six (v : Fin 3 → GaussianRational) :
    HasUnitMultiple 6 v ↔ Residue 2 v := by
  refine exists_congr fun c => exists_congr fun a => exists_congr fun b =>
    and_congr_right fun _ => and_congr_right fun _ => ?_
  have h : (((a 0 + a 1 + a 2 : ℤ) : ZMod 3) = 2) ↔ (3 : ℤ) ∣ a 0 + a 1 + a 2 - 2 := by
    rw [← three_dvd_iff, Int.cast_sub, sub_eq_zero]; norm_num
  rw [h, Fin.sum_univ_three]
  ring_nf
  omega

/-- A nonzero rational vector has a multiple with integer coordinates not all divisible by `3`. -/
private theorem exists_primitive {ι : Type*} [Fintype ι] (q : ι → ℚ) (hq : ∃ i, q i ≠ 0) :
    ∃ (c : ℚ) (z : ι → ℤ), c ≠ 0 ∧ (∀ i, c * q i = z i) ∧ ∃ i, ¬ (3 : ℤ) ∣ z i := by
  classical
  obtain ⟨j, hj⟩ := hq
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) q
  choose y hy using hd
  have hd0 : ((d : ℤ) : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero d.2
  have hy' : ∀ i, (y i : ℚ) = (d : ℤ) * q i := fun i => by
    have := hy i
    simpa [Algebra.smul_def] using this
  have hyj : y j ≠ 0 := fun h => by
    have := hy' j
    rw [h, Int.cast_zero, eq_comm, mul_eq_zero] at this
    exact this.elim hd0 hj
  obtain ⟨g, hg, hg1⟩ := Finset.extract_gcd y ⟨j, Finset.mem_univ j⟩
  set G := Finset.univ.gcd y
  have hG : G ≠ 0 := fun h => hyj (by rw [hg j (Finset.mem_univ j), h, zero_mul])
  have hGq : (G : ℚ) ≠ 0 := by exact_mod_cast hG
  refine ⟨(d : ℤ) / G, g, div_ne_zero hd0 hGq, fun i => ?_, ?_⟩
  · have h := hy' i
    rw [hg i (Finset.mem_univ i), Int.cast_mul] at h
    field_simp
    linarith
  · by_contra h
    push Not at h
    have h3 : (3 : ℤ) ∣ Finset.univ.gcd g := Finset.dvd_gcd fun i _ => h i
    rw [hg1] at h3
    omega

/-- The residue is an invariant of the ray. -/
private theorem residue_unique {s t : ZMod 3} {v : Fin 3 → GaussianRational}
    (hs : Residue s v) (ht : Residue t v) : s = t := by
  obtain ⟨c, a, b, hc, h, rfl⟩ := hs
  obtain ⟨c', a', b', hc', h', rfl⟩ := ht
  obtain ⟨q, hq⟩ : ∃ q : GaussianRational, ∀ k, c' * v k = q * (c * v k) :=
    ⟨c' * c⁻¹, fun k => by rw [mul_assoc, inv_mul_cancel_left₀ hc]⟩
  obtain ⟨m, z, -, hz, hz3⟩ := exists_primitive ![q.re, q.im, 1] ⟨2, by simp⟩
  have e0 := hz 0
  have e1 := hz 1
  have e2 := hz 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, mul_one] at e0 e1 e2
  have key : ∀ k, z 2 * (1 + 3 * a' k) = z 0 * (1 + 3 * a k) - z 1 * (3 * b k) ∧
      z 2 * (3 * b' k) = z 0 * (3 * b k) + z 1 * (1 + 3 * a k) := fun k => by
    have hk := hq k
    rw [h, h'] at hk
    have hre := congrArg QuadraticAlgebra.re hk
    have him := congrArg QuadraticAlgebra.im hk
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] at hre him
    constructor
    · have : (z 2 : ℚ) * ((1 + 3 * a' k : ℤ) : ℚ) =
          z 0 * ((1 + 3 * a k : ℤ) : ℚ) - z 1 * ((3 * b k : ℤ) : ℚ) := by
        rw [← e0, ← e1, ← e2]; linear_combination m * hre
      exact_mod_cast this
    · have : (z 2 : ℚ) * ((3 * b' k : ℤ) : ℚ) =
          z 0 * ((3 * b k : ℤ) : ℚ) + z 1 * ((1 + 3 * a k : ℤ) : ℚ) := by
        rw [← e0, ← e1, ← e2]; linear_combination m * him
      exact_mod_cast this
  have z1 : ((z 1 : ℤ) : ZMod 3) = 0 := by
    rw [three_dvd_iff]
    exact ⟨z 2 * b' 0 - z 0 * b 0 - z 1 * a 0, by linear_combination -(key 0).2⟩
  have z02 : ((z 0 : ℤ) : ZMod 3) = z 2 := by
    rw [← sub_eq_zero, ← Int.cast_sub, three_dvd_iff]
    exact ⟨z 2 * a' 0 - z 0 * a 0 + z 1 * b 0, by linear_combination -(key 0).1⟩
  have z2 : ((z 2 : ℤ) : ZMod 3) ≠ 0 := fun h0 => by
    obtain ⟨i, hi⟩ := hz3
    rw [← three_dvd_iff] at hi
    fin_cases i
    · exact hi (z02.trans h0)
    · exact hi z1
    · exact hi h0
  have sum : z 2 * (1 + (a' 0 + a' 1 + a' 2)) =
      z 0 * (1 + (a 0 + a 1 + a 2)) - z 1 * (b 0 + b 1 + b 2) := by
    have := (key 0).1
    have := (key 1).1
    have := (key 2).1
    linarith
  have sum3 := congrArg (Int.cast : ℤ → ZMod 3) sum
  push_cast at sum3 ⊢
  rw [z1, z02, zero_mul, sub_zero] at sum3
  have cancel : ∀ m p q : ZMod 3, m ≠ 0 → m * (1 + p) = m * (1 + q) → q = p := by decide
  exact cancel _ _ _ z2 sum3

/-- The two components of the orthogonality relation. -/
private theorem orthogonal_iff (u v : Fin 3 → GaussianRational) :
    star u ⬝ᵥ v = 0 ↔
      (u 0).re * (v 0).re + (u 0).im * (v 0).im + ((u 1).re * (v 1).re + (u 1).im * (v 1).im) +
        ((u 2).re * (v 2).re + (u 2).im * (v 2).im) = 0 ∧
      (u 0).re * (v 0).im - (u 0).im * (v 0).re + ((u 1).re * (v 1).im - (u 1).im * (v 1).re) +
        ((u 2).re * (v 2).im - (u 2).im * (v 2).re) = 0 := by
  rw [QuadraticAlgebra.ext_iff]
  simp only [dotProduct, Fin.sum_univ_three, Pi.star_apply, QuadraticAlgebra.re_add,
    QuadraticAlgebra.im_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
    QuadraticAlgebra.re_star, QuadraticAlgebra.im_star, QuadraticAlgebra.re_zero,
    QuadraticAlgebra.im_zero]
  refine and_congr ?_ ?_ <;> ring_nf

private theorem orthogonal_smul {u v : Fin 3 → GaussianRational} (h : star u ⬝ᵥ v = 0)
    {u' v' : Fin 3 → GaussianRational} {c d : GaussianRational}
    (hu : ∀ k, c * u k = u' k) (hv : ∀ k, d * v k = v' k) : star u' ⬝ᵥ v' = 0 := by
  obtain rfl : c • u = u' := funext hu
  obtain rfl : d • v = v' := funext hv
  rw [star_smul, smul_dotProduct, dotProduct_smul, h, smul_zero, smul_zero]

private theorem orthogonal_symm {u v : Fin 3 → GaussianRational} (h : star u ⬝ᵥ v = 0) :
    star v ⬝ᵥ u = 0 := by
  obtain ⟨h1, h2⟩ := (orthogonal_iff _ _).1 h
  exact (orthogonal_iff _ _).2 ⟨by linarith, by linarith⟩

/-- Orthogonal rays with residues have opposite classes. -/
private theorem residue_orthogonal {s t : ZMod 3} {u v : Fin 3 → GaussianRational}
    (h : star u ⬝ᵥ v = 0) (hs : Residue s u) (ht : Residue t v) : 1 + s + t = 0 := by
  obtain ⟨c, a, b, -, hu, rfl⟩ := hs
  obtain ⟨d, a', b', -, hv, rfl⟩ := ht
  have h1 := ((orthogonal_iff _ _).1 (orthogonal_smul h hu hv)).1
  have h2 : (1 + 3 * a 0) * (1 + 3 * a' 0) + 3 * b 0 * (3 * b' 0) +
      ((1 + 3 * a 1) * (1 + 3 * a' 1) + 3 * b 1 * (3 * b' 1)) +
      ((1 + 3 * a 2) * (1 + 3 * a' 2) + 3 * b 2 * (3 * b' 2)) = 0 := by dsimp only at h1; exact_mod_cast h1
  have h3 : (3 : ℤ) ∣ 1 + (a 0 + a 1 + a 2) + (a' 0 + a' 1 + a' 2) :=
    ⟨-(a 0 * a' 0 + b 0 * b' 0 + a 1 * a' 1 + b 1 * b' 1 + a 2 * a' 2 + b 2 * b' 2), by linarith⟩
  rw [← three_dvd_iff] at h3
  exact_mod_cast h3

/-- The form induced on `(1, 1, 1)^⊥ / (1, 1, 1)` over the field of nine elements is
anisotropic of rank one. -/
private theorem rank_one : ∀ p q r s : ZMod 3, p * r + q * s = 0 → p * s - q * r = 0 →
    (p = 0 ∧ q = 0) ∨ (r = 0 ∧ s = 0) := by decide

private theorem inverse_nine : ∀ p q : ZMod 3, (p ≠ 0 ∨ q ≠ 0) →
    (p * p + q * q) * (p * p + q * q) = 1 := by decide

/-- An integral vector proportional to `(1, 1, 1)` modulo `3`, but not zero modulo `3`, has a
residue. -/
private theorem residue_of_proportional {v : Fin 3 → GaussianRational} {c : ℚ} {x y : Fin 3 → ℤ}
    (hv : ∀ k, (QuadraticAlgebra.C c : GaussianRational) * v k = ⟨x k, y k⟩)
    (h0 : ∃ k, (x k : ZMod 3) ≠ 0 ∨ (y k : ZMod 3) ≠ 0)
    (hx : ∀ k, (x k : ZMod 3) = x 0) (hy : ∀ k, (y k : ZMod 3) = y 0) : ∃ t, Residue t v := by
  have h1 : ((x 0 : ZMod 3) ≠ 0 ∨ (y 0 : ZMod 3) ≠ 0) := by
    obtain ⟨k, hk⟩ := h0
    rwa [hx k, hy k] at hk
  set n : ℤ := x 0 * x 0 + y 0 * y 0
  have hn : (n : ZMod 3) * n = 1 := by
    have := inverse_nine _ _ h1
    simpa [n] using this
  have hre : ∀ k, ∃ a, n * (x 0 * x k + y 0 * y k) = 1 + 3 * a := fun k => by
    have : (3 : ℤ) ∣ n * (x 0 * x k + y 0 * y k) - 1 := by
      rw [← three_dvd_iff]
      push_cast
      rw [hx k, hy k]
      have := hn
      simp only [n] at this ⊢
      push_cast at this ⊢
      linear_combination this
    obtain ⟨a, ha⟩ := this
    exact ⟨a, by linarith⟩
  have him : ∀ k, ∃ b, n * (x 0 * y k - y 0 * x k) = 3 * b := fun k => by
    have : (3 : ℤ) ∣ n * (x 0 * y k - y 0 * x k) := by
      rw [← three_dvd_iff]
      push_cast
      rw [hx k, hy k]
      ring
    exact this
  choose a ha using hre
  choose b hb using him
  refine ⟨_, ⟨(n * x 0 : ℤ), (-(n * y 0) : ℤ)⟩ * QuadraticAlgebra.C c, a, b, ?_, fun k => ?_, rfl⟩
  · intro h
    have := ha 0
    have hk := congrArg (· * v 0) h
    simp only [mul_assoc, hv 0, zero_mul] at hk
    have hr := congrArg QuadraticAlgebra.re hk
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_zero] at hr
    have hr' : n * x 0 * x 0 + -1 * -(n * y 0) * y 0 = 0 := by exact_mod_cast hr
    have : 1 + 3 * a 0 = 0 := by rw [← ha 0]; linarith
    omega
  · rw [mul_assoc, hv k, ← ha k, ← hb k]
    ext
    · simp only [QuadraticAlgebra.re_mul]; push_cast; ring
    · simp only [QuadraticAlgebra.im_mul]; push_cast; ring

private theorem exists_integral {v : Fin 3 → GaussianRational} (hv : v ≠ 0) :
    ∃ (c : ℚ) (x y : Fin 3 → ℤ), (∀ k, (QuadraticAlgebra.C c : GaussianRational) * v k = ⟨x k, y k⟩) ∧
      ∃ k, (x k : ZMod 3) ≠ 0 ∨ (y k : ZMod 3) ≠ 0 := by
  have hq : ∃ i : Fin 3 × Bool, (if i.2 then (v i.1).re else (v i.1).im) ≠ 0 := by
    by_contra h
    push Not at h
    refine hv (funext fun k => QuadraticAlgebra.ext ?_ ?_)
    · simpa using h (k, true)
    · simpa using h (k, false)
  obtain ⟨c, z, -, hz, ⟨k, s⟩, hk⟩ := exists_primitive _ hq
  refine ⟨c, fun k => z (k, true), fun k => z (k, false), fun k => ?_, k, ?_⟩
  · have h1 := hz (k, true)
    have h2 := hz (k, false)
    ext
    · simpa using h1
    · simpa using h2
  · rw [← three_dvd_iff] at hk
    cases s
    · exact Or.inr hk
    · exact Or.inl hk

/-- If one ray of an orthogonal triple has a residue, so has at least one of the other two. -/
private theorem exists_second_residue {s : ZMod 3} {u v w : Fin 3 → GaussianRational}
    (hu : Residue s u) (hv : v ≠ 0) (hw : w ≠ 0) (huv : star u ⬝ᵥ v = 0) (huw : star u ⬝ᵥ w = 0)
    (hvw : star v ⬝ᵥ w = 0) : (∃ t, Residue t v) ∨ ∃ t, Residue t w := by
  obtain ⟨c, a, b, -, hu, -⟩ := hu
  obtain ⟨d, x, y, hv, hv0⟩ := exists_integral hv
  obtain ⟨e, x', y', hw, hw0⟩ := exists_integral hw
  have sums : ∀ {v' : Fin 3 → GaussianRational} {d' : ℚ} {p q : Fin 3 → ℤ}, star u ⬝ᵥ v' = 0 →
      (∀ k, (QuadraticAlgebra.C d' : GaussianRational) * v' k = ⟨p k, q k⟩) →
      (p 0 + p 1 + p 2 : ZMod 3) = 0 ∧ (q 0 + q 1 + q 2 : ZMod 3) = 0 := by
    intro v' d' p q ho hp
    obtain ⟨h1, h2⟩ := (orthogonal_iff _ _).1 (orthogonal_smul ho hu hp)
    have h1' : (1 + 3 * a 0) * p 0 + 3 * b 0 * q 0 + ((1 + 3 * a 1) * p 1 + 3 * b 1 * q 1) +
        ((1 + 3 * a 2) * p 2 + 3 * b 2 * q 2) = 0 := by dsimp only at h1; exact_mod_cast h1
    have h2' : (1 + 3 * a 0) * q 0 - 3 * b 0 * p 0 + ((1 + 3 * a 1) * q 1 - 3 * b 1 * p 1) +
        ((1 + 3 * a 2) * q 2 - 3 * b 2 * p 2) = 0 := by dsimp only at h2; exact_mod_cast h2
    have h3 : (3 : ZMod 3) = 0 := by decide
    have h1'' := congrArg (Int.cast : ℤ → ZMod 3) h1'
    have h2'' := congrArg (Int.cast : ℤ → ZMod 3) h2'
    push_cast at h1'' h2''
    simp only [h3, zero_mul, add_zero, one_mul, sub_zero] at h1'' h2''
    exact ⟨h1'', h2''⟩
  obtain ⟨sx, sy⟩ := sums huv hv
  obtain ⟨sx', sy'⟩ := sums huw hw
  obtain ⟨h1, h2⟩ := (orthogonal_iff _ _).1 (orthogonal_smul hvw hv hw)
  have h1' : x 0 * x' 0 + y 0 * y' 0 + (x 1 * x' 1 + y 1 * y' 1) + (x 2 * x' 2 + y 2 * y' 2) = 0 := by
    dsimp only at h1; exact_mod_cast h1
  have h2' : x 0 * y' 0 - y 0 * x' 0 + (x 1 * y' 1 - y 1 * x' 1) + (x 2 * y' 2 - y 2 * x' 2) = 0 := by
    dsimp only at h2; exact_mod_cast h2
  have h1'' := congrArg (Int.cast : ℤ → ZMod 3) h1'
  have h2'' := congrArg (Int.cast : ℤ → ZMod 3) h2'
  push_cast at h1'' h2''
  have h3 : (3 : ZMod 3) = 0 := by decide
  have ex : (x 2 : ZMod 3) = -x 0 - x 1 := by linear_combination sx
  have ey : (y 2 : ZMod 3) = -y 0 - y 1 := by linear_combination sy
  have ex' : (x' 2 : ZMod 3) = -x' 0 - x' 1 := by linear_combination sx'
  have ey' : (y' 2 : ZMod 3) = -y' 0 - y' 1 := by linear_combination sy'
  rw [ex, ey, ex', ey'] at h1'' h2''
  have third : ∀ p q r : ZMod 3, r = -p - q → q - p = 0 → q = p ∧ r = p := by decide
  rcases rank_one (x 1 - x 0) (y 1 - y 0) (x' 1 - x' 0) (y' 1 - y' 0)
      (by linear_combination (2 : ZMod 3) * h1'' -
        (x 0 * x' 0 + y 0 * y' 0 + x 1 * x' 1 + y 1 * y' 1 + x 0 * x' 1 + x 1 * x' 0 +
          y 0 * y' 1 + y 1 * y' 0 : ZMod 3) * h3)
      (by linear_combination (2 : ZMod 3) * h2'' -
        (x 0 * y' 0 - y 0 * x' 0 + x 1 * y' 1 - y 1 * x' 1 + x 0 * y' 1 + x 1 * y' 0 -
          y 0 * x' 1 - y 1 * x' 0 : ZMod 3) * h3) with ⟨hp, hq⟩ | ⟨hp, hq⟩
  · obtain ⟨p1, p2⟩ := third _ _ _ ex hp
    obtain ⟨q1, q2⟩ := third _ _ _ ey hq
    refine Or.inl (residue_of_proportional hv hv0 ?_ ?_) <;> intro k <;> fin_cases k <;>
      first | rfl | assumption
  · obtain ⟨p1, p2⟩ := third _ _ _ ex' hp
    obtain ⟨q1, q2⟩ := third _ _ _ ey' hq
    refine Or.inr (residue_of_proportional hw hw0 ?_ ?_) <;> intro k <;> fin_cases k <;>
      first | rfl | assumption

private theorem rayWeight_of_zero {v : Fin 3 → GaussianRational} (h : Residue 0 v) :
    rayWeight v = 2 / 3 := by
  rw [rayWeight, ite_eq_left ((hasUnitMultiple_three v).2 h)]

private theorem rayWeight_of_two {v : Fin 3 → GaussianRational} (h : Residue 2 v) :
    rayWeight v = 0 := by
  rw [rayWeight, ite_eq_right, ite_eq_left ((hasUnitMultiple_six v).2 h)]
  exact fun h0 => absurd (residue_unique h ((hasUnitMultiple_three v).1 h0)) (by decide)

private theorem rayWeight_of_not {v : Fin 3 → GaussianRational} (h0 : ¬ Residue 0 v)
    (h2 : ¬ Residue 2 v) : rayWeight v = 1 / 3 := by
  rw [rayWeight, ite_eq_right (mt (hasUnitMultiple_three v).1 h0),
    ite_eq_right (mt (hasUnitMultiple_six v).1 h2)]

private theorem opposite : ∀ s t : ZMod 3, 1 + s + t = 0 → (s = 0 → t = 2) ∧ (s = 2 → t = 0) := by
  decide

/-- The frame identity when the first ray is exceptional and the second one has a residue. -/
private theorem sum_of_two {s t : ZMod 3} {u v w : Fin 3 → GaussianRational}
    (hs : s = 0 ∨ s = 2) (hu : Residue s u) (hv : Residue t v) (huv : star u ⬝ᵥ v = 0)
    (huw : star u ⬝ᵥ w = 0) (hvw : star v ⬝ᵥ w = 0) :
    rayWeight u + rayWeight v + rayWeight w = 1 := by
  have hst := opposite _ _ (residue_orthogonal huv hu hv)
  have hw : ∀ r, ¬ Residue r w := fun r hr => by
    have h1 := residue_orthogonal huw hu hr
    have h2 := residue_orthogonal hvw hv hr
    have h3 := residue_orthogonal huv hu hv
    have : ∀ s t r : ZMod 3, (s = 0 ∨ s = 2) → 1 + s + r = 0 → 1 + t + r = 0 → 1 + s + t = 0 →
      False := by decide
    exact this s t r hs h1 h2 h3
  rw [rayWeight_of_not (hw 0) (hw 2)]
  rcases hs with rfl | rfl
  · obtain rfl := hst.1 rfl
    rw [rayWeight_of_zero hu, rayWeight_of_two hv]; norm_num
  · obtain rfl := hst.2 rfl
    rw [rayWeight_of_two hu, rayWeight_of_zero hv]; norm_num

/-- The frame identity when the first ray is exceptional. -/
private theorem sum_of_one {s : ZMod 3} {u v w : Fin 3 → GaussianRational}
    (hs : s = 0 ∨ s = 2) (hu : Residue s u) (hv : v ≠ 0) (hw : w ≠ 0) (huv : star u ⬝ᵥ v = 0)
    (huw : star u ⬝ᵥ w = 0) (hvw : star v ⬝ᵥ w = 0) :
    rayWeight u + rayWeight v + rayWeight w = 1 := by
  rcases exists_second_residue hu hv hw huv huw hvw with ⟨t, ht⟩ | ⟨t, ht⟩
  · exact sum_of_two hs hu ht huv huw hvw
  · have := sum_of_two hs hu ht huw huv (orthogonal_symm hvw)
    linarith

private theorem rayWeight_frame {u v w : Fin 3 → GaussianRational} (hu : u ≠ 0) (hv : v ≠ 0)
    (hw : w ≠ 0) (huv : star u ⬝ᵥ v = 0) (huw : star u ⬝ᵥ w = 0) (hvw : star v ⬝ᵥ w = 0) :
    rayWeight u + rayWeight v + rayWeight w = 1 := by
  by_cases h1 : ∃ s : ZMod 3, (s = 0 ∨ s = 2) ∧ Residue s u
  · obtain ⟨s, hs, h⟩ := h1
    exact sum_of_one hs h hv hw huv huw hvw
  by_cases h2 : ∃ s : ZMod 3, (s = 0 ∨ s = 2) ∧ Residue s v
  · obtain ⟨s, hs, h⟩ := h2
    have := sum_of_one hs h hu hw (orthogonal_symm huv) hvw huw
    linarith
  by_cases h3 : ∃ s : ZMod 3, (s = 0 ∨ s = 2) ∧ Residue s w
  · obtain ⟨s, hs, h⟩ := h3
    have := sum_of_one hs h hu hv (orthogonal_symm huw) (orthogonal_symm hvw) huv
    linarith
  push Not at h1 h2 h3
  rw [rayWeight_of_not (h1 0 (.inl rfl)) (h1 2 (.inr rfl)),
    rayWeight_of_not (h2 0 (.inl rfl)) (h2 2 (.inr rfl)),
    rayWeight_of_not (h3 0 (.inl rfl)) (h3 2 (.inr rfl))]
  norm_num

private theorem hasUnitMultiple_smul (r : ℤ) {c : GaussianRational} (hc : c ≠ 0)
    (v : Fin 3 → GaussianRational) : HasUnitMultiple r (c • v) ↔ HasUnitMultiple r v := by
  constructor
  · rintro ⟨d, a, b, hd, h, h9⟩
    exact ⟨d * c, a, b, mul_ne_zero hd hc,
      fun k => by rw [mul_assoc]; exact h k, h9⟩
  · rintro ⟨d, a, b, hd, h, h9⟩
    refine ⟨d * c⁻¹, a, b, mul_ne_zero hd (inv_ne_zero hc), fun k => ?_, h9⟩
    rw [← h k, Pi.smul_apply, smul_eq_mul, mul_assoc, inv_mul_cancel_left₀ hc]

/-- A vector with a vanishing coordinate has weight `1/3`. -/
private theorem rayWeight_of_coord_zero {v : Fin 3 → GaussianRational} {k : Fin 3} (hk : v k = 0) :
    rayWeight v = 1 / 3 := by
  have h : ∀ t, ¬ Residue t v := by
    rintro t ⟨c, a, b, -, h, -⟩
    have hr := congrArg QuadraticAlgebra.re (h k)
    rw [hk, mul_zero, QuadraticAlgebra.re_zero] at hr
    dsimp only at hr
    have : 0 = 1 + 3 * a k := by exact_mod_cast hr
    omega
  exact rayWeight_of_not (h 0) (h 2)

private theorem rayWeight_ones : rayWeight (fun _ => ⟨1, 0⟩) = 2 / 3 := by
  refine rayWeight_of_zero ⟨1, 0, 0, one_ne_zero, fun k => ?_, by simp⟩
  ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

/-- **A frame function on the rays of `ℚ(i)³` that is not a quadratic form.** The function
`rayWeight` has values in `{0, 1/3, 2/3}`, is constant on rays, and sums to `1`
on every triple of pairwise orthogonal nonzero vectors. No complex `3 × 3` matrix `A` gives its
values as `v* A v / v* v`, even on the seven nonzero vectors with coordinates `0` and `1`. In
particular neither `rayWeight` nor its restriction to `ℚ³` comes from a matrix. -/
theorem rayWeight_frame_function_not_quadratic :
    (∀ v : Fin 3 → GaussianRational,
      rayWeight v = 0 ∨ rayWeight v = 1 / 3 ∨ rayWeight v = 2 / 3) ∧
    (∀ (c : GaussianRational) (v : Fin 3 → GaussianRational), c ≠ 0 →
      rayWeight (c • v) = rayWeight v) ∧
    (∀ u v w : Fin 3 → GaussianRational, u ≠ 0 → v ≠ 0 → w ≠ 0 →
      star u ⬝ᵥ v = 0 → star u ⬝ᵥ w = 0 → star v ⬝ᵥ w = 0 →
      rayWeight u + rayWeight v + rayWeight w = 1) ∧
    ¬ ∃ A : Matrix (Fin 3) (Fin 3) ℂ, ∀ v : Fin 3 → ℚ, v ≠ 0 →
      (∀ k, v k = 0 ∨ v k = 1) →
      (rayWeight (fun k => ⟨v k, 0⟩) : ℂ) =
        (star (fun k => (v k : ℂ)) ⬝ᵥ A *ᵥ fun k => (v k : ℂ)) /
          (star (fun k => (v k : ℂ)) ⬝ᵥ fun k => (v k : ℂ)) := by
  refine ⟨fun v => ?_, fun c v hc => ?_, fun u v w hu hv hw => rayWeight_frame hu hv hw, ?_⟩
  · rw [rayWeight]
    split_ifs
    · exact .inr (.inr rfl)
    · exact .inl rfl
    · exact .inr (.inl rfl)
  · rw [rayWeight, rayWeight, propext (hasUnitMultiple_smul 3 hc v),
      propext (hasUnitMultiple_smul 6 hc v)]
  · rintro ⟨A, hA⟩
    have third : ∀ (v : Fin 3 → ℚ) (k : Fin 3), v ≠ 0 → (∀ j, v j = 0 ∨ v j = 1) → v k = 0 →
        (1 / 3 : ℂ) = (star (fun k => (v k : ℂ)) ⬝ᵥ A *ᵥ fun k => (v k : ℂ)) /
          (star (fun k => (v k : ℂ)) ⬝ᵥ fun k => (v k : ℂ)) := fun v k hv hv01 hk => by
      rw [← hA v hv hv01, rayWeight_of_coord_zero (k := k) (QuadraticAlgebra.ext hk rfl)]
      norm_num
    have ones := hA (fun _ => 1) (fun h => one_ne_zero (congrFun h 0)) (fun _ => .inr rfl)
    simp only [Rat.cast_one] at ones
    rw [rayWeight_ones] at ones
    have h0 := third ![1, 0, 0] 1 (fun h => by simpa using congrFun h 0)
      (fun j => by fin_cases j <;> simp) rfl
    have h1 := third ![0, 1, 0] 0 (fun h => by simpa using congrFun h 1)
      (fun j => by fin_cases j <;> simp) rfl
    have h2 := third ![0, 0, 1] 0 (fun h => by simpa using congrFun h 2)
      (fun j => by fin_cases j <;> simp) rfl
    have h01 := third ![1, 1, 0] 2 (fun h => by simpa using congrFun h 0)
      (fun j => by fin_cases j <;> simp) rfl
    have h02 := third ![1, 0, 1] 1 (fun h => by simpa using congrFun h 0)
      (fun j => by fin_cases j <;> simp) rfl
    have h12 := third ![0, 1, 1] 0 (fun h => by simpa using congrFun h 1)
      (fun j => by fin_cases j <;> simp) rfl
    simp [dotProduct, mulVec, Fin.sum_univ_three] at h0 h1 h2 h01 h02 h12 ones
    norm_num at h0 h1 h2 h01 h02 h12 ones
    have : (1 : ℂ) = 0 := by
      linear_combination ones - 2 * h01 - 2 * h02 - 2 * h12 + h0 + h1 + h2
    exact one_ne_zero this

end D5.S3.QuantumContext.GaussianRationalFrameFunction
