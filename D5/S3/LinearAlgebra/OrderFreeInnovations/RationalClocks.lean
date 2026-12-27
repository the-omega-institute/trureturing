/- GID: D5/S3/LinearAlgebra/OrderFreeInnovations/RationalClocks
   generality: I
   mirror-B: D5/B/S3/LinearAlgebra/OrderFreeInnovations/RationalClocks
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: On rational n-space, n >= 4, order-free sums are weighted sums of p-adic valuations. -/

/-
admission_basis: escape-witness
attained_dotProduct_rational: content.  escape_witness: for positive rationals `m` and `d` some
  `m (z² + d)` with `z ≠ 0` is a sum of three squares, by a check modulo eight and the three-square
  theorem; it yields orthogonal vectors with a prescribed ratio of lengths.  For `n ≤ 4` the number
  `1 / 8` is missing, since `7` is not a sum of three rational squares.
rational_orderFree_iff: content.  escape_witness: every rational `a ∈ (0, 1)` is linked to some `s`
  such that `s` and `a s` are both attained in rational four-space.
Direct frozen dependencies: D5/S3/QuadraticForms/LegendreThreeSquares.rational_ternary_iff.
-/

import D5.S3.LinearAlgebra.OrderFreeInnovations.FourSquareClocks
import D5.S3.QuadraticForms.LegendreThreeSquares
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.NumberTheory.SumFourSquares

/-!
# Order-free sums over the rational numbers

Consider `ℚⁿ` with the dot product, `n ≥ 4`, and any seed `o ≠ 0`.  A clock `T_f` is invariant under
permutations of independent lists exactly if there are elements `c_p`, one for each prime `p`, with
`f(t) = f(1) + ∑_p v_p(t) c_p` for all attained innovations `t`.  The `c_p` are unique and can be
prescribed freely.  Then `T_f(L) = m f(1) + ∑_p v_p(D(L)) c_p` for a list `L` of length `m`.  All
rational numbers in `(0, 1]` are attained innovations exactly if `n ≥ 5`, for every seed.

In dimension four the numbers `t` are those for which `1 / t - 1` is a sum of three squares, and
the statement follows from the four-square identity.  For `n ≥ 5` a reflection moves the seed into a
copy of `ℚ⁴` that is orthogonal to a unit vector.  For a number `a` that is not attained in `ℚ⁴`,
the three-square theorem supplies a linked pair `(a, s)` such that `s` and `a s` are both attained
in `ℚ⁴`.  The identity `f(a s) - f(1) = (f(a) - f(1)) + (f(s) - f(1))` then determines `f(a)`.
-/

set_option autoImplicit false

namespace D5.S3.LinearAlgebra.OrderFreeInnovations.RationalClocks

open Submodule Module
open D5.S3.LinearAlgebra.OrderFreeInnovations.InnovationProduct
open D5.S3.LinearAlgebra.OrderFreeInnovations.OrderFreeClocks
open D5.S3.LinearAlgebra.OrderFreeInnovations.FourSquareClocks

private def dot (n : ℕ) : LinearMap.BilinForm ℚ (Fin n → ℚ) := dotProductBilin ℚ ℚ

private lemma dot_apply {n : ℕ} (x y : Fin n → ℚ) : dot n x y = x ⬝ᵥ y := rfl

private lemma dot_symm (n : ℕ) : (dot n).IsSymm := ⟨fun x y => dotProduct_comm x y⟩

private lemma dot_ne {n : ℕ} (x : Fin n → ℚ) (hx : x ≠ 0) : dot n x x ≠ 0 :=
  dotProduct_self_eq_zero.not.2 hx

private lemma dot_self_nonneg {n : ℕ} (x : Fin n → ℚ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private lemma dot_self_pos {n : ℕ} {x : Fin n → ℚ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x :=
  (dot_self_nonneg x).lt_of_ne' (dot_ne x hx)

/-- A positive rational number is a natural number divided by the square of its denominator. -/
private lemma eq_nat_div_sq {t : ℚ} (ht : 0 < t) :
    0 < t.num.toNat * t.den ∧ t * t.den ^ 2 = (t.num.toNat * t.den : ℕ) := by
  have h1 := Rat.num_pos.2 ht
  refine ⟨Nat.mul_pos (by omega) t.den_pos, ?_⟩
  have h2 : ((t.num.toNat : ℕ) : ℚ) = t * t.den := by
    rw [Rat.mul_den_eq_num]
    exact_mod_cast Int.toNat_of_nonneg h1.le
  push_cast
  rw [h2]
  ring

/-- Positive rational numbers are sums of four squares (Lagrange). -/
private lemma exists_four_squares {t : ℚ} (ht : 0 < t) :
    ∃ x : Fin 4 → ℚ, x ≠ 0 ∧ x ⬝ᵥ x = t := by
  suffices h : ∃ x : Fin 4 → ℚ, x ⬝ᵥ x = t by
    obtain ⟨x, hx⟩ := h
    refine ⟨x, ?_, hx⟩
    rintro rfl
    rw [dotProduct_zero] at hx
    exact ht.ne hx
  obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares (t.num.toNat * t.den)
  have hd : (t.den : ℚ) ≠ 0 := by exact_mod_cast t.den_ne_zero
  have h1 : ((a : ℚ) ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) = t * t.den ^ 2 := by
    rw [(eq_nat_div_sq ht).2, ← h]
    push_cast
    rfl
  have h2 : (a / t.den : ℚ) * (a / t.den) + b / t.den * (b / t.den) + c / t.den * (c / t.den) +
      d / t.den * (d / t.den) = t := by
    field_simp
    linear_combination h1
  exact ⟨![a / t.den, b / t.den, c / t.den, d / t.den], by
    simpa [dotProduct, Fin.sum_univ_four] using h2⟩

/-- For positive rationals `m` and `c` some `m (z² + c)` with `z ≠ 0` is a sum of three squares. -/
private lemma exists_three_squares {m c : ℚ} (hm : 0 < m) (hc : 0 < c) :
    ∃ z : ℚ, z ≠ 0 ∧ ∃ x : Fin 3 → ℚ, x ⬝ᵥ x = m * (z ^ 2 + c) := by
  obtain ⟨hM, h1⟩ := eq_nat_div_sq hm
  obtain ⟨hC, h2⟩ := eq_nat_div_sq hc
  obtain ⟨i, M, hM4, hM1⟩ := Nat.exists_eq_pow_mul_and_not_dvd hM.ne' 4 (by norm_num)
  obtain ⟨j, C, hC4, hC1⟩ := Nat.exists_eq_pow_mul_and_not_dvd hC.ne' 4 (by norm_num)
  have hm0 : (m.den : ℚ) ≠ 0 := by exact_mod_cast m.den_ne_zero
  have hc0 : (c.den : ℚ) ≠ 0 := by exact_mod_cast c.den_ne_zero
  rw [hM1] at h1
  rw [hC1] at h2
  push_cast at h1 h2
  obtain ⟨w, hw, h3⟩ : ∃ w : ℕ, 0 < w ∧ ¬ ∃ a b : ℕ, M * (w ^ 2 + C) = 4 ^ a * (8 * b + 7) := by
    have key : ∀ N : ℕ, N % 4 ≠ 0 → N % 8 ≠ 7 → ¬ ∃ a b : ℕ, N = 4 ^ a * (8 * b + 7) := by
      rintro N h4 h5 ⟨a, b, rfl⟩
      rcases a with _ | a
      · omega
      · exact h4 (Nat.mod_eq_zero_of_dvd ⟨4 ^ a * (8 * b + 7), by ring⟩)
    obtain ⟨w, hw, h4, h5⟩ : ∃ w : ℕ, 0 < w ∧ (M % 8 * (w ^ 2 + C % 8)) % 4 ≠ 0 ∧
        (M % 8 * (w ^ 2 + C % 8)) % 8 ≠ 7 := by
      have h6 : ∀ r s : Fin 8, (r : ℕ) % 4 ≠ 0 → (s : ℕ) % 4 ≠ 0 → ∃ w : Fin 5, 0 < (w : ℕ) ∧
          ((r : ℕ) * ((w : ℕ) ^ 2 + s)) % 4 ≠ 0 ∧ ((r : ℕ) * ((w : ℕ) ^ 2 + s)) % 8 ≠ 7 := by
        decide
      obtain ⟨w, hw⟩ := h6 ⟨M % 8, by omega⟩ ⟨C % 8, by omega⟩ (by simp only; omega)
        (by simp only; omega)
      exact ⟨w, hw⟩
    have h8 : M * (w ^ 2 + C) % 8 = M % 8 * (w ^ 2 + C % 8) % 8 := by
      conv_lhs => rw [Nat.mul_mod, Nat.add_mod]
      conv_rhs => rw [Nat.mul_mod, Nat.add_mod]
      simp
    exact ⟨w, hw, key _ (by omega) (by omega)⟩
  obtain ⟨x, y, z, h4⟩ :=
    (D5.S3.QuadraticForms.LegendreThreeSquares.rational_ternary_iff _).2 h3
  push_cast at h4
  have hw0 : (w : ℚ) ≠ 0 := by exact_mod_cast hw.ne'
  refine ⟨2 ^ j * w / c.den, by positivity, (2 ^ (i + j) / (m.den * c.den) : ℚ) • ![x, y, z], ?_⟩
  have h5 : (![x, y, z] : Fin 3 → ℚ) ⬝ᵥ ![x, y, z] = M * (w ^ 2 + C) := by
    rw [← h4]
    simp [dotProduct, Fin.sum_univ_three, sq]
  rw [smul_dotProduct, dotProduct_smul, h5, smul_eq_mul, smul_eq_mul]
  have e4 : ∀ k : ℕ, (4 : ℚ) ^ k = (2 ^ k) ^ 2 := fun k => by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [e4] at h1 h2
  clear hm hc hM hC hM1 hC1
  generalize (m.den : ℚ) = p at h1 hm0 ⊢
  generalize (c.den : ℚ) = q at h2 hc0 ⊢
  obtain rfl : m = (2 ^ i) ^ 2 * M / p ^ 2 := by rw [← h1]; field_simp
  obtain rfl : c = (2 ^ j) ^ 2 * C / q ^ 2 := by rw [← h2]; field_simp
  rw [pow_add]
  field_simp

/-- `ℚᵏ` as the last `k` coordinates of `ℚᵐ⁺ᵏ`. -/
private def lastCoords (m k : ℕ) : (Fin k → ℚ) →ₗ[ℚ] (Fin (m + k) → ℚ) where
  toFun u := Fin.append 0 u
  map_add' u v := by
    ext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  map_smul' c u := by
    ext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

private lemma append_dot {m k : ℕ} (a b : Fin m → ℚ) (c d : Fin k → ℚ) :
    Fin.append a c ⬝ᵥ Fin.append b d = a ⬝ᵥ b + c ⬝ᵥ d := by
  simp [dotProduct, Fin.sum_univ_add]

private lemma lastCoords_dot {m k : ℕ} (u v : Fin k → ℚ) :
    lastCoords m k u ⬝ᵥ lastCoords m k v = u ⬝ᵥ v :=
  (append_dot 0 0 u v).trans (by rw [dotProduct_zero, zero_add])

/-- Every nonzero vector of `ℚⁿ`, `n ≥ 5`, lies in an isometric copy of `ℚ⁴` that is orthogonal to a
unit vector: a reflection moves the vector into the last four coordinates. -/
private lemma exists_frame {n : ℕ} (hn : 5 ≤ n) {o : Fin n → ℚ} (ho : o ≠ 0) :
    ∃ (J : (Fin 4 → ℚ) →ₗ[ℚ] (Fin n → ℚ)) (x : Fin 4 → ℚ) (e : Fin n → ℚ),
      (∀ u v, J u ⬝ᵥ J v = u ⬝ᵥ v) ∧ x ≠ 0 ∧ J x = o ∧ e ⬝ᵥ e = 1 ∧ ∀ u, J u ⬝ᵥ e = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 4 := ⟨n - 5, by omega⟩
  obtain ⟨x, hx, hxo⟩ := exists_four_squares (dot_self_pos ho)
  let J₀ := lastCoords (m + 1) 4
  have hJ : ∀ u v, J₀ u ⬝ᵥ J₀ v = u ⬝ᵥ v := lastCoords_dot
  set e₀ : Fin (m + 1 + 4) → ℚ := Fin.append (Pi.single 0 1) 0 with he₀
  have he : e₀ ⬝ᵥ e₀ = 1 := by simp [he₀, append_dot]
  have hJe : ∀ u, J₀ u ⬝ᵥ e₀ = 0 := fun u => by
    change Fin.append 0 u ⬝ᵥ _ = _
    rw [he₀, append_dot, zero_dotProduct, dotProduct_zero, zero_add]
  by_cases hw : J₀ x - o = 0
  · exact ⟨J₀, x, e₀, hJ, hx, sub_eq_zero.1 hw, he, hJe⟩
  set w := J₀ x - o with hwd
  have hw0 : w ⬝ᵥ w ≠ 0 := dot_ne w hw
  -- the reflection in the hyperplane orthogonal to `w`
  let τ : (Fin (m + 1 + 4) → ℚ) →ₗ[ℚ] (Fin (m + 1 + 4) → ℚ) :=
    LinearMap.id - (((2 / (w ⬝ᵥ w)) • dot _ w).smulRight w)
  have hτ1 : ∀ y, τ y = y - (2 * (w ⬝ᵥ y) / (w ⬝ᵥ w)) • w := fun y => by
    simp only [τ, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply,
      LinearMap.smul_apply, dot_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div]
  have hτ : ∀ y y', τ y ⬝ᵥ τ y' = y ⬝ᵥ y' := fun y y' => by
    simp only [hτ1, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm y w]
    field_simp
    ring
  have hτo : τ (J₀ x) = o := by
    have h4 : 2 * (w ⬝ᵥ J₀ x) = w ⬝ᵥ w := by
      simp only [hwd, sub_dotProduct, dotProduct_sub, dotProduct_comm o (J₀ x), hJ, hxo]
      ring
    rw [hτ1, h4, div_self hw0, one_smul, hwd]
    abel
  exact ⟨τ ∘ₗ J₀, x, τ e₀, fun u v => by simp only [LinearMap.comp_apply, hτ, hJ], hx, hτo,
    by rw [hτ, he], fun u => by simp only [LinearMap.comp_apply, hτ, hJe]⟩

section isometry
variable {k n : ℕ} {J : (Fin k → ℚ) →ₗ[ℚ] (Fin n → ℚ)} (hJ : ∀ u v, J u ⬝ᵥ J v = u ⬝ᵥ v)
include hJ

private lemma isometry_injective : Function.Injective J :=
  (injective_iff_map_eq_zero J).2 fun u hu => by
    by_contra h
    refine dot_ne u h ?_
    rw [dot_apply, ← hJ, hu, dotProduct_zero]

/-- An isometric embedding does not change innovations. -/
private lemma innovation_map (U : Submodule ℚ (Fin k → ℚ)) (y : Fin k → ℚ) :
    innovation (dot n) (U.map J) (J y) = innovation (dot k) U y := by
  obtain ⟨h1, h2⟩ := (isResidual_iff_eq_residual (dot_symm k) dot_ne U y _).2 rfl
  have h3 := (isResidual_iff_eq_residual (dot_symm n) dot_ne (U.map J) (J y)
    (J (residual (dot k) U y))).1 ⟨by
      rw [← map_sub]
      exact mem_map_of_mem h1, by
      rintro _ ⟨u, hu, rfl⟩
      rw [dot_apply, hJ]
      exact h2 u hu⟩
  simp only [innovation, ← h3, dot_apply, hJ]

private lemma attained_map {x : Fin k → ℚ} (hx : x ≠ 0) {t : ℚ} (h : t ∈ attained (dot k) x) :
    t ∈ attained (dot n) (J x) := by
  have hinj := isometry_injective hJ
  rw [(attained_eq (dot_symm k) dot_ne hx).2.1] at h
  obtain ⟨U, y, _, hxU, hy, rfl⟩ := h
  rw [(attained_eq (dot_symm n) dot_ne ((map_ne_zero_iff J hinj).2 hx)).2.1]
  refine ⟨U.map J, J y, inferInstance, mem_map_of_mem hxU, ?_, (innovation_map hJ U y).symm⟩
  rintro ⟨u, hu, h⟩
  exact hy (hinj h ▸ hu)

/-- An isometric embedding maps linked pairs to linked pairs. -/
private lemma linked_map {x : Fin k → ℚ} {a s : ℚ} (h : Linked (dot k) x a s) :
    Linked (dot n) (J x) a s := by
  have hinj := isometry_injective hJ
  have hinn := innovation_map hJ
  obtain ⟨U, y, p, _, hoU, hy, hpU, hpy, rfl, rfl⟩ := h
  have hsup : U.map J ⊔ span ℚ {J y} = (U ⊔ span ℚ {y}).map J := by
    rw [Submodule.map_sup, Submodule.map_span, Set.image_singleton]
  refine ⟨U.map J, J y, J p, inferInstance, mem_map_of_mem hoU, ?_, ?_, ?_, (hinn U y).symm, ?_⟩
  · rintro ⟨u, hu, h⟩
    exact hy (hinj h ▸ hu)
  · rintro _ ⟨u, hu, rfl⟩
    rw [dot_apply, hJ]
    exact hpU u hu
  · rw [hsup]
    rintro ⟨u, hu, h⟩
    exact hpy (hinj h ▸ hu)
  · rw [hsup, hinn]

end isometry

/-- The product of the quaternion `x` and the purely imaginary quaternion `u`. -/
private def mulIm (x : Fin 4 → ℚ) (u : Fin 3 → ℚ) : Fin 4 → ℚ :=
  ![-(x 1 * u 0) - x 2 * u 1 - x 3 * u 2, x 0 * u 0 + x 2 * u 2 - x 3 * u 1,
    x 0 * u 1 - x 1 * u 2 + x 3 * u 0, x 0 * u 2 + x 1 * u 1 - x 2 * u 0]

private lemma mulIm_dot (x : Fin 4 → ℚ) (u v : Fin 3 → ℚ) :
    mulIm x u ⬝ᵥ mulIm x v = (x ⬝ᵥ x) * (u ⬝ᵥ v) := by
  simp [mulIm, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three]
  ring

private lemma dot_mulIm (x : Fin 4 → ℚ) (u : Fin 3 → ℚ) : x ⬝ᵥ mulIm x u = 0 := by
  simp [mulIm, dotProduct, Fin.sum_univ_four]
  ring

private lemma exists_orth (u : Fin 3 → ℚ) : ∃ v : Fin 3 → ℚ, v ≠ 0 ∧ u ⬝ᵥ v = 0 := by
  by_cases h : u 0 = 0 ∧ u 1 = 0
  · refine ⟨![1, 0, 0], fun h1 => one_ne_zero (congrFun h1 0), ?_⟩
    simp [dotProduct, Fin.sum_univ_three, h.1]
  · refine ⟨![u 1, -u 0, 0], fun h1 => h ⟨?_, congrFun h1 0⟩, ?_⟩
    · exact neg_eq_zero.1 (congrFun h1 1)
    · simp [dotProduct, Fin.sum_univ_three]
      ring

/-- For `n ≥ 5` and any seed, every `a ∈ (0, 1)` is linked to a number `s` such that `s` and `a s`
both have the form `1 / (1 + u ⬝ u)` with `u ∈ ℚ³`. -/
private lemma exists_linked {n : ℕ} (hn : 5 ≤ n) {o : Fin n → ℚ} (ho : o ≠ 0) {a : ℚ}
    (ha : a ∈ Set.Ioo (0 : ℚ) 1) :
    ∃ s, Linked (dot n) o a s ∧ (∃ u : Fin 3 → ℚ, s = 1 / (1 + u ⬝ᵥ u)) ∧
      ∃ u : Fin 3 → ℚ, a * s = 1 / (1 + u ⬝ᵥ u) := by
  obtain ⟨J, x, e, hJ, hx, rfl, he, hJe⟩ := exists_frame hn ho
  have hd := dot_self_pos hx
  set d := x ⬝ᵥ x with hdd
  have hs := dot_symm n
  obtain ⟨m, hm, rfl⟩ : ∃ m : ℚ, 0 < m ∧ m / (1 + m) = a :=
    ⟨a / (1 - a), div_pos ha.1 (sub_pos.2 ha.2), by
      have := (sub_pos.2 ha.2).ne'
      field_simp
      ring⟩
  obtain ⟨z, hz, ρ, hρ⟩ := exists_three_squares hm hd
  obtain ⟨π, hπ, hρπ⟩ := exists_orth ρ
  have hP := dot_self_pos hπ
  have hR : 0 < ρ ⬝ᵥ ρ := by rw [hρ]; positivity
  -- the numbers `k`, `u` with `m (1 + ...)`
  set v := ρ ⬝ᵥ ρ / (d ^ 2 * (π ⬝ᵥ π)) with hv
  have hv0 : 0 < v := by positivity
  obtain ⟨k, hk, u, hu⟩ := exists_three_squares (m := v * (1 + m) / m) (c := 1 / (v * (1 + m)))
    (by positivity) (by positivity)
  set U := span ℚ {J x} ⊔ span ℚ {e} with hU
  set r := J (mulIm x (d⁻¹ • ρ)) with hr
  set p := J (mulIm x π) with hp
  have hrr : r ⬝ᵥ r = ρ ⬝ᵥ ρ / d := by
    rw [hr, hJ, mulIm_dot, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← hdd]
    field_simp
  have hpp : p ⬝ᵥ p = d * (π ⬝ᵥ π) := by rw [hp, hJ, mulIm_dot]
  have hrp : r ⬝ᵥ p = 0 := by
    rw [hr, hp, hJ, mulIm_dot, smul_dotProduct, hρπ, smul_zero, mul_zero]
  have hUJ : ∀ w ∈ U, ∀ y, w ⬝ᵥ J (mulIm x y) = 0 := fun w hw y => by
    obtain ⟨w1, hw1, w2, hw2, rfl⟩ := mem_sup.1 hw
    obtain ⟨l1, rfl⟩ := mem_span_singleton.1 hw1
    obtain ⟨l2, rfl⟩ := mem_span_singleton.1 hw2
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, hJ, dot_mulIm, dotProduct_comm e, hJe]
    simp
  set w := (z / d) • J x + e with hw
  have hwU : w ∈ U := add_mem (mem_sup_left (smul_mem _ _ (mem_span_singleton_self _)))
    (mem_sup_right (mem_span_singleton_self _))
  have hww : w ⬝ᵥ w = (z ^ 2 + d) / d := by
    simp only [hw, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hJ, hJe, dotProduct_comm e, he, ← hdd]
    field_simp
    ring
  have h1 : innovation (dot n) U (w + r) = m / (1 + m) := by
    rw [(innovation_values hs dot_ne U).2.2 w hwU r fun y hy => hUJ y hy _]
    simp only [dot_apply]
    rw [hww, hrr, hρ]
    have : z ^ 2 + d ≠ 0 := by positivity
    field_simp
  have hne : ∀ {W : Submodule ℚ (Fin n → ℚ)} [FiniteDimensional ℚ W] {y : Fin n → ℚ} {t : ℚ},
      innovation (dot n) W y = t → 0 < t → y ∉ W := fun h2 h3 h4 => by
    rw [((innovation_values hs dot_ne _).1 _).2 h4] at h2
    exact h3.ne h2
  have hxU := hne h1 (by positivity)
  have hrW : r ∈ U ⊔ span ℚ {w + r} := by
    have := sub_mem (mem_sup_right (S := U) (mem_span_singleton_self (R := ℚ) (w + r)))
      (mem_sup_left (T := span ℚ {w + r}) hwU)
    simpa using this
  have hpW : ∀ y ∈ U ⊔ span ℚ {w + r}, dot n y p = 0 := by
    intro y hy
    obtain ⟨y1, hy1, y2, hy2, rfl⟩ := mem_sup.1 hy
    obtain ⟨l, rfl⟩ := mem_span_singleton.1 hy2
    rw [dot_apply, add_dotProduct, smul_dotProduct, add_dotProduct, hUJ y1 hy1, hUJ w hwU, hrp]
    simp
  have h2 : innovation (dot n) (U ⊔ span ℚ {w + r}) (k • r + p) = 1 / (1 + k ^ 2 * v) := by
    rw [(innovation_values hs dot_ne _).2.2 _ (smul_mem _ k hrW) p hpW]
    simp only [dot_apply, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [hrr, hpp, hv]
    field_simp
    ring
  refine ⟨_, ⟨U, w + r, k • r + p, inferInstance, mem_sup_left (mem_span_singleton_self _), hxU,
    fun y hy => ?_, hne h2 (by positivity), h1.symm, h2.symm⟩,
    ⟨(k / (d * (π ⬝ᵥ π))) • crossProduct ρ π, ?_⟩, u, ?_⟩
  · rw [dot_apply, dotProduct_add, dotProduct_smul, hUJ y hy, hUJ y hy, smul_zero, add_zero]
  · rw [smul_dotProduct, dotProduct_smul, cross_dot_cross, hρπ, smul_eq_mul, smul_eq_mul, hv,
      zero_mul, sub_zero]
    congr 2
    field_simp
  · rw [hu]
    field_simp
    ring

section primes

private lemma finite_support {t : ℚ} (ht : t ≠ 0) :
    {p : Nat.Primes | padicValRat p t ≠ 0}.Finite := by
  have h1 : t.num.natAbs * t.den ≠ 0 :=
    mul_ne_zero (Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 ht)) t.den_ne_zero
  refine Set.Finite.of_finite_image (f := fun p : Nat.Primes => (p : ℕ))
    ((Nat.divisors (t.num.natAbs * t.den)).finite_toSet.subset ?_) Subtype.val_injective.injOn
  rintro _ ⟨p, hp, rfl⟩
  simp only [Finset.mem_coe, Nat.mem_divisors]
  refine ⟨?_, h1⟩
  by_contra h
  refine hp ?_
  rw [padicValRat, padicValInt, padicValNat.eq_zero_of_not_dvd fun h2 => h (h2.mul_right _),
    padicValNat.eq_zero_of_not_dvd fun h2 => h (h2.mul_left _)]
  rfl

variable {A : Type*} [AddCommGroup A]

private lemma primeSum_mul (c : Nat.Primes → A) {s t : ℚ} (hs : s ≠ 0) (ht : t ≠ 0) :
    ∑ᶠ p : Nat.Primes, padicValRat p (s * t) • c p =
      ∑ᶠ p : Nat.Primes, padicValRat p s • c p + ∑ᶠ p : Nat.Primes, padicValRat p t • c p := by
  rw [← finsum_add_distrib]
  · refine finsum_congr fun p => ?_
    have : Fact (p : ℕ).Prime := ⟨p.2⟩
    rw [padicValRat.mul hs ht, add_smul]
  · exact (finite_support hs).subset fun p hp h => hp (by simp only [h, zero_smul])
  · exact (finite_support ht).subset fun p hp h => hp (by simp only [h, zero_smul])

private lemma primeSum_prime (c : Nat.Primes → A) (q : Nat.Primes) :
    ∑ᶠ p : Nat.Primes, padicValRat p ((q : ℕ) : ℚ) • c p = c q := by
  rw [finsum_eq_single _ q]
  · rw [padicValRat.self q.2.one_lt, one_smul]
  · intro p hp
    have h1 : ¬ (p : ℕ) ∣ q := fun h =>
      hp (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.2 q.2).1 h))
    rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd h1, Nat.cast_zero, zero_smul]

/-- A function that is additive on products of positive rational numbers is a sum over primes. -/
private lemma eq_primeSum {χ : ℚ → A} (h : ∀ s t : ℚ, 0 < s → 0 < t → χ (s * t) = χ s + χ t)
    {t : ℚ} (ht : 0 < t) : χ t = ∑ᶠ p : Nat.Primes, padicValRat p t • χ (p : ℕ) := by
  let δ : ℚ → A := fun t => χ t - ∑ᶠ p : Nat.Primes, padicValRat p t • χ (p : ℕ)
  have hδ : ∀ s t : ℚ, 0 < s → 0 < t → δ (s * t) = δ s + δ t := fun s t hs ht => by
    simp only [δ]
    rw [h s t hs ht, primeSum_mul _ hs.ne' ht.ne']
    abel
  have h1 : ∀ n : ℕ, 0 < n → δ n = 0 := by
    intro n
    induction n using Nat.recOnMul with
    | zero => exact fun h0 => absurd h0 (lt_irrefl 0)
    | one =>
      intro _
      have := hδ 1 1 one_pos one_pos
      rw [mul_one] at this
      simpa using this
    | prime p hpp =>
      exact fun _ => sub_eq_zero.2 (primeSum_prime (fun q => χ (q : ℕ)) ⟨p, hpp⟩).symm
    | mul a b ha hb =>
      intro hab
      have ha0 : 0 < a := Nat.pos_of_mul_pos_right hab
      have hb0 : 0 < b := Nat.pos_of_mul_pos_left hab
      rw [Nat.cast_mul, hδ _ _ (by exact_mod_cast ha0) (by exact_mod_cast hb0), ha ha0, hb hb0,
        add_zero]
  have h2 := hδ (t * t.den) t.den (by have := t.den_pos; positivity) (by exact_mod_cast t.den_pos)
  obtain ⟨h3, h4⟩ := eq_nat_div_sq ht
  rw [mul_assoc, ← sq, h4, h1 _ h3, h1 _ t.den_pos, add_zero,
    hδ t t.den ht (by exact_mod_cast t.den_pos), h1 _ t.den_pos, add_zero] at h2
  exact sub_eq_zero.1 h2.symm

end primes

section main
variable {A : Type*} [AddCommGroup A] {n : ℕ} {o : Fin n → ℚ}

/-- The numbers `1 / (1 + u ⬝ u)` are the attained innovations of `ℚ⁴`. -/
private lemma attained_four {x : Fin 4 → ℚ} (hx : x ≠ 0) :
    attained (dot 4) x = {t | ∃ u : Fin 3 → ℚ, t = 1 / (1 + u ⬝ᵥ u)} := by
  refine (attained_dotProduct_four hx).trans (Set.ext fun t => ⟨?_, ?_⟩)
  · rintro ⟨a, b, c, rfl⟩
    exact ⟨![a, b, c], by simp [dotProduct, Fin.sum_univ_three, sq, add_assoc]⟩
  · rintro ⟨u, rfl⟩
    exact ⟨u 0, u 1, u 2, by simp [dotProduct, Fin.sum_univ_three, sq, add_assoc]⟩

/-- In `ℚ⁴` the linked law gives a sum over primes. -/
private lemma exists_primeSum {x : Fin 4 → ℚ} (hx : x ≠ 0) {f : ℚ → A}
    (h : ∀ a s : ℚ, Linked (dot 4) x a s → f (a * s) - f 1 = (f a - f 1) + (f s - f 1)) :
    ∃ c : Nat.Primes → A, ∀ u : Fin 3 → ℚ, f (1 / (1 + u ⬝ᵥ u)) =
      f 1 + ∑ᶠ p : Nat.Primes, padicValRat p (1 / (1 + u ⬝ᵥ u)) • c p := by
  have h1 := ((clock_admissible_orderFree_tfae (dot_symm 4) dot_ne hx f).1.out 1 3).2 h
  obtain ⟨χ, h2, h3⟩ := ((dotProduct_orderFree_tfae (Or.inl rfl) hx f).1.out 1 3).1 h1
  refine ⟨fun p => χ (p : ℕ), fun u => ?_⟩
  rw [h3 _ ((attained_four hx).symm ▸ ⟨u, rfl⟩), ← eq_primeSum (χ := χ)]
  · intro s t hs ht
    obtain ⟨y, hy, rfl⟩ := exists_four_squares hs
    obtain ⟨z, hz, rfl⟩ := exists_four_squares ht
    exact h2 y z hy hz
  · have := dot_self_nonneg u
    positivity

/-- The coefficients are determined by the numbers `1 / (1 + u ⬝ u)`. -/
private lemma coeff_unique {c c' : Nat.Primes → A}
    (h : ∀ u : Fin 3 → ℚ, ∑ᶠ p : Nat.Primes, padicValRat p (1 / (1 + u ⬝ᵥ u)) • c p =
      ∑ᶠ p : Nat.Primes, padicValRat p (1 / (1 + u ⬝ᵥ u)) • c' p) : c = c' := by
  have hx : (Pi.single 0 1 : Fin 4 → ℚ) ≠ 0 := Pi.single_ne_zero_iff.2 one_ne_zero
  have hadd : ∀ (b : Nat.Primes → A) (x y : Fin 4 → ℚ), x ≠ 0 → y ≠ 0 →
      ∑ᶠ p : Nat.Primes, padicValRat p ((x ⬝ᵥ x) * (y ⬝ᵥ y)) • b p =
        ∑ᶠ p : Nat.Primes, padicValRat p (x ⬝ᵥ x) • b p +
          ∑ᶠ p : Nat.Primes, padicValRat p (y ⬝ᵥ y) • b p := fun b x y hx hy =>
    primeSum_mul b (dot_ne x hx) (dot_ne y hy)
  have h1 : ∀ b : Nat.Primes → A, ∑ᶠ p : Nat.Primes, padicValRat p (1 : ℚ) • b p = 0 := fun b => by
    simp
  funext p
  obtain ⟨x, hx0, hxp⟩ := exists_four_squares (t := ((p : ℕ) : ℚ)) (by exact_mod_cast p.2.pos)
  have h2 := ((dotProduct_orderFree_tfae (Or.inl rfl) hx
    (fun t => ∑ᶠ p : Nat.Primes, padicValRat p t • c' p)).2 _ (hadd c')
    (fun a _ => by rw [h1, zero_add])).2 (fun t => ∑ᶠ p : Nat.Primes, padicValRat p t • c p)
    (hadd c) (fun a ha => by
      obtain ⟨u, rfl⟩ := (attained_four hx).subset ha
      rw [h1, zero_add]
      exact (h u).symm) x hx0
  rwa [hxp, primeSum_prime, primeSum_prime] at h2

/-- **Attained innovations of rational spaces.** For the dot product on `ℚⁿ` and any seed `o ≠ 0`,
the attained innovations are all rational numbers in `(0, 1]` exactly if `n ≥ 5`. -/
theorem attained_dotProduct_rational (ho : o ≠ 0) :
    attained (dotProductBilin ℚ ℚ) o = Set.Ioc (0 : ℚ) 1 ↔ 5 ≤ n := by
  change attained (dot n) o = _ ↔ _
  constructor
  · intro h
    by_contra! hn
    obtain ⟨m, hm⟩ : ∃ m, 4 = m + n := ⟨4 - n, by omega⟩
    have hJ : ∃ J : (Fin n → ℚ) →ₗ[ℚ] (Fin 4 → ℚ), ∀ u v, J u ⬝ᵥ J v = u ⬝ᵥ v := by
      rw [hm]
      exact ⟨lastCoords m n, lastCoords_dot⟩
    obtain ⟨J, hJ⟩ := hJ
    have h1 : (1 / 8 : ℚ) ∈ attained (dot 4) (J o) :=
      attained_map hJ ho (h ▸ ⟨by norm_num, by norm_num⟩)
    rw [show dot 4 = dotProductBilin ℚ ℚ from rfl,
      attained_dotProduct_four ((map_ne_zero_iff J (isometry_injective hJ)).2 ho)] at h1
    obtain ⟨a, b, c, h2⟩ := h1
    have h3 : 0 < 1 + a ^ 2 + b ^ 2 + c ^ 2 := by positivity
    rw [div_eq_div_iff (by norm_num) h3.ne'] at h2
    exact (D5.S3.QuadraticForms.LegendreThreeSquares.rational_ternary_iff 7).1
      ⟨a, b, c, by push_cast; linarith⟩ ⟨0, 0, rfl⟩
  intro hn
  ext t
  constructor
  · rintro ⟨h1, L, -, h2⟩
    have h3 := (innovations_mem_Icc (dot_symm n) (fun x hx => dot_self_pos hx) ho L).1 t h2
    exact ⟨h3.1.lt_of_ne' h1, h3.2⟩
  · rintro ⟨h1, h2⟩
    rcases h2.lt_or_eq with h2 | rfl
    · obtain ⟨s, h3, -⟩ := exists_linked hn ho ⟨h1, h2⟩
      exact ((attained_eq (dot_symm n) dot_ne ho).2.2.1 _ _ h3).1
    · obtain ⟨J, x, e, -, -, rfl, he, hJe⟩ := exists_frame hn ho
      have he0 : e ≠ 0 := by
        rintro rfl
        simp at he
      have h3 := ((innovation_values (dot_symm n) dot_ne (span ℚ {J x})).2.1 e he0).2 fun u hu => by
        obtain ⟨l, rfl⟩ := mem_span_singleton.1 hu
        rw [map_smul, LinearMap.smul_apply, dot_apply, hJe, smul_zero]
      rw [(attained_eq (dot_symm n) dot_ne ho).2.1]
      exact ⟨_, e, inferInstance, mem_span_singleton_self _, fun h4 => one_ne_zero
        (h3.symm.trans (((innovation_values (dot_symm n) dot_ne _).1 e).2 h4)), h3.symm⟩

/-- **Rational spaces of dimension at least four.** For the dot product on `ℚⁿ` with `n ≥ 4` and any
seed `o ≠ 0`, the clock `T_f` is invariant under permutations of admissible lists iff there are
elements `c_p`, one for each prime `p`, with `f(t) = f(1) + ∑_p v_p(t) c_p` for every attained
innovation `t`. The `c_p` are then unique, and `T_f(L) = m f(1) + ∑_p v_p(D(L)) c_p` for every
admissible list of length `m`. -/
theorem rational_orderFree_iff (hn : 4 ≤ n) (ho : o ≠ 0) (f : ℚ → A) :
    ((∀ L L' : List (Fin n → ℚ), Admissible ℚ o L → L.Perm L' →
        clock (dotProductBilin ℚ ℚ) o f L = clock (dotProductBilin ℚ ℚ) o f L') ↔
      ∃! c : Nat.Primes → A, ∀ t ∈ attained (dotProductBilin ℚ ℚ) o,
        f t = f 1 + ∑ᶠ p : Nat.Primes, padicValRat p t • c p) ∧
    ∀ c : Nat.Primes → A, (∀ t ∈ attained (dotProductBilin ℚ ℚ) o,
        f t = f 1 + ∑ᶠ p : Nat.Primes, padicValRat p t • c p) →
      ∀ L : List (Fin n → ℚ), Admissible ℚ o L →
        clock (dotProductBilin ℚ ℚ) o f L = L.length • f 1 +
          ∑ᶠ p : Nat.Primes, padicValRat p (gramRatio (dotProductBilin ℚ ℚ) o L) • c p := by
  have hs := dot_symm n
  have hlaw := (clock_admissible_orderFree_tfae hs dot_ne ho f).1.out 1 3
  -- the numbers `1 / (1 + u ⬝ u)` are attained, and up to a linked step there are no others
  have hS : (∀ u : Fin 3 → ℚ, 1 / (1 + u ⬝ᵥ u) ∈ attained (dot n) o) ∧
      ∀ t ∈ attained (dot n) o, (∃ u : Fin 3 → ℚ, t = 1 / (1 + u ⬝ᵥ u)) ∨
        ∃ s, Linked (dot n) o t s ∧ (∃ u : Fin 3 → ℚ, s = 1 / (1 + u ⬝ᵥ u)) ∧
          ∃ u : Fin 3 → ℚ, t * s = 1 / (1 + u ⬝ᵥ u) := by
    rcases hn.eq_or_lt with rfl | hn
    · rw [attained_four ho]
      exact ⟨fun u => ⟨u, rfl⟩, fun t ht => Or.inl ht⟩
    · have h1 : attained (dot n) o = Set.Ioc (0 : ℚ) 1 := (attained_dotProduct_rational ho).2 hn
      rw [h1]
      refine ⟨fun u => ?_, fun t ht => ?_⟩
      · have h2 := dot_self_nonneg u
        exact ⟨by positivity, by rw [div_le_one (by positivity)]; linarith⟩
      · rcases ht.2.lt_or_eq with h2 | rfl
        · exact Or.inr (exists_linked hn ho ⟨ht.1, h2⟩)
        · exact Or.inl ⟨0, by simp⟩
  refine ⟨⟨fun h => ?_, fun ⟨c, hc, _⟩ => ?_⟩, fun c hc L hL => ?_⟩
  · have h1 := hlaw.1 h
    obtain ⟨c, hc⟩ : ∃ c : Nat.Primes → A, ∀ u : Fin 3 → ℚ, f (1 / (1 + u ⬝ᵥ u)) =
        f 1 + ∑ᶠ p : Nat.Primes, padicValRat p (1 / (1 + u ⬝ᵥ u)) • c p := by
      rcases hn.eq_or_lt with rfl | hn
      · exact exists_primeSum ho h1
      · obtain ⟨J, x, -, hJ, hx, rfl, -⟩ := exists_frame hn ho
        exact exists_primeSum hx fun a s has => h1 a s (linked_map hJ has)
    refine ⟨c, fun t ht => ?_, fun c' hc' => coeff_unique fun u => ?_⟩
    · rcases hS.2 t ht with ⟨u, rfl⟩ | ⟨s, h2, ⟨u, rfl⟩, v, h3⟩
      · exact hc u
      · have h4 := h1 _ _ h2
        have h5 := primeSum_mul c ht.1 ((hS.1 u).1)
        rw [h3, hc u, hc v, ← h3, h5] at h4
        rw [add_sub_cancel_left, add_sub_cancel_left, add_left_inj] at h4
        rw [h4, add_sub_cancel]
    · exact add_left_cancel ((hc' _ (hS.1 u)).symm.trans (hc u))
  · refine hlaw.2 fun a s has => ?_
    obtain ⟨h1, h2, h3⟩ := (attained_eq hs dot_ne ho).2.2.1 a s has
    rw [hc _ h1, hc _ h2, hc _ h3, primeSum_mul c h1.1 h2.1]
    abel
  · let χ : Additive (⊤ : Subgroup ℚˣ) →+ A :=
      { toFun := fun u => ∑ᶠ p : Nat.Primes, padicValRat p ((u.toMul : ℚˣ) : ℚ) • c p
        map_zero' := by simp
        map_add' := fun u v => primeSum_mul c (Units.ne_zero _) (Units.ne_zero _) }
    obtain ⟨d, h1, h2⟩ := clock_eq_of_hom hs dot_ne (f := f) ⊤ χ (fun _ _ => Subgroup.mem_top _)
      (fun u hu => sub_eq_iff_eq_add'.2 (hc _ hu)) hL
    rw [show dotProductBilin ℚ ℚ = dot n from rfl, h2, ← h1]
    rfl

end main

end D5.S3.LinearAlgebra.OrderFreeInnovations.RationalClocks
