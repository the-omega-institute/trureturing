/- GID: D5/S3/Combinatorics/GroupActions/AffinePairs/OrbitLoads
   generality: I
   mirror-B: D5/B/S3/Combinatorics/GroupActions/AffinePairs/OrbitLoads
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Load values on pair orbits with scalar, diagonal or monomial linear part. -/

import D5.S3.Combinatorics.GroupActions.AffinePairs.CoordinateGroups
import D5.S3.Combinatorics.GroupActions.AffinePairs.DigitLoad
import Mathlib.Order.Bounds.Basic

/-!
# Loads on the orbits of three affine groups

The words have `n` digits in the field with four elements. A pair `(x, y)` of words has the binary
load of the preceding module.

* `scalar_orbit_load`: distribution, values, minimum and maximum of the load on the orbits of the
  group of the maps `w ↦ u • w + t` with a scalar `u ≠ 0`. They depend only on the numbers of the
  digits `1`, `ω` and `ω + 1` in the difference.
* `scalar_orbit_full_range`: an orbit reaches both `0` and `3 n` iff the difference is a nonzero
  constant word. No orbit takes all values between them if `n ≥ 2`.
* `coordinate_orbit_load`: if every coordinate has its own scalar, the values fill an interval.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.GroupActions.AffinePairs.OrbitLoads

open MulAction Polynomial QuadraticAlgebra
open DifferenceOrbits CoordinateGroups DigitLoad
open D5.S3.Quantum.Algebra.AffineWalsh

variable {ι : Type*} [Fintype ι]

/-- The number of the digits of `d` that are equal to `e`. -/
def digitCount (d : ι → Scalar) (e : Scalar) : ℕ := (Finset.univ.filter fun i => d i = e).card

/-! ### Scalars -/

private def omegaUnit : Scalarˣ :=
  ⟨ω, ω + 1, by decide +kernel, by decide +kernel⟩

private theorem unit_cases (u : Scalarˣ) : u = 1 ∨ u = omegaUnit ∨ u = omegaUnit ^ 2 := by
  have h : ∀ v : Scalar, v ≠ 0 → v = 1 ∨ v = ω ∨ v = ω ^ 2 := by decide +kernel
  rcases h u u.ne_zero with h | h | h
  · exact Or.inl (Units.ext h)
  · exact Or.inr (Or.inl (Units.ext h))
  · exact Or.inr (Or.inr (Units.ext h))

private theorem oddCount_smul (d : ι → Scalar) (v a b : Scalar) (hab : a ≠ b)
    (hv : ∀ e : Scalar, oddDigit (v * e) = if e = a ∨ e = b then 1 else 0) :
    oddCount (fun i => v * d i) = digitCount d a + digitCount d b := by
  classical
  rw [oddCount, digitCount, digitCount, ← Finset.card_union_of_disjoint
    (Finset.disjoint_filter.2 fun i _ h1 h2 => hab (h1.symm.trans h2)), ← Finset.filter_or,
    Finset.card_filter]
  exact Finset.sum_congr rfl fun i _ => hv (d i)

private theorem oddCount_units (d : ι → Scalar) :
    oddCount ((1 : Scalarˣ) • d) = digitCount d 1 + digitCount d ω ∧
    oddCount (omegaUnit • d) = digitCount d 1 + digitCount d (ω + 1) ∧
    oddCount ((omegaUnit ^ 2) • d) = digitCount d ω + digitCount d (ω + 1) :=
  ⟨oddCount_smul d 1 1 ω (by decide +kernel) (by decide +kernel),
    oddCount_smul d ω 1 (ω + 1) (by decide +kernel) (by decide +kernel),
    oddCount_smul d (ω ^ 2) ω (ω + 1) (by decide +kernel) (by decide +kernel)⟩

omit [Fintype ι] in
private theorem mem_orbit_units {d e : ι → Scalar} : e ∈ orbit Scalarˣ d ↔
    e = (1 : Scalarˣ) • d ∨ e = omegaUnit • d ∨ e = (omegaUnit ^ 2) • d := by
  constructor
  · rintro ⟨u, rfl⟩
    rcases unit_cases u with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩

private theorem sum_orbit_units [DecidableEq ι] {M : Type*} [AddCommMonoid M] {d : ι → Scalar}
    (hd : d ≠ 0) (f : (ι → Scalar) → M) :
    open Classical in
    ∑ e : ι → Scalar with e ∈ orbit Scalarˣ d, f e =
      f ((1 : Scalarˣ) • d) + (f (omegaUnit • d) + f ((omegaUnit ^ 2) • d)) := by
  classical
  have inj : Function.Injective fun u : Scalarˣ => u • d := fun u v h =>
    Units.ext (smul_left_injective Scalar hd h)
  have h : (Finset.univ.filter fun e : ι → Scalar => e ∈ orbit Scalarˣ d) =
      {(1 : Scalarˣ) • d, omegaUnit • d, (omegaUnit ^ 2) • d} := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, mem_orbit_units]
  have h1 : (1 : Scalarˣ) • d ≠ omegaUnit • d := fun h => absurd (inj h) (by decide +kernel)
  have h2 : (1 : Scalarˣ) • d ≠ (omegaUnit ^ 2) • d := fun h =>
    absurd (inj h) (by decide +kernel)
  have h3 : omegaUnit • d ≠ (omegaUnit ^ 2) • d := fun h => absurd (inj h) (by decide +kernel)
  rw [h, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, h1, h2,
    or_self, not_false_eq_true]), Finset.sum_insert (by simp only [Finset.mem_singleton, h3,
    not_false_eq_true]), Finset.sum_singleton]

/-- Let `x` and `y` be words with `n` digits, and let `a`, `b`, `c` count the digits `1`, `ω` and
`ω + 1` of `x - y`. On the orbit of `(x, y)` under the maps `w ↦ u • w + t` with a scalar `u ≠ 0`,
the generating polynomial of the load is a sum of three terms, one for each of the numbers `a + b`,
`a + c`, `b + c`. If `x = y`, it is a single term. The values are `s + 2 * j` with `j ≤ n` and `s`
one of the three numbers. The least value is `a + b + c - max a b c` and the greatest value is
`2 * n + (a + b + c) - min a b c`. -/
theorem scalar_orbit_load [DecidableEq ι] (x y : ι → Scalar) (a b c : ℕ)
    (ha : digitCount (x - y) 1 = a) (hb : digitCount (x - y) ω = b)
    (hc : digitCount (x - y) (ω + 1) = c) :
    open Classical in
    ∑ p : (ι → Scalar) × (ι → Scalar) with p ∈ orbit (affineGroup Scalarˣ (ι → Scalar)) (x, y),
        (X : ℕ[X]) ^ load p =
      (if x = y then loadPolynomial (Fintype.card ι) 0 else
        loadPolynomial (Fintype.card ι) (a + b) + loadPolynomial (Fintype.card ι) (a + c) +
          loadPolynomial (Fintype.card ι) (b + c)) ∧
    load '' orbit (affineGroup Scalarˣ (ι → Scalar)) (x, y) =
      {v | ∃ s, (s = a + b ∨ s = a + c ∨ s = b + c) ∧ ∃ j ≤ Fintype.card ι, v = s + 2 * j} ∧
    IsLeast (load '' orbit (affineGroup Scalarˣ (ι → Scalar)) (x, y))
      (a + b + c - max a (max b c)) ∧
    IsGreatest (load '' orbit (affineGroup Scalarˣ (ι → Scalar)) (x, y))
      (2 * Fintype.card ι + (a + b + c) - min a (min b c)) := by
  classical
  obtain ⟨hpoly, hval⟩ := affine_orbit_load Scalarˣ (x, y)
  obtain ⟨h1, h2, h3⟩ := oddCount_units (x - y)
  rw [ha, hb] at h1
  rw [ha, hc] at h2
  rw [hb, hc] at h3
  have hvalues : load '' orbit (affineGroup Scalarˣ (ι → Scalar)) (x, y) =
      {v | ∃ s, (s = a + b ∨ s = a + c ∨ s = b + c) ∧ ∃ j ≤ Fintype.card ι, v = s + 2 * j} := by
    rw [hval]
    ext v
    constructor
    · rintro ⟨e, he, h⟩
      refine ⟨oddCount e, ?_, h⟩
      rcases mem_orbit_units.1 he with rfl | rfl | rfl
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
    · rintro ⟨s, rfl | rfl | rfl, h⟩
      · exact ⟨_, mem_orbit_units.2 (Or.inl rfl), h1 ▸ h⟩
      · exact ⟨_, mem_orbit_units.2 (Or.inr (Or.inl rfl)), h2 ▸ h⟩
      · exact ⟨_, mem_orbit_units.2 (Or.inr (Or.inr rfl)), h3 ▸ h⟩
  refine ⟨?_, hvalues, ?_, ?_⟩
  · rw [hpoly]
    split_ifs with hxy
    · subst hxy
      have h0 : (Finset.univ.filter fun e : ι → Scalar => e ∈ orbit Scalarˣ (x - x)) = {0} := by
        ext e
        simp [mem_orbit_iff, eq_comm]
      rw [h0, Finset.sum_singleton]
      congr 1
      exact Finset.sum_eq_zero fun i _ => (show oddDigit 0 = 0 by decide +kernel)
    · rw [sum_orbit_units (sub_ne_zero.2 hxy), h1, h2, h3, add_assoc]
  · rw [hvalues]
    refine ⟨?_, ?_⟩
    · by_cases h1 : b ≤ a ∧ c ≤ a
      · exact ⟨b + c, Or.inr (Or.inr rfl), 0, Nat.zero_le _, by omega⟩
      · by_cases h2 : c ≤ b
        · exact ⟨a + c, Or.inr (Or.inl rfl), 0, Nat.zero_le _, by omega⟩
        · exact ⟨a + b, Or.inl rfl, 0, Nat.zero_le _, by omega⟩
    · rintro v ⟨s, hs, j, -, rfl⟩
      omega
  · rw [hvalues]
    refine ⟨?_, ?_⟩
    · by_cases h1 : a ≤ b ∧ a ≤ c
      · exact ⟨b + c, Or.inr (Or.inr rfl), _, le_rfl, by omega⟩
      · by_cases h2 : b ≤ c
        · exact ⟨a + c, Or.inr (Or.inl rfl), _, le_rfl, by omega⟩
        · exact ⟨a + b, Or.inl rfl, _, le_rfl, by omega⟩
    · rintro v ⟨s, hs, j, hj, rfl⟩
      omega

private theorem digitCount_sum (d : ι → Scalar) :
    digitCount d 1 + digitCount d ω + digitCount d (ω + 1) = hammingNorm d ∧
      hammingNorm d ≤ Fintype.card ι := by
  classical
  refine ⟨?_, hammingNorm_le_card_fintype⟩
  simp only [digitCount, hammingNorm, Finset.card_filter, ← Finset.sum_add_distrib]
  have h : ∀ e : Scalar, ((if e = 1 then 1 else 0) + if e = ω then 1 else 0) +
      (if e = ω + 1 then 1 else 0) = if e ≠ 0 then 1 else 0 := by decide +kernel
  exact Finset.sum_congr rfl fun i _ => h (d i)

private theorem digitCount_const (u e : Scalar) :
    digitCount (fun _ : ι => u) e = if u = e then Fintype.card ι else 0 := by
  by_cases h : u = e <;> simp [digitCount, h]

private theorem digitCount_const_unit (u : Scalarˣ) :
    (digitCount (fun _ : ι => (u : Scalar)) 1 = Fintype.card ι ∧
      digitCount (fun _ : ι => (u : Scalar)) ω = 0 ∧
      digitCount (fun _ : ι => (u : Scalar)) (ω + 1) = 0) ∨
    (digitCount (fun _ : ι => (u : Scalar)) 1 = 0 ∧
      digitCount (fun _ : ι => (u : Scalar)) ω = Fintype.card ι ∧
      digitCount (fun _ : ι => (u : Scalar)) (ω + 1) = 0) ∨
    (digitCount (fun _ : ι => (u : Scalar)) 1 = 0 ∧
      digitCount (fun _ : ι => (u : Scalar)) ω = 0 ∧
      digitCount (fun _ : ι => (u : Scalar)) (ω + 1) = Fintype.card ι) := by
  have h : ∀ v : Scalar, v ≠ 0 → (v = 1 ∧ v ≠ ω ∧ v ≠ ω + 1) ∨ (v ≠ 1 ∧ v = ω ∧ v ≠ ω + 1) ∨
      (v ≠ 1 ∧ v ≠ ω ∧ v = ω + 1) := by decide +kernel
  simp only [digitCount_const]
  rcases h u u.ne_zero with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨ite_eq_left h1, ite_eq_right h2, ite_eq_right h3⟩
  · exact Or.inr (Or.inl ⟨ite_eq_right h1, ite_eq_left h2, ite_eq_right h3⟩)
  · exact Or.inr (Or.inr ⟨ite_eq_right h1, ite_eq_right h2, ite_eq_left h3⟩)

private theorem eq_const_of_digitCount {d : ι → Scalar} {e : Scalar}
    (h : digitCount d e = Fintype.card ι) : d = fun _ => e :=
  funext fun i => (Finset.mem_filter.1
    ((Finset.ext_iff.1 (Finset.eq_univ_of_card _ h) i).2 (Finset.mem_univ i))).2

/-- The orbit of a pair `(x, y)` of words with `n` digits under the maps `w ↦ u • w + t` contains
pairs with load `0` and pairs with load `3 * n` iff all digits of `x - y` are equal and nonzero.
In that case the load takes on the orbit exactly the values `2 * j` and `n + 2 * j` with `j ≤ n`.
If `n ≥ 2`, no orbit takes all values from `0` to `3 * n`. -/
theorem scalar_orbit_full_range (x y : ι → Scalar) :
    ((0 ∈ load '' orbit (affineGroup Scalarˣ (ι → Scalar)) (x, y) ∧
        3 * Fintype.card ι ∈ load '' orbit (affineGroup Scalarˣ (ι → Scalar)) (x, y)) ↔
      ∃ u : Scalarˣ, x - y = fun _ => (u : Scalar)) ∧
    ((∃ u : Scalarˣ, x - y = fun _ => (u : Scalar)) →
      load '' orbit (affineGroup Scalarˣ (ι → Scalar)) (x, y) =
        {v | ∃ j ≤ Fintype.card ι, v = 2 * j ∨ v = Fintype.card ι + 2 * j}) ∧
    (2 ≤ Fintype.card ι →
      ¬ Set.Iic (3 * Fintype.card ι) ⊆
        load '' orbit (affineGroup Scalarˣ (ι → Scalar)) (x, y)) := by
  classical
  obtain ⟨hsum, hle⟩ := digitCount_sum (x - y)
  obtain ⟨-, hval, -, -⟩ := scalar_orbit_load x y _ _ _ rfl rfl rfl
  have hconst : (∃ u : Scalarˣ, x - y = fun _ => (u : Scalar)) →
      load '' orbit (affineGroup Scalarˣ (ι → Scalar)) (x, y) =
        {v | ∃ j ≤ Fintype.card ι, v = 2 * j ∨ v = Fintype.card ι + 2 * j} := by
    rintro ⟨u, hu⟩
    have hc := digitCount_const_unit (ι := ι) u
    rw [← hu] at hc
    rw [hval]
    ext v
    constructor
    · rintro ⟨s, hs, j, hj, rfl⟩
      exact ⟨j, hj, by omega⟩
    · rintro ⟨j, hj, h | h⟩
      · exact ⟨0, by omega, j, hj, by omega⟩
      · exact ⟨Fintype.card ι, by omega, j, hj, h⟩
  refine ⟨⟨?_, fun h => ?_⟩, hconst, fun hn h => ?_⟩
  · rw [hval]
    rintro ⟨⟨s₀, h₀, j₀, -, e₀⟩, s₁, h₁, j₁, hj₁, e₁⟩
    have : digitCount (x - y) 1 = Fintype.card ι ∨ digitCount (x - y) ω = Fintype.card ι ∨
        digitCount (x - y) (ω + 1) = Fintype.card ι := by omega
    rcases this with h | h | h
    · exact ⟨1, eq_const_of_digitCount h⟩
    · exact ⟨omegaUnit, eq_const_of_digitCount h⟩
    · exact ⟨omegaUnit⁻¹, eq_const_of_digitCount h⟩
  · rw [hconst h]
    exact ⟨⟨0, Nat.zero_le _, Or.inl rfl⟩, Fintype.card ι, le_rfl, Or.inr (by omega)⟩
  · rw [hval] at h
    obtain ⟨s₀, h₀, j₀, _, e₀⟩ := h (show 0 ∈ Set.Iic (3 * Fintype.card ι) from Nat.zero_le _)
    obtain ⟨s₁, h₁, j₁, _, e₁⟩ := h (show 1 ∈ Set.Iic (3 * Fintype.card ι) from by
      rw [Set.mem_Iic]; omega)
    obtain ⟨s₂, h₂, j₂, _, e₂⟩ := h (show 3 * Fintype.card ι ∈ Set.Iic (3 * Fintype.card ι) from
      Set.mem_Iic.2 le_rfl)
    omega

/-! ### One scalar for each coordinate -/

private theorem exists_scaled (d : ι → Scalar) (s : ℕ) (hs : s ≤ hammingNorm d) :
    ∃ e ∈ orbit (ι → Scalarˣ) d, oddCount e = s := by
  classical
  obtain ⟨J, hJ, hJs⟩ := Finset.exists_subset_card_eq hs
  have key : ∀ (a : Scalar) (j : Bool), (j = true → a ≠ 0) →
      ∃ u : Scalar, u ≠ 0 ∧ oddDigit (u * a) = if j then 1 else 0 := by decide +kernel
  have hne : ∀ i, decide (i ∈ J) = true → d i ≠ 0 := fun i hi =>
    (Finset.mem_filter.1 (hJ (of_decide_eq_true hi))).2
  choose u hu using fun i => key (d i) (decide (i ∈ J)) (hne i)
  refine ⟨_, ⟨fun i => Units.mk0 (u i) (hu i).1, rfl⟩, ?_⟩
  change ∑ i, oddDigit (u i * d i) = s
  simp only [(hu _).2, decide_eq_true_eq]
  rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, hJs, Nat.cast_id]

private theorem oddCount_le_hammingNorm (d : ι → Scalar) : oddCount d ≤ hammingNorm d := by
  rw [oddCount, hammingNorm, Finset.card_filter]
  refine Finset.sum_le_sum fun i _ => ?_
  generalize d i = e
  revert e; decide +kernel

/-- Let the maps `w ↦ (u i * w i + t i)` with scalars `u i ≠ 0` act on pairs of words with `n`
digits. On the orbit of `(x, y)` the load takes all values from `0` to `2 * n + m`, where `m > 0` is
the Hamming distance of `x` and `y`. If `x = y`, it takes the values `0, 2, …, 2 * n`. The values
are the same if permutations of the coordinates are added to the group. -/
theorem coordinate_orbit_load (x y : ι → Scalar) :
    load '' orbit (affineGroup (ι → Scalarˣ) (ι → Scalar)) (x, y) =
      (if x = y then {v | ∃ j ≤ Fintype.card ι, v = 2 * j} else
        Set.Iic (2 * Fintype.card ι + hammingDist x y)) ∧
    load '' orbit (affineGroup (monomialGroup Scalar ι) (ι → Scalar)) (x, y) =
      load '' orbit (affineGroup (ι → Scalarˣ) (ι → Scalar)) (x, y) := by
  classical
  have hm : hammingNorm (x - y) = hammingDist x y := by
    simp only [hammingDist, hammingNorm, Pi.sub_apply, ne_eq, sub_eq_zero]
  have hn : hammingDist x y ≤ Fintype.card ι := hammingDist_le_card_fintype
  have hdiag : load '' orbit (affineGroup (ι → Scalarˣ) (ι → Scalar)) (x, y) =
      {v | ∃ s ≤ hammingDist x y, ∃ j ≤ Fintype.card ι, v = s + 2 * j} := by
    rw [(affine_orbit_load (ι → Scalarˣ) (x, y)).2]
    ext v
    constructor
    · rintro ⟨e, he, h⟩
      refine ⟨oddCount e, ?_, h⟩
      have h1 : hammingNorm e = hammingNorm (x - y) := by
        obtain ⟨u, rfl⟩ := he
        exact congrArg Finset.card
          (Finset.filter_congr fun i _ => not_congr (u i).mul_right_eq_zero)
      exact hm ▸ h1 ▸ oddCount_le_hammingNorm e
    · rintro ⟨s, hs, h⟩
      obtain ⟨e, he, rfl⟩ := exists_scaled (x - y) s (hm ▸ hs)
      exact ⟨e, he, h⟩
  refine ⟨?_, Set.Subset.antisymm ?_ ?_⟩
  · rw [hdiag]
    ext v
    split_ifs with hxy
    · rw [hxy, hammingDist_self]
      constructor
      · rintro ⟨s, hs, j, hj, rfl⟩
        exact ⟨j, hj, by omega⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨0, le_rfl, j, hj, by omega⟩
    · have hpos : 0 < hammingDist x y := hammingDist_pos.2 hxy
      constructor
      · rintro ⟨s, hs, j, hj, rfl⟩
        rw [Set.mem_Iic]; omega
      · intro hv
        rw [Set.mem_Iic] at hv
        by_cases h1 : v ≤ 2 * Fintype.card ι + 1
        · exact ⟨v % 2, by omega, v / 2, by omega, by omega⟩
        · exact ⟨v - 2 * Fintype.card ι, by omega, _, le_rfl, by omega⟩
  · rintro _ ⟨⟨x', y'⟩, h, rfl⟩
    rw [hdiag]
    have h1 : hammingDist x' y' = hammingDist x y := by
      rwa [(monomial_pairs (K := Scalar)).1] at h
    have h2 : load (x', y') ∈ load '' orbit (affineGroup (ι → Scalarˣ) (ι → Scalar)) (x', y') :=
      ⟨_, mem_orbit_self _, rfl⟩
    rw [(affine_orbit_load (ι → Scalarˣ) (x', y')).2] at h2
    obtain ⟨e, he, h3⟩ := h2
    refine ⟨oddCount e, ?_, h3⟩
    have h4 : hammingNorm e = hammingNorm (x' - y') := by
      obtain ⟨u, rfl⟩ := he
      exact congrArg Finset.card (Finset.filter_congr fun i _ => not_congr (u i).mul_right_eq_zero)
    have h5 : hammingNorm (x' - y') = hammingDist x' y' := by
      simp only [hammingDist, hammingNorm, Pi.sub_apply, ne_eq, sub_eq_zero]
    exact h1 ▸ h5 ▸ h4 ▸ oddCount_le_hammingNorm e
  · refine Set.image_mono ?_
    rintro ⟨x', y'⟩ h
    rw [(diagonal_pairs (K := Scalar)).1] at h
    rw [(monomial_pairs (K := Scalar)).1]
    exact congrArg Finset.card (Finset.filter_congr fun i _ => not_congr (h i))

end D5.S3.Combinatorics.GroupActions.AffinePairs.OrbitLoads
