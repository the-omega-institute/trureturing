/- GID: D5/S3/LinearAlgebra/Matrix/CornerSteps/TransvectionGeneration
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/Matrix/CornerSteps/TransvectionGeneration
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Generation of SL over Z[1/a] by transvections, reduction modulo q, and level two. -/

import D5.S3.LinearAlgebra.Matrix.CornerSteps.EvenColumnReduction
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Integer
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.RingTheory.Int.Basic

/-!
# Generation of special linear groups by transvections

Let `ι` be a finite type.

* `closure_transvection_eq_top`: the transvections generate `SL(ι, ℤ[1/a])` for every integer `a`,
  in particular `SL(ι, ℤ)`.
* `exists_smul_primitive`: an integral vector is a multiple of a primitive one.
* `exists_primitive_congr`: an integral vector that is unimodular modulo `q` lifts to a primitive
  one with the same support.
* `reduction_surjective_and_ker`: `SL(ι, ℤ) → SL(ι, ℤ/q)` is onto with kernel `Γ(q)`.
* `block_inf_congruence_two_le`: over `ℤ[1/b]` the transvections `E_ij(2r)` and the sign pairs of a
  block generate its level-two congruence subgroup.
-/

set_option autoImplicit false

namespace D5.S3.LinearAlgebra.Matrix.CornerSteps.TransvectionGeneration

open _root_.Matrix hiding transvection
open _root_.Matrix.SpecialLinearGroup (transvection)
open D5.S3.LinearAlgebra.Matrix.CornerSteps.EvenColumnReduction

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Reduction of integral matrices of determinant one modulo `q`. -/
def reduction (q : ℕ) : SpecialLinearGroup ι ℤ →* SpecialLinearGroup ι (ZMod q) :=
  SpecialLinearGroup.map (Int.castRingHom (ZMod q))

private theorem transvection_mulVec {R : Type*} [CommRing R] {i j : ι} (hij : i ≠ j) (r : R)
    (x : ι → R) : (transvection hij r).1 *ᵥ x = x + Pi.single i (r * x j) := by
  rw [SpecialLinearGroup.transvection_coe, add_mulVec, one_mulVec, single_mulVec_eq,
    ← Pi.single_smul, smul_eq_mul, mul_one]

private theorem map_transvection {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {i j : ι}
    (hij : i ≠ j) (r : R) :
    SpecialLinearGroup.map f (transvection hij r) = transvection hij (f r) := by
  ext a b
  simp [SpecialLinearGroup.transvection_coe, Matrix.single_apply, Matrix.one_apply, apply_ite f]

private theorem map_mulVec {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (g : SpecialLinearGroup ι R) (x : ι → R) :
    (SpecialLinearGroup.map f g).1 *ᵥ (f ∘ x) = f ∘ (g.1 *ᵥ x) := by
  ext i
  simp [mulVec, dotProduct]

private theorem map_mem_block {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {T : Finset ι} {d : R} {g : SpecialLinearGroup ι R}
    (hg : g ∈ blockSubgroup T ⊓ congruenceSubgroup d) :
    SpecialLinearGroup.map f g ∈ blockSubgroup T ⊓ congruenceSubgroup (f d) := by
  have h1 : ∀ i j, (1 : Matrix ι ι S) i j = f ((1 : Matrix ι ι R) i j) := fun i j => by
    rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
  refine ⟨fun j hj => ⟨fun i => ?_, fun i => ?_⟩, fun i j => ?_⟩
  · rw [h1, ← (hg.1 j hj).1 i]; rfl
  · rw [h1, ← (hg.1 j hj).2 i]; rfl
  · rw [h1]
    exact (map_dvd f (hg.2 i j)).trans (by rw [map_sub]; rfl)

/-- A subgroup that contains `E_ij(r)` contains `E_ij(s)` for every integer `s` with `r ∣ s`. -/
private theorem transvection_mem_of_dvd {H : Subgroup (SpecialLinearGroup ι ℤ)} {i j : ι}
    (hij : i ≠ j) {r : ℤ} (hr : transvection hij r ∈ H) {s : ℤ} (hs : r ∣ s) :
    transvection hij s ∈ H := by
  let A : AddSubgroup ℤ :=
    { carrier := {t | transvection hij t ∈ H}
      zero_mem' := by
        change transvection hij 0 ∈ H
        rw [SpecialLinearGroup.transvection_coeff_zero]; exact H.one_mem
      add_mem' := fun {a b} ha hb => by
        change transvection hij (a + b) ∈ H
        rw [SpecialLinearGroup.transvection_add]; exact H.mul_mem ha hb
      neg_mem' := fun {a} ha => by
        change transvection hij (-a) ∈ H
        rw [← SpecialLinearGroup.transvection_inv]; exact H.inv_mem ha }
  obtain ⟨k, rfl⟩ := hs
  have h : k • r ∈ A := A.zsmul_mem hr k
  rwa [smul_eq_mul, mul_comm] at h

/-- The sign pair is the square of `E_ij(1) E_ji(-1) E_ij(1)`. -/
private theorem signPair_eq_transvections {i j : ι} (hij : i ≠ j) :
    signPair hij = (transvection hij (1 : ℤ) * transvection hij.symm (-1 : ℤ) *
      transvection hij (1 : ℤ)) * (transvection hij (1 : ℤ) * transvection hij.symm (-1 : ℤ) *
        transvection hij (1 : ℤ)) := by
  refine Subtype.ext (Matrix.mulVec_injective (funext fun x => ?_))
  ext k
  simp only [signPair, mulVec_diagonal, SpecialLinearGroup.coe_mul, ← mulVec_mulVec,
    transvection_mulVec, Pi.add_apply, Pi.single_apply, ite_true, ite_eq_right hij,
    ite_eq_right hij.symm]
  by_cases hi : k = i
  · subst hi; simp [hij]
  · by_cases hj : k = j
    · subst hj; simp [hi]
    · simp [hi, hj]

/-! ### Primitive integral vectors -/

omit [DecidableEq ι] in
/-- **Content.** Every integral vector with at least one coordinate is an integer multiple of a
primitive vector. -/
theorem exists_smul_primitive [Nonempty ι] (y : ι → ℤ) :
    ∃ (d : ℤ) (x : ι → ℤ), y = d • x ∧ ∃ w : ι → ℤ, w ⬝ᵥ x = 1 := by
  classical
  by_cases hy : y = 0
  · obtain ⟨i⟩ := ‹Nonempty ι›
    exact ⟨0, Pi.single i 1, by rw [hy, zero_smul], Pi.single i 1, by simp⟩
  obtain ⟨d, hd⟩ := (IsPrincipalIdealRing.principal (Ideal.span (Set.range y))).principal
  have hdvd : ∀ i, d ∣ y i := fun i => by
    rw [← Ideal.mem_span_singleton, ← Ideal.submodule_span_eq, ← hd]
    exact Ideal.subset_span ⟨i, rfl⟩
  choose x hx using hdvd
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hy (funext fun i => by rw [hx i, zero_mul]; rfl)
  have hmem : d ∈ Ideal.span (Set.range y) := by
    rw [hd]; exact Submodule.mem_span_singleton_self d
  obtain ⟨w, hw⟩ := Ideal.mem_span_range_iff_exists_fun.1 hmem
  refine ⟨d, x, funext hx, w, ?_⟩
  apply mul_left_cancel₀ hd0
  rw [mul_one, dotProduct, Finset.mul_sum]
  conv_rhs => rw [← hw]
  exact Finset.sum_congr rfl fun i _ => by rw [hx i]; ring

/-- If `a`, `q`, `d` have no common factor and `d ≠ 0`, some `a + t q` is prime to `d`. -/
private theorem exists_isCoprime_add_mul (a q d : ℤ) (hd : d ≠ 0)
    (h : ∃ α β γ : ℤ, α * a + β * q + γ * d = 1) : ∃ t : ℤ, IsCoprime (a + t * q) d := by
  obtain ⟨α, β, γ, h⟩ := h
  refine ⟨∏ p ∈ d.natAbs.primeFactors.filter (fun p : ℕ => ¬ ((p : ℤ) ∣ a)), (p : ℤ), ?_⟩
  set t : ℤ := ∏ p ∈ d.natAbs.primeFactors.filter (fun p : ℕ => ¬ ((p : ℤ) ∣ a)), (p : ℤ)
  rw [Int.isCoprime_iff_gcd_eq_one]
  change Nat.Coprime (a + t * q).natAbs d.natAbs
  apply Nat.coprime_of_dvd
  intro p hp h1 h2
  have h1' : (p : ℤ) ∣ a + t * q := Int.natCast_dvd.2 h1
  have h2' : (p : ℤ) ∣ d := Int.natCast_dvd.2 h2
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  by_cases ha : (p : ℤ) ∣ a
  · have h3 : (p : ℤ) ∣ t * q := (dvd_add_right ha).1 h1'
    rcases hpZ.dvd_or_dvd h3 with h4 | h4
    · obtain ⟨r, hr, hpr⟩ := (Prime.dvd_finsetProd_iff hpZ _).1 h4
      rw [Finset.mem_filter] at hr
      have hrp := Nat.prime_of_mem_primeFactors hr.1
      have : p = r := (Nat.prime_dvd_prime_iff_eq hp hrp).1 (Int.natCast_dvd_natCast.1 hpr)
      subst this
      exact hr.2 ha
    · have : (p : ℤ) ∣ 1 := by
        rw [← h]
        exact dvd_add (dvd_add (ha.mul_left _) (h4.mul_left _)) (h2'.mul_left _)
      exact hpZ.not_dvd_one this
  · have h4 : (p : ℤ) ∣ t := by
      apply Finset.dvd_prod_of_mem (fun p : ℕ => (p : ℤ))
      rw [Finset.mem_filter]
      exact ⟨Nat.mem_primeFactors.2 ⟨hp, h2, Int.natAbs_ne_zero.2 hd⟩, ha⟩
    exact ha ((dvd_add_left (h4.mul_right q)).1 h1')

omit [DecidableEq ι] in
/-- **Primitive lifts.** Let `S` have at least two elements. An integral vector that is supported
in `S` and unimodular modulo `q` is congruent modulo `q` to a primitive integral vector supported
in `S`. -/
theorem exists_primitive_congr (S : Finset ι) (hS : 2 ≤ S.card) (q : ℤ) (y : ι → ℤ)
    (hy : ∀ j ∉ S, y j = 0) (hw : ∃ (w : ι → ℤ) (t : ℤ), w ⬝ᵥ y + t * q = 1) :
    ∃ x : ι → ℤ, (∀ j ∉ S, x j = 0) ∧ (∀ i, q ∣ x i - y i) ∧ ∃ w : ι → ℤ, w ⬝ᵥ x = 1 := by
  classical
  obtain ⟨w, t, hw⟩ := hw
  by_cases hq : q = 0
  · subst hq
    exact ⟨y, hy, fun i => by simp, w, by simpa using hw⟩
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < S.card)
  -- replace the entry at `a` by zero and make the entry at `b` nonzero
  let z : ι → ℤ := fun i => if i = a then 0 else if i = b ∧ y b = 0 then q else y i
  have hz : z ≠ 0 := by
    intro h
    have := congrFun h b
    by_cases hyb : y b = 0 <;> simp [z, hab.symm, hyb, hq] at this
  have : Nonempty ι := ⟨a⟩
  obtain ⟨d, x, hzx', v, hv⟩ := exists_smul_primitive z
  have hd : d ≠ 0 := by rintro rfl; exact hz (by rw [hzx', zero_smul])
  have hzx : ∀ i, z i = d * x i := fun i => congrFun hzx' i
  have hzy : ∀ i, i ≠ a → q ∣ z i - y i := by
    intro i hi
    by_cases h : i = b ∧ y b = 0
    · obtain ⟨rfl, h⟩ := h; simp [z, hi, h]
    · simp [z, hi, h]
  choose! k hk using hzy
  obtain ⟨s, r, m, hm⟩ := exists_isCoprime_add_mul (y a) q d hd
    ⟨w a, t - ∑ i ∈ Finset.univ.erase a, w i * k i, ∑ i ∈ Finset.univ.erase a, w i * x i, by
      rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at hw
      have : ∑ i ∈ Finset.univ.erase a, w i * y i =
          (∑ i ∈ Finset.univ.erase a, w i * x i) * d -
            (∑ i ∈ Finset.univ.erase a, w i * k i) * q := by
        rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        have h1 := hk i (Finset.ne_of_mem_erase hi)
        have h2 := hzx i
        linear_combination w i * h2 - w i * h1
      rw [this] at hw
      linear_combination hw⟩
  refine ⟨Function.update z a (y a + s * q), ?_, ?_, Function.update (m • v) a r, ?_⟩
  · intro j hj
    have hja : j ≠ a := by rintro rfl; exact hj ha
    have hjb : j ≠ b := by rintro rfl; exact hj hb
    simp [z, hja, hjb, hy j hj]
  · intro i
    by_cases hi : i = a
    · subst hi; simp
    · rw [Function.update_of_ne hi, hk i hi]; exact Dvd.intro _ rfl
  · rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    have hza : x a = 0 := by
      have : z a = 0 := by simp [z]
      rw [hzx a] at this
      exact (mul_eq_zero.1 this).resolve_left hd
    have hsum : ∑ i ∈ Finset.univ.erase a, v i * x i = 1 := by
      rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ a), hza, mul_zero,
        zero_add] at hv
      exact hv
    have : ∑ i ∈ Finset.univ.erase a, Function.update (m • v) a r i *
        Function.update z a (y a + s * q) i = m * d * ∑ i ∈ Finset.univ.erase a, v i * x i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hia := Finset.ne_of_mem_erase hi
      rw [Function.update_of_ne hia, Function.update_of_ne hia, hzx i]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [this, hsum, Function.update_self, Function.update_self]
    linear_combination hm

omit [DecidableEq ι] in
/-- A unimodular vector over `ℤ[1/a]` is a unit times a primitive integral vector. -/
private theorem exists_unit_smul_primitive (a : ℤ) {R : Type*} [CommRing R]
    [IsLocalization.Away a R] [Nontrivial R] (y : ι → R) (hw : ∃ w : ι → R, w ⬝ᵥ y = 1) :
    ∃ (u : Rˣ) (x : ι → ℤ), (∀ j, y j = 0 → x j = 0) ∧ (∃ w : ι → ℤ, w ⬝ᵥ x = 1) ∧
      ∀ i, y i = u * (x i : R) := by
  obtain ⟨w, hw⟩ := hw
  have hu : IsUnit ((a : ℤ) : R) := by
    simpa using IsLocalization.Away.algebraMap_isUnit (S := R) a
  have ha : a ≠ 0 := by
    rintro rfl
    simp at hu
  have hinj : ∀ z : ℤ, (z : R) = 0 → z = 0 := by
    intro z hz
    obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq (S := R) a (a := z) (b := 0) (by simpa)
    exact mul_left_cancel₀ (pow_ne_zero n ha) hn
  obtain ⟨⟨s, m, hm⟩, hb⟩ := IsLocalization.exist_integer_multiples_of_finite
    (Submonoid.powers a) y
  have hs : IsUnit ((s : ℤ) : R) := by
    rw [← hm]; push_cast; exact hu.pow m
  have hb' : ∀ i, ∃ z : ℤ, (z : R) = (s : R) * y i := by
    intro i
    obtain ⟨z, hz⟩ := hb i
    exact ⟨z, by simpa using hz⟩
  choose z hz using hb'
  have hz0 : z ≠ 0 := by
    rintro rfl
    have hy0 : ∀ i, y i = 0 := fun i => by
      have := hz i
      rw [Pi.zero_apply, Int.cast_zero] at this
      exact (hs.mul_right_eq_zero.1 this.symm)
    rw [show y = 0 from funext hy0, dotProduct_zero] at hw
    exact zero_ne_one hw
  obtain ⟨i₀, -⟩ : ∃ i, z i ≠ 0 := by
    by_contra h; push Not at h; exact hz0 (funext h)
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨d, x, hzx', hx⟩ := exists_smul_primitive z
  have hd : d ≠ 0 := by rintro rfl; exact hz0 (by rw [hzx', zero_smul])
  have hzx : ∀ i, z i = d * x i := fun i => congrFun hzx' i
  obtain ⟨σ, hσ⟩ := hs
  have hyx : ∀ i, y i = ((σ⁻¹ : Rˣ) : R) * d * x i := by
    intro i
    have h1 := hz i
    rw [hzx i, ← hσ] at h1
    rw [mul_assoc, ← Int.cast_mul, h1, Units.inv_mul_cancel_left]
  have hunit : IsUnit (((σ⁻¹ : Rˣ) : R) * d) := by
    apply IsUnit.of_mul_eq_one (∑ i, w i * x i)
    rw [← hw, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hyx i]; ring
  obtain ⟨u, hu'⟩ := hunit
  refine ⟨u, x, fun j hj => ?_, hx, fun i => by rw [hu', hyx i]⟩
  have h1 := hz j
  rw [hj, mul_zero] at h1
  have h2 := hinj _ h1
  rw [hzx j] at h2
  exact (mul_eq_zero.1 h2).resolve_left hd

/-! ### Generation by transvections -/

/-- A vector with a unit coordinate in a block is moved to any unit vector of the block. -/
private theorem exists_move_of_isUnit {R : Type*} [CommRing R] [Nontrivial R]
    (H : Subgroup (SpecialLinearGroup ι R)) (S : Finset ι) (hS : 2 ≤ S.card)
    (hE : ∀ i ∈ S, ∀ j ∈ S, ∀ hij : i ≠ j, ∀ r : R, transvection hij r ∈ H)
    (c : ι) (hc : c ∈ S) (y : ι → R) (hy : ∀ j ∉ S, y j = 0) (hu : ∃ j, IsUnit (y j)) :
    ∃ h ∈ H, h ∈ blockSubgroup S ∧ h.1 *ᵥ y = Pi.single c 1 := by
  -- it is enough to move the vector after one transvection of the block
  have step : ∀ {i j : ι} (_ : i ∈ S) (_ : j ∈ S) (hij : i ≠ j) (r : R) (y : ι → R),
      (∃ h ∈ H, h ∈ blockSubgroup S ∧ h.1 *ᵥ (y + Pi.single i (r * y j)) = Pi.single c 1) →
        ∃ h ∈ H, h ∈ blockSubgroup S ∧ h.1 *ᵥ y = Pi.single c 1 := by
    rintro i j hi hj hij r y ⟨h, hH, hhS, hhy⟩
    refine ⟨h * transvection hij r, H.mul_mem hH (hE i hi j hj hij r), mul_mem hhS
      ((generator_mem_block (R := R) hi hj hij).1 1 _ (one_dvd _)).1, ?_⟩
    rw [SpecialLinearGroup.coe_mul, ← mulVec_mulVec, transvection_mulVec, hhy]
  -- the transvections that clear a column with entry one at `c`
  have clear : ∀ T ⊆ S.erase c, ∀ y : ι → R, (∀ j, j ≠ c → j ∉ T → y j = 0) → y c = 1 →
      ∃ h ∈ H, h ∈ blockSubgroup S ∧ h.1 *ᵥ y = Pi.single c 1 := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _ y hy hyc
      refine ⟨1, H.one_mem, one_mem _, ?_⟩
      rw [SpecialLinearGroup.coe_one, one_mulVec]
      ext j
      by_cases hj : j = c
      · subst hj; simp [hyc]
      · simp [hj, hy j hj]
    | insert k T _ ih =>
      intro hT y hy hyc
      obtain ⟨hkc, hkS⟩ := Finset.mem_erase.1 (hT (Finset.mem_insert_self k T))
      refine step hkS hc hkc (-y k) y (ih ((Finset.subset_insert k T).trans hT) _ ?_ ?_)
      · intro j hjc hjT
        rw [Pi.add_apply, Pi.single_apply, hyc]
        split_ifs with hjk
        · subst hjk; ring
        · rw [hy j hjc (by simp [hjk, hjT]), add_zero]
      · simp [hyc, hkc.symm]
  -- a unit coordinate different from `c`
  have away : ∀ y : ι → R, (∀ j ∉ S, y j = 0) → (∃ j, j ≠ c ∧ IsUnit (y j)) →
      ∃ h ∈ H, h ∈ blockSubgroup S ∧ h.1 *ᵥ y = Pi.single c 1 := by
    rintro y hy ⟨j, hjc, u, hu⟩
    have hjS : j ∈ S := by
      by_contra h; rw [hy j h] at hu; exact u.ne_zero hu
    refine step hc hjS hjc.symm ((1 - y c) * ((u⁻¹ : Rˣ) : R)) y
      (clear (S.erase c) subset_rfl _ (fun k hkc hk => ?_) ?_)
    · have : k ∉ S := fun h => hk (Finset.mem_erase.2 ⟨hkc, h⟩)
      simp [hkc, hy k this]
    · rw [← hu]; simp [mul_assoc]
  obtain ⟨j, hj⟩ := hu
  by_cases hjc : j = c
  · subst hjc
    obtain ⟨u, hu⟩ := hj
    obtain ⟨k, hkS, hkj⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) j
    refine step hkS hc hkj ((1 - y k) * ((u⁻¹ : Rˣ) : R)) y (away _ (fun l hl => ?_) ⟨k, hkj, ?_⟩)
    · have : l ≠ k := by rintro rfl; exact hl hkS
      simp [this, hy l hl]
    · rw [← hu]; simp [mul_assoc]
  · exact away y hy ⟨j, hjc, hj⟩

/-- Let `y` be a unit times the image of a primitive integral vector supported in a block. The
transvections of the block move `y` to any unit vector of the block. -/
private theorem exists_move_of_lift {R : Type*} [CommRing R] [Nontrivial R]
    (H : Subgroup (SpecialLinearGroup ι R)) (S : Finset ι) (hS : 2 ≤ S.card)
    (hE : ∀ i ∈ S, ∀ j ∈ S, ∀ hij : i ≠ j, ∀ r : R, transvection hij r ∈ H)
    (c : ι) (hc : c ∈ S) (y : ι → R) (u : Rˣ) (x : ι → ℤ) (hxS : ∀ j ∉ S, x j = 0)
    (hxw : ∃ w : ι → ℤ, w ⬝ᵥ x = 1) (hyx : ∀ i, y i = u * (x i : R)) :
    ∃ h ∈ H, h ∈ blockSubgroup S ∧ h.1 *ᵥ y = Pi.single c 1 := by
  set H' := H.comap (SpecialLinearGroup.map (Int.castRingHom R)) with hH'
  have hE' : ∀ i ∈ S, ∀ j ∈ S, ∀ (hij : i ≠ j) (r : ℤ), transvection hij r ∈ H' := by
    intro i hi j hj hij r
    rw [hH', Subgroup.mem_comap, map_transvection]; exact hE i hi j hj hij _
  obtain ⟨h, hH, hhS, hhx⟩ := exists_move_to_odd_indicator S hS H'
    (fun i hi j hj hij => hE' i hi j hj hij 2)
    (fun i hi j hj hij => by
      rw [signPair_eq_transvections]
      exact H'.mul_mem (H'.mul_mem (H'.mul_mem (hE' _ hi _ hj _ _) (hE' _ hj _ hi _ _))
        (hE' _ hi _ hj _ _)) (H'.mul_mem (H'.mul_mem (hE' _ hi _ hj _ _) (hE' _ hj _ hi _ _))
        (hE' _ hi _ hj _ _))) x hxS hxw
  -- some coordinate is odd
  obtain ⟨j, hj⟩ : ∃ j, x j % 2 = 1 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨w, hw⟩ := exists_dual_mulVec h hxw
    rw [hhx] at hw
    have : (fun i => x i % 2) = 0 := by ext i; have := hcon i; simp; omega
    rw [this, dotProduct_zero] at hw
    exact zero_ne_one hw
  have hy' : y = (u : R) • (Int.castRingHom R ∘ x) := by ext i; simp [hyx]
  have hmove : (SpecialLinearGroup.map (Int.castRingHom R) h).1 *ᵥ y =
      (u : R) • (Int.castRingHom R ∘ fun i => x i % 2) := by
    rw [hy', mulVec_smul, map_mulVec, hhx]
  obtain ⟨h', hH', hhS', hhy'⟩ := exists_move_of_isUnit H S hS hE c hc
    ((SpecialLinearGroup.map (Int.castRingHom R) h).1 *ᵥ y)
    (fun k hk => by rw [hmove]; simp [hxS k hk])
    ⟨j, by rw [hmove]; simp [hj]⟩
  refine ⟨h' * SpecialLinearGroup.map (Int.castRingHom R) h, H.mul_mem hH' hH,
    mul_mem hhS' (map_mem_block _ hhS).1, ?_⟩
  rw [SpecialLinearGroup.coe_mul, ← mulVec_mulVec, hhy']

/-- If every unimodular vector over `R` is a unit times the image of a primitive integral vector
with the same support, then the transvections generate `SL(ι, R)`. -/
private theorem closure_eq_top_of_lift {R : Type*} [CommRing R]
    (hlift : Nontrivial R → ∀ S : Finset ι, 2 ≤ S.card → ∀ y : ι → R, (∀ j ∉ S, y j = 0) →
      (∃ w : ι → R, w ⬝ᵥ y = 1) → ∃ (u : Rˣ) (x : ι → ℤ), (∀ j ∉ S, x j = 0) ∧
        (∃ w : ι → ℤ, w ⬝ᵥ x = 1) ∧ ∀ i, y i = u * (x i : R)) :
    Subgroup.closure {g : SpecialLinearGroup ι R | ∃ (i j : ι) (hij : i ≠ j) (r : R),
      g = transvection hij r} = ⊤ := by
  rw [eq_top_iff]
  rintro g -
  set H := Subgroup.closure {g : SpecialLinearGroup ι R | ∃ (i j : ι) (hij : i ≠ j) (r : R),
      g = transvection hij r} with hHdef
  have hE : ∀ (i j : ι) (hij : i ≠ j) (r : R), transvection hij r ∈ H :=
    fun i j hij r => Subgroup.subset_closure ⟨i, j, hij, r, rfl⟩
  rcases subsingleton_or_nontrivial R with hR | hR
  · have : g = 1 := Subtype.ext (Subsingleton.elim _ _)
    rw [this]; exact H.one_mem
  refine block_inf_congruence_le 1 H Finset.univ (fun i _ j _ hij r _ => hE i j hij r) ?_
    ⟨fun j hj => absurd (Finset.mem_univ j) hj, fun _ _ => one_dvd _⟩
  intro S _ hS c hc y hy hw _
  obtain ⟨u, x, hxS, hxw, hyx⟩ := hlift hR S hS y hy hw
  obtain ⟨h, hH, hhS, hhy⟩ := exists_move_of_lift H S hS (fun i _ j _ => hE i j) c hc y u x hxS
    hxw hyx
  exact ⟨h, hH, ⟨hhS, fun _ _ => one_dvd _⟩, hhy⟩

/-- **Generation by transvections.** For every integer `a` the group `SL(ι, ℤ[1/a])` is generated
by the transvections `E_ij(r)`. The case `a = 1` is `SL(ι, ℤ)`. -/
theorem closure_transvection_eq_top (a : ℤ) (R : Type*) [CommRing R] [IsLocalization.Away a R] :
    Subgroup.closure {g : SpecialLinearGroup ι R | ∃ (i j : ι) (hij : i ≠ j) (r : R),
      g = transvection hij r} = ⊤ := by
  apply closure_eq_top_of_lift
  intro hR S _ y hy hw
  obtain ⟨u, x, h1, h2, h3⟩ := exists_unit_smul_primitive a y hw
  exact ⟨u, x, fun j hj => h1 j (hy j hj), h2, h3⟩

/-! ### Reduction modulo `q` -/

private theorem closure_transvection_zmod (q : ℕ) [NeZero q] :
    Subgroup.closure {g : SpecialLinearGroup ι (ZMod q) | ∃ (i j : ι) (hij : i ≠ j) (r : ZMod q),
      g = transvection hij r} = ⊤ := by
  apply closure_eq_top_of_lift
  rintro - S hS y hy ⟨w, hw⟩
  have hcast : ∀ a : ZMod q, ((a.val : ℤ) : ZMod q) = a := fun a => by simp
  obtain ⟨x, hxS, hxy, hxw⟩ := exists_primitive_congr S hS (q : ℤ) (fun i => ((y i).val : ℤ))
    (fun j hj => by simp [hy j hj]) (by
      have h0 : ((q : ℤ)) ∣ 1 - (fun i => ((w i).val : ℤ)) ⬝ᵥ (fun i => ((y i).val : ℤ)) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simp only [dotProduct, Int.cast_sub, Int.cast_one, Int.cast_sum, Int.cast_mul, hcast]
        rw [sub_eq_zero]; exact hw.symm
      obtain ⟨t, ht⟩ := h0
      exact ⟨_, t, by linear_combination -ht⟩)
  refine ⟨1, x, hxS, hxw, fun i => ?_⟩
  have := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ q).2 (hxy i)
  rw [Units.val_one, one_mul, ← this, hcast]

/-- **Reduction modulo `q`.** For every `q` the reduction `SL(ι, ℤ) → SL(ι, ℤ/q)` is surjective,
and its kernel is the principal congruence subgroup `Γ(q)`. -/
theorem reduction_surjective_and_ker (q : ℕ) :
    Function.Surjective (reduction (ι := ι) q) ∧
      (reduction (ι := ι) q).ker = congruenceSubgroup (q : ℤ) := by
  constructor
  · rcases Nat.eq_zero_or_pos q with rfl | hq
    · -- here `ℤ/0` is `ℤ`
      intro g
      refine ⟨g, ?_⟩
      ext i j
      exact Int.cast_id
    · have : NeZero q := ⟨hq.ne'⟩
      rw [← MonoidHom.range_eq_top, eq_top_iff, ← closure_transvection_zmod (ι := ι) q,
        Subgroup.closure_le]
      rintro _ ⟨i, j, hij, r, rfl⟩
      refine ⟨transvection hij (r.val : ℤ), ?_⟩
      rw [reduction, map_transvection]
      simp
  · ext g
    rw [MonoidHom.mem_ker, SpecialLinearGroup.ext_iff]
    refine forall₂_congr fun i j => ?_
    have h1 : (reduction q g) i j = ((g.1 i j : ℤ) : ZMod q) := rfl
    have h2 : (1 : SpecialLinearGroup ι (ZMod q)) i j =
        (((1 : Matrix ι ι ℤ) i j : ℤ) : ZMod q) := by
      rw [SpecialLinearGroup.coe_one, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
    rw [h1, h2, eq_comm, ZMod.intCast_eq_intCast_iff_dvd_sub]

/-! ### Level two over `ℤ[1/b]` -/

section LevelTwo
variable {R : Type*} [CommRing R]

/-- For odd `b` every element of `ℤ[1/b]` is an integer plus a multiple of four, and an integer that
is even in `ℤ[1/b]` is even. -/
private theorem mod_four {b : ℤ} (hb : Odd b) [IsLocalization.Away b R] :
    (∀ r : R, ∃ (z : ℤ) (q : R), r = z + 4 * q) ∧ ∀ z : ℤ, (2 : R) ∣ (z : R) → 2 ∣ z := by
  constructor
  · intro r
    obtain ⟨m, z, hz⟩ := IsLocalization.Away.surj (S := R) b r
    have hz' : r * (b : R) ^ m = (z : R) := by simpa using hz
    have hcop : IsCoprime (b ^ m) 4 := by
      apply IsCoprime.pow_left
      have : IsCoprime b (2 ^ 2) := IsCoprime.pow_right (Int.isCoprime_two_right.2 hb)
      simpa using this
    obtain ⟨e, f, hef⟩ := hcop
    refine ⟨e * z, f * r, ?_⟩
    have h : (e : R) * (b : R) ^ m + f * 4 = 1 := by
      exact_mod_cast congrArg (Int.cast : ℤ → R) hef
    push_cast
    linear_combination -r * h + (e : R) * hz'
  · rintro z ⟨r, hr⟩
    obtain ⟨m, w, hw⟩ := IsLocalization.Away.surj (S := R) b r
    have hw' : r * (b : R) ^ m = (w : R) := by simpa using hw
    obtain ⟨k, hk⟩ := IsLocalization.Away.exists_of_eq (S := R) b (a := z * b ^ m) (b := 2 * w) (by
      simp only [algebraMap_int_eq, eq_intCast]; push_cast
      rw [hr, ← hw']; ring)
    have h2 : (2 : ℤ) ∣ b ^ k * (z * b ^ m) := by rw [hk]; exact ⟨b ^ k * w, by ring⟩
    have hodd : ∀ l, ¬ (2 : ℤ) ∣ b ^ l := fun l h => by
      have := hb.pow (n := l)
      rw [← Int.not_even_iff_odd] at this
      exact this (even_iff_two_dvd.2 h)
    rcases Int.prime_two.dvd_or_dvd h2 with h | h
    · exact absurd h (hodd k)
    · exact (Int.prime_two.dvd_or_dvd h).resolve_right (hodd m)

private theorem block_inf_congruence_two_le_of_odd {b : ℤ} (hb : Odd b) [IsLocalization.Away b R]
    (S : Finset ι) (H : Subgroup (SpecialLinearGroup ι R))
    (hE : ∀ i ∈ S, ∀ j ∈ S, ∀ hij : i ≠ j, ∀ r : R, transvection hij (2 * r) ∈ H)
    (hD : ∀ i ∈ S, ∀ j ∈ S, ∀ hij : i ≠ j, signPair hij ∈ H) :
    blockSubgroup S ⊓ congruenceSubgroup 2 ≤ H := by
  obtain ⟨hfour, htwo⟩ := mod_four (R := R) hb
  have hRn : Nontrivial R := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have := htwo 1 ⟨0, Subsingleton.elim _ _⟩
    omega
  have hsign : ∀ {i j : ι} (hij : i ≠ j),
      SpecialLinearGroup.map (Int.castRingHom R) (signPair hij) = signPair hij := by
    intro i j hij
    ext k l
    change Int.castRingHom R (diagonal (fun m => if m = i ∨ m = j then (-1 : ℤ) else 1) k l) =
      diagonal (fun m => if m = i ∨ m = j then (-1 : R) else 1) k l
    rw [diagonal_apply, diagonal_apply]
    split_ifs <;> simp
  refine block_inf_congruence_le 2 H S ?_ ?_
  · rintro i hi j hj hij r ⟨s, rfl⟩
    exact hE i hi j hj hij s
  intro S' hS' hS2 c hc y hy hw hyc
  obtain ⟨u, x, hx0, hxw, hyx⟩ := exists_unit_smul_primitive b y hw
  -- the unit `u` is `±1` modulo four
  obtain ⟨z, q, hzq⟩ := hfour (u : R)
  have hz : z % 2 = 1 := by
    by_contra h
    obtain ⟨t, ht⟩ : (2 : ℤ) ∣ z := by omega
    have h1 := htwo 1 ⟨(t + 2 * q) * ((u⁻¹ : Rˣ) : R), by
      have h2 : (u : R) = 2 * (t + 2 * q) := by rw [hzq, ht]; push_cast; ring
      rw [← mul_assoc, ← h2, Units.mul_inv, Int.cast_one]⟩
    omega
  obtain ⟨η, w, hη, hzη⟩ : ∃ η w : ℤ, (η = 1 ∨ η = -1) ∧ z = η + 4 * w := by
    rcases (by omega : z % 4 = 1 ∨ z % 4 = 3) with h | h
    · exact ⟨1, z / 4, Or.inl rfl, by omega⟩
    · exact ⟨-1, z / 4 + 1, Or.inr rfl, by omega⟩
  have huη : (u : R) = η + 4 * (w + q) := by rw [hzq, hzη]; push_cast; ring
  have hxc : (fun i => x i % 2) = Pi.single c 1 := by
    ext i
    have h1 : (2 : ℤ) ∣ x i - (Pi.single c 1 : ι → ℤ) i := by
      apply htwo
      obtain ⟨s, hs⟩ := hyc i
      have h2 : (((Pi.single c 1 : ι → ℤ) i : ℤ) : R) = (Pi.single c 1 : ι → R) i := by
        rw [Pi.single_apply, Pi.single_apply]; split_ifs <;> simp
      obtain ⟨t, ht⟩ : (2 : ℤ) ∣ z - 1 := by omega
      have h3 : (z : R) = 2 * t + 1 := by
        have := congrArg (Int.cast : ℤ → R) ht
        push_cast at this; linear_combination this
      refine ⟨s - (t + 2 * q) * x i, ?_⟩
      rw [Int.cast_sub, h2]
      rw [hyx i, hzq, h3] at hs
      linear_combination hs
    rw [Pi.single_apply] at h1 ⊢
    split_ifs at h1 ⊢ <;> omega
  -- the integral part of the reduction
  obtain ⟨h, hh, hhS, hhx⟩ := exists_move_to_odd_indicator S' hS2
    (H.comap (SpecialLinearGroup.map (Int.castRingHom R)))
    (fun i hi j hj hij => by
      rw [Subgroup.mem_comap, map_transvection]
      simpa using hE i (hS' hi) j (hS' hj) hij 1)
    (fun i hi j hj hij => by
      rw [Subgroup.mem_comap, hsign]; exact hD i (hS' hi) j (hS' hj) hij)
    x (fun j hj => hx0 j (hy j hj)) hxw
  have hhS' := map_mem_block (Int.castRingHom R) hhS
  rw [show Int.castRingHom R 2 = 2 by simp] at hhS'
  have hstep1 : (SpecialLinearGroup.map (Int.castRingHom R) h).1 *ᵥ y = Pi.single c (u : R) := by
    have h1 : y = (u : R) • (Int.castRingHom R ∘ x) := by ext i; simp [hyx]
    rw [h1, mulVec_smul, map_mulVec, hhx, hxc]
    ext i
    by_cases hi : i = c
    · subst hi; simp
    · simp [hi]
  -- three even transvections replace the unit `u` by the sign `η`
  obtain ⟨j, hjS, hjc⟩ := Finset.exists_mem_ne (by omega : 1 < S'.card) c
  have hT : ∀ {i k : ι} (hik : i ≠ k), i ∈ S' → k ∈ S' → ∀ r : R,
      transvection hik (2 * r) ∈ H ⊓ (blockSubgroup S' ⊓ congruenceSubgroup 2) :=
    fun hik hi hk r => ⟨hE _ (hS' hi) _ (hS' hk) hik r,
      (generator_mem_block (R := R) hi hk hik).1 2 _ (Dvd.intro _ rfl)⟩
  let E : SpecialLinearGroup ι R := transvection hjc (2 * (-(η : R))) *
    (transvection hjc.symm (2 * (-(w + q))) * transvection hjc (2 * ((u⁻¹ : Rˣ) : R)))
  have hEm : E ∈ H ⊓ (blockSubgroup S' ⊓ congruenceSubgroup 2) :=
    mul_mem (hT _ hjS hc _) (mul_mem (hT _ hc hjS _) (hT _ hjS hc _))
  have hηη : (η : R) * η = 1 := by rcases hη with rfl | rfl <;> simp
  have hEy : E.1 *ᵥ Pi.single c (u : R) = Pi.single c (η : R) := by
    have e1 : (transvection hjc (2 * ((u⁻¹ : Rˣ) : R))).1 *ᵥ Pi.single c (u : R) =
        Pi.single c (u : R) + Pi.single j 2 := by
      rw [transvection_mulVec, Pi.single_eq_same, mul_assoc, Units.inv_mul, mul_one]
    have e2 : (transvection hjc.symm (2 * (-((w : R) + q)))).1 *ᵥ
        (Pi.single c (u : R) + Pi.single j 2) = Pi.single c (η : R) + Pi.single j 2 := by
      rw [transvection_mulVec, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hjc, zero_add,
        add_right_comm, ← Pi.single_add]
      congr 2
      rw [huη]; ring
    have e3 : (transvection hjc (2 * (-(η : R)))).1 *ᵥ
        (Pi.single c (η : R) + Pi.single j 2) = Pi.single c (η : R) := by
      rw [transvection_mulVec, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hjc.symm,
        add_zero, add_assoc, ← Pi.single_add]
      have : (2 : R) + 2 * -(η : R) * η = 0 := by linear_combination (-2 : R) * hηη
      rw [this, Pi.single_zero, add_zero]
    rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, ← mulVec_mulVec, ← mulVec_mulVec,
      e1, e2, e3]
  have hEh := mul_mem hEm (show _ ∈ H ⊓ (blockSubgroup S' ⊓ congruenceSubgroup 2) from ⟨hh, hhS'⟩)
  have hEhy : (E * SpecialLinearGroup.map (Int.castRingHom R) h).1 *ᵥ y =
      Pi.single c (η : R) := by
    rw [SpecialLinearGroup.coe_mul, ← mulVec_mulVec, hstep1, hEy]
  rcases hη with rfl | rfl
  · exact ⟨_, hEh.1, hEh.2, by rw [hEhy, Int.cast_one]⟩
  · have hP : signPair hjc ∈ H ⊓ (blockSubgroup S' ⊓ congruenceSubgroup 2) :=
      ⟨hD j (hS' hjS) c (hS' hc) hjc, (generator_mem_block (R := R) hjS hc hjc).2⟩
    refine ⟨_, (mul_mem hP hEh).1, (mul_mem hP hEh).2, ?_⟩
    rw [SpecialLinearGroup.coe_mul, ← mulVec_mulVec, hEhy]
    ext k
    simp only [signPair, mulVec_diagonal]
    by_cases hk : k = c
    · subst hk; simp
    · simp [hk]

/-- **Level two.** Let `R = ℤ[1/b]` for an integer `b`. A subgroup of `SL(ι, R)` that contains the
transvections `E_ij(2r)` and the sign pairs with `i ≠ j` in `S` contains every matrix of the block
`S` that is congruent to `1` modulo two. The case `b = 1` is `SL(ι, ℤ)`. For even `b` the
congruence is void and the block is the whole group `SL(S, R)`. -/
theorem block_inf_congruence_two_le (b : ℤ) [IsLocalization.Away b R]
    (S : Finset ι) (H : Subgroup (SpecialLinearGroup ι R))
    (hE : ∀ i ∈ S, ∀ j ∈ S, ∀ hij : i ≠ j, ∀ r : R, transvection hij (2 * r) ∈ H)
    (hD : ∀ i ∈ S, ∀ j ∈ S, ∀ hij : i ≠ j, signPair hij ∈ H) :
    blockSubgroup S ⊓ congruenceSubgroup 2 ≤ H := by
  rcases Int.even_or_odd b with ⟨t, ht⟩ | hb
  · rcases subsingleton_or_nontrivial R with hR | hR
    · intro g _
      have : g = 1 := Subtype.ext (Subsingleton.elim _ _)
      rw [this]; exact H.one_mem
    have h2 : IsUnit (2 : R) := by
      have h := IsLocalization.Away.algebraMap_isUnit (S := R) b
      rw [ht, ← two_mul, map_mul] at h
      simpa using isUnit_of_mul_isUnit_left h
    obtain ⟨v, hv⟩ := h2.exists_right_inv
    have hE' : ∀ i ∈ S, ∀ j ∈ S, ∀ hij : i ≠ j, ∀ r : R, transvection hij r ∈ H := by
      intro i hi j hj hij r
      have h := hE i hi j hj hij (v * r)
      rwa [← mul_assoc, hv, one_mul] at h
    refine block_inf_congruence_le 2 H S (fun i hi j hj hij r _ => hE' i hi j hj hij r) ?_
    intro S' hS' hS2 c hc y hy hw _
    obtain ⟨u, x, hx0, hxw, hyx⟩ := exists_unit_smul_primitive b y hw
    obtain ⟨h, hH, hhS, hhy⟩ := exists_move_of_lift H S' hS2
      (fun i hi j hj => hE' i (hS' hi) j (hS' hj)) c hc y u x (fun j hj => hx0 j (hy j hj))
      hxw hyx
    exact ⟨h, hH, ⟨hhS, fun _ _ => h2.dvd⟩, hhy⟩
  · exact block_inf_congruence_two_le_of_odd hb S H hE hD

end LevelTwo

end D5.S3.LinearAlgebra.Matrix.CornerSteps.TransvectionGeneration
