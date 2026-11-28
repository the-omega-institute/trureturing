/- GID: D5/S3/Quantum/AURICOmega/FiniteOrderContrast
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/FiniteOrderContrast
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Constrain the rational coefficient of a relation between finite-order endomorphisms. -/

import OmegaBuild.Commands
import Mathlib.NumberTheory.NumberField.House
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.Tactic

/-!
A rational relation between two finite-order complex endomorphisms forces
the absolute value of the coefficient to be one half, one or two.
-/

compile_only_with_mathlib

namespace D5.S3.Quantum.AURICOmega.FiniteOrderContrast

section RootOfUnityArithmetic

open scoped NumberField

private theorem numerator_denominator_bounds_in_number_field {F : Type*} [Field F] [NumberField F]
    {u v : F} {n p q : ℕ} (hn : n ≠ 0) (hq : q ≠ 0) (hcop : p.Coprime q)
    (hu : u ^ n = 1) (hv : v ^ n = 1) (hu' : u ≠ 1)
    (hrel : (q : F) * (1 - u) = (p : F) * (v - u / v)) : p ≤ 2 ∧ q ≤ 2 := by
  let a : F := (v - u / v) / q
  have hqF : (q : F) ≠ 0 := Nat.cast_ne_zero.mpr hq
  have ha : (q : F) * a = v - u / v := by dsimp [a]; field_simp
  have hpa : (p : F) * a = 1 - u := by
    apply mul_left_cancel₀ hqF
    calc
      (q : F) * ((p : F) * a) = (p : F) * ((q : F) * a) := by ring
      _ = (p : F) * (v - u / v) := by rw [ha]
      _ = _ := hrel.symm
  have ha0 : a ≠ 0 := by
    intro h
    apply hu'
    exact (sub_eq_zero.mp (by simpa [h] using hpa.symm)).symm
  have hdiv : (u / v) ^ n = 1 := by simp [div_pow, hu, hv]
  have hint (x : F) (hx : x ^ n = 1) : IsIntegral ℤ x :=
    IsIntegral.of_pow (Nat.pos_of_ne_zero hn) (by rw [hx]; exact isIntegral_one)
  have hbez := Nat.gcd_eq_gcd_ab p q
  rw [hcop.gcd_eq_one] at hbez
  have hbezF : (p : F) * (Nat.gcdA p q : F) + (q : F) * (Nat.gcdB p q : F) = 1 := by
    exact_mod_cast hbez.symm
  have ha_int : IsIntegral ℤ a := by
    have ha_eq : a = (Nat.gcdA p q : F) * (1 - u) +
        (Nat.gcdB p q : F) * (v - u / v) := by
      rw [← hpa, ← ha]
      calc
        a = 1 * a := (one_mul a).symm
        _ = ((p : F) * (Nat.gcdA p q : F) + (q : F) * (Nat.gcdB p q : F)) * a := by
          rw [hbezF]
        _ = _ := by ring
    rw [ha_eq]
    exact ((isIntegral_intCast (R := ℤ) (Nat.gcdA p q)).mul (isIntegral_one.sub (hint u hu))).add
      ((isIntegral_intCast (R := ℤ) (Nat.gcdB p q)).mul ((hint v hv).sub (hint (u / v) hdiv)))
  obtain ⟨σ, hσ⟩ := NumberField.exists_conjugate_one_le_norm
    (K := F) (α := ⟨a, ha_int⟩) (by
      intro hz
      exact ha0 (congrArg (fun x : 𝓞 F => (x : F)) hz))
  change 1 ≤ ‖σ a‖ at hσ
  have hnσ (x : F) (hx : x ^ n = 1) : ‖σ x‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, hx, map_one]) hn
  have hbound : ‖σ (v - u / v)‖ ≤ 2 := by
    rw [map_sub]
    calc
      ‖σ v - σ (u / v)‖ ≤ ‖σ v‖ + ‖σ (u / v)‖ := norm_sub_le _ _
      _ = 2 := by rw [hnσ v hv, hnσ (u / v) hdiv]; norm_num
  have hqc : ‖σ (q : F)‖ = (q : ℝ) := by simp
  have hscale : (q : ℝ) * ‖σ a‖ = ‖σ (v - u / v)‖ := by
    rw [← ha, map_mul, norm_mul, hqc]
  have hpbound : ‖σ (1 - u)‖ ≤ 2 := by
    rw [map_sub, map_one]
    calc
      ‖1 - σ u‖ ≤ ‖(1 : ℂ)‖ + ‖σ u‖ := norm_sub_le _ _
      _ = 2 := by simp [hnσ u hu]; norm_num
  have hpc : ‖σ (p : F)‖ = (p : ℝ) := by simp
  have hpscale : (p : ℝ) * ‖σ a‖ = ‖σ (1 - u)‖ := by
    rw [← hpa, map_mul, norm_mul, hpc]
  constructor
  · exact_mod_cast
      (calc
        (p : ℝ) ≤ (p : ℝ) * ‖σ a‖ := by
          simpa using mul_le_mul_of_nonneg_left hσ (Nat.cast_nonneg p)
        _ = ‖σ (1 - u)‖ := hpscale
        _ ≤ 2 := hpbound)
  · exact_mod_cast
      (calc
        (q : ℝ) ≤ (q : ℝ) * ‖σ a‖ := by
          simpa using mul_le_mul_of_nonneg_left hσ (Nat.cast_nonneg q)
        _ = ‖σ (v - u / v)‖ := hscale
        _ ≤ 2 := hbound)

/-- The reduced numerator and denominator in the root-of-unity relation are at most two. -/
private theorem numerator_denominator_bounds {u v : ℂ} {m n p q : ℕ}
    (hm : m ≠ 0) (hn : n ≠ 0) (hq : q ≠ 0) (hcop : p.Coprime q)
    (hu : u ^ m = 1) (hv : v ^ n = 1) (hu' : u ≠ 1)
    (hrel : (q : ℂ) * (1 - u) = (p : ℂ) * (v - u / v)) : p ≤ 2 ∧ q ≤ 2 := by
  let F := IntermediateField.adjoin ℚ ({u, v} : Set ℂ)
  have : NumberField F := {
    to_finiteDimensional := IntermediateField.finiteDimensional_adjoin (by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact IsIntegral.of_pow (Nat.pos_of_ne_zero hm) (by rw [hu]; exact isIntegral_one)
      · exact IsIntegral.of_pow (Nat.pos_of_ne_zero hn) (by rw [hv]; exact isIntegral_one)) }
  let uF : F := ⟨u, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  let vF : F := ⟨v, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  refine numerator_denominator_bounds_in_number_field (n := m * n) (u := uF) (v := vF)
    (mul_ne_zero hm hn) hq hcop ?_ ?_ ?_ ?_
  · apply F.val.injective
    simp [uF, pow_mul, hu]
  · apply F.val.injective
    simp [vF, Nat.mul_comm m n, pow_mul, hv]
  · intro h
    apply hu'
    simpa [uF] using congrArg F.val h
  · apply F.val.injective
    simpa [uF, vF] using hrel

private theorem positive_rational_coefficients {u v : ℂ} {m n : ℕ} {d : ℚ}
    (hd : 0 < d) (hdOne : d ≠ 1)
    (hm : m ≠ 0) (hn : n ≠ 0) (hu : u ^ m = 1) (hv : v ^ n = 1) (hu' : u ≠ 1)
    (hrel : 1 - u = (d : ℂ) * (v - u / v)) : d = 1 / 2 ∨ d = 2 := by
  let p := d.num.natAbs
  let q := d.den
  have hnum : 0 ≤ d.num := le_of_lt (Rat.num_pos.mpr hd)
  have hpn : (p : ℤ) = d.num := Int.natAbs_of_nonneg hnum
  have hdfrac : (p : ℚ) / q = d := by
    calc
      (p : ℚ) / q = (d.num : ℚ) / (d.den : ℚ) := by rw [← hpn, Int.cast_natCast]
      _ = d := by simpa only [Rat.divInt_eq_div, Int.cast_natCast] using d.num_div_den
  have hq : q ≠ 0 := d.den_ne_zero
  have hpPos : 0 < p := Nat.pos_of_ne_zero (by
    intro hp
    exact hd.ne' (by simpa [hp] using hdfrac.symm))
  have hfracC : (d : ℂ) = (p : ℂ) / q := by
    simpa only [Rat.cast_div, Rat.cast_natCast] using
      congrArg (fun r : ℚ => (r : ℂ)) hdfrac.symm
  have hrel' : (q : ℂ) * (1 - u) = (p : ℂ) * (v - u / v) := by
    rw [hrel, hfracC]
    field_simp
  obtain ⟨hp2, hq2⟩ := numerator_denominator_bounds hm hn hq d.reduced hu hv hu' hrel'
  have hpNe : p ≠ q := by
    intro hp
    apply hdOne
    rw [← hdfrac, hp, div_self (Nat.cast_ne_zero.mpr hq)]
  have hcases : (p = 1 ∧ q = 2) ∨ (p = 2 ∧ q = 1) := by omega
  rcases hcases with ⟨hp, hq'⟩ | ⟨hp, hq'⟩
  · left
    rw [← hdfrac, hp, hq']
    norm_num
  · right
    rw [← hdfrac, hp, hq']
    norm_num

end RootOfUnityArithmetic

section FiniteOrderOperators

open Module Polynomial

/-- Each vector lies in the finite-dimensional span of its orbit under a finite-order map. -/
private theorem iSup_eigenspace_eq_top_of_pow_eq_one {E : Type*}
    [AddCommGroup E] [Module ℂ E] {V : End ℂ E} {n : ℕ} (hn : n ≠ 0)
    (hV : V ^ n = 1) : (⨆ v : ℂ, V.eigenspace v) = ⊤ := by
  apply top_unique
  intro x _
  let orbit (i : Fin n) := (V ^ (i : ℕ)) x
  let S := Submodule.span ℂ (Set.range orbit)
  have hS : ∀ y ∈ S, V y ∈ S := by
    suffices S ≤ S.comap V from fun _ hy ↦ this hy
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    change V ((V ^ (i : ℕ)) x) ∈ S
    rw [← End.mul_apply, ← pow_succ', pow_eq_pow_mod _ hV]
    exact Submodule.subset_span
      (Set.mem_range_self (f := orbit) ⟨(i + 1 : ℕ) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero hn)⟩)
  let W : End ℂ S := V.restrict hS
  have hW : W ^ n = 1 := by
    ext y
    rw [End.pow_restrict]
    change (V ^ n) (y : E) = y
    rw [hV, End.one_apply]
  have : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite _ (Set.finite_range orbit)
  have hss : W.IsSemisimple := by
    apply End.isSemisimple_of_squarefree_aeval_eq_zero (p := X ^ n - C (1 : ℂ))
      (separable_X_pow_sub_C 1 (Nat.cast_ne_zero.mpr hn) one_ne_zero).squarefree
    simp [hW]
  have hle : (⨆ v : ℂ, W.eigenspace v) ≤ (⨆ v : ℂ, V.eigenspace v).comap S.subtype := by
    refine iSup_le fun v y hy ↦ le_iSup (fun v : ℂ ↦ V.eigenspace v) v ?_
    exact V.eigenspace_restrict_le_eigenspace hS v ⟨y, hy, rfl⟩
  rw [hss.iSup_eigenspace_eq_top] at hle
  have hx : x ∈ S := by
    simpa [orbit] using Submodule.subset_span (R := ℂ)
      (Set.mem_range_self (f := orbit) ⟨0, Nat.pos_of_ne_zero hn⟩)
  exact hle (Submodule.mem_top (x := (⟨x, hx⟩ : S)))

private theorem eigenvalue_pow_eq_one {E : Type*} [AddCommGroup E] [Module ℂ E]
    {L : End ℂ E} {n : ℕ} (hn : L ^ n = 1) {a : ℂ} {x : E}
    (hx : x ≠ 0) (he : L x = a • x) : a ^ n = 1 := by
  have hev : L.HasEigenvector a x := ⟨End.mem_eigenspace_iff.mpr he, hx⟩
  apply smul_left_injective ℂ hx
  simpa [hn] using (hev.pow_apply n).symm

private theorem positive_operator_coefficients {E : Type*} [AddCommGroup E] [Module ℂ E]
    {U V : End ℂ E} {m n : ℕ} {d : ℚ}
    (hd : 0 < d) (hdOne : d ≠ 1) (hm : m ≠ 0) (hn : n ≠ 0)
    (hU : U ^ m = 1) (hV : V ^ n = 1) (hU' : U ≠ 1)
    (hrel : ∀ x, V (U x) - (d : ℂ) • U x = V x - (d : ℂ) • V (V x)) :
    d = 1 / 2 ∨ d = 2 := by
  have hdnorm : ‖(d : ℂ)‖ ≠ 1 := by
    have hpos : (0 : ℝ) < d := by exact_mod_cast hd
    rw [Complex.norm_ratCast, abs_of_nonneg hpos.le]
    exact_mod_cast hdOne
  have hdnotroot : (d : ℂ) ^ n ≠ 1 :=
    fun h ↦ hdnorm (Complex.norm_eq_one_of_pow_eq_one h hn)
  obtain ⟨v, x, hxv, hxU⟩ : ∃ v x, x ∈ V.eigenspace v ∧ U x ≠ x := by
    by_contra! h
    have hle : (⨆ v : ℂ, V.eigenspace v) ≤ U.eigenspace 1 := by
      refine iSup_le fun v x hx ↦ End.mem_eigenspace_iff.mpr ?_
      simpa using h v x hx
    rw [iSup_eigenspace_eq_top_of_pow_eq_one hn hV] at hle
    apply hU'
    ext x
    simpa using End.mem_eigenspace_iff.mp (hle (Submodule.mem_top (x := x)))
  have hx0 : x ≠ 0 := by
    intro h
    exact hxU (by simp [h])
  have hvx := End.mem_eigenspace_iff.mp hxv
  have hvroot := eigenvalue_pow_eq_one hV hx0 hvx
  have hv0 : v ≠ 0 := by
    intro h
    simp [h, hn] at hvroot
  have hvd : v - (d : ℂ) ≠ 0 := by
    intro h
    exact hdnotroot (sub_eq_zero.mp h ▸ hvroot)
  let u := (v - (d : ℂ) * v ^ 2) / (v - (d : ℂ))
  have hu_def : (v - (d : ℂ)) * u = v - (d : ℂ) * v ^ 2 := by
    dsimp [u]
    field_simp
  have heq : V (U x - u • x) = (d : ℂ) • (U x - u • x) := by
    have heq' : V (U x) - (d : ℂ) • U x = (v - (d : ℂ) * v ^ 2) • x := by
      calc
        V (U x) - (d : ℂ) • U x = V x - (d : ℂ) • V (V x) := hrel x
        _ = _ := by simp [hvx, smul_smul, sub_smul, pow_two]
    rw [← hu_def, sub_mul, sub_smul, mul_smul, mul_smul] at heq'
    rw [map_sub, map_smul, hvx, smul_sub, ← mul_smul, mul_comm u v, mul_smul]
    abel_nf at heq' ⊢
    rw [← sub_eq_zero] at heq' ⊢
    convert heq' using 1; abel
  have hux : U x = u • x := by
    by_contra h
    exact hdnotroot (eigenvalue_pow_eq_one hV (sub_ne_zero.mpr h) heq)
  have hu0 : u ≠ 1 := by
    intro h
    apply hxU
    simpa [h] using hux
  have hscalar : 1 - u = (d : ℂ) * (v - u / v) := by
    field_simp
    linear_combination -hu_def
  exact positive_rational_coefficients hd hdOne hm hn
    (eigenvalue_pow_eq_one hU hx0 hux) hvroot hu0 hscalar

/-- The absolute rational coefficients of the translated reflection identity with
finite-order operators and a nonidentity reference operator. -/
theorem abs_rational_coefficient_of_endomorphisms {E : Type*} [AddCommGroup E] [Module ℂ E]
    {U V : End ℂ E} {m n : ℕ} {d : ℚ}
    (hm : m ≠ 0) (hn : n ≠ 0) (hU : U ^ m = 1) (hV : V ^ n = 1) (hne : U ≠ 1)
    (hrel : ∀ x, V (U x) - (d : ℂ) • U x = V x - (d : ℂ) • V (V x)) :
    |d| = 1 ∨ |d| = 1 / 2 ∨ |d| = 2 := by
  by_cases hunit : |d| = 1
  · exact Or.inl hunit
  right
  rcases lt_trichotomy d 0 with hneg | hz | hpos
  · rw [abs_of_neg hneg] at hunit ⊢
    have hVneg : (-V) ^ (2 * n) = 1 := by
      rw [pow_mul, neg_sq, ← pow_mul, Nat.mul_comm, pow_mul, hV, one_pow]
    apply positive_operator_coefficients (neg_pos.mpr hneg) hunit hm
      (Nat.mul_ne_zero (by decide) hn) hU hVneg hne
    intro x
    simpa [LinearMap.neg_apply, sub_eq_add_neg, add_comm] using congrArg Neg.neg (hrel x)
  · have hmul : V * U = V := by
      ext x
      simpa [hz] using hrel x
    have hpow : V ^ (n - 1) * V = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn), hV]
    exfalso
    apply hne
    calc
      U = (V ^ (n - 1) * V) * U := by rw [hpow, one_mul]
      _ = 1 := by rw [mul_assoc, hmul, hpow]
  · rw [abs_of_pos hpos] at hunit ⊢
    exact positive_operator_coefficients hpos hunit hm hn hU hV hne hrel

end FiniteOrderOperators

end D5.S3.Quantum.AURICOmega.FiniteOrderContrast
