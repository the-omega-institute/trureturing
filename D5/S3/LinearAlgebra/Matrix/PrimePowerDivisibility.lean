/- GID: D5/S3/LinearAlgebra/Matrix/PrimePowerDivisibility
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/Matrix/PrimePowerDivisibility
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs]
   utility: none
   digest: Matrix powers detect prime-power divisibility of the integral spectrum. -/

import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Ring

/-! Prime-power divisibility of the integral spectrum of a finite square integer matrix. -/

set_option autoImplicit false

open Matrix Polynomial
open scoped Matrix

namespace D5.S3.LinearAlgebra.Matrix.PrimePowerDivisibility

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Complex spectrum of an integer matrix, extending scalars entrywise. -/
abbrev complexMatrix (A : Matrix ι ι ℤ) : Matrix ι ι ℂ :=
  A.map (Int.castRingHom ℂ)

omit [Nonempty ι] in
private theorem complexMatrix_pow (A : Matrix ι ι ℤ) (m : ℕ) :
    complexMatrix (A ^ m) = complexMatrix A ^ m :=
  Matrix.map_pow A (Int.castRingHom ℂ) m

private theorem scaled_charpoly_lifts (A : Matrix ι ι ℤ) (d : ℤ) (hd : d ≠ 0)
    (hspec : ∀ a ∈ spectrum ℂ (complexMatrix A), ∃ z : ℤ, d ∣ z ∧ a = (z : ℂ)) :
    ∃ P : ℤ[X], P.map (Int.castRingHom ℂ) =
      (((d : ℂ)⁻¹) • complexMatrix A).charpoly ∧
      P.natDegree = Fintype.card ι ∧ P.Monic := by
  let B := ((d : ℂ)⁻¹) • complexMatrix A
  have hl : B.charpoly ∈ Polynomial.lifts (Int.castRingHom ℂ) := by
    apply (IsAlgClosed.splits B.charpoly).mem_lift_of_roots_mem_range B.charpoly_monic
    intro a ha
    have hsa := Matrix.mem_spectrum_iff_isRoot_charpoly.mpr
      ((Polynomial.mem_roots B.charpoly_monic.ne_zero).mp ha)
    change a ∈ spectrum ℂ (((d : ℂ)⁻¹) • complexMatrix A) at hsa
    rw [spectrum.smul_eq_smul _ _
      (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ (complexMatrix A))] at hsa
    obtain ⟨b, hb, hba⟩ := hsa
    obtain ⟨z, ⟨w, hw⟩, hz⟩ := hspec b hb
    have hdc : (d : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hd
    refine ⟨w, ?_⟩
    change (w : ℂ) = a
    change (d : ℂ)⁻¹ * b = a at hba
    rw [← hba, hz, hw, Int.cast_mul, ← mul_assoc, inv_mul_cancel₀ hdc, one_mul]
  obtain ⟨P, hP, hdP, hmP⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl B.charpoly_monic
  exact ⟨P, hP, hdP.trans B.charpoly_natDegree_eq_dim, hmP⟩

/-- The fixed denominator d^(dimension−1) suffices for every power of A/d. -/
private theorem fixed_denominator (A : Matrix ι ι ℤ) (d : ℤ) (hd : d ≠ 0)
    (P : ℤ[X]) (hP : P.map (Int.castRingHom ℂ) =
      (((d : ℂ)⁻¹) • complexMatrix A).charpoly)
    (hdeg : P.natDegree = Fintype.card ι) (hmonic : P.Monic) (m : ℕ) :
    ∃ W : Matrix ι ι ℤ, complexMatrix W =
      (d : ℂ) ^ (Fintype.card ι - 1) • (((d : ℂ)⁻¹) • complexMatrix A) ^ m := by
  let B := (d : ℂ)⁻¹ • complexMatrix A
  let R := (X : ℤ[X]) ^ m %ₘ P
  have hp1 : P ≠ 1 := by
    intro he
    rw [he, natDegree_one] at hdeg
    exact Fintype.card_ne_zero hdeg.symm
  have hlt : R.natDegree < Fintype.card ι := by
    rw [← hdeg]
    exact natDegree_modByMonic_lt _ hmonic hp1
  have hR : R.map (Int.castRingHom ℂ) = X ^ m %ₘ B.charpoly := by
    dsimp only [R]
    rw [map_modByMonic _ hmonic, Polynomial.map_pow, map_X, hP]
  have hsum : B ^ m = ∑ i ∈ Finset.range (Fintype.card ι),
      ((R.coeff i : ℤ) : ℂ) • B ^ i := by
    rw [B.pow_eq_aeval_mod_charpoly, ← hR, aeval_eq_sum_range'
      ((natDegree_map_le (f := Int.castRingHom ℂ)).trans_lt hlt)]
    simp only [coeff_map, Int.coe_castRingHom]
  let W : Matrix ι ι ℤ := ∑ i ∈ Finset.range (Fintype.card ι),
    (R.coeff i * d ^ (Fintype.card ι - 1 - i)) • A ^ i
  refine ⟨W, ?_⟩
  change complexMatrix W = (d : ℂ) ^ (Fintype.card ι - 1) • B ^ m
  rw [hsum, Finset.smul_sum]
  change (Int.castRingHom ℂ).mapMatrix W = _
  dsimp only [W]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ Fintype.card ι - 1 := by
    have := Finset.mem_range.mp hi
    omega
  have hdc : (d : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hd
  have he : (d : ℂ) ^ (Fintype.card ι - 1 - i) =
      (d : ℂ) ^ (Fintype.card ι - 1) * ((d : ℂ)⁻¹) ^ i := by
    rw [inv_pow, ← div_eq_mul_inv, eq_div_iff (pow_ne_zero _ hdc),
      ← pow_add, Nat.sub_add_cancel hi']
  change complexMatrix ((R.coeff i * d ^ (Fintype.card ι - 1 - i)) • A ^ i) =
    (d : ℂ) ^ (Fintype.card ι - 1) • ((R.coeff i : ℤ) : ℂ) • B ^ i
  have hBi : B ^ i = (d : ℂ)⁻¹ ^ i • complexMatrix (A ^ i) := by
    simp only [B, smul_pow, complexMatrix_pow]
  rw [hBi]
  ext x y
  simp only [complexMatrix, Matrix.map_apply, Matrix.smul_apply, Int.coe_castRingHom]
  simp only [Int.cast_mul, Int.cast_pow, smul_eq_mul]
  rw [he]
  ring

private theorem matrix_forward (A : Matrix ι ι ℤ) (d : ℤ) (hd : d ≠ 0) (m : ℕ)
    (hm : Fintype.card ι - 1 ≤ m)
    (hspec : ∀ a ∈ spectrum ℂ (complexMatrix A), ∃ z : ℤ, d ∣ z ∧ a = (z : ℂ)) :
    ∀ x y, d ^ (m - (Fintype.card ι - 1)) ∣ (A ^ m) x y := by
  obtain ⟨P, hP, hdeg, hmonic⟩ := scaled_charpoly_lifts A d hd hspec
  obtain ⟨W, hW⟩ := fixed_denominator A d hd P hP hdeg hmonic m
  have hc : (d : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hd
  have h := congrArg (fun M : Matrix ι ι ℂ => (d : ℂ) ^ (m - (Fintype.card ι - 1)) • M) hW
  simp only [smul_pow, smul_smul, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hm,
    inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hc), one_smul] at h
  intro x y
  refine ⟨W x y, ?_⟩
  rw [← complexMatrix_pow] at h
  have hxy : ((A ^ m) x y : ℂ) = (d : ℂ) ^ (m - (Fintype.card ι - 1)) * (W x y : ℂ) :=
    congrArg (fun M : Matrix ι ι ℂ => M x y) h.symm
  exact_mod_cast hxy

/-- Integral eigenvalues of A lift entrywise p-power divisibility of A^m back to A's spectrum. -/
private theorem matrix_converse (A : Matrix ι ι ℤ) (p r m k : ℕ) [Fact p.Prime]
    (hgap : (r - 1) * m < k)
    (hspec : ∀ a ∈ spectrum ℂ (complexMatrix A), ∃ z : ℤ, a = (z : ℂ))
    (hentry : ∀ x y, (p : ℤ) ^ k ∣ (A ^ m) x y) :
    ∀ a ∈ spectrum ℂ (complexMatrix A), ∃ z : ℤ, (p : ℤ) ^ r ∣ z ∧ a = (z : ℂ) := by
  classical
  let d := (p : ℤ) ^ k
  have hd : d ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hdc : (d : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hd
  let Q : Matrix ι ι ℤ := fun x y => (hentry x y).choose
  have hQ : complexMatrix Q = (d : ℂ)⁻¹ • complexMatrix A ^ m := by
    rw [← complexMatrix_pow]
    ext x y
    change (Q x y : ℂ) = (d : ℂ)⁻¹ * ((A ^ m) x y : ℂ)
    have hxy : ((A ^ m) x y : ℂ) = (d : ℂ) * (Q x y : ℂ) := by
      exact_mod_cast (hentry x y).choose_spec
    rw [hxy, ← mul_assoc, inv_mul_cancel₀ hdc, one_mul]
  intro a ha
  obtain ⟨z, hz⟩ := hspec a ha
  refine ⟨z, ?_, hz⟩
  have hpow := spectrum.pow_mem_pow (complexMatrix A) m ha
  have hq : (d : ℂ)⁻¹ * a ^ m ∈ spectrum ℂ (complexMatrix Q) := by
    rw [hQ, spectrum.smul_eq_smul _ _
      (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ (complexMatrix A ^ m))]
    exact ⟨a ^ m, hpow, rfl⟩
  have hroot := Matrix.mem_spectrum_iff_isRoot_charpoly.mp hq
  rw [Matrix.charpoly_map] at hroot
  have hint : IsIntegral ℤ ((z ^ m : ℤ) / (d : ℂ)) := by
    refine ⟨Q.charpoly, Q.charpoly_monic, ?_⟩
    rw [hz, ← Int.cast_pow, ← div_eq_inv_mul] at hroot
    simpa [Polynomial.IsRoot, Polynomial.eval_map, Polynomial.aeval_def] using hroot
  have hrat : IsIntegral ℤ (((z ^ m : ℤ) : ℚ) / (d : ℚ)) := by
    apply (isIntegral_ratCast_iff (K := ℂ)).mp
    simpa using hint
  obtain ⟨w, hw⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp hrat
  change (w : ℚ) = _ at hw
  have hw' := (eq_div_iff (by exact_mod_cast hd : (d : ℚ) ≠ 0)).mp hw
  have hzpow : d ∣ z ^ m := by
    refine ⟨w, ?_⟩
    exact_mod_cast (show ((z ^ m : ℤ) : ℚ) = (d : ℚ) * (w : ℚ) by
      rw [mul_comm (d : ℚ)]
      exact hw'.symm)
  by_cases hzero : z = 0
  · simp [hzero]
  · have hv := ((padicValInt_dvd_iff k (z ^ m)).mp hzpow).resolve_left
      (pow_ne_zero _ hzero)
    rw [padicValInt, Int.natAbs_pow, padicValNat.pow] at hv
    apply (padicValInt_dvd_iff r z).mpr
    right
    by_contra! hlt
    have hle : padicValNat p z.natAbs ≤ r - 1 := by
      change padicValNat p z.natAbs < r at hlt
      omega
    have hle' : m * padicValNat p z.natAbs ≤ (r - 1) * m := by
      rw [Nat.mul_comm (r - 1) m]
      exact Nat.mul_le_mul_left m hle
    exact (not_le_of_gt hgap) (hv.trans hle')

private theorem prime_power_bounds (n r : ℕ) (hn : 0 < n) (hr : 1 ≤ r) :
    let m := r * (n - 1) + 1
    n ≤ m ∧ (r - 1) * m < r * (m - n + 1) := by
  dsimp
  let t := n - 1
  have hn' : n = t + 1 := by omega
  have hle : t ≤ r * t := by
    simpa using Nat.mul_le_mul_right t hr
  have hmul : (r - 1) * (r * t + 1) + (r * t + 1) = r * (r * t + 1) := by
    rw [← Nat.succ_mul]
    congr 1
    omega
  have hsplit : r * (r * t + 1 - (t + 1) + 1) + r * t = r * (r * t + 1) := by
    rw [← Nat.mul_add]
    congr 1
    omega
  change n ≤ r * t + 1 ∧ (r - 1) * (r * t + 1) < r * (r * t + 1 - n + 1)
  rw [hn']
  omega

/-- In positive dimension, divisibility of the integral spectrum by a prime power is
equivalent to entrywise divisibility of the indicated matrix power. -/
theorem matrix_prime_power_iff (A : Matrix ι ι ℤ) (p r : ℕ) [Fact p.Prime]
    (hr : 1 ≤ r)
    (hspec : ∀ a ∈ spectrum ℂ (complexMatrix A), ∃ z : ℤ, a = (z : ℂ)) :
    let n := Fintype.card ι
    let m := r * (n - 1) + 1
    let k := r * (m - n + 1)
    (∀ a ∈ spectrum ℂ (complexMatrix A), ∃ z : ℤ, (p : ℤ) ^ r ∣ z ∧ a = (z : ℂ)) ↔
      ∀ x y, (p : ℤ) ^ k ∣ (A ^ m) x y := by
  let n := Fintype.card ι
  let m := r * (n - 1) + 1
  let k := r * (m - n + 1)
  change _ ↔ ∀ x y, (p : ℤ) ^ k ∣ (A ^ m) x y
  obtain ⟨hm, hk⟩ := prime_power_bounds n r Fintype.card_pos hr
  change n ≤ m at hm
  have hn : 0 < n := Fintype.card_pos
  have he : m - (n - 1) = m - n + 1 := by omega
  constructor
  · intro h
    have h' := matrix_forward A ((p : ℤ) ^ r)
      (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) m
      (by change n - 1 ≤ m; omega) h
    change ∀ x y, (p : ℤ) ^ (r * (m - n + 1)) ∣ (A ^ m) x y
    change ∀ x y, ((p : ℤ) ^ r) ^ (m - (n - 1)) ∣ (A ^ m) x y at h'
    simpa only [← pow_mul, he] using h'
  · exact matrix_converse A p r m k hk hspec

end D5.S3.LinearAlgebra.Matrix.PrimePowerDivisibility
