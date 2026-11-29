/- GID: D5/S3/Observer/Hilbert/NymanSmoothJumpSharpness
   generality: G
   mirror-B: D5/B/S3/Observer/Hilbert/NymanSmoothJumpSharpness
   mirror-E: none(waiver:universal-hilbert-theorem)
   anchors: [mathlib/module/Mathlib.Analysis.Matrix.Order]
   utility: none
   digest: Sharp complete Nyman jump energy on finite prime support. -/

import D5.S3.Observer.Hilbert.BalazardReciprocalCells
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The complete divisor jumps reduce to a tensor product of geometric kernels on
prime valuations. Rectangles of alternating coefficients approach the lower bound. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Observer.Hilbert.NymanSmoothJumpSharpness

open scoped BigOperators

private theorem cast_eq_product {n : ℕ} {primes : Finset ℕ}
    (hn : n ≠ 0) (hs : n.primeFactors ⊆ primes) :
    (n : ℝ) = ∏ p ∈ primes, (p : ℝ) ^ n.factorization p := by
  have h := Nat.prod_factorization_pow_eq_self hn
  rw [Nat.prod_factorization_eq_prod_primeFactors] at h
  calc
    _ = ((∏ p ∈ n.primeFactors, p ^ n.factorization p : ℕ) : ℝ) := by
      exact_mod_cast h.symm
    _ = _ := by
      push_cast
      apply Finset.prod_subset hs
      intro p _ hp
      have hz : n.factorization p = 0 := by
        apply Finsupp.notMem_support_iff.mp
        simpa only [Nat.support_factorization] using hp
      rw [hz, pow_zero]

private theorem ratio_prime_valuation {i j : ℕ} {primes : Finset ℕ}
    (hi : i ≠ 0) (hj : j ≠ 0) (hpi : i.primeFactors ⊆ primes)
    (hpj : j.primeFactors ⊆ primes) (hp : ∀ p ∈ primes, Nat.Prime p) :
    (i : ℝ) * (j : ℝ) / (i.lcm j : ℝ)^2 =
      ∏ p ∈ primes, (1 / (p : ℝ)) ^
        ((i.factorization p - j.factorization p) + (j.factorization p - i.factorization p)) := by
  have hl := Nat.lcm_ne_zero hi hj
  have hg : i.gcd j ≠ 0 := Nat.ne_of_gt (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hi))
  have hgs := (Nat.primeFactors_mono (Nat.gcd_dvd_left i j) hi).trans hpi
  have hls : (i.lcm j).primeFactors ⊆ primes := by
    refine (Nat.primeFactors_mono (Nat.lcm_dvd (Nat.dvd_mul_right i j)
      (Nat.dvd_mul_left j i)) (mul_ne_zero hi hj)).trans ?_
    rw [Nat.primeFactors_mul hi hj]
    exact Finset.union_subset hpi hpj
  have hmul : (i.gcd j : ℝ) * (i.lcm j : ℝ) = (i : ℝ) * (j : ℝ) := by
    exact_mod_cast Nat.gcd_mul_lcm i j
  have hlr : (i.lcm j : ℝ) ≠ 0 := by exact_mod_cast hl
  calc
    _ = (i.gcd j : ℝ) / (i.lcm j : ℝ) := by rw [← hmul]; field_simp
    _ = _ := by
      rw [cast_eq_product hg hgs, cast_eq_product hl hls, ← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro p hmem
      rw [Nat.factorization_gcd hi hj, Nat.factorization_lcm hi hj]
      simp only [Finsupp.inf_apply, Finsupp.sup_apply]
      have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (hp p hmem).ne_zero
      set a := i.factorization p
      set b := j.factorization p
      rcases le_total a b with hab | hba
      · rw [min_eq_left hab, max_eq_right hab, Nat.sub_eq_zero_of_le hab, zero_add,
          one_div_pow, pow_sub₀ _ hp0 hab]
        field_simp
      · rw [min_eq_right hba, max_eq_left hba, Nat.sub_eq_zero_of_le hba, add_zero,
          one_div_pow, pow_sub₀ _ hp0 hba]
        field_simp

private theorem geometric_kernel_factor (r : ℝ) (i j n : ℕ) (hi : i ≤ n) (hj : j ≤ n) :
    (1 - r ^ 2) * (∑ m ∈ Finset.range n,
      if i ≤ m ∧ j ≤ m then r ^ (m - i) * r ^ (m - j) else 0)
      + r ^ (n - i) * r ^ (n - j) = r ^ ((i - j) + (j - i)) := by
  induction n with
  | zero =>
      obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi
      obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
      simp
  | succ n ih =>
      by_cases hi' : i ≤ n
      · by_cases hj' : j ≤ n
        · rw [Finset.sum_range_succ, ite_eq_left ⟨hi', hj'⟩]
          have hiShift : n + 1 - i = (n - i) + 1 := by omega
          have hjShift : n + 1 - j = (n - j) + 1 := by omega
          rw [hiShift, hjShift, pow_succ, pow_succ, ← ih hi' hj']
          ring
        · obtain rfl : j = n + 1 := by omega
          have hzero : (∑ m ∈ Finset.range (n + 1),
              if i ≤ m ∧ n + 1 ≤ m then r ^ (m - i) * r ^ (m - (n + 1)) else 0) = 0 := by
            apply Finset.sum_eq_zero
            intro m hm
            have hml : m < n + 1 := Finset.mem_range.mp hm
            rw [ite_eq_right (by omega)]
          rw [hzero]
          simp [Nat.sub_eq_zero_of_le hi]
      · obtain rfl : i = n + 1 := by omega
        have hzero : (∑ m ∈ Finset.range (n + 1),
            if n + 1 ≤ m ∧ j ≤ m then r ^ (m - (n + 1)) * r ^ (m - j) else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro m hm
          have hml : m < n + 1 := Finset.mem_range.mp hm
          rw [ite_eq_right (by omega)]
        rw [hzero]
        simp [Nat.sub_eq_zero_of_le hj]

open scoped Kronecker ComplexOrder Matrix

private theorem kronecker_lower {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] {A : Matrix n n ℂ} {B : Matrix m m ℂ}
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : (A - a • 1).PosSemidef) (hB : (B - b • 1).PosSemidef) :
    ((A ⊗ₖ B) - (a * b) • 1).PosSemidef := by
  have hAi : (a • (1 : Matrix n n ℂ)).PosSemidef := Matrix.PosSemidef.one.smul ha
  have hBi : (b • (1 : Matrix m m ℂ)).PosSemidef := Matrix.PosSemidef.one.smul hb
  have hBpos : B.PosSemidef := by simpa only [sub_add_cancel] using hB.add hBi
  have hsum := (hA.kronecker hBpos).add (hAi.kronecker hB)
  have heq : ((A - a • 1) ⊗ₖ B) + ((a • 1) ⊗ₖ (B - b • 1)) =
      (A ⊗ₖ B) - (a * b) • 1 := by
    ext ⟨i, k⟩ ⟨j, l⟩
    simp [Matrix.one_apply, Complex.real_smul]
    by_cases hij : i = j <;> by_cases hkl : k = l <;> simp [hij, hkl] <;> ring
  rw [heq] at hsum
  exact hsum

private def powerProduct (primes : Finset ℕ) (a : primes → ℕ) : ℕ :=
  ∏ p : primes, (p : ℕ) ^ a p

private theorem factorization_power_product {primes : Finset ℕ}
    (hp : ∀ p ∈ primes, Nat.Prime p) (a : primes → ℕ) (p : primes) :
    (powerProduct primes a).factorization p = a p := by
  unfold powerProduct
  rw [Nat.factorization_prod_apply (S := (Finset.univ : Finset primes))
    (g := fun q => (q : ℕ) ^ a q) (fun q _ => pow_ne_zero _ (hp q q.property).ne_zero)]
  rw [Finset.sum_eq_single p]
  · exact Nat.factorization_pow_self (hp p p.property)
  · intro q _ hqp
    have hval : (q : ℕ) ≠ p := fun h => hqp (Subtype.ext h)
    have hzero : (q : ℕ).factorization p = 0 := by
      by_contra h
      exact hval ((hp q q.property).eq_of_factorization_pos h)
    simp [Nat.factorization_pow, Finsupp.smul_apply, hzero]
  · simp

private theorem power_product_injective {primes : Finset ℕ} (hp : ∀ p ∈ primes, Nat.Prime p) :
    Function.Injective (powerProduct primes) := by
  intro a b h
  funext p
  rw [← factorization_power_product hp a p, ← factorization_power_product hp b p, h]

private theorem power_product_support (primes : Finset ℕ)
    (hp : ∀ p ∈ primes, Nat.Prime p) (a : primes → ℕ) :
    (powerProduct primes a).primeFactors ⊆ primes := by
  intro q hq
  by_contra hnq
  have hzero : (powerProduct primes a).factorization q = 0 := by
    unfold powerProduct
    rw [Nat.factorization_prod_apply (S := (Finset.univ : Finset primes))
      (g := fun p => (p : ℕ) ^ a p) (fun p _ => pow_ne_zero _ (hp p p.property).ne_zero)]
    apply Finset.sum_eq_zero
    intro p _
    have hpq : (p : ℕ).factorization q = 0 := by
      by_contra h
      exact hnq (((hp p p.property).eq_of_factorization_pos h) ▸ p.property)
    simp [Nat.factorization_pow, Finsupp.smul_apply, hpq]
  exact Finsupp.notMem_support_iff.mpr hzero (by simpa only [Nat.support_factorization] using hq)

private def productKernel {k L : ℕ} (A : Fin k → Matrix (Fin L) (Fin L) ℂ) :
    Matrix (Fin k → Fin L) (Fin k → Fin L) ℂ :=
  Matrix.of fun x y => ∏ p, A p (x p) (y p)

private theorem product_kernel_lower {k L : ℕ} (A : Fin k → Matrix (Fin L) (Fin L) ℂ)
    (bounds : Fin k → ℝ) (hpos : ∀ p, 0 ≤ bounds p)
    (hA : ∀ p, (A p - bounds p • 1).PosSemidef) :
    (productKernel A - (∏ p, bounds p) • 1).PosSemidef := by
  induction k with
  | zero =>
      have hId : productKernel A = 1 := by
        ext x y
        have hxy : x = y := funext fun p => p.elim0
        simp [productKernel, Matrix.one_apply, hxy]
      simpa [hId] using (Matrix.PosSemidef.zero :
        (0 : Matrix (Fin 0 → Fin L) (Fin 0 → Fin L) ℂ).PosSemidef)
  | succ k ih =>
      let e := (Fin.consEquiv (fun _ : Fin (k + 1) => Fin L)).symm
      let tailA : Fin k → Matrix (Fin L) (Fin L) ℂ := fun p => A p.succ
      let tailB : Fin k → ℝ := fun p => bounds p.succ
      have htail : (productKernel tailA - (∏ p, tailB p) • 1).PosSemidef :=
        ih tailA tailB (fun p => hpos p.succ) (fun p => hA p.succ)
      have hTailPos : 0 ≤ ∏ p, tailB p := Finset.prod_nonneg fun p _ => hpos p.succ
      have hk := (kronecker_lower (hpos 0) hTailPos (hA 0) htail).submatrix e
      have hKernel : ((A 0 ⊗ₖ productKernel tailA) - (bounds 0 * ∏ p, tailB p) • 1).submatrix e e =
          productKernel A - (∏ p, bounds p) • 1 := by
        ext x y
        simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply]
        rw [Matrix.one_apply, Matrix.one_apply]
        have hEq : e x = e y ↔ x = y := e.injective.eq_iff
        simp only [hEq, productKernel, Matrix.of_apply]
        rw [Fin.prod_univ_succ bounds, Fin.prod_univ_succ (fun p => A p (x p) (y p))]
        rfl
      rwa [hKernel] at hk

private def geometricTransform {n : ℕ} (r : ℝ) (x : Fin (n + 1) → ℂ) (m : ℕ) : ℂ :=
  ∑ i, if i.val ≤ m then (r : ℂ) ^ (m - i.val) * x i else 0

private theorem geometric_transform_recurrence {n : ℕ} (r : ℝ) (x : Fin (n + 1) → ℂ)
    (m : Fin (n + 1)) :
    geometricTransform r x m.val - (r : ℂ) *
      (if m.val = 0 then 0 else geometricTransform r x (m.val - 1)) = x m := by
  classical
  unfold geometricTransform
  by_cases h : m.val = 0
  · simp only [ite_eq_left h, mul_zero, sub_zero]
    rw [Finset.sum_eq_single m]
    · simp
    · intro i _ hi
      apply ite_eq_right
      intro hm
      exact hi (Fin.ext (by omega))
    · simp
  · simp only [ite_eq_right h, Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single m]
    · simp [show ¬m.val ≤ m.val - 1 by omega]
    · intro i _ hi
      have hv : i.val ≠ m.val := fun hval => hi (Fin.ext hval)
      by_cases hle : i.val ≤ m.val
      · have hiPrev : i.val ≤ m.val - 1 := by omega
        have hsub : m.val - i.val = (m.val - 1 - i.val) + 1 := by omega
        rw [ite_eq_left hle, ite_eq_left hiPrev, hsub, pow_succ]
        ring
      · have hiPrev : ¬i.val ≤ m.val - 1 := by omega
        simp [hle, hiPrev]
    · simp

private theorem geometric_transform_norm_bound {n : ℕ} (r : ℝ) (hr : 0 ≤ r)
    (x : Fin (n + 1) → ℂ) :
    (∑ i, ‖x i‖ ^ 2) ≤ (1 + r)^2 * ∑ m : Fin (n + 1), ‖geometricTransform r x m.val‖ ^ 2 := by
  let y := geometricTransform r x
  let z (m : ℕ) := if m = 0 then 0 else y (m - 1)
  have hz : (∑ m : Fin (n + 1), ‖z m.val‖ ^ 2) ≤ ∑ m : Fin (n + 1), ‖y m.val‖ ^ 2 := by
    rw [Fin.sum_univ_succ (fun m : Fin (n + 1) => ‖z m.val‖^2),
      Fin.sum_univ_castSucc (fun m : Fin (n + 1) => ‖y m.val‖^2)]
    simp [z]
  have hpoint (m : Fin (n + 1)) :
      ‖x m‖^2 ≤ (1 + r) * (‖y m.val‖^2 + r * ‖z m.val‖^2) := by
    rw [← geometric_transform_recurrence r x m]
    change ‖y m.val - (r : ℂ) * z m.val‖^2 ≤ _
    have ht := norm_sub_le (y m.val) ((r : ℂ) * z m.val)
    rw [Complex.norm_mul, Complex.norm_real, Real.norm_of_nonneg hr] at ht
    have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr ht
    refine hsq.trans ?_
    nlinarith [mul_nonneg hr (sq_nonneg (‖y m.val‖ - ‖z m.val‖))]
  calc
    _ ≤ ∑ m : Fin (n + 1), (1 + r) * (‖y m.val‖^2 + r * ‖z m.val‖^2) :=
      Finset.sum_le_sum fun m _ => hpoint m
    _ = (1 + r) * ((∑ m : Fin (n + 1), ‖y m.val‖^2) + r * ∑ m : Fin (n + 1), ‖z m.val‖^2) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ (1 + r) * ((∑ m : Fin (n + 1), ‖y m.val‖^2) + r * ∑ m : Fin (n + 1), ‖y m.val‖^2) := by
      exact mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left hz hr) _) (by positivity)
    _ = _ := by ring

private def geometricKernel (r : ℝ) (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun i j => (r : ℂ) ^ ((i.val - j.val) + (j.val - i.val))

private def geometricFactor (r : ℝ) (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun m i => if i.val ≤ m.val then (r : ℂ) ^ (m.val - i.val) else 0

private def geometricWeight (r : ℝ) {n : ℕ} (m : Fin (n + 1)) : ℝ :=
  if m = Fin.last n then 1 else 1 - r ^ 2

private theorem geometric_kernel_eq_matrix (r : ℝ) (n : ℕ) :
    geometricKernel r n = (geometricFactor r n)ᴴ *
      Matrix.diagonal (fun m => (geometricWeight r m : ℂ)) * geometricFactor r n := by
  ext i j
  rw [Matrix.mul_apply]
  have hstar (m : Fin (n + 1)) : star (geometricFactor r n m i) = geometricFactor r n m i := by
    change star (if i.val ≤ m.val then (r : ℂ) ^ (m.val - i.val) else 0) = _
    unfold geometricFactor
    simp only [Matrix.of_apply]
    split_ifs <;> simp
  simp_rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, hstar]
  simp only [geometricFactor, Matrix.of_apply]
  rw [Fin.sum_univ_castSucc]
  simp only [geometricWeight, Fin.castSucc_ne_last, ↓reduceIte, Fin.val_castSucc,
    Fin.val_last, ite_eq_left (Nat.le_of_lt_succ i.isLt), ite_eq_left (Nat.le_of_lt_succ j.isLt)]
  simp_rw [mul_comm _ ((1 - r ^ 2 : ℝ) : ℂ), mul_assoc]
  rw [← Finset.mul_sum]
  have hsum :
      (∑ m : Fin n, (if i.val ≤ m.val then (r : ℂ) ^ (m.val - i.val) else 0) *
        (if j.val ≤ m.val then (r : ℂ) ^ (m.val - j.val) else 0)) =
      ∑ m ∈ Finset.range n, if i.val ≤ m ∧ j.val ≤ m then
        (r : ℂ) ^ (m - i.val) * (r : ℂ) ^ (m - j.val) else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro m _
    split_ifs <;> simp_all
  rw [hsum]
  have h := geometric_kernel_factor r i.val j.val n
    (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt)
  apply_fun Complex.ofReal at h
  simpa [geometricKernel, Matrix.of_apply, apply_ite] using h.symm

private theorem geometric_kernel_form (r : ℝ) {n : ℕ} (x : Fin (n + 1) → ℂ) :
    (star x ⬝ᵥ (geometricKernel r n *ᵥ x)).re =
      ∑ m : Fin (n + 1), geometricWeight r m * ‖geometricTransform r x m.val‖ ^ 2 := by
  let U := geometricFactor r n
  let d (m : Fin (n + 1)) : ℂ := geometricWeight r m
  have hK : geometricKernel r n = Uᴴ * Matrix.diagonal d * U := geometric_kernel_eq_matrix r n
  rw [hK, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  change Complex.reLm (∑ _, _) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro m _
  have hU : (U *ᵥ x) m = geometricTransform r x m.val := by
    simp only [U, geometricFactor, geometricTransform, Matrix.mulVec, dotProduct, Matrix.of_apply]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp
  simp only [Pi.star_apply, hU, d]
  generalize geometricTransform r x m.val = z
  change (star z * ((geometricWeight r m : ℂ) * z)).re = _
  rw [show star z * ((geometricWeight r m : ℂ) * z) =
      (geometricWeight r m : ℂ) * (star z * z) by ring]
  change ((geometricWeight r m : ℂ) * ((starRingEnd ℂ) z * z)).re = _
  rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.ofReal_re]

private theorem dotProduct_identity_form {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℂ) (c : ℝ) :
    (star x ⬝ᵥ ((c • (1 : Matrix ι ι ℂ)) *ᵥ x)).re = c * ∑ i, ‖x i‖ ^ 2 := by
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, Complex.real_smul, Complex.re_ofReal_mul]
  congr 1
  unfold dotProduct
  change Complex.reLm (∑ _, _) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change ((starRingEnd ℂ) (x i) * x i).re = _
  rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private theorem geometric_kernel_lower (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) (n : ℕ) :
    (geometricKernel r n - ((1 - r) / (1 + r)) • 1).PosSemidef := by
  let c := (1 - r) / (1 + r)
  have hc : 0 ≤ c := div_nonneg (sub_nonneg.mpr hr') (by positivity)
  have hfactor : c * (1 + r)^2 = 1 - r^2 := by
    dsimp [c]
    field_simp
    ring
  have hK : (geometricKernel r n).IsHermitian := by
    change (geometricKernel r n)ᴴ = geometricKernel r n
    ext i j
    simp [geometricKernel, add_comm]
  have hId : (c • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)).IsHermitian :=
    (Matrix.PosSemidef.one.smul hc).isHermitian
  have hHerm := hK.sub hId
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm
  intro x
  apply RCLike.nonneg_iff.mpr
  refine ⟨?_, hHerm.im_star_dotProduct_mulVec_self x⟩
  change 0 ≤ (star x ⬝ᵥ ((geometricKernel r n - c • 1) *ᵥ x)).re
  rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, geometric_kernel_form,
    dotProduct_identity_form, sub_nonneg]
  calc
    c * (∑ i, ‖x i‖ ^ 2) ≤ c * ((1 + r)^2 * ∑ m : Fin (n + 1),
        ‖geometricTransform r x m.val‖^2) :=
      mul_le_mul_of_nonneg_left (geometric_transform_norm_bound r hr x) hc
    _ = (1 - r^2) * (∑ m : Fin (n + 1), ‖geometricTransform r x m.val‖^2) := by
      rw [← mul_assoc, hfactor]
    _ ≤ _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      unfold geometricWeight
      split_ifs <;> nlinarith [sq_nonneg r]

private theorem finite_product_kernel_lower {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ι → ℝ) (hr : ∀ p, 0 ≤ r p) (hr' : ∀ p, r p ≤ 1) (n : ℕ) :
    ((Matrix.of (fun (x y : ι → Fin (n + 1)) =>
        ∏ p, geometricKernel (r p) n (x p) (y p))) -
      (∏ p, (1 - r p) / (1 + r p)) • 1).PosSemidef := by
  let e := Fintype.equivFin ι
  let f := e.arrowCongr (Equiv.refl (Fin (n + 1)))
  let t (p : Fin (Fintype.card ι)) := r (e.symm p)
  let A (p : Fin (Fintype.card ι)) := geometricKernel (t p) n
  let b (p : Fin (Fintype.card ι)) := (1 - t p) / (1 + t p)
  have hb (p) : 0 ≤ b p := div_nonneg (sub_nonneg.mpr (hr' (e.symm p))) (add_nonneg zero_le_one (hr (e.symm p)))
  have hp := (product_kernel_lower A b hb fun p =>
    geometric_kernel_lower (t p) (hr (e.symm p)) (hr' (e.symm p)) n).submatrix f
  have hscalar : (∏ p, b p) = ∏ p, (1 - r p) / (1 + r p) :=
    Fintype.prod_equiv e.symm _ _ fun _ => rfl
  have hmatrix : (productKernel A - (∏ p, b p) • 1).submatrix f f =
      (Matrix.of (fun (x y : ι → Fin (n + 1)) =>
        ∏ p, geometricKernel (r p) n (x p) (y p))) - (∏ p, (1 - r p) / (1 + r p)) • 1 := by
    ext x y
    simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, hscalar, Matrix.one_apply,
      f.injective.eq_iff, productKernel, Matrix.of_apply]
    congr 1
    apply Fintype.prod_equiv e.symm
    intro p
    rfl
  rw [hmatrix] at hp
  exact hp

private abbrev SmoothIndex (primes : Finset ℕ) (N : ℕ) :=
  {i : Fin N // (i.val + 1).primeFactors ⊆ primes}

private theorem smooth_valuation_injective {primes : Finset ℕ} {N : ℕ} :
    Function.Injective (fun (i : SmoothIndex primes N) (p : primes) =>
      (i.val.val + 1).factorization p) := by
  intro i j h
  apply Subtype.ext
  apply Fin.ext
  have hvals : (i.val.val + 1).factorization = (j.val.val + 1).factorization := by
    ext p
    by_cases hp : p ∈ primes
    · exact congrFun h ⟨p, hp⟩
    · have hi : p ∉ (i.val.val + 1).factorization.support := by
        rw [Nat.support_factorization]
        exact fun hm => hp (i.property hm)
      have hj : p ∉ (j.val.val + 1).factorization.support := by
        rw [Nat.support_factorization]
        exact fun hm => hp (j.property hm)
      rw [Finsupp.notMem_support_iff.mp hi, Finsupp.notMem_support_iff.mp hj]
  have hg := Nat.eq_of_factorization_eq (Nat.succ_ne_zero i.val.val) (Nat.succ_ne_zero j.val.val)
    (fun p => DFunLike.congr_fun hvals p)
  omega

private noncomputable def arithmeticKernel (primes : Finset ℕ) (N : ℕ) :
    Matrix (SmoothIndex primes N) (SmoothIndex primes N) ℂ :=
  Matrix.of fun i j => ((i.val.val + 1 : ℕ) : ℂ) * ((j.val.val + 1 : ℕ) : ℂ) /
    ((Nat.lcm (i.val.val + 1) (j.val.val + 1) : ℕ) : ℂ)^2

private theorem arithmetic_kernel_lower (primes : Finset ℕ) (N : ℕ)
    (hprime : ∀ p ∈ primes, Nat.Prime p) :
    (arithmeticKernel primes N - (∏ p ∈ primes, (1 - (1 : ℝ) / p) / (1 + (1 : ℝ) / p)) • 1).PosSemidef := by
  classical
  let n := (Finset.univ : Finset (Fin N)).sup (fun i => primes.sup ((i.val + 1).factorization))
  let e (i : SmoothIndex primes N) (p : primes) : Fin (n + 1) :=
    ⟨(i.val.val + 1).factorization p, Nat.lt_succ_of_le <|
      (Finset.le_sup (f := (i.val.val + 1).factorization) p.property).trans
        (Finset.le_sup (f := fun k : Fin N => primes.sup ((k.val + 1).factorization)) (Finset.mem_univ i.val))⟩
  have he : Function.Injective e := by
    intro i j h
    apply smooth_valuation_injective
    funext p
    exact congrArg Fin.val (congrFun h p)
  let r (p : primes) : ℝ := 1 / (p : ℕ)
  have hr (p) : 0 ≤ r p := by simp only [r]; positivity
  have hr' (p) : r p ≤ 1 := by
    have hp : (1 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast (hprime p p.property).one_lt.le
    simpa only [r] using (div_le_one (lt_of_lt_of_le zero_lt_one hp)).mpr hp
  let K := Matrix.of (fun (x y : primes → Fin (n + 1)) =>
    ∏ p, geometricKernel (r p) n (x p) (y p))
  let c := ∏ p : primes, (1 - r p) / (1 + r p)
  have hK : (K - c • 1).PosSemidef := finite_product_kernel_lower r hr hr' n
  have hsub := hK.submatrix e
  have hc : c = ∏ p ∈ primes, (1 - (1 : ℝ) / p) / (1 + (1 : ℝ) / p) :=
    Finset.prod_coe_sort primes (fun p => (1 - (1 : ℝ) / p) / (1 + (1 : ℝ) / p))
  have hEq : (K - c • 1).submatrix e e =
      arithmeticKernel primes N - (∏ p ∈ primes, (1 - (1 : ℝ) / p) / (1 + (1 : ℝ) / p)) • 1 := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, hc, Matrix.one_apply,
      he.eq_iff, K, arithmeticKernel, geometricKernel, Matrix.of_apply]
    congr 1
    have hij := ratio_prime_valuation (Nat.succ_ne_zero i.val.val) (Nat.succ_ne_zero j.val.val)
      i.property j.property hprime
    apply_fun Complex.ofReal at hij
    rw [← Finset.prod_coe_sort primes] at hij
    simpa [Complex.ofReal_prod, r, e] using hij.symm
  rwa [hEq] at hsub

open BalazardReciprocalCells
open Finset Function
open scoped BigOperators

private theorem inverse_square_on_multiples (d : ℕ) (hd : 0 < d) :
    HasSum (fun m : ℕ ↦ if d ∣ m then (1 : ℝ) / (m : ℝ) ^ 2 else 0)
      ((Real.pi ^ 2 / 6) / (d : ℝ) ^ 2) := by
  have hcast : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hinj : Injective (fun k : ℕ ↦ d * k) := by
    intro k l h
    exact Nat.eq_of_mul_eq_mul_left hd h
  apply (hinj.hasSum_iff ?_).mp
  · convert hasSum_zeta_two.div_const ((d : ℝ) ^ 2) using 1
    ext k
    change (if d ∣ d * k then (1 : ℝ) / ((d * k : ℕ) : ℝ) ^ 2 else 0) =
      (1 / (k : ℝ) ^ 2) / (d : ℝ) ^ 2
    rw [ite_eq_left (dvd_mul_right d k), Nat.cast_mul, mul_pow]
    ring
  · intro m hm
    apply ite_eq_right
    rintro ⟨k, rfl⟩
    exact hm ⟨k, rfl⟩

private theorem square_divisor_sum (N m : ℕ) (c : Fin N → ℂ) :
    ‖(∑ i : Fin N, if i.val + 1 ∣ m then c i else 0) / (m : ℂ)‖ ^ 2 =
      ∑ i : Fin N, ∑ j : Fin N,
        ((starRingEnd ℂ) (c i) * c j).re *
          (if Nat.lcm (i.val + 1) (j.val + 1) ∣ m then (1 : ℝ) / (m : ℝ) ^ 2 else 0) := by
  classical
  let a (i : Fin N) : ℂ := if i.val + 1 ∣ m then c i else 0
  have hs : ‖∑ i, a i‖ ^ 2 = ∑ i, ∑ j, ((starRingEnd ℂ) (a i) * a j).re := by
    rw [Complex.sq_norm]
    have h := congrArg Complex.re (Complex.mul_conj (∑ i, a i))
    rw [Complex.ofReal_re] at h
    rw [← h, mul_comm, map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    change Complex.reLm _ = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact map_sum Complex.reLm _ _
  change ‖(∑ i, a i) / (m : ℂ)‖ ^ 2 = _
  rw [norm_div, Complex.norm_natCast, div_pow, hs, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  simp only [a, Nat.lcm_dvd_iff]
  split_ifs <;> simp_all [div_eq_mul_inv]

private theorem divisor_sum_norm_sq_hasSum (N : ℕ) (c : Fin N → ℂ) :
    HasSum (fun m : ℕ ↦ ‖(∑ i : Fin N, if i.val + 1 ∣ m then c i else 0) / (m : ℂ)‖ ^ 2)
      ((Real.pi ^ 2 / 6) * ∑ i : Fin N, ∑ j : Fin N,
        ((starRingEnd ℂ) (c i) * c j).re /
          (Nat.lcm (i.val + 1) (j.val + 1) : ℝ) ^ 2) := by
  classical
  let L (i j : Fin N) := Nat.lcm (i.val + 1) (j.val + 1)
  let a (i j : Fin N) := ((starRingEnd ℂ) (c i) * c j).re
  have hpair (i j : Fin N) :
      HasSum (fun m : ℕ ↦ a i j *
        (if L i j ∣ m then (1 : ℝ) / (m : ℝ) ^ 2 else 0))
        (a i j * ((Real.pi ^ 2 / 6) / (L i j : ℝ) ^ 2)) := by
    exact (inverse_square_on_multiples (L i j) (Nat.lcm_pos (by omega) (by omega))).mul_left _
  have hi (i : Fin N) := hasSum_sum (s := Finset.univ) (fun j (_ : j ∈ Finset.univ) ↦ hpair i j)
  have h := hasSum_sum (s := Finset.univ) (fun i (_ : i ∈ Finset.univ) ↦ hi i)
  convert h using 1
  · funext m
    exact square_divisor_sum N m c
  · simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    change (Real.pi ^ 2 / 6) * (a i j / (L i j : ℝ) ^ 2) = _
    ring

/-- The quadratic form for the actual normalized divisor jumps on positive indices. -/
private theorem jump_energy_eq_gram (N : ℕ) (c : EuclideanSpace ℂ (Fin N)) :
    (∑' m : ℕ, ‖jumpReadout N c (m + 1)‖ ^ 2) =
      (Real.pi ^ 2 / 6) * ∑ i : Fin N, ∑ j : Fin N,
        ((starRingEnd ℂ) (c i) * c j).re /
          (Nat.lcm (i.val + 1) (j.val + 1) : ℝ) ^ 2 := by
  have h := (hasSum_nat_add_iff' 1).mpr (divisor_sum_norm_sq_hasSum N (fun i ↦ c i))
  simpa [jumpReadout] using h.tsum_eq

open D5.S3.Observer.Hilbert.BalazardReciprocalCells

private theorem sum_smooth {R : Type*} [AddCommMonoid R] {primes : Finset ℕ} {N : ℕ}
    (f : Fin N → R) (hzero : ∀ i, ¬ (i.val + 1).primeFactors ⊆ primes → f i = 0) :
    (∑ i : SmoothIndex primes N, f i.val) = ∑ i, f i := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter (fun i : Fin N => (i.val + 1).primeFactors ⊆ primes))
    (fun x => by simp) f]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro i _ hi
  exact hzero i (by simpa using hi)

private theorem arithmetic_form {primes : Finset ℕ} {N : ℕ} (c : Fin N → ℂ) :
    let b (i : SmoothIndex primes N) := c i.val / ((i.val.val + 1 : ℕ) : ℂ)
    (star b ⬝ᵥ (arithmeticKernel primes N *ᵥ b)).re =
      ∑ i : SmoothIndex primes N, ∑ j : SmoothIndex primes N,
        ((starRingEnd ℂ) (c i.val) * c j.val).re / (Nat.lcm (i.val.val + 1) (j.val.val + 1) : ℝ)^2 := by
  classical
  dsimp only
  rw [Matrix.dot_mulVec_eq_sum_sum, Finset.sum_comm]
  change Complex.reLm (∑ _, _) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  let l := Nat.lcm (i.val.val + 1) (j.val.val + 1)
  have hi : ((i.val.val + 1 : ℕ) : ℂ) ≠ 0 := by positivity
  have hj : ((j.val.val + 1 : ℕ) : ℂ) ≠ 0 := by positivity
  have hCancel : (starRingEnd ℂ) (c i.val / ((i.val.val + 1 : ℕ) : ℂ)) *
      arithmeticKernel primes N i j * (c j.val / ((j.val.val + 1 : ℕ) : ℂ)) =
      ((starRingEnd ℂ) (c i.val) * c j.val) / ((l : ℂ)^2) := by
    rw [map_div₀, show (starRingEnd ℂ) ((i.val.val + 1 : ℕ) : ℂ) = ((i.val.val + 1 : ℕ) : ℂ) by simp]
    simp only [arithmeticKernel, Matrix.of_apply, l]
    field_simp
  change (((starRingEnd ℂ) (c i.val / ((i.val.val + 1 : ℕ) : ℂ)) *
      arithmeticKernel primes N i j * (c j.val / ((j.val.val + 1 : ℕ) : ℂ))).re) = _
  rw [hCancel]
  have hcast : ((l : ℂ) ^ 2) = (((l : ℝ)^2 : ℝ) : ℂ) := by norm_cast
  rw [hcast]
  exact Complex.div_ofReal_re _ _

private theorem complete_weighted_jump_lower {N : ℕ} (primes : Finset ℕ)
    (hprime : ∀ p ∈ primes, Nat.Prime p) (c : EuclideanSpace ℂ (Fin N))
    (hsupport : ∀ i, c i ≠ 0 → (i.val + 1).primeFactors ⊆ primes) :
    (Real.pi^2 / 6) * (∏ p ∈ primes, (1 - (1 : ℝ) / p) / (1 + (1 : ℝ) / p)) *
      (∑ i : Fin N, ‖c i / ((i.val + 1 : ℕ) : ℂ)‖^2) ≤
    ∑' m : ℕ, ‖jumpReadout N c (m + 1)‖^2 := by
  classical
  let K := arithmeticKernel primes N
  let a := ∏ p ∈ primes, (1 - (1 : ℝ) / p) / (1 + (1 : ℝ) / p)
  let b (i : SmoothIndex primes N) := c i.val / ((i.val.val + 1 : ℕ) : ℂ)
  have hK : (K - a • 1).PosSemidef := arithmetic_kernel_lower primes N hprime
  have h := hK.re_dotProduct_nonneg b
  change 0 ≤ (star b ⬝ᵥ ((K - a • 1) *ᵥ b)).re at h
  rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, dotProduct_identity_form, sub_nonneg] at h
  let hQ (i j : Fin N) : ℝ := ((starRingEnd ℂ) (c i) * c j).re /
    (Nat.lcm (i.val + 1) (j.val + 1) : ℝ)^2
  have hb : (∑ i : SmoothIndex primes N, ‖b i‖^2) = ∑ i : Fin N, ‖c i / ((i.val + 1 : ℕ) : ℂ)‖^2 := by
    apply sum_smooth (fun i : Fin N => ‖c i / ((i.val + 1 : ℕ) : ℂ)‖^2)
    intro i hi
    have hc : c i = 0 := not_imp_comm.mp (hsupport i) hi
    simp [hc]
  have hform := arithmetic_form (primes := primes) (fun i => c i)
  dsimp only at hform
  change (star b ⬝ᵥ (K *ᵥ b)).re = ∑ i : SmoothIndex primes N, ∑ j : SmoothIndex primes N, hQ i.val j.val at hform
  have hsum : (∑ i : SmoothIndex primes N, ∑ j : SmoothIndex primes N, hQ i.val j.val) =
      ∑ i : Fin N, ∑ j : Fin N, hQ i j := by
    have hinner (i : Fin N) : (∑ j : SmoothIndex primes N, hQ i j.val) = ∑ j : Fin N, hQ i j := by
      apply sum_smooth
      intro j hj
      have hc : c j = 0 := not_imp_comm.mp (hsupport j) hj
      simp [hQ, hc]
    simp_rw [hinner]
    apply sum_smooth (fun i : Fin N => ∑ j : Fin N, hQ i j)
    intro i hi
    have hc : c i = 0 := not_imp_comm.mp (hsupport i) hi
    simp [hQ, hc]
  rw [hb, hform, hsum] at h
  rw [jump_energy_eq_gram, mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by positivity)

private theorem alternating_sign_distance (i j : ℕ) :
    (-1 : ℝ) ^ i * (-1 : ℝ) ^ j = (-1 : ℝ) ^ ((i - j) + (j - i)) := by
  rw [← pow_add]
  have h : i + j = ((i - j) + (j - i)) + 2 * min i j := by omega
  rw [h, pow_add, pow_mul]
  norm_num

private theorem sum_reversed_powers (r : ℝ) (L : ℕ) :
    ∑ i ∈ Finset.range L, r ^ (L - i) = r * ∑ i ∈ Finset.range L, r ^ i := by
  induction L with
  | zero => simp
  | succ L ih =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ (fun i => r ^ i)]
      simp only [Nat.sub_zero, Nat.add_sub_add_right, ih, pow_succ]
      ring

private theorem sum_geometric_kernel (r : ℝ) (hr : r ≠ 1) (L : ℕ) :
    ∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L, r ^ ((i - j) + (j - i)) =
      (L : ℝ) * (1 + r) / (1 - r) - 2 * r * (1 - r ^ L) / (1 - r)^2 := by
  induction L with
  | zero => simp
  | succ L ih =>
      rw [Finset.sum_range_succ]
      simp_rw [Finset.sum_range_succ (fun j => r ^ ((_ - j) + (j - _))), Finset.sum_add_distrib]
      have hcol : (∑ i ∈ Finset.range L, r ^ ((i - L) + (L - i))) =
          ∑ i ∈ Finset.range L, r ^ (L - i) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hle := Nat.le_of_lt (Finset.mem_range.mp hi)
        simp [Nat.sub_eq_zero_of_le hle]
      have hrow : (∑ j ∈ Finset.range L, r ^ ((L - j) + (j - L))) =
          ∑ i ∈ Finset.range L, r ^ (L - i) := by
        simpa only [add_comm] using hcol
      rw [ih, hcol, hrow, sum_reversed_powers, geom_sum_eq hr]
      push_cast
      simp only [Nat.sub_self, add_zero, pow_zero, pow_succ]
      have hr0 : 1 - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hr)
      have hr1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr
      field_simp
      ring

private abbrev ExponentRectangle (primes : Finset ℕ) (n : ℕ) := primes → Fin (n + 1)

private def rectangleSize (primes : Finset ℕ) (n : ℕ) : ℕ := ∏ p : primes, (p : ℕ)^n

private def rectangleEmbed {primes : Finset ℕ} {n : ℕ}
    (hprime : ∀ p ∈ primes, Nat.Prime p) (u : ExponentRectangle primes n) : Fin (rectangleSize primes n) :=
  ⟨powerProduct primes (Fin.val ∘ u) - 1, by
    have hpos : 0 < powerProduct primes (Fin.val ∘ u) :=
      Finset.prod_pos fun p _ => pow_pos (hprime p p.property).pos _
    have hle : powerProduct primes (Fin.val ∘ u) ≤ rectangleSize primes n :=
      Finset.prod_le_prod fun p _ => pow_le_pow_right₀ (hprime p p.property).one_lt.le (Nat.le_of_lt_succ (u p).isLt)
    omega⟩

private theorem rectangle_embed_val {primes : Finset ℕ} {n : ℕ}
    (hprime : ∀ p ∈ primes, Nat.Prime p) (u : ExponentRectangle primes n) :
    (rectangleEmbed hprime u).val + 1 = powerProduct primes (Fin.val ∘ u) := by
  have hpos : 0 < powerProduct primes (Fin.val ∘ u) :=
    Finset.prod_pos fun p _ => pow_pos (hprime p p.property).pos _
  exact Nat.sub_add_cancel hpos

private theorem rectangle_embed_injective {primes : Finset ℕ} {n : ℕ}
    (hprime : ∀ p ∈ primes, Nat.Prime p) : Function.Injective (@rectangleEmbed primes n hprime) := by
  intro u v huv
  have h := congrArg (fun i : Fin (rectangleSize primes n) => i.val + 1) huv
  simp only [rectangle_embed_val] at h
  have he := power_product_injective hprime h
  funext p
  exact Fin.ext (congrFun he p)

private theorem sum_on_rectangle {R : Type*} [AddCommMonoid R] {primes : Finset ℕ} {n : ℕ}
    (hprime : ∀ p ∈ primes, Nat.Prime p) (f : Fin (rectangleSize primes n) → R)
    (hzero : ∀ i ∉ Set.range (@rectangleEmbed primes n hprime), f i = 0) :
    (∑ i, f i) = ∑ u : ExponentRectangle primes n, f (rectangleEmbed hprime u) := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (rectangleEmbed hprime)))
    (f := f) (fun i _ hi => hzero i (by simpa using hi))]
  exact Finset.sum_image (rectangle_embed_injective hprime).injOn

private def rectangleSign {primes : Finset ℕ} {n : ℕ} (u : ExponentRectangle primes n) : ℝ :=
  ∏ p, (-1 : ℝ) ^ (u p).val

private noncomputable def rectangleVector {primes : Finset ℕ} (n : ℕ)
    (hprime : ∀ p ∈ primes, Nat.Prime p) : EuclideanSpace ℂ (Fin (rectangleSize primes n)) := by
  classical
  exact WithLp.toLp 2 fun i =>
    if hi : i ∈ Set.range (@rectangleEmbed primes n hprime) then
      ((i.val + 1 : ℕ) : ℂ) * (rectangleSign (Classical.choose hi) : ℂ) else 0

private theorem rectangle_vector_apply {primes : Finset ℕ} {n : ℕ}
    (hprime : ∀ p ∈ primes, Nat.Prime p) (u : ExponentRectangle primes n) :
    rectangleVector n hprime (rectangleEmbed hprime u) =
      (((rectangleEmbed hprime u).val + 1 : ℕ) : ℂ) * (rectangleSign u : ℂ) := by
  classical
  change (if hi : rectangleEmbed hprime u ∈ Set.range (@rectangleEmbed primes n hprime) then
    (((rectangleEmbed hprime u).val + 1 : ℕ) : ℂ) * (rectangleSign (Classical.choose hi) : ℂ)
      else 0) = _
  rw [dite_eq_left ⟨u, rfl⟩]
  have hu := rectangle_embed_injective hprime (Classical.choose_spec (show
    rectangleEmbed hprime u ∈ Set.range (@rectangleEmbed primes n hprime) from ⟨u, rfl⟩))
  rw [hu]

private theorem rectangle_vector_zero {primes : Finset ℕ} {n : ℕ}
    (hprime : ∀ p ∈ primes, Nat.Prime p) (i : Fin (rectangleSize primes n))
    (hi : i ∉ Set.range (@rectangleEmbed primes n hprime)) : rectangleVector n hprime i = 0 := by
  classical
  change (if hj : i ∈ Set.range (@rectangleEmbed primes n hprime) then
    ((i.val + 1 : ℕ) : ℂ) * (rectangleSign (Classical.choose hj) : ℂ) else 0) = _
  rw [dite_eq_right hi]

private theorem rectangle_vector_support {primes : Finset ℕ} {n : ℕ}
    (hprime : ∀ p ∈ primes, Nat.Prime p) (i : Fin (rectangleSize primes n))
    (hi : rectangleVector n hprime i ≠ 0) : (i.val + 1).primeFactors ⊆ primes := by
  have hmem : i ∈ Set.range (@rectangleEmbed primes n hprime) := by
    by_contra hm
    exact hi (rectangle_vector_zero hprime i hm)
  obtain ⟨u, rfl⟩ := hmem
  rw [rectangle_embed_val]
  exact power_product_support primes hprime _

private theorem rectangle_sign_abs {primes : Finset ℕ} {n : ℕ} (u : ExponentRectangle primes n) :
    |rectangleSign u| = 1 := by
  simp [rectangleSign, Finset.abs_prod, abs_pow]

private theorem rectangle_vector_norm {primes : Finset ℕ} {n : ℕ}
    (hprime : ∀ p ∈ primes, Nat.Prime p) :
    ∑ i : Fin (rectangleSize primes n), ‖rectangleVector n hprime i / ((i.val + 1 : ℕ) : ℂ)‖^2 =
      (n + 1 : ℝ)^primes.card := by
  classical
  apply (sum_on_rectangle hprime _ (fun i hi => by simp [rectangle_vector_zero hprime i hi])).trans
  simp only [rectangle_vector_apply]
  have hterm (u : ExponentRectangle primes n) : ‖(((rectangleEmbed hprime u).val + 1 : ℕ) : ℂ) *
      (rectangleSign u : ℂ) / ((((rectangleEmbed hprime u).val + 1 : ℕ)) : ℂ)‖ ^ 2 = 1 := by
    rw [mul_comm, mul_div_cancel_right₀ _ (by positivity), Complex.norm_real, Real.norm_eq_abs,
      rectangle_sign_abs, one_pow]
  simp_rw [hterm]
  simp

private theorem rectangle_gram_factor {primes : Finset ℕ} {n : ℕ}
    (hprime : ∀ p ∈ primes, Nat.Prime p)
    (u v : ExponentRectangle primes n) :
    let i := rectangleEmbed hprime u
    let j := rectangleEmbed hprime v
    let c := rectangleVector n hprime
    ((starRingEnd ℂ) (c i) * c j).re / (Nat.lcm (i.val + 1) (j.val + 1) : ℝ)^2 =
      ∏ p : primes, (-(1 / (p : ℕ)) : ℝ) ^ (((u p).val - (v p).val) + ((v p).val - (u p).val)) := by
  dsimp only
  rw [rectangle_vector_apply, rectangle_vector_apply]
  let i := (rectangleEmbed hprime u).val + 1
  let j := (rectangleEmbed hprime v).val + 1
  have hreal : ((starRingEnd ℂ) ((i : ℂ) * (rectangleSign u : ℂ)) *
      ((j : ℂ) * (rectangleSign v : ℂ))).re = (i : ℝ) * (j : ℝ) * rectangleSign u * rectangleSign v := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast (n := j)]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.conj_ofReal,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  change ((starRingEnd ℂ) ((i : ℂ) * (rectangleSign u : ℂ)) *
      ((j : ℂ) * (rectangleSign v : ℂ))).re / (Nat.lcm i j : ℝ)^2 = _
  rw [hreal, show (i : ℝ) * (j : ℝ) * rectangleSign u * rectangleSign v / (Nat.lcm i j : ℝ)^2 =
      ((i : ℝ) * (j : ℝ) / (Nat.lcm i j : ℝ)^2) * (rectangleSign u * rectangleSign v) by ring]
  have hi : i.primeFactors ⊆ primes := by
    dsimp [i]; rw [rectangle_embed_val]; exact power_product_support primes hprime _
  have hj : j.primeFactors ⊆ primes := by
    dsimp [j]; rw [rectangle_embed_val]; exact power_product_support primes hprime _
  rw [ratio_prime_valuation (Nat.succ_ne_zero _) (Nat.succ_ne_zero _) hi hj hprime,
    ← Finset.prod_coe_sort primes]
  simp only [rectangleSign, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p _
  have hui : i.factorization p = (u p).val := by
    dsimp [i]; rw [rectangle_embed_val]; exact factorization_power_product hprime _ p
  have hvj : j.factorization p = (v p).val := by
    dsimp [j]; rw [rectangle_embed_val]; exact factorization_power_product hprime _ p
  rw [hui, hvj, alternating_sign_distance, ← mul_pow]
  congr 1
  ring

private theorem rectangle_jump_energy {primes : Finset ℕ} (n : ℕ)
    (hprime : ∀ p ∈ primes, Nat.Prime p) :
    let c := rectangleVector n hprime
    (∑' m : ℕ, ‖jumpReadout (rectangleSize primes n) c (m + 1)‖^2) =
      (Real.pi^2 / 6) * ∏ p : primes,
        let r : ℝ := - (1 / (p : ℕ))
        ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), r ^ ((i - j) + (j - i)) := by
  classical
  dsimp only
  rw [jump_energy_eq_gram]
  congr 1
  let c := rectangleVector n hprime
  let G (i j : Fin (rectangleSize primes n)) := ((starRingEnd ℂ) (c i) * c j).re /
    (Nat.lcm (i.val + 1) (j.val + 1) : ℝ)^2
  change (∑ i, ∑ j, G i j) = _
  have hsum1 : (∑ i, ∑ j, G i j) = ∑ u : ExponentRectangle primes n, ∑ j, G (rectangleEmbed hprime u) j := by
    apply sum_on_rectangle
    intro i hi
    simp [G, c, rectangle_vector_zero hprime i hi]
  have hsum2 (u : ExponentRectangle primes n) : (∑ j, G (rectangleEmbed hprime u) j) =
      ∑ v : ExponentRectangle primes n, G (rectangleEmbed hprime u) (rectangleEmbed hprime v) := by
    apply sum_on_rectangle
    intro j hj
    simp [G, c, rectangle_vector_zero hprime j hj]
  rw [hsum1]
  simp_rw [hsum2]
  let F (p : primes) (i j : Fin (n + 1)) := (-(1 / (p : ℕ)) : ℝ) ^
    ((i.val - j.val) + (j.val - i.val))
  have hterm (u v : ExponentRectangle primes n) : G (rectangleEmbed hprime u) (rectangleEmbed hprime v) =
      ∏ p : primes, F p (u p) (v p) := rectangle_gram_factor hprime u v
  have hprod (u : ExponentRectangle primes n) : (∑ v : ExponentRectangle primes n, ∏ p : primes, F p (u p) (v p)) =
      ∏ p : primes, ∑ j : Fin (n + 1), F p (u p) j := (Fintype.prod_sum _).symm
  simp_rw [hterm, hprod]
  rw [← Fintype.prod_sum (fun p (i : Fin (n + 1)) => ∑ j : Fin (n + 1), F p i j)]
  apply Finset.prod_congr rfl
  intro p _
  dsimp [F]
  simp only [← Fin.sum_univ_eq_sum_range]

open Filter
open scoped Topology

private noncomputable def normalizedGeometricSum (r : ℝ) (n : ℕ) : ℝ :=
  (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), r ^ ((i - j) + (j - i))) /
    (n + 1 : ℝ)

private theorem normalized_geometric_sum_tendsto {r : ℝ} (hr : |r| < 1) :
    Tendsto (normalizedGeometricSum r) atTop (𝓝 ((1 + r) / (1 - r))) := by
  have hrOne : r ≠ 1 := by rintro rfl; norm_num at hr
  have hp : Tendsto (fun n : ℕ => r ^ (n+1)) atTop (𝓝 0) := by
    simpa only [pow_succ, zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr).mul_const r
  have hrInv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hDiff := ((tendsto_const_nhds (x := (1 : ℝ))).sub hp).mul hrInv
  have ht := (tendsto_const_nhds (x := ((1 + r) / (1 - r)))).sub
    (hDiff.const_mul ((2 * r) / (1 - r)^2))
  simp only [sub_zero, mul_zero] at ht
  apply ht.congr
  intro n
  unfold normalizedGeometricSum
  rw [sum_geometric_kernel r hrOne]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hr0 : 1-r ≠ 0 := sub_ne_zero.mpr (Ne.symm hrOne)
  push_cast
  field_simp

private noncomputable def jumpConstant (primes : Finset ℕ) : ℝ :=
  (Real.pi^2 / 6) * ∏ p ∈ primes, (1 - (1 : ℝ) / p) / (1 + (1 : ℝ) / p)

private theorem rectangle_ratios_tendsto (primes : Finset ℕ) (hprime : ∀ p ∈ primes, Nat.Prime p) :
    Tendsto (fun n : ℕ =>
      (∑' m : ℕ, ‖jumpReadout (rectangleSize primes n) (rectangleVector n hprime) (m + 1)‖^2) /
        (n + 1 : ℝ)^primes.card) atTop (𝓝 (jumpConstant primes)) := by
  let r (p : primes) : ℝ := -(1 / (p : ℕ))
  have hr (p : primes) : |r p| < 1 := by
    have hp : (1 : ℝ) < (p : ℕ) := by exact_mod_cast (hprime p p.property).one_lt
    simpa [r, abs_of_nonneg (show 0 ≤ (1 : ℝ) / (p : ℕ) by positivity)] using
      (div_lt_one (lt_trans zero_lt_one hp)).mpr hp
  have ht := (tendsto_finsetProd (Finset.univ : Finset primes)
    (fun p _ => normalized_geometric_sum_tendsto (hr p))).const_mul (Real.pi^2 / 6)
  have hconst : (Real.pi^2 / 6) * (∏ p : primes, (1 + r p) / (1 - r p)) = jumpConstant primes := by
    unfold jumpConstant
    congr 1
    simpa [r, sub_eq_add_neg] using
      Finset.prod_coe_sort primes (fun p => (1 - (1 : ℝ) / p) / (1 + (1 : ℝ) / p))
  rw [hconst] at ht
  apply ht.congr
  intro n
  rw [rectangle_jump_energy n hprime]
  simp only [normalizedGeometricSum, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_coe, r]
  ring

/-- The sharp lower constant for the complete normalized divisor-jump energy, among all
finite vectors whose nonzero coefficients are supported on integers with prime factors in `primes`. -/
theorem smooth_jump_lower_optimal (primes : Finset ℕ)
    (hprime : ∀ p ∈ primes, Nat.Prime p) :
    IsGreatest { a : ℝ | ∀ N (c : EuclideanSpace ℂ (Fin N)),
      (∀ i, c i ≠ 0 → (i.val + 1).primeFactors ⊆ primes) →
      a * (∑ i : Fin N, ‖c i / ((i.val + 1 : ℕ) : ℂ)‖^2) ≤
        ∑' m : ℕ, ‖jumpReadout N c (m + 1)‖^2 } ((Real.pi^2 / 6) * (∏ p ∈ primes, (1 - (1 : ℝ) / p) / (1 + (1 : ℝ) / p))) := by
  change IsGreatest _ (jumpConstant primes)
  refine ⟨fun N c hc => complete_weighted_jump_lower primes hprime c hc, ?_⟩
  intro a ha
  refine ge_of_tendsto' (rectangle_ratios_tendsto primes hprime) fun n => ?_
  apply (le_div_iff₀ (by positivity)).mpr
  rw [← rectangle_vector_norm (n := n) hprime]
  exact ha (rectangleSize primes n) (rectangleVector n hprime) (rectangle_vector_support hprime)

end D5.S3.Observer.Hilbert.NymanSmoothJumpSharpness
