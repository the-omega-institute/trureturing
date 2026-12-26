/- GID: D5/S3/LinearAlgebra/Matrix/Toeplitz/DayLaurent
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/Matrix/Toeplitz/DayLaurent
   mirror-E: none(waiver:registration-pending)
   anchors: []
   utility: none
   digest: Day's determinant identity over Laurent series for the damped Eulerian symbol. -/

import D5.S3.LinearAlgebra.Matrix.Toeplitz.RootBranches
import Mathlib.RingTheory.PowerSeries.Log
import D5.S3.LinearAlgebra.Matrix.Toeplitz.EulerianSymbol
import Mathlib.Data.Finset.Sum
import D5.S3.LinearAlgebra.Matrix.Toeplitz.SignedSelections

set_option autoImplicit false
set_option relaxedAutoImplicit false

section

open Finset PowerSeries
open scoped BigOperators PowerSeries

namespace EulerianToeplitz.RootBranches

variable {K : Type*} [Field K]
variable {k : ℕ} {x : K} {q y : Fin (k + 2) → K}

local notation "r" => k + 2

noncomputable def limitingBase (x : K) (q : Fin r → K) (S : Finset (Fin r)) : K :=
  x * ∏ i ∈ S, q i

noncomputable def normalizedBase (B : RootBranches k x q y) (S T : Finset (Fin r)) :
    K⟦X⟧ :=
  (1 - X)^r * (∏ i ∈ S, (B.far i * C (q i)⁻¹)) * ∏ i ∈ T, B.near i

noncomputable def dayLog [CharZero K] (B : RootBranches k x q y) (S T : Finset (Fin r)) : K⟦X⟧ :=
  logOf (B.normalizedBase S T)

noncomputable def drift (B : RootBranches k x q y) (S : Finset (Fin r)) : K :=
  -(r : K) + ∑ i ∈ S, coeff 1 (B.far i) / q i

private theorem constantCoeff_normalizedBase (B : RootBranches k x q y) (hq : ∀ i, q i ≠ 0)
    (S T : Finset (Fin r)) : constantCoeff (B.normalizedBase S T) = 1 := by
  simp [normalizedBase, map_prod, B.far_constant, hq]

private theorem coeff_one_prod {ι : Type*} (S : Finset ι) (f : ι → K⟦X⟧)
    (h : ∀ i ∈ S, constantCoeff (f i) = 1) :
    coeff 1 (∏ i ∈ S, f i) = ∑ i ∈ S, coeff 1 (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    have hS j (hj : j ∈ S) := h j (mem_insert_of_mem hj)
    rw [prod_insert hi, sum_insert hi, PowerSeries.coeff_one_mul, ih hS,
      h i (mem_insert_self _ _), map_prod, prod_eq_one hS]
    simp

private theorem coeff_one_damping (n : ℕ) : coeff 1 ((1 - X : K⟦X⟧)^n) = -(n : K) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, PowerSeries.coeff_one_mul, ih, map_pow]
    simp [Nat.cast_succ, sub_eq_add_neg, add_comm]

private theorem coeff_one_normalizedBase (B : RootBranches k x q y) (hq : ∀ i, q i ≠ 0)
    (S T : Finset (Fin r)) :
    coeff 1 (B.normalizedBase S T) = B.drift S + ∑ i ∈ T, y i := by
  have hfar (i : Fin r) : constantCoeff (B.far i * C (q i)⁻¹) = 1 := by
    simp [B.far_constant, hq]
  have hnear (i : Fin r) : constantCoeff (B.near i) = 1 := B.near_constant i
  rw [normalizedBase, PowerSeries.coeff_one_mul, PowerSeries.coeff_one_mul,
    coeff_one_damping, coeff_one_prod S _ (fun i _ => hfar i),
    coeff_one_prod T _ (fun i _ => hnear i)]
  simp [drift, map_prod, hfar, hnear, div_eq_mul_inv, add_comm]

variable [CharZero K] in
private theorem subst_logOf (f : K⟦X⟧) (hf : constantCoeff f = 1) :
    (exp K).subst (logOf f) = f := by
  have h : HasSubst (f - 1) := HasSubst.of_constantCoeff_zero' (by simp [hf])
  rw [logOf_eq, ← subst_comp_subst_apply (HasSubst.log (A := K)) h, subst_exp_log,
    ← coe_substAlgHom h, map_add, map_one, coe_substAlgHom h, subst_X h, add_sub_cancel]

variable [CharZero K] in
private theorem coeff_one_logOf (f : K⟦X⟧) (hf : constantCoeff f = 1) :
    coeff 1 (logOf f) = coeff 1 f := by
  have h : constantCoeff (f - 1) = 0 := by simp [hf]
  rw [logOf_eq]
  have h' := congrArg (constantCoeff (R := K)) (derivative_subst
    (f := log K) (g := f - 1) (HasSubst.of_constantCoeff_zero' h))
  rw [map_mul] at h'
  have hder (p : K⟦X⟧) : constantCoeff (PowerSeries.derivative p) = coeff 1 p := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_derivative]
    simp
  change constantCoeff (PowerSeries.derivative _) =
    constantCoeff ((PowerSeries.derivative (log K)).subst (f - 1)) *
      constantCoeff (PowerSeries.derivative (f - 1)) at h'
  have hs : constantCoeff ((PowerSeries.derivative (log K)).subst (f - 1)) = 1 := by
    rw [constantCoeff_eq, constantCoeff_subst_of_constantCoeff_zero h, hder, coeff_one_log, map_one]
  rw [hs, one_mul, hder, hder, map_sub] at h'
  simpa using h'

variable [CharZero K] in
theorem dayLog_spec (B : RootBranches k x q y) (hq : ∀ i, q i ≠ 0)
    (S T : Finset (Fin r)) :
    constantCoeff (B.dayLog S T) = 0 ∧
      (exp K).subst (B.dayLog S T) = B.normalizedBase S T ∧
      coeff 1 (B.dayLog S T) = B.drift S + ∑ i ∈ T, y i := by
  have h := B.constantCoeff_normalizedBase hq S T
  exact ⟨constantCoeff_logOf h, subst_logOf _ h,
    (coeff_one_logOf _ h).trans (B.coeff_one_normalizedBase hq S T)⟩

theorem limitingBase_mul_normalizedBase (B : RootBranches k x q y) (hq : ∀ i, q i ≠ 0)
    (S T : Finset (Fin r)) :
    C (limitingBase x q S) * B.normalizedBase S T =
      C x * (1 - X)^r * (∏ i ∈ S, B.far i) * ∏ i ∈ T, B.near i := by
  simp only [limitingBase, normalizedBase, map_mul, map_prod]
  have h : (∏ i ∈ S, C (q i)) * ∏ i ∈ S, (B.far i * C (q i)⁻¹) = ∏ i ∈ S, B.far i := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    rw [mul_left_comm, ← map_mul, mul_inv_cancel₀ (hq i), map_one, mul_one]
  rw [show ∀ a b c d e : K⟦X⟧, (a * b) * (c * d * e) = a * c * (b * d) * e
    from fun a b c d e => by ac_rfl, h]

end EulerianToeplitz.RootBranches

end

section

open Finset
open scoped BigOperators PowerSeries LaurentSeries Polynomial

namespace EulerianToeplitz.RootBranches

variable {K : Type*} [Field K] [CharZero K]
variable {k : ℕ} {x : K} {q y : Fin (k+2) → K}

local notation "r" => k + 2
local notation "ι" => HahnSeries.ofPowerSeries ℤ K
local notation "aη" => (1 - ι PowerSeries.X)
local notation "bη" => ι (outerPole K)

omit [CharZero K] in
private theorem damping_ne_zero : (aη : LaurentSeries K) ≠ 0 := by
  have h : (1 - PowerSeries.X : K⟦X⟧) ≠ 0 := by
    intro he
    have h₀ := congrArg (PowerSeries.constantCoeff (R := K)) he
    simp at h₀
  simpa only [map_zero, map_sub, map_one] using
    (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)).ne h

private theorem damping_square_ne_one : 1 - (aη : LaurentSeries K) * aη ≠ 0 := by
  have h : (1 - (1 - PowerSeries.X) * (1 - PowerSeries.X) : K⟦X⟧) ≠ 0 := by
    intro he
    have h₁ := congrArg (PowerSeries.coeff (R := K) 1) he
    have h₂ : (2 : K) ≠ 0 := two_ne_zero
    apply h₂
    simp [PowerSeries.coeff_one_mul, ← two_mul] at h₁
  simpa only [map_sub, map_mul, map_one, map_zero] using
    (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)).ne h

omit [CharZero K] in
/-- The entire Laurent-side determinant is regular, and its constant term is the
literal undamped Toeplitz determinant. -/
theorem coeff_zero_dampedDet (k n : ℕ) (x : K) :
    ((dampedMatrix k n aη (ι (PowerSeries.C x))).det).coeff 0 =
      originalDet (k+1) n x := by
  let M := dampedMatrix k n (1 - PowerSeries.X : K⟦X⟧) (PowerSeries.C x)
  have hM : M.map ι = dampedMatrix k n aη (ι (PowerSeries.C x)) := by
    ext i j
    by_cases hij : i = j <;> simp [M, dampedMatrix, hij]
  rw [← hM]
  change ((RingHom.mapMatrix ι M).det).coeff (0 : ℤ) = _
  rw [← RingHom.map_det]
  change (ι M.det).coeff (↑(0 : ℕ) : ℤ) = _
  rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    RingHom.map_det, originalDet]
  congr 1
  ext i j
  by_cases hij : i = j <;> simp [M, dampedMatrix, hij]

private theorem map_complement {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (S : Finset α) :
    Sᶜ.map e.toEmbedding = (S.map e.toEmbedding)ᶜ := by
  ext j
  obtain ⟨i, rfl⟩ := e.surjective j
  simp

private theorem map_univ_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) : (univ : Finset α).map e.toEmbedding = univ := by
  ext j
  obtain ⟨i, rfl⟩ := e.surjective j
  simp

noncomputable def unsplitWeight (B : RootBranches k x q y)
    (U : Finset (Fin r ⊕ Fin r)) : LaurentSeries K :=
  ((∏ i ∈ U, (ι (B.branch i) - aη)^r) * ∏ j ∈ Uᶜ, (bη - ι (B.branch j))^r) /
    ((bη-aη)^(r*r) * ∏ i ∈ U, ∏ j ∈ Uᶜ, (ι (B.branch i) - ι (B.branch j)))

set_option maxHeartbeats 800000 in
/-- The checked balanced-pole formula at the actual formal Eulerian numerator. -/
theorem dampedDet_day_sum (B : RootBranches k x q y) (hk : Even r) (hx : x ≠ 0)
    (hq : Function.Injective q) (hq₁ : ∀ i, q i ≠ 1) (hy : Function.Injective y) (n : ℕ) :
    (dampedMatrix k n aη (ι (PowerSeries.C x))).det =
      ∑ U ∈ (univ : Finset (Fin r ⊕ Fin r)).powersetCard r,
        (ι (PowerSeries.C x) * aη^r * ∏ i ∈ U, ι (B.branch i))^n * B.unsplitWeight U := by
  classical
  let e : (Fin r ⊕ Fin r) ≃ Fin (r+r) := finSumFinEquiv
  let z := fun i => ι (B.branch (e.symm i))
  let p : Polynomial (LaurentSeries K) := ∏ i, (Polynomial.X - Polynomial.C (z i))
  have hm : p.Monic := Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)
  have hd : p.natDegree = r+r := by
    simp [p, Polynomial.natDegree_prod' _ _ (by simp :
      ∏ i : Fin (r+r), (Polynomial.X - Polynomial.C (z i)).leadingCoeff ≠ 0)]
  have hr i : p.eval (z i) = 0 := by
    rw [Polynomial.eval_prod]
    exact prod_eq_zero (mem_univ i) (by simp)
  have hz : Function.Injective z := (B.laurent_branch_injective hq hy hq₁).comp e.symm.injective
  let c := ι (PowerSeries.C x) * aη ^ r
  have hp : symbolNumerator k aη (ι (PowerSeries.C x)) = Polynomial.C c * p := by
    rw [B.laurent_factorization hx hk (B.branch_injective hq hy hq₁)]
    congr 1
    exact Fintype.prod_equiv e _ _ (fun i => by simp [z])
  obtain ⟨b, hb⟩ := exists_inverse_mod_inner (damping_square_ne_one (K := K)) k
  have hday := RationalToeplitz.det_balanced_split_poles (n := n)
    (fun _ : Fin r => aη) (fun _ => (aη : LaurentSeries K)⁻¹)
    (fun _ => inv_ne_zero (damping_ne_zero (K := K))) hm hd c z hr hz
    (by simpa [innerDen, outerDen] using hb)
  simp only [prod_const, card_univ, Fintype.card_fin, inv_inv] at hday
  rw [← hp, ← innerDen, ← outerDen, rationalToeplitz_eq_dampedMatrix k n _ _ hb,
    hk.neg_one_pow, one_mul, ← outerPole_laurent] at hday
  rw [hday, ← map_univ_equiv e, powersetCard_map, sum_map]
  apply sum_congr rfl
  intro U _
  have hmap : (mapEmbedding e.toEmbedding).toEmbedding U = U.map e.toEmbedding := rfl
  simp only [hmap, ← map_complement, prod_map, Equiv.coe_toEmbedding, z,
    Equiv.symm_apply_apply, ← pow_mul, unsplitWeight, c, mul_div_assoc]

end EulerianToeplitz.RootBranches

end

section

open Finset
open scoped BigOperators PowerSeries LaurentSeries

namespace EulerianToeplitz

variable {K : Type*} [Field K] [CharZero K]

private theorem nearInitial_power_relation {k : ℕ} {y : K}
    (hy : (nearInitial k).IsRoot y) : (1 + y)^(k+2) = -(1-y)^(k+2) := by
  have h := hy.eq_zero
  simp only [nearInitial, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
    Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_sub] at h
  exact eq_neg_of_add_eq_zero_left
    ((mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))

set_option maxHeartbeats 800000 in
private theorem nearInitial_eval_one_prod {k : ℕ} (hk : Even (k+2)) {y : Fin (k+2) → K}
    (hy : Function.Injective y) (hyroot : ∀ i, (nearInitial k).IsRoot (y i)) :
    (∏ i, (1-y i)) = (2 : K)^(k+1) := by
  let p : Polynomial K := nearInitial k
  have hdeg : p.natDegree = k+2 := natDegree_nearInitial k hk
  have hp : p ≠ 0 := by
    intro hz
    rw [hz, Polynomial.natDegree_zero] at hdeg
    omega
  let u := (univ : Finset (Fin (k+2))).val.map y
  have hle : u ≤ p.roots := by
    apply (Multiset.le_iff_subset (univ.nodup.map hy)).mpr
    intro z hz
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hz
    exact (Polynomial.mem_roots hp).mpr (hyroot i)
  have hroots : p.roots = u :=
    (Multiset.eq_of_le_of_card_le hle (by simpa [hdeg, u] using Polynomial.card_roots' p)).symm
  have hsplit : p.Splits := Polynomial.splits_iff_card_roots.mpr (by simp [hroots, hdeg, u])
  have hf : p = Polynomial.C p.leadingCoeff * ∏ i, (Polynomial.X - Polynomial.C (y i)) := by
    conv_lhs => rw [hsplit.eq_prod_roots, hroots, Multiset.map_map]
    rfl
  have hlead : p.leadingCoeff = 2 * ((k+1).factorial : K) := by
    let plus : Polynomial K := 1 + Polynomial.X
    let minus : Polynomial K := 1 - Polynomial.X
    have hp₁ : plus = Polynomial.X - Polynomial.C (-1) := by simp [plus, add_comm]
    have hm₁ : minus = -(Polynomial.X - Polynomial.C 1) := by simp [minus, neg_sub]
    have hp₂ : (plus ^ (k+2)).coeff (k+2) = 1 := by
      have h := ((Polynomial.monic_X_sub_C (-1 : K)).pow (k+2)).coeff_natDegree
      simpa [hp₁, Polynomial.natDegree_pow] using h
    have hm₂ : (minus ^ (k+2)).coeff (k+2) = 1 := by
      have h := ((Polynomial.monic_X_sub_C (1 : K)).pow (k+2)).coeff_natDegree
      rw [hm₁, hk.neg_pow]
      rwa [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] at h
    rw [← Polynomial.coeff_natDegree, hdeg]
    change (Polynomial.C ((k+1).factorial : K) * (plus^(k+2) + minus^(k+2))).coeff (k+2) = _
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_add, hp₂, hm₂]
    ring
  have h := congrArg (Polynomial.eval (1 : K)) hf
  change p.eval (1 : K) = (Polynomial.C p.leadingCoeff * _).eval 1 at h
  rw [hlead, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod] at h
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h
  change (nearInitial k).eval (1 : K) = _ at h
  simp only [nearInitial, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
    Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_sub,
    sub_self, zero_pow (show k+2 ≠ 0 by omega), add_zero, one_add_one_eq_two] at h
  have hn : ((k+1).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero : (2 : K) ≠ 0) hn)
  rw [← h, show k+2 = (k+1)+1 by omega, pow_succ]
  ring

namespace RootBranches

variable {k : ℕ} {x : K} {q y : Fin (k + 2) → K}

local notation "r" => k + 2
local notation "ι" => HahnSeries.ofPowerSeries ℤ K
local notation "a" => (1 - PowerSeries.X : K⟦X⟧)
local notation "b" => outerPole K

noncomputable def dayWeight (B : RootBranches k x q y) (S T : Finset (Fin r)) :
    LaurentSeries K :=
  ((∏ i ∈ S, (ι (B.far i) - ι a)^r) *
    (∏ i ∈ T, (ι (B.near i) - ι a)^r) *
    (∏ j ∈ Sᶜ, (ι b - ι (B.far j))^r) *
    (∏ j ∈ Tᶜ, (ι b - ι (B.near j))^r)) /
  ((ι b - ι a)^(r*r) *
    (∏ i ∈ S, ∏ j ∈ Sᶜ, (ι (B.far i) - ι (B.far j))) *
    (∏ i ∈ S, ∏ j ∈ Tᶜ, (ι (B.far i) - ι (B.near j))) *
    (∏ i ∈ T, ∏ j ∈ Sᶜ, (ι (B.near i) - ι (B.far j))) *
    (∏ i ∈ T, ∏ j ∈ Tᶜ, (ι (B.near i) - ι (B.near j))))

noncomputable def farConstantWeight (q : Fin r → K) (S : Finset (Fin r)) : K :=
  (2 : K)⁻¹ ^ r * (∏ i ∈ S, (1-q i)^(r-S.card)) *
    (∏ j ∈ Sᶜ, (1-q j)^S.card) / (∏ i ∈ S, ∏ j ∈ Sᶜ, (q i-q j))

omit [CharZero K] in
theorem map_farConstantWeight {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (f : F →+* K) (q : Fin r → F) (S : Finset (Fin r)) :
    f (ReciprocalSelection.farWeight q S) = farConstantWeight (f ∘ q) S := by
  simp [ReciprocalSelection.farWeight, ReciprocalSelection.crossProduct, farConstantWeight, map_prod, map_ofNat]

private theorem normalize_near_pole_products (hk : Even r) (hy : Function.Injective y)
    (hyroot : ∀ i, (nearInitial k).IsRoot (y i)) (T : Finset (Fin r)) :
    (∏ i ∈ T, (1+y i)^r) * (∏ j ∈ Tᶜ, (1-y j)^r) =
      (-1 : K)^T.card * ((2 : K)^(k+1))^r := by
  have heq i : (1+y i)^r = (-1 : K) * (1-y i)^r := by
    rw [nearInitial_power_relation (hyroot i), neg_one_mul]
  simp_rw [heq]
  rw [prod_mul_distrib, prod_const, mul_assoc, ← prod_union disjoint_compl_right,
    union_compl, prod_pow, nearInitial_eval_one_prod hk hy hyroot]

omit [CharZero K] in
private theorem mixed_sign {s h : ℕ} (hsh : Even (s+h)) :
    (-1 : K)^(s*h) = (-1 : K)^h := by
  have hm : Even (s*h+h) := by
    rw [show s*h+h = (s+1)*h by ring]
    rcases Nat.even_or_odd h with hh | hh
    · exact hh.mul_left _
    · apply Even.mul_right
      rw [Nat.even_iff] at hsh ⊢
      rw [Nat.odd_iff] at hh
      omega
  have hu : (-1 : K)^(s*h) * (-1 : K)^h = 1 := by rw [← pow_add, hm.neg_one_pow]
  have hv : (-1 : K)^h * (-1 : K)^h = 1 := by rw [← mul_pow]; simp
  calc
    (-1 : K)^(s*h) = (-1 : K)^(s*h) * ((-1 : K)^h * (-1 : K)^h) := by simp [hv]
    _ = (-1 : K)^h := by rw [← mul_assoc, hu, one_mul]

private theorem weight_constant_arithmetic {s h : ℕ} (hsh : s+h = r) (hk : Even r)
    {p u v e n : K} (hp : p ≠ 0) (hu : u ≠ 0) (he : e ≠ 0) (hn : n ≠ 0)
    (hsign : p = (-1 : K)^s * v) :
    (p^r * u^r * ((-1 : K)^h * ((2 : K)^(k+1))^r)) /
        ((2 : K)^(r*r) * e * p^s * u^h * n) =
      (2 : K)⁻¹ ^ r * v^h * u^s / e / n := by
  have htwo : (2 : K)^r * ((2 : K)^(k+1))^r = (2 : K)^(r*r) := by
    rw [← mul_pow, mul_comm (2 : K), ← pow_succ, pow_mul]
  have hph : p^h = (-1 : K)^h * v^h := by
    rw [hsign, mul_pow, ← pow_mul, mixed_sign (hsh ▸ hk)]
  have hv : (-1 : K)^h * (-1 : K)^h = 1 := by rw [← mul_pow]; simp
  let c : K := ((2 : K)^(k+1))^r
  have hp' : p^r = p^s*p^h := by rw [← pow_add, hsh]
  have hu' : u^r = u^h*u^s := by rw [← pow_add, add_comm h s, hsh]
  have hnum : p^r * u^r * ((-1 : K)^h * c) = (p^s * u^h * c) * (v^h * u^s) := by
    rw [hp', hu', hph]
    calc
      _ = (p^s * u^h * c) * (v^h * u^s) * ((-1 : K)^h * (-1 : K)^h) := by ac_rfl
      _ = _ := by rw [hv, mul_one]
  change p^r * u^r * ((-1 : K)^h * c) / _ = _
  rw [hnum, ← htwo, inv_pow]
  change (p^s * u^h * c) * (v^h * u^s) / ((2^r * c) * e * p^s * u^h * n) = _
  have hc : c ≠ 0 := pow_ne_zero _ (pow_ne_zero _ two_ne_zero)
  field_simp [pow_ne_zero _ hp, pow_ne_zero _ hu, pow_ne_zero _ (two_ne_zero : (2 : K) ≠ 0),
    hc, he, hn]

omit [CharZero K] in
private theorem coeff_dayShift (d : ℕ) (U : K⟦X⟧) (j : ℤ) :
    (HahnSeries.single (-(d : ℤ)) 1 * ι U).coeff j =
      if j + d < 0 then 0 else PowerSeries.coeff (j + d).natAbs U := by
  rw [HahnSeries.coeff_single_mul, one_mul]
  simpa [sub_neg_eq_add] using PowerSeries.coeff_coe (f := U) (j + d)

set_option maxHeartbeats 1200000 in
private theorem dayWeight_normalized (B : RootBranches k x q y) (hk : Even r)
    (hq : Function.Injective q) (hq₁ : ∀ i, q i ≠ 1)
    (hy : Function.Injective y) (hyroot : ∀ i, (nearInitial k).IsRoot (y i))
    (S T : Finset (Fin r)) (hST : S.card + T.card = r) :
    ∃ U : K⟦X⟧,
      B.dayWeight S T = HahnSeries.single (-((S.card*T.card : ℕ) : ℤ)) 1 * ι U ∧
      PowerSeries.constantCoeff U =
        farConstantWeight q S / (∏ i ∈ T, ∏ j ∈ Tᶜ, (y i-y j)) := by
  classical
  let d := S.card * T.card
  have ht : Tᶜ.card = S.card := by rw [card_compl]; simp; omega
  obtain ⟨V, hVu, hVfac, hV₀⟩ := B.near_cross_product hy T Tᶜ disjoint_compl_right
  rw [ht, Nat.mul_comm T.card S.card] at hVfac
  have ha i := (B.near_pole_factors i).1
  have hb i := (B.near_pole_factors i).2.1
  have hab := (B.near_pole_factors (0 : Fin r)).2.2.1
  let N : K⟦X⟧ :=
    (∏ i ∈ S, (B.far i - a)^r) *
    (∏ j ∈ Sᶜ, (b - B.far j)^r) *
    ((∏ i ∈ T, (1 + B.nearCoordinate i)^r) *
      ∏ j ∈ Tᶜ, (b - B.nearCoordinate j)^r)
  let D : K⟦X⟧ :=
    (b+1)^(r*r) *
    (∏ i ∈ S, ∏ j ∈ Sᶜ, (B.far i-B.far j)) *
    (∏ i ∈ S, ∏ j ∈ Tᶜ, (B.far i-B.near j)) *
    (∏ i ∈ T, ∏ j ∈ Sᶜ, (B.near i-B.far j)) * V
  let p := ∏ i ∈ S, (q i-1)
  let u := ∏ j ∈ Sᶜ, (1-q j)
  let v := ∏ i ∈ S, (1-q i)
  let e := ∏ i ∈ S, ∏ j ∈ Sᶜ, (q i-q j)
  let w := ∏ i ∈ T, ∏ j ∈ Tᶜ, (y i-y j)
  have hp : p ≠ 0 := prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (hq₁ i)
  have hu : u ≠ 0 := prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (hq₁ i).symm
  have he : e ≠ 0 := prod_ne_zero_iff.mpr fun i hi => prod_ne_zero_iff.mpr fun j hj =>
    sub_ne_zero.mpr fun h => (mem_compl.mp hj) (hq h ▸ hi)
  have hw : w ≠ 0 := by
    change (∏ i ∈ T, ∏ j ∈ Tᶜ, (y i-y j)) ≠ 0
    rw [← hV₀]
    exact (PowerSeries.isUnit_iff_constantCoeff.mp hVu).ne_zero
  have hn : PowerSeries.constantCoeff N =
      p^r * u^r * ((-1 : K)^T.card * ((2 : K)^(k+1))^r) := by
    have hb₀ : PowerSeries.constantCoeff b = 1 := by
      simp [outerPole, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    have hna i := (B.near_pole_factors i).2.2.2.1
    have hnb i := (B.near_pole_factors i).2.2.2.2.1
    simp only [N, map_mul, map_prod, map_pow, hna, hnb, map_sub, B.far_constant,
      map_one, PowerSeries.constantCoeff_X, sub_zero, hb₀]
    rw [normalize_near_pole_products hk hy hyroot, prod_pow, prod_pow]
  have hd : PowerSeries.constantCoeff D = (2 : K)^(r*r) * e * p^S.card * u^T.card * w := by
    simp only [D, map_mul, map_pow,
      (B.near_pole_factors (0 : Fin r)).2.2.2.2.2, map_prod, hV₀]
    simp only [fun i j => (B.cross_constant i j).1, fun i j => (B.cross_constant i j).2.1,
      fun i j => (B.cross_constant i j).2.2, prod_const, ht, prod_pow]
    rfl
  have hD : PowerSeries.constantCoeff D ≠ 0 := by
    rw [hd]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (pow_ne_zero _ two_ne_zero) he) (pow_ne_zero _ hp)) (pow_ne_zero _ hu)) hw
  have hDinv : ι D⁻¹ = (ι D)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul, mul_comm, PowerSeries.mul_inv_cancel _ hD, map_one]
  let Xη : LaurentSeries K := ι PowerSeries.X
  have hXη : Xη ≠ 0 := by
    simpa only [Xη, map_zero] using
      (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)).ne PowerSeries.X_ne_zero
  have hfacN :
      (∏ i ∈ S, (ι (B.far i) - ι a)^r) *
      (∏ i ∈ T, (ι (B.near i) - ι a)^r) *
      (∏ j ∈ Sᶜ, (ι b - ι (B.far j))^r) *
      (∏ j ∈ Tᶜ, (ι b - ι (B.near j))^r) = Xη^(r*r) * ι N := by
    simp only [← map_sub, ← map_pow, ← map_prod, ← map_mul, Xη]
    congr 1
    simp_rw [ha, hb, mul_pow, prod_mul_distrib, prod_const, ← pow_mul]
    rw [ht, show r*r = r*T.card + r*S.card by rw [← Nat.mul_add, add_comm T.card S.card, hST], pow_add]
    dsimp only [N]
    ac_rfl
  have hfacD :
      (ι b - ι a)^(r*r) *
      (∏ i ∈ S, ∏ j ∈ Sᶜ, (ι (B.far i) - ι (B.far j))) *
      (∏ i ∈ S, ∏ j ∈ Tᶜ, (ι (B.far i) - ι (B.near j))) *
      (∏ i ∈ T, ∏ j ∈ Sᶜ, (ι (B.near i) - ι (B.far j))) *
      (∏ i ∈ T, ∏ j ∈ Tᶜ, (ι (B.near i) - ι (B.near j))) =
        Xη^(r*r) * Xη^d * ι D := by
    simp only [← map_sub, ← map_pow, ← map_prod, ← map_mul, Xη]
    congr 1
    rw [hab, mul_pow, hVfac]
    dsimp only [D, d]
    ring
  have hmon : (Xη^d)⁻¹ = (HahnSeries.single (-(d : ℤ)) 1 : LaurentSeries K) := by
    apply inv_eq_of_mul_eq_one_right
    change ι PowerSeries.X ^ d * _ = _
    rw [← map_pow, HahnSeries.ofPowerSeries_X_pow, HahnSeries.single_mul_single]
    simp
  have hsign : p = (-1 : K)^S.card * v := by
    change (∏ i ∈ S, (q i-1)) = _
    simp_rw [show ∀ i, q i-1 = (-1 : K) * (1-q i) by intro i; ring]
    rw [prod_mul_distrib, prod_const]
  refine ⟨N * D⁻¹, ?_, ?_⟩
  · change _ = HahnSeries.single (-(d : ℤ)) 1 * ι (N * D⁻¹)
    rw [show ι (N * D⁻¹) = ι N * (ι D)⁻¹ by rw [map_mul, hDinv]]
    rw [dayWeight, hfacN, hfacD, div_eq_mul_inv, mul_inv_rev, mul_inv_rev, ← hmon]
    calc
      _ = (Xη^(r*r) * (Xη^(r*r))⁻¹) * ((Xη^d)⁻¹ * (ι N * (ι D)⁻¹)) := by ring
      _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero _ hXη), one_mul]
  · rw [map_mul, PowerSeries.constantCoeff_inv, hn, hd, ← div_eq_mul_inv,
      weight_constant_arithmetic hST hk hp hu he hw hsign, farConstantWeight,
      show r - S.card = T.card by omega, prod_pow, prod_pow]

theorem dayWeight_coefficients (B : RootBranches k x q y) (hk : Even r)
    (hq : Function.Injective q) (hq₁ : ∀ i, q i ≠ 1)
    (hy : Function.Injective y) (hyroot : ∀ i, (nearInitial k).IsRoot (y i))
    (S T : Finset (Fin r)) (hST : S.card + T.card = r) :
    (∀ j : ℤ, j < -((S.card*T.card : ℕ) : ℤ) → (B.dayWeight S T).coeff j = 0) ∧
    (B.dayWeight S T).coeff (-((S.card*T.card : ℕ) : ℤ)) =
      farConstantWeight q S / (∏ i ∈ T, ∏ j ∈ Tᶜ, (y i-y j)) := by
  obtain ⟨U, hU, h₀⟩ := B.dayWeight_normalized hk hq hq₁ hy hyroot S T hST
  rw [hU]
  constructor
  · intro j hj
    rw [coeff_dayShift, ite_eq_left (by omega)]
  · rw [coeff_dayShift, neg_add_cancel]
    simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using h₀

end RootBranches

end EulerianToeplitz

end
