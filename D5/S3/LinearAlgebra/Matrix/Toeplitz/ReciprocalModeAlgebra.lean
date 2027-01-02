/- GID: D5/S3/LinearAlgebra/Matrix/Toeplitz/ReciprocalModeAlgebra
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/Matrix/Toeplitz/ReciprocalModeAlgebra
   mirror-E: none(waiver:registration-pending)
   anchors: []
   utility: none
   digest: Irreducibility, Laurent orders and multiplicative independence of reciprocal roots. -/

import D5.S3.LinearAlgebra.Matrix.Toeplitz.EulerianSymbol
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Analysis.Complex.Basic
import D5.S3.LinearAlgebra.Matrix.Toeplitz.DistantRoots
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.FieldTheory.SplittingField.IsSplittingField
import Mathlib.RingTheory.LaurentSeries
import D5.S3.LinearAlgebra.Matrix.Toeplitz.RootBranches

set_option autoImplicit false
set_option relaxedAutoImplicit false

section

open Polynomial

namespace EulerianToeplitz

variable {K : Type*} [Field K]

theorem distantFactor_map {L : Type*} [Field L] (f : K →+* L) (k : ℕ) (x : K) :
    (distantFactor k x).map f = distantFactor k (f x) := by
  have hm (j : ℕ) : (eulerian (K := K) j).map f = eulerian (K := L) j := by
    induction j with
    | zero => simp [eulerian]
    | succ j ih =>
      simp [eulerian, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub,
        ← derivative_map, ih]
  simp [distantFactor, hm, Polynomial.map_mul, Polynomial.map_add,
    Polynomial.map_pow, Polynomial.map_sub]

/-- The two-variable expression is primitive as a linear polynomial in the parameter
if its parameter coefficient and constant coefficient are coprime. -/
private theorem irreducible_parameter_pencil (A B : K[X]) (hA : A ≠ 0)
    (hc : IsCoprime A B) (hp : 0 < (C (X : K[X]) * A.map C + B.map C).natDegree) :
    Irreducible
      ((C (X : K[X]) * A.map C + B.map C).map (algebraMap K[X] (RatFunc K))) := by
  let p : K[X][X] := C (X : K[X]) * A.map C + B.map C
  have heq : Bivariate.swap (C A * X + C B) = p := by
    rw [map_add, map_mul, Bivariate.swap_C, Bivariate.swap_Y, Bivariate.swap_C, mul_comm]
  have hi : Irreducible p := heq ▸
    (MulEquiv.irreducible_iff Bivariate.swap).2
      (irreducible_C_mul_X_add_C hA hc.isRelPrime)
  exact (hi.isPrimitive (Nat.ne_of_gt hp)).irreducible_iff_irreducible_map_fraction_map.mp hi

theorem irreducible_distantFactor_ratFunc [CharZero K] (k : ℕ) :
    Irreducible (distantFactor k (RatFunc.X : RatFunc K)) := by
  let A : K[X] := (1 - X) ^ (k + 2)
  let B : K[X] := 2 * X * eulerian k
  have hB : B.eval 1 ≠ 0 := by
    simp [B, eval_one_eulerian, Nat.factorial_ne_zero]
  have hc : IsCoprime A B := by
    have hB' : ¬ (X - C (1 : K)) ∣ B := fun h => hB (dvd_iff_isRoot.mp h)
    have hlin : IsCoprime (X - C (1 : K)) B :=
      (irreducible_X_sub_C (1 : K)).coprime_iff_not_dvd.mpr hB'
    have hneg : IsCoprime (1 - X : K[X]) B := by
      rw [show (1 - X : K[X]) = -(X - C 1) by simp]
      exact hlin.neg_left
    exact hneg.pow_left
  let p : K[X][X] := C (X : K[X]) * A.map C + B.map C
  have hp : 0 < p.natDegree := by
    apply Nat.pos_of_ne_zero
    intro hd
    have h := coeff_eq_zero_of_natDegree_lt (p := p) (n := k + 2) (by omega)
    have hBdeg : B.natDegree ≤ k + 1 := by
      calc
        B.natDegree ≤ (2 * X : K[X]).natDegree + (eulerian (K := K) k).natDegree :=
          natDegree_mul_le
        _ ≤ k + 1 := by
          have h2 : (2 * X : K[X]).natDegree ≤ 1 :=
            natDegree_mul_le.trans (by simp)
          have := natDegree_eulerian_le (K := K) k
          omega
    have hAcoeff : A.coeff (k + 2) ≠ 0 := by
      have hdeg : (1 - X : K[X]).natDegree = 1 := by
        rw [show (1 - X : K[X]) = -(X - C 1) by simp, natDegree_neg, natDegree_X_sub_C]
      have he : A.natDegree = k + 2 := by simp [A, natDegree_pow, hdeg]
      rw [← he, coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr (pow_ne_zero _ (by intro h; rw [h] at hdeg; simp at hdeg))
    simp [p, coeff_add, coeff_C_mul, coeff_map, coeff_eq_zero_of_natDegree_lt
      (show B.natDegree < k + 2 by omega), hAcoeff] at h
  have hi := irreducible_parameter_pencil A B
    (pow_ne_zero _ (by intro h; have h' := congrArg (fun q : K[X] => q.eval 0) h; simp at h'))
    hc hp
  have hmap : (algebraMap K[X] (RatFunc K)).comp (C : K →+* K[X]) =
      algebraMap K (RatFunc K) := by
    ext y
    exact (IsScalarTower.algebraMap_apply K K[X] (RatFunc K) y).symm
  have hAmap : (A.map C).map (algebraMap K[X] (RatFunc K)) =
      (1 - X) ^ (k + 2) := by simp [A]
  have hBmap : (B.map C).map (algebraMap K[X] (RatFunc K)) =
      2 * X * eulerian k := by
    simp only [B, Polynomial.map_map, hmap, Polynomial.map_mul, Polynomial.map_ofNat, map_X]
    congr 1
    simpa [distantFactor, Polynomial.map_mul, Polynomial.map_add] using
      distantFactor_map (algebraMap K (RatFunc K)) k 0
  simpa only [distantFactor, Polynomial.map_mul, Polynomial.map_add, map_C,
      RatFunc.algebraMap_X, hAmap, hBmap] using hi

example (k : ℕ) : Irreducible (distantFactor k (RatFunc.X : RatFunc ℂ)) :=
  irreducible_distantFactor_ratFunc k

end EulerianToeplitz

end

section

open Polynomial
open scoped LaurentSeries BigOperators

namespace EulerianToeplitz

variable {K : Type*} [Field K]

theorem distantFactor_natDegree_le (k : ℕ) (x : K) :
    (distantFactor k x).natDegree ≤ k + 2 := by
  have hv : (1 - X : K[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
  have hv' : ((1 - X : K[X]) ^ (k + 2)).natDegree ≤ k + 2 :=
    natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (k + 2) hv)
  have hu : (2 * X : K[X]).natDegree ≤ 1 := natDegree_mul_le.trans (by simp)
  have ht := natDegree_eulerian_le (K := K) k
  exact (natDegree_add_le _ _).trans (max_le
    (natDegree_mul_le.trans (by simpa using hv'))
    (natDegree_mul_le.trans (by omega)))

@[simp] theorem distantFactor_eval_zero (k : ℕ) (x : K) :
    (distantFactor k x).eval 0 = x := by
  simp [distantFactor]

private theorem distantFactor_reciprocal (k : ℕ) (hk : Even (k + 2)) (x : K)
    {z : K} (hz : z ≠ 0) :
    (distantFactor k x).eval z⁻¹ * z ^ (k + 2) = (distantFactor k x).eval z := by
  have hb : (1 - z⁻¹) * z = -(1 - z) := by
    rw [sub_mul, inv_mul_cancel₀ hz, one_mul, neg_sub]
  have hb' : (1 - z⁻¹) ^ (k + 2) * z ^ (k + 2) = (1 - z) ^ (k + 2) := by
    rw [← mul_pow, hb, hk.neg_pow]
  let : Invertible z := invertibleOfNonzero hz
  have ha := eval₂_reflect_mul_pow (RingHom.id K) z k (eulerian (K := K) k)
      (natDegree_eulerian_le k)
  rw [reflect_eulerian, eval₂_id, eval₂_id, invOf_eq_inv] at ha
  simp only [distantFactor, eval_add, eval_mul, eval_C, eval_pow, eval_sub, eval_one,
    eval_X, eval_ofNat, add_mul]
  calc
    x * (1 - z⁻¹) ^ (k + 2) * z ^ (k + 2) +
        2 * z⁻¹ * (eulerian k).eval z⁻¹ * z ^ (k + 2) =
      x * ((1 - z⁻¹) ^ (k + 2) * z ^ (k + 2)) +
        2 * (z⁻¹ * z) * z * ((eulerian k).eval z⁻¹ * z ^ k) := by
          rw [pow_add z k 2, pow_two z]
          ring
    _ = _ := by rw [hb', ha, inv_mul_cancel₀ hz, mul_one]

theorem distantFactor_isRoot_inv (k : ℕ) (hk : Even (k + 2)) {x z : K} (hz : z ≠ 0)
    (hr : (distantFactor k x).IsRoot z) : (distantFactor k x).IsRoot z⁻¹ :=
  (mul_eq_zero.mp ((distantFactor_reciprocal k hk x hz).trans hr)).resolve_right
    (pow_ne_zero _ hz)

private theorem exists_algEquiv_of_irreducible_roots {L : Type*} [Field L] [Algebra K L]
    [Normal K L] {p : K[X]} (hp : Irreducible p) {a b : L}
    (ha : aeval a p = 0) (hb : aeval b p = 0) :
    ∃ σ : L ≃ₐ[K] L, σ a = b := by
  have he : minpoly K a = minpoly K b :=
    (minpoly.eq_of_irreducible hp ha).symm.trans (minpoly.eq_of_irreducible hp hb)
  exact IsConjRoot.exists_algEquiv (show IsConjRoot K b a from he.symm)

private theorem order_prod {L : Type*} [Field L] {ι : Type*} (s : Finset ι)
    (f : ι → L⸨X⸩) (hf : ∀ i ∈ s, f i ≠ 0) :
    (∏ i ∈ s, f i).order = ∑ i ∈ s, (f i).order := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hs j (hj : j ∈ s) := hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, Finset.sum_insert hi, HahnSeries.order_mul
      (hf i (Finset.mem_insert_self i s)) (Finset.prod_ne_zero_iff.mpr hs), ih hs]

private theorem order_inv {L : Type*} [Field L] {a : L⸨X⸩} (ha : a ≠ 0) :
    a⁻¹.order = -a.order := by
  have h := HahnSeries.order_mul ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, HahnSeries.order_one] at h
  omega

private theorem order_zpow {L : Type*} [Field L] {a : L⸨X⸩} (ha : a ≠ 0) (n : ℤ) :
    (a ^ n).order = n * a.order := by
  have h (k : ℕ) : (a ^ k).order = (k : ℤ) * a.order := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, HahnSeries.order_mul (pow_ne_zero _ ha) ha, ih, Nat.cast_succ,
        add_mul, one_mul]
  cases n with
  | ofNat k => exact h k
  | negSucc k =>
    change (a ^ (-((k + 1 : ℕ) : ℤ))).order = -((k + 1 : ℕ) : ℤ) * a.order
    rw [zpow_neg, zpow_natCast, order_inv (pow_ne_zero _ ha), h, neg_mul]

/-- A Laurent embedding with order supported on one pair separates all integer products
of any system of distinct reciprocal-pair representatives. -/
private theorem reciprocal_products_injective {L E : Type*} [Field L] [Field E]
    [Algebra K L] [Normal K L] {p : K[X]} (hp : Irreducible p)
    (j : L →+* E⸨X⸩) (a : L) (ha : aeval a p = 0)
    (hord : (j a).order = 1)
    (hsupp : ∀ b : L, aeval b p = 0 → b ≠ a → b ≠ a⁻¹ → (j b).order = 0)
    {ι : Type*} [Fintype ι] (q : ι → L) (hq : Function.Injective q)
    (hroot : ∀ i, aeval (q i) p = 0) (hnz : ∀ i, q i ≠ 0)
    (hpair : ∀ i l, q i ≠ (q l)⁻¹) :
    Function.Injective (fun b : ι → ℤ => ∏ i, q i ^ b i) := by
  classical
  intro s t hst
  funext i
  obtain ⟨σ, hσ⟩ := exists_algEquiv_of_irreducible_roots hp (hroot i) ha
  let f : L →+* E⸨X⸩ := j.comp σ.toRingHom
  have hf (l : ι) : f (q l) ≠ 0 := (_root_.map_ne_zero f).mpr (hnz l)
  have hfi : (f (q i)).order = 1 := by
    change (j (σ (q i))).order = 1
    rwa [hσ]
  have hzero (l : ι) (hli : l ≠ i) : (f (q l)).order = 0 := by
    apply hsupp (σ (q l))
    · rw [Polynomial.aeval_algHom_apply σ, hroot, map_zero]
    · rw [← hσ]
      exact fun h => hli (hq (σ.injective h))
    · rw [← hσ, ← map_inv₀]
      exact fun h => hpair l i (σ.injective h)
  have horder (b : ι → ℤ) : (f (∏ l, q l ^ b l)).order = b i := by
    rw [map_prod, order_prod _ _ (fun l _ => (_root_.map_ne_zero f).mpr (zpow_ne_zero _ (hnz l)))]
    simp_rw [map_zpow₀, order_zpow (hf _)]
    rw [Finset.sum_eq_single i (fun l _ hli => by simp [hzero l hli])
      (fun hi => (hi (Finset.mem_univ _)).elim), hfi, mul_one]
  exact (horder s).symm.trans ((congrArg (fun z => (f z).order) hst).trans (horder t))

end EulerianToeplitz

end

section

open Polynomial
open scoped Polynomial PowerSeries LaurentSeries

namespace EulerianToeplitz

variable {F : Type*} [Field F]

private theorem order_of_unit_constant {a : F⟦X⟧}
    (ha : PowerSeries.constantCoeff a ≠ 0) : (a : F⸨X⸩).order = 0 := by
  have hc : (a : F⸨X⸩).coeff 0 ≠ 0 := by
    simpa [PowerSeries.coeff_coe, PowerSeries.coeff_zero_eq_constantCoeff] using ha
  apply le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hc)
  by_contra! h
  have hz : (a : F⸨X⸩).coeff (a : F⸨X⸩).order = 0 := by
    rw [PowerSeries.coeff_coe, ite_eq_left h]
  exact (HahnSeries.ne_zero_of_coeff_ne_zero hc) (HahnSeries.coeff_order_eq_zero.mp hz)

private noncomputable def powerSeriesPencil (k : ℕ) : F⟦X⟧[X] :=
  C PowerSeries.X * (1 - X) ^ (k + 2) +
    2 * X * (eulerian (K := F) k).map PowerSeries.C

private theorem order_of_zero_branch [CharZero F] (k : ℕ) {a : F⟦X⟧}
    (ha : PowerSeries.constantCoeff a = 0)
    (hr : (powerSeriesPencil k).IsRoot a) :
    (a : F⸨X⸩).order = 1 := by
  let x : F⸨X⸩ := (PowerSeries.X : F⟦X⟧)
  let b : F⸨X⸩ := a
  let A : F⟦X⟧ := ((eulerian (K := F) k).map PowerSeries.C).eval a
  have hC : PowerSeries.constantCoeff.comp (PowerSeries.C (R := F)) = RingHom.id F := by
    ext z
    simp
  have hA : PowerSeries.constantCoeff A = 1 := by
    dsimp only [A]
    rw [← eval_map_apply, Polynomial.map_map, hC, Polynomial.map_id, ha,
      ← coeff_zero_eq_eval_zero, coeff_zero_eulerian]
  have h1 : ((1 - a : F⟦X⟧) : F⸨X⸩).order = 0 :=
    order_of_unit_constant (by simp [ha])
  have htwo : PowerSeries.constantCoeff (-(2 : F⟦X⟧)) ≠ 0 := by
    rw [map_neg, map_ofNat]
    exact neg_ne_zero.mpr (by norm_num)
  have h2 := order_of_unit_constant htwo
  have hx : x.order = 1 := by
    change ((PowerSeries.X : F⟦X⟧) : F⸨X⸩).order = 1
    rw [PowerSeries.coe_X, HahnSeries.order_single (one_ne_zero : (1 : F) ≠ 0)]
  have hb : b ≠ 0 := by
    intro hz
    have ht : a = 0 := (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := F))
      (show (a : F⸨X⸩) = ((0 : F⟦X⟧) : F⸨X⸩) by simpa [b] using hz)
    have hh : (powerSeriesPencil k).eval a = 0 := hr
    simp [ht, powerSeriesPencil] at hh
  have e : x * ((1 - a : F⟦X⟧) : F⸨X⸩) ^ (k + 2) =
      ((-(2 : F⟦X⟧)) : F⸨X⸩) * b * (A : F⸨X⸩) := by
    have hh : (PowerSeries.X : F⟦X⟧) * (1 - a) ^ (k + 2) + 2 * a * A = 0 := by
      simpa [powerSeriesPencil, IsRoot, A] using hr
    have hp : (PowerSeries.X : F⟦X⟧) * (1 - a) ^ (k + 2) = -2 * a * A := by
      linear_combination hh
    simpa only [map_mul, map_pow, map_neg, b, x] using
      congrArg (HahnSeries.ofPowerSeries ℤ F) hp
  have hne (c : F⸨X⸩) (h : c.order ≠ 0) : c ≠ 0 := fun hc => h (hc ▸ HahnSeries.order_zero)
  have haA : (A : F⸨X⸩) ≠ 0 := by
    intro h
    have ha' : A = 0 := (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := F))
      (show (A : F⸨X⸩) = ((0 : F⟦X⟧) : F⸨X⸩) by simpa using h)
    simp [ha'] at hA
  have hy : ((1 - a : F⟦X⟧) : F⸨X⸩) ≠ 0 := by
    intro h
    have he := PowerSeries.constantCoeff.congr_arg
      ((HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := F))
        (show ((1 - a : F⟦X⟧) : F⸨X⸩) = ((0 : F⟦X⟧) : F⸨X⸩) by simpa using h))
    simp [ha] at he
  have hz : (HahnSeries.ofPowerSeries ℤ F) (-(2 : F⟦X⟧)) ≠ 0 :=
    fun h => htwo (by rw [(HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := F))
        (h.trans (map_zero (HahnSeries.ofPowerSeries ℤ F)).symm), map_zero])
  have hhA : (A : F⸨X⸩).order = 0 :=
    order_of_unit_constant (a := A) (by rw [hA]; exact one_ne_zero)
  rw [← map_neg] at e
  have he := congrArg HahnSeries.order e
  rw [HahnSeries.order_mul (hne x (by simp [hx])) (pow_ne_zero _ hy),
    HahnSeries.order_pow, hx, h1, nsmul_zero, add_zero,
    HahnSeries.order_mul (mul_ne_zero hz hb) haA, HahnSeries.order_mul hz hb, h2,
    hhA, zero_add, add_zero] at he
  exact he.symm

/-- A simple finite special fiber and the reciprocal identity realize every root in
the Laurent field, with additive order supported on exactly the zero branch and its inverse. -/
theorem distantFactor_laurent_witness [CharZero F] (k : ℕ) (hk : Even (k + 2))
    (s : Finset F) (hs : s.card = k + 1) (h0 : 0 ∈ s)
    (hr : ∀ z ∈ s, (distantFactor k (0 : F)).IsRoot z ∧
      (distantFactor k (0 : F)).derivative.eval z ≠ 0) :
    let x : F⸨X⸩ := (PowerSeries.X : F⟦X⟧)
    let q := distantFactor k x
    q.Splits ∧ ∃ a : F⸨X⸩, q.IsRoot a ∧ q.IsRoot a⁻¹ ∧
      a.order = 1 ∧ a⁻¹.order = -1 ∧
      ∀ b : F⸨X⸩, q.IsRoot b → b ≠ a → b ≠ a⁻¹ → b.order = 0 := by
  classical
  dsimp only
  let x : F⸨X⸩ := (PowerSeries.X : F⟦X⟧)
  let q := distantFactor k x
  let p : F⟦X⟧[X] := powerSeriesPencil k
  let e := HahnSeries.ofPowerSeries ℤ F
  have hC : PowerSeries.constantCoeff.comp (PowerSeries.C (R := F)) = RingHom.id F := by
    ext z
    simp
  have hred : p.map PowerSeries.constantCoeff = distantFactor k (0 : F) := by
    simp [p, powerSeriesPencil, distantFactor, Polynomial.map_mul, Polynomial.map_add,
      Polynomial.map_map, hC]
  have hCe : e.comp PowerSeries.C = algebraMap F F⸨X⸩ := by
    apply RingHom.ext
    intro z
    rw [RingHom.comp_apply, LaurentSeries.algebraMap_apply]
    exact PowerSeries.coe_C z
  have hqmap : p.map e = q := by
    rw [show q = (distantFactor k (0 : F)).map (algebraMap F F⸨X⸩) + C x * (1 - X) ^ (k + 2)
      from by rw [distantFactor_map, map_zero]; simp [q, distantFactor, add_comm]]
    simp [p, powerSeriesPencil, distantFactor, Polynomial.map_mul, Polynomial.map_add,
      Polynomial.map_map, hCe, x, e, add_comm]
  have hex (z : {z // z ∈ s}) : ∃ b : F⟦X⟧, PowerSeries.constantCoeff b = z ∧ p.IsRoot b := by
    apply ExistsUnique.exists
    apply PowerSeries.existsUnique_eval_eq_zero_of_simple_root
    · rw [hred]
      exact (hr z z.property).1
    · rw [hred]
      exact (hr z z.property).2.isUnit
  choose w hw using hex
  let f : {z // z ∈ s} → F⸨X⸩ := fun z => e (w z)
  have hf : Function.Injective f := by
    intro z y he
    have h := (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := F)) he
    apply Subtype.ext
    rw [← (hw z).1, ← (hw y).1, h]
  have hq (z : {z // z ∈ s}) : q.IsRoot (f z) := by
    have h := eval_map_apply (f := e) (p := p) (w z)
    rw [hqmap] at h
    exact h.trans (by rw [show p.eval (w z) = 0 from (hw z).2, map_zero])
  let z0 : {z // z ∈ s} := ⟨0, h0⟩
  let a := f z0
  have ha : a.order = 1 := order_of_zero_branch k (hw z0).1 (hw z0).2
  have hfx (z : {z // z ∈ s}) (hz : z ≠ z0) : (f z).order = 0 :=
    order_of_unit_constant (fun h => hz (Subtype.ext ((hw z).1.symm.trans h)))
  have han : a ≠ 0 := fun h => by rw [h, HahnSeries.order_zero] at ha; omega
  have hi : a⁻¹.order = -1 := by
    have h := HahnSeries.order_mul han (inv_ne_zero han)
    rw [mul_inv_cancel₀ han, HahnSeries.order_one, ha] at h
    omega
  have har : q.IsRoot a⁻¹ := distantFactor_isRoot_inv k hk han (hq z0)
  let u := s.attach.image f
  have hu : u.card = k + 1 := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_attach, hs]
  have huinv : a⁻¹ ∉ u := by
    intro hh
    obtain ⟨z, _, hz⟩ := Finset.mem_image.mp hh
    by_cases hz0 : z = z0
    · rw [hz0, ← show a = f z0 from rfl] at hz
      rw [← hz, ha] at hi
      omega
    · have h := hfx z hz0
      rw [hz, hi] at h
      omega
  let v := insert a⁻¹ u
  have hv : v.card = k + 2 := by rw [Finset.card_insert_of_notMem huinv, hu]
  have hnz : q ≠ 0 := by
    intro h
    have hx : x ≠ 0 := by
      dsimp only [x]
      rw [PowerSeries.coe_X]
      simp
    have h' := distantFactor_eval_zero k x
    rw [show distantFactor k x = 0 from h, eval_zero] at h'
    exact hx h'.symm
  have hvsub : v ⊆ q.roots.toFinset := by
    intro b hb
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots hnz).mpr
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact har
    · obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hb
      exact hq z
  have hl := Finset.card_le_card hvsub
  have hm := Multiset.toFinset_card_le q.roots
  have hh := card_roots' q
  have hd : q.natDegree ≤ k + 2 := distantFactor_natDegree_le k x
  have hsplit : q.Splits := splits_iff_card_roots.mpr (by omega)
  refine ⟨hsplit, a, hq z0, har, ha, hi, ?_⟩
  intro b hb hba hbi
  have hbv : b ∈ v := by
    rw [Finset.eq_of_subset_of_card_le hvsub (by omega)]
    exact Multiset.mem_toFinset.mpr ((mem_roots hnz).mpr hb)
  obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp ((Finset.mem_insert.mp hbv).resolve_left hbi)
  exact hfx z (fun h => hba (congrArg f h))

end EulerianToeplitz

end

section

open Polynomial
open scoped LaurentSeries

namespace EulerianToeplitz

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Embed the canonical splitting field into a splitting ambient field, with every ambient
root in the image. -/
private theorem exists_splittingEmbedding {p : K[X]} (hp : p ≠ 0)
    (hs : (p.map (algebraMap K L)).Splits) :
    ∃ j : p.SplittingField →ₐ[K] L, ∀ a : L, aeval a p = 0 →
      ∃ b : p.SplittingField, aeval b p = 0 ∧ j b = a := by
  let S := IntermediateField.adjoin K (p.rootSet L)
  let _ : p.IsSplittingField K S := IntermediateField.adjoin_rootSet_isSplittingField hs
  let equiv := Polynomial.IsSplittingField.algEquiv S p
  let j := S.val.comp equiv.symm.toAlgHom
  refine ⟨j, fun a ha => ?_⟩
  have ham : a ∈ S := IntermediateField.subset_adjoin K _
    ((Polynomial.mem_rootSet_of_ne hp).mpr ha)
  let u : S := ⟨a, ham⟩
  have hj : j (equiv u) = a := by simp [j, u]
  refine ⟨equiv u, j.injective ?_, hj⟩
  change j (aeval (equiv u) p) = j 0
  rw [← Polynomial.aeval_algHom_apply j, hj, ha, map_zero]

theorem products_injective_of_splitting_transfer {E : Type*} [Field E]
    [Algebra K E⸨X⸩] {p : K[X]} (hp : Irreducible p)
    (hs : (p.map (algebraMap K E⸨X⸩)).Splits)
    (a : E⸨X⸩) (ha : aeval a p = 0) (hord : a.order = 1)
    (hsupp : ∀ b : E⸨X⸩, aeval b p = 0 → b ≠ a → b ≠ a⁻¹ → b.order = 0)
    (ht : (p.map (algebraMap K L)).Splits)
    {ι : Type*} [Fintype ι] (q : ι → L) (hq : Function.Injective q)
    (hroot : ∀ i, aeval (q i) p = 0) (hnz : ∀ i, q i ≠ 0)
    (hpair : ∀ i l, q i ≠ (q l)⁻¹) :
    Function.Injective (fun b : ι → ℤ => ∏ i, q i ^ b i) := by
  obtain ⟨j, hj⟩ := exists_splittingEmbedding hp.ne_zero hs
  obtain ⟨c, hc, hca⟩ := hj a ha
  obtain ⟨l, hl⟩ := exists_splittingEmbedding hp.ne_zero ht
  have hx (i : ι) := hl (q i) (hroot i)
  choose u hu hqu using hx
  have hsupport (b : p.SplittingField) (hb : aeval b p = 0) (h1 : b ≠ c) (h2 : b ≠ c⁻¹) :
      (j b).order = 0 := by
    apply hsupp
    · rw [Polynomial.aeval_algHom_apply j, hb, map_zero]
    · intro he
      exact h1 (j.injective (he.trans hca.symm))
    · intro he
      apply h2
      apply j.injective
      change j b = j c⁻¹
      rw [map_inv₀, hca]
      exact he
  have hinj := reciprocal_products_injective hp j.toRingHom c hc
    (show (j c).order = 1 by rwa [hca]) hsupport u
    (fun i k h => hq (by simpa only [hqu] using congrArg l h)) hu
    (fun i h => hnz i (by simpa only [map_zero, hqu] using congrArg l h))
    (fun i k h => hpair i k (by simpa only [map_inv₀, hqu] using congrArg l h))
  intro b d h
  apply hinj
  apply l.injective
  change l (∏ i, u i ^ b i) = l (∏ i, u i ^ d i)
  rw [map_prod, map_prod]
  simp only [map_zpow₀, hqu]
  exact h

end EulerianToeplitz

end
