/- GID: D5/S3/LinearAlgebra/Matrix/Toeplitz/RecurrenceTheory
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/Matrix/Toeplitz/RecurrenceTheory
   mirror-E: none(waiver:registration-pending)
   anchors: []
   utility: none
   digest: Minimal exponential-polynomial recurrence order and field change for recurrences. -/

import Mathlib.Algebra.LinearRecurrence
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

set_option autoImplicit false
set_option relaxedAutoImplicit false

section

set_option autoImplicit false

noncomputable section

open Polynomial Finset

namespace PolynomialExponentialRecurrence

variable {K : Type*} [Field K]

/-- The forward shift on sequences indexed by the natural numbers. -/
def shift : Module.End K (ℕ → K) := LinearMap.funLeft K K (· + 1)

/-- The mode with polynomial envelope `p` and exponential base `a`. -/
def mode (a : K) : K[X] →ₗ[K] (ℕ → K) where
  toFun p n := p.eval (n : K) * a ^ n
  map_add' p q := by ext n; simp [add_mul]
  map_smul' c p := by ext n; simp [mul_assoc]

@[simp] private theorem mode_apply (a : K) (p : K[X]) (n : ℕ) :
    mode a p n = p.eval (n : K) * a ^ n := rfl

private theorem shift_pow_apply (k : ℕ) (u : ℕ → K) (n : ℕ) :
    (shift ^ k) u n = u (n + k) := by
  induction k generalizing u n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    change (shift ^ k) u (n + 1) = _
    rw [ih]
    congr 1
    omega

/-- A polynomial in the forward shift acts by its coefficients on successive values. -/
private theorem aeval_shift_apply (q : K[X]) (u : ℕ → K) (n : ℕ) :
    aeval shift q u n = ∑ k ∈ range (q.natDegree + 1), q.coeff k * u (n + k) := by
  rw [aeval_eq_sum_range, LinearMap.sum_apply, Finset.sum_apply]
  exact sum_congr rfl fun k _ => by
    rw [LinearMap.smul_apply, Pi.smul_apply, shift_pow_apply, smul_eq_mul]

private def envelopeAction (a : K) : K[X] →ₐ[K] Module.End K K[X] :=
  aeval (a • taylor 1)

private theorem translation_pow_apply (a : K) (k : ℕ) (p : K[X]) :
    ((a • taylor (1 : K)) ^ k : Module.End K K[X]) p = a ^ k • taylor (k : K) p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, LinearMap.smul_apply, map_smul,
      taylor_taylor, smul_smul, ← pow_succ', Nat.cast_succ, add_comm (1 : K)]

private theorem envelopeAction_apply (a : K) (q p : K[X]) :
    envelopeAction a q p =
      ∑ k ∈ range (q.natDegree + 1), (q.coeff k * a ^ k) • taylor (k : K) p := by
  unfold envelopeAction
  rw [aeval_eq_sum_range, LinearMap.sum_apply]
  exact sum_congr rfl fun k _ => by
    rw [LinearMap.smul_apply, translation_pow_apply, smul_smul]

private theorem aeval_mode (a : K) (q p : K[X]) :
    aeval shift q (mode a p) = mode a (envelopeAction a q p) := by
  ext n
  rw [aeval_shift_apply, envelopeAction_apply, map_sum, Finset.sum_apply]
  refine sum_congr rfl fun k _ => ?_
  simp [taylor_eval, Nat.cast_add, pow_add]
  ring

private theorem natDegree_envelopeAction_le (a : K) (q p : K[X]) :
    (envelopeAction a q p).natDegree ≤ p.natDegree := by
  rw [envelopeAction_apply]
  exact natDegree_sum_le_of_forall_le _ _ fun k _ =>
    (natDegree_smul_le _ _).trans_eq (natDegree_taylor _ _)

private theorem coeff_envelopeAction_natDegree (a : K) (q p : K[X]) :
    (envelopeAction a q p).coeff p.natDegree = q.eval a * p.leadingCoeff := by
  rw [envelopeAction_apply, finsetSum_coeff, eval_eq_sum_range, sum_mul]
  exact sum_congr rfl fun k _ => by rw [coeff_smul, coeff_taylor_natDegree, smul_eq_mul]

private theorem envelopeAction_degree (a : K) (q p : K[X]) (hq : q.eval a ≠ 0)
    (hp : p ≠ 0) : envelopeAction a q p ≠ 0 ∧
      (envelopeAction a q p).natDegree = p.natDegree := by
  have hc : (envelopeAction a q p).coeff p.natDegree ≠ 0 := by
    rw [coeff_envelopeAction_natDegree]
    exact mul_ne_zero hq (leadingCoeff_ne_zero.mpr hp)
  exact ⟨by intro h; simp [h] at hc,
    le_antisymm (natDegree_envelopeAction_le a q p) (le_natDegree_of_ne_zero hc)⟩

private theorem envelopeAction_same_base (a : K) (p : K[X]) :
    envelopeAction a (X - C a) p = a • (taylor 1 p - p) := by
  simp [envelopeAction, Module.algebraMap_end_apply, smul_sub]

section CharZero

variable [CharZero K]

private theorem difference_degree (a : K) (ha : a ≠ 0)
    (p : K[X]) (m : ℕ) (hd : p.natDegree = m + 1) :
    envelopeAction a (X - C a) p ≠ 0 ∧
      (envelopeAction a (X - C a) p).natDegree = m := by
  let q := envelopeAction a (X - C a) p
  have hle : q.natDegree ≤ p.natDegree := natDegree_envelopeAction_le a (X - C a) p
  have htop : q.coeff p.natDegree = 0 := by
    rw [coeff_envelopeAction_natDegree]
    simp
  have hcm : q.coeff m ≠ 0 := by
    let H := hasseDeriv m p
    have hH : H.natDegree < 2 := by
      change (hasseDeriv m p).natDegree < 2
      have hb := natDegree_hasseDeriv_le p m
      omega
    have h1 : H.eval 1 = p.coeff m + ((m + 1 : ℕ) : K) * p.leadingCoeff := by
      rw [eval_eq_sum_range' hH, sum_range_succ, sum_range_one]
      simp only [one_pow, mul_one, H, hasseDeriv_coeff, zero_add, Nat.choose_self,
        Nat.cast_one, one_mul, add_comm 1 m]
      rw [Nat.choose_succ_self_right, ← hd, coeff_natDegree]
    dsimp only [q]
    rw [envelopeAction_same_base, coeff_smul, coeff_sub, taylor_coeff]
    change a * (H.eval 1 - p.coeff m) ≠ 0
    rw [h1, add_sub_cancel_left]
    exact mul_ne_zero ha (mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero m)
      (leadingCoeff_ne_zero.mpr (by intro h; simp [h] at hd)))
  change q ≠ 0 ∧ q.natDegree = m
  have hne : q ≠ 0 := by intro h; simp [h] at hcm
  refine ⟨hne, le_antisymm ?_ (le_natDegree_of_ne_zero hcm)⟩
  by_contra! h
  have hq : q.natDegree = p.natDegree := by omega
  exact (leadingCoeff_ne_zero.mpr hne)
    (by rw [← coeff_natDegree, hq, htop])

omit [CharZero K] in
private theorem difference_of_degree_zero (a : K) (p : K[X]) (hp : p.natDegree = 0) :
    envelopeAction a (X - C a) p = 0 := by
  rw [envelopeAction_same_base, eq_C_of_natDegree_le_zero (le_of_eq hp), taylor_C,
    sub_self, smul_zero]

private theorem difference_power_eq_zero_iff (a : K) (ha : a ≠ 0) (p : K[X]) (k : ℕ) :
    envelopeAction a ((X - C a) ^ k) p = 0 ↔ p = 0 ∨ p.natDegree < k := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, map_mul, Module.End.mul_apply, ih]
    cases hd : p.natDegree with
    | zero => rw [difference_of_degree_zero a p hd]; simp
    | succ m =>
      obtain ⟨hne, hdeg⟩ := difference_degree a ha p m hd
      have hp : p ≠ 0 := by intro h; simp [h] at hd
      rw [hdeg, or_iff_right hne, or_iff_right hp, Nat.succ_lt_succ_iff]

private theorem eq_zero_of_mode_eq_zero_on_tail {a : K} (ha : a ≠ 0) {p : K[X]}
    (N : ℕ) (h : ∀ n ≥ N, mode a p n = 0) : p = 0 := by
  let f (i : Fin (p.natDegree + 1)) : K := ((N + i.val : ℕ) : K)
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero p (f := f)
  · intro i j hij
    apply Fin.ext
    exact Nat.add_left_cancel (Nat.cast_inj.mp hij)
  · intro i
    exact (mul_eq_zero.mp (h (N + i.val) (Nat.le_add_right N _))).resolve_right
      (pow_ne_zero _ ha)
  · simp

private theorem aeval_mode_eq_zero_of_dvd (a : K) (ha : a ≠ 0) (q p : K[X])
    (hq : (X - C a) ^ (p.natDegree + 1) ∣ q) : aeval shift q (mode a p) = 0 := by
  obtain ⟨r, rfl⟩ := hq
  have hz : envelopeAction a ((X - C a) ^ (p.natDegree + 1)) p = 0 :=
    (difference_power_eq_zero_iff a ha p _).2 (Or.inr (Nat.lt_succ_self _))
  rw [aeval_mode, mul_comm, map_mul, Module.End.mul_apply, hz, map_zero, map_zero]

variable {ι : Type*} [Fintype ι]

/-- The sum of polynomial-exponential modes over a finite family. -/
def modeSum (a : ι → K) (p : ι → K[X]) : ℕ → K := ∑ i, mode (a i) (p i)

omit [CharZero K] in
private theorem aeval_modeSum (a : ι → K) (p : ι → K[X]) (q : K[X]) :
    aeval shift q (modeSum a p) = modeSum a (fun i => envelopeAction (a i) q (p i)) := by
  unfold modeSum
  rw [map_sum]
  exact sum_congr rfl fun i _ => aeval_mode (a i) q (p i)

/-- At pairwise distinct nonzero bases the polynomial envelopes are independent on every tail. -/
private theorem independence_on_tail (a : ι → K) (ha : Function.Injective a)
    (ha0 : ∀ i, a i ≠ 0) (p : ι → K[X]) (N : ℕ)
    (h : ∀ n ≥ N, modeSum a p n = 0) : ∀ i, p i = 0 := by
  classical
  intro i
  let Q : K[X] := ∏ j ∈ univ.erase i, (X - C (a j)) ^ ((p j).natDegree + 1)
  have heval : Q.eval (a i) ≠ 0 := by
    change evalRingHom (a i) Q ≠ 0
    rw [show Q = _ from rfl, map_prod]
    apply prod_ne_zero_iff.mpr
    intro j hj
    rw [map_pow]
    simpa using pow_ne_zero ((p j).natDegree + 1)
      (sub_ne_zero.mpr (ha.ne (Ne.symm (ne_of_mem_erase hj))))
  have hisolate : aeval shift Q (modeSum a p) =
      mode (a i) (envelopeAction (a i) Q (p i)) := by
    unfold modeSum
    rw [map_sum, sum_eq_single i]
    · exact aeval_mode (a i) Q (p i)
    · intro j hj hji
      apply aeval_mode_eq_zero_of_dvd (a j) (ha0 j)
      exact dvd_prod_of_mem _ (mem_erase.mpr ⟨hji, hj⟩)
    · simp
  have hz : envelopeAction (a i) Q (p i) = 0 := by
    apply eq_zero_of_mode_eq_zero_on_tail (ha0 i) N
    intro n hn
    rw [← hisolate, aeval_shift_apply]
    exact sum_eq_zero fun k _ => by rw [h (n + k) (hn.trans (Nat.le_add_right _ _)), mul_zero]
  by_contra hp
  exact (envelopeAction_degree (a i) Q (p i) heval hp).1 hz

/-- The product with the required root multiplicities. -/
def productAnnihilator (a : ι → K) (p : ι → K[X]) : K[X] :=
  ∏ i, (X - C (a i)) ^ ((p i).natDegree + 1)

omit [CharZero K] in
private theorem productAnnihilator_monic (a : ι → K) (p : ι → K[X]) :
    (productAnnihilator a p).Monic :=
  monic_prod_of_monic _ _ fun i _ => (monic_X_sub_C (a i)).pow _

omit [CharZero K] in
private theorem productAnnihilator_natDegree (a : ι → K) (p : ι → K[X]) :
    (productAnnihilator a p).natDegree = ∑ i, ((p i).natDegree + 1) := by
  classical
  unfold productAnnihilator
  rw [natDegree_prod_of_monic univ _ (fun i _ => (monic_X_sub_C (a i)).pow _)]
  simp [natDegree_pow]

/-- The product annihilates the sum at every natural index, including zero. -/
private theorem product_annihilates (a : ι → K) (ha0 : ∀ i, a i ≠ 0) (p : ι → K[X]) :
    aeval shift (productAnnihilator a p) (modeSum a p) = 0 := by
  classical
  unfold modeSum
  rw [map_sum]
  apply sum_eq_zero
  intro i _
  exact aeval_mode_eq_zero_of_dvd (a i) (ha0 i) _ _
    (dvd_prod_of_mem _ (mem_univ i))

/-- Every fixed tail has the same annihilators, exactly the multiples of the product. -/
private theorem annihilator_dvd_iff_on_tail (a : ι → K) (ha : Function.Injective a)
    (ha0 : ∀ i, a i ≠ 0) (p : ι → K[X]) (hp : ∀ i, p i ≠ 0) (q : K[X]) (N : ℕ) :
    (∀ n ≥ N, aeval shift q (modeSum a p) n = 0) ↔ productAnnihilator a p ∣ q := by
  classical
  constructor
  · intro h
    rw [aeval_modeSum] at h
    have hz := independence_on_tail a ha ha0 _ N h
    by_cases hq : q = 0
    · rw [hq]
      exact dvd_zero _
    unfold productAnnihilator
    apply Fintype.prod_dvd_of_coprime
    · intro i j hij
      exact (pairwise_coprime_X_sub_C ha hij).pow_left.pow_right
    · intro i
      obtain ⟨r, heq, hndvd⟩ := q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hq (a i)
      have hre : r.eval (a i) ≠ 0 := by
        intro he
        exact hndvd (dvd_iff_isRoot.mpr he)
      have hi := hz i
      rw [heq, map_mul, Module.End.mul_apply, difference_power_eq_zero_iff (a i) (ha0 i)] at hi
      obtain ⟨hne, hdeg⟩ := envelopeAction_degree (a i) r (p i) hre (hp i)
      rw [or_iff_right hne, hdeg] at hi
      exact (pow_dvd_pow _ (Nat.succ_le_of_lt hi)).trans (pow_rootMultiplicity_dvd q (a i))
  · rintro ⟨r, rfl⟩ n _
    rw [mul_comm, map_mul, Module.End.mul_apply, product_annihilates a ha0 p, map_zero]
    rfl

omit [CharZero K] in
private theorem charPoly_eval_shift (E : LinearRecurrence K) (u : ℕ → K) (n : ℕ) :
    aeval shift E.charPoly u n =
      u (n + E.order) - ∑ i : Fin E.order, E.coeffs i * u (n + i) := by
  rw [LinearRecurrence.charPoly]
  simp only [map_sub, map_sum, LinearMap.sub_apply, Pi.sub_apply, LinearMap.sum_apply,
    Finset.sum_apply, aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply, Pi.smul_apply, shift_pow_apply,
    smul_eq_mul, one_mul]

omit [CharZero K] in
private theorem exists_recurrence_of_monic (q : K[X]) (hq : q.Monic) :
    ∃ E : LinearRecurrence K, E.order = q.natDegree ∧ E.charPoly = q := by
  let E : LinearRecurrence K := ⟨q.natDegree, fun i => -q.coeff i⟩
  refine ⟨E, rfl, ?_⟩
  change monomial q.natDegree 1 - ∑ i : Fin q.natDegree, monomial i (-q.coeff i) = q
  simp only [monomial_neg, sum_neg_distrib, sub_neg_eq_add]
  rw [← C_mul_X_pow_eq_monomial, C_1, one_mul]
  simp_rw [← C_mul_X_pow_eq_monomial]
  refine Eq.trans ?_ hq.as_sum.symm
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun i : ℕ => C (q.coeff i) * X ^ i) q.natDegree

/-- A sequence agreeing with the mode sum from `N` has the product recurrence from `N`.
Any recurrence valid on any tail of that sequence has at least the order of the product. -/
theorem least_eventual_recurrence_order (a : ι → K) (ha : Function.Injective a)
    (ha0 : ∀ i, a i ≠ 0) (p : ι → K[X]) (hp : ∀ i, p i ≠ 0)
    (u : ℕ → K) (N : ℕ) (hu : ∀ n ≥ N, u n = modeSum a p n) :
    (∃ E : LinearRecurrence K, E.charPoly = productAnnihilator a p ∧
      E.order = ∑ i, ((p i).natDegree + 1) ∧ E.IsSolution (fun n => u (N + n))) ∧
    (∀ (E : LinearRecurrence K) (M : ℕ), E.IsSolution (fun n => u (M + n)) →
      (∑ i, ((p i).natDegree + 1)) ≤ E.order) := by
  obtain ⟨E, horder, hchar⟩ :=
    exists_recurrence_of_monic _ (productAnnihilator_monic a p)
  constructor
  · refine ⟨E, hchar, horder.trans (productAnnihilator_natDegree a p), fun n => ?_⟩
    have hzero : aeval shift E.charPoly (modeSum a p) (N + n) = 0 := by
      rw [hchar, product_annihilates a ha0 p]
      rfl
    rw [charPoly_eval_shift, sub_eq_zero] at hzero
    simpa only [Nat.add_assoc, hu _ (Nat.le_add_right N _)] using hzero
  · intro R M hR
    have hdiv : productAnnihilator a p ∣ R.charPoly := by
      apply (annihilator_dvd_iff_on_tail a ha ha0 p hp R.charPoly (max N M)).mp
      intro n hn
      rw [charPoly_eval_shift, sub_eq_zero]
      have hnN : N ≤ n := (le_max_left _ _).trans hn
      have hnM : M ≤ n := (le_max_right _ _).trans hn
      have hr := hR (n - M)
      simpa only [← Nat.add_assoc, Nat.add_sub_cancel' hnM,
        hu _ (hnN.trans (Nat.le_add_right n _))] using hr
    have hd := natDegree_le_of_dvd hdiv R.charPoly_monic.ne_zero
    rw [productAnnihilator_natDegree, natDegree_eq_of_degree_eq_some
      (R.charPoly_degree_eq_order)] at hd
    exact hd

end CharZero
end PolynomialExponentialRecurrence

end

section

set_option autoImplicit false

noncomputable section

open Polynomial

namespace RationalRecurrenceSpecialization

universe u

variable {K L : Type u} [Field K] [Field L]

private theorem eval_sum (f : K →+* L) (x : L) {ι : Type*} (s : Finset ι)
    (r : ι → RatFunc K) (hr : ∀ i ∈ s, (r i).denom.eval₂ f x ≠ 0) :
    (RatFunc.denom (∑ i ∈ s, r i)).eval₂ f x ≠ 0 ∧
      RatFunc.eval f x (∑ i ∈ s, r i) = ∑ i ∈ s, RatFunc.eval f x (r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hri := hr i (Finset.mem_insert_self i s)
    obtain ⟨hrs, he⟩ := ih fun j hj => hr j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    constructor
    · intro h
      have hz := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero f x
        (RatFunc.denom_add_dvd (r i) (∑ j ∈ s, r j)) h
      rw [eval₂_mul] at hz
      exact mul_ne_zero hri hrs hz
    · rw [RatFunc.eval_add f x hri hrs, he]

/-- Specialize the coefficients of a monic recurrence, keeping the same order. -/
def specialize (f : K →+* L) (x : L) (E : LinearRecurrence (RatFunc K)) :
    LinearRecurrence L := ⟨E.order, fun i => RatFunc.eval f x (E.coeffs i)⟩

/-- At a point where all coefficient denominators are nonzero, every polynomial term of
the sequence can be evaluated on the original tail of the rational-function recurrence. -/
private theorem specializes_at (f : K →+* L) (D : ℕ → K[X]) (E : LinearRecurrence (RatFunc K))
    (N : ℕ) (h : E.IsSolution (fun n => algebraMap K[X] (RatFunc K) (D (N + n))))
    (x : L) (hx : ∀ i, (E.coeffs i).denom.eval₂ f x ≠ 0) :
    (specialize f x E).IsSolution (fun n => (D (N + n)).eval₂ f x) := by
  intro n
  let term (i : Fin E.order) := E.coeffs i * algebraMap K[X] (RatFunc K) (D (N + (n + i)))
  have hD (j : ℕ) :
      (RatFunc.denom (algebraMap K[X] (RatFunc K) (D j))).eval₂ f x ≠ 0 := by simp
  have hterm (i : Fin E.order) : (term i).denom.eval₂ f x ≠ 0 := by
    intro hzero
    have hz := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero f x
      (RatFunc.denom_mul_dvd (E.coeffs i)
        (algebraMap K[X] (RatFunc K) (D (N + (n + i))))) hzero
    rw [eval₂_mul] at hz
    exact mul_ne_zero (hx i) (hD _) hz
  have hn : algebraMap K[X] (RatFunc K) (D (N + (n + E.order))) = ∑ i, term i := h n
  have hev := congrArg (RatFunc.eval f x) hn
  rw [(eval_sum f x Finset.univ term (fun i _ => hterm i)).2] at hev
  change (D (N + (n + E.order))).eval₂ f x =
    ∑ i, RatFunc.eval f x (E.coeffs i) * (D (N + (n + i))).eval₂ f x
  rw [RatFunc.eval_algebraMap] at hev
  apply hev.trans
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [term]
  rw [RatFunc.eval_mul f x (hx i) (hD _), RatFunc.eval_algebraMap, Algebra.algebraMap_self, RingHom.id_apply]

/-- Only finitely many points are zeros of any of the coefficient denominators. -/
private theorem finite_exceptional_poles (f : K →+* L) (E : LinearRecurrence (RatFunc K)) :
    Set.Finite {x : L | ∃ i : Fin E.order, (E.coeffs i).denom.eval₂ f x = 0} := by
  classical
  let P : L[X] := ∏ i, (E.coeffs i).denom.map f
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
    fun h => (RatFunc.denom_ne_zero _) ((Polynomial.map_eq_zero_iff f.injective).mp h)
  refine (finite_setOfPred_isRoot hP).subset fun x hx => ?_
  obtain ⟨i, hi⟩ := hx
  change evalRingHom x P = 0
  unfold P
  rw [map_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  change (map f (E.coeffs i).denom).eval x = 0
  rwa [← eval₂_eq_eval_map]

/-- An order bound valid on an infinite set of scalar specializations also bounds each
eventual recurrence over the rational-function field. -/
theorem order_lower_bound (f : K →+* L) (D : ℕ → K[X]) (G : Set L) (hG : G.Infinite)
    (d : ℕ) (hd : ∀ x ∈ G, ∀ (R : LinearRecurrence L) (M : ℕ),
      R.IsSolution (fun n => (D (M + n)).eval₂ f x) → d ≤ R.order)
    (E : LinearRecurrence (RatFunc K)) (N : ℕ)
    (hE : E.IsSolution (fun n => algebraMap K[X] (RatFunc K) (D (N + n)))) :
    d ≤ E.order := by
  obtain ⟨x, hx, hxp⟩ := (hG.sdiff (finite_exceptional_poles f E)).nonempty
  exact hd x hx (specialize f x E) N
    (specializes_at f D E N hE x fun i hi => hxp ⟨i, hi⟩)

end RationalRecurrenceSpecialization

end

section

namespace LinearRecurrence

variable {K L : Type*} [Field K] [Field L]

/-- A recurrence for an embedded sequence descends with the same order.
Project the coefficients to the scalar line of the base field. The projection
commutes with all the scalar factors coming from the sequence. -/
theorem exists_isSolution_of_map (f : K →+* L) (u : ℕ → K)
    (E : LinearRecurrence L) (hE : E.IsSolution (fun n => f (u n))) :
    ∃ R : LinearRecurrence K, R.order = E.order ∧ R.IsSolution u := by
  let : Algebra K L := f.toAlgebra
  let incl : K →ₗ[K] L := Algebra.linearMap K L
  have hincl (a : K) : incl a = f a := rfl
  obtain ⟨retract, hretract⟩ := incl.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr f.injective)
  have hleft (a : K) : retract (f a) = a := by
    rw [← hincl]
    exact LinearMap.congr_fun hretract a
  have hmul (a : K) (b : L) : retract (b * f a) = retract b * a := by
    rw [mul_comm b, mul_comm (retract b)]
    change retract (a • b) = a • retract b
    exact retract.map_smul a b
  refine ⟨⟨E.order, fun i => retract (E.coeffs i)⟩, rfl, fun n => ?_⟩
  have hn := congrArg retract (hE n)
  simpa only [hleft, map_sum, hmul] using hn

end LinearRecurrence

end
