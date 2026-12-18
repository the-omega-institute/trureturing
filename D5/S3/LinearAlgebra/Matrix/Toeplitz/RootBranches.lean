/- GID: D5/S3/LinearAlgebra/Matrix/Toeplitz/RootBranches
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/Matrix/Toeplitz/RootBranches
   mirror-E: none(waiver:registration-pending)
   anchors: []
   utility: none
   digest: Simple-root power-series lifting and the branches of the damped Eulerian symbol. -/

import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.PowerSeries.Inverse
import D5.S3.LinearAlgebra.Matrix.Toeplitz.EulerianSymbol
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.RingTheory.PowerSeries.Basic
import D5.S3.LinearAlgebra.Matrix.Toeplitz.DistantRoots
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.LaurentSeries

set_option autoImplicit false
set_option relaxedAutoImplicit false

section

open scoped PowerSeries Polynomial

namespace PowerSeries

open Polynomial in
private theorem exists_monic_lift {R : Type*} [CommRing R] [Nontrivial R]
    (p : Polynomial R⟦X⟧) (hp : p.Monic) (a : R)
    (hroot : (p.map constantCoeff).eval a = 0)
    (hsimple : IsUnit ((p.map constantCoeff).derivative.eval a)) :
    ∃ z : R⟦X⟧, constantCoeff z = a ∧ p.eval z = 0 := by
  let I : Ideal R⟦X⟧ := Ideal.span {PowerSeries.X}
  have hI (z : R⟦X⟧) : z ∈ I ↔ constantCoeff z = 0 :=
    Ideal.mem_span_singleton.trans X_dvd_iff
  have hderiv : IsUnit (p.derivative.eval (C a)) := by
    apply isUnit_iff_constantCoeff.mpr
    rw [← eval_map_apply, ← derivative_map, constantCoeff_C]
    exact hsimple
  obtain ⟨z, hz, haz⟩ := HenselianRing.is_henselian (I := I) p hp (C a)
    ((hI _).mpr (by rw [← eval_map_apply, constantCoeff_C]; exact hroot))
    (hderiv.map (Ideal.Quotient.mk I))
  refine ⟨z, ?_, hz⟩
  simpa [sub_eq_zero] using (hI _).mp haz

open Polynomial in
/-- A simple root of the constant-coefficient reduction of a polynomial over
formal power series lifts uniquely, including when the polynomial is nonmonic. -/
theorem existsUnique_eval_eq_zero_of_simple_root {R : Type*} [CommRing R] [Nontrivial R]
    (p : Polynomial R⟦X⟧) (a : R)
    (hroot : (p.map constantCoeff).eval a = 0)
    (hsimple : IsUnit ((p.map constantCoeff).derivative.eval a)) :
    ∃! z : R⟦X⟧, constantCoeff z = a ∧ p.eval z = 0 := by
  let q := (p.taylor (C a)).divX
  let b := p.eval (C a)
  let d := constantCoeff (q.coeff 0)
  let n := q.natDegree
  have hb : constantCoeff b = 0 := by
    rw [show b = p.eval (C a) from rfl, ← eval_map_apply, constantCoeff_C]
    exact hroot
  have hd : IsUnit d := by
    dsimp [d, q]
    rw [coeff_divX, zero_add, taylor_coeff_one, ← eval_map_apply, ← derivative_map,
      constantCoeff_C]
    exact hsimple
  -- For t = z - C a the equation is t q(t) + b = 0. Hensel lifts the unit
  -- root of the monic equation in u obtained by substituting t = b/u.
  let f := q.comp (Polynomial.C b * Polynomial.X)
  let g := Polynomial.X ^ (n + 1) + f.reflect n
  have hf : f.natDegree ≤ n :=
    q.natDegree_comp_le.trans (by
      have h : (Polynomial.C b * Polynomial.X).natDegree ≤ 1 :=
        natDegree_mul_le.trans (by simp)
      exact (Nat.mul_le_mul_left _ h).trans (by simp [n]))
  have hg : g.Monic := by
    apply (monic_X_pow _).add_of_left
    rw [degree_X_pow]
    exact (degree_le_natDegree.trans (WithBot.coe_le_coe.mpr (natDegree_reflect_le.trans (max_eq_left hf).le))).trans_lt
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n))
  have hg₀ : g.map constantCoeff = Polynomial.X ^ n * (Polynomial.X + Polynomial.C d) := by
    dsimp [g, f]
    rw [Polynomial.map_add, ← reflect_map, Polynomial.map_comp]
    simp only [Polynomial.map_pow, Polynomial.map_X]
    simp only [Polynomial.map_mul, Polynomial.map_C, hb, Polynomial.map_X, C_0, zero_mul, comp_zero,
      ← coeff_zero_eq_eval_zero, Polynomial.coeff_map, reflect_C, pow_succ]
    rw [mul_add, mul_comm _ (Polynomial.C d)]
  have hgroot : (g.map constantCoeff).eval (-d) = 0 := by simp [hg₀]
  have hgsimple : IsUnit ((g.map constantCoeff).derivative.eval (-d)) := by
    simpa [hg₀, derivative_mul] using hd.neg.pow n
  obtain ⟨u, hu₀, hgu⟩ := exists_monic_lift g hg (-d) hgroot hgsimple
  obtain ⟨v, rfl⟩ := isUnit_iff_constantCoeff.mpr (hu₀ ▸ hd.neg : IsUnit (constantCoeff u))
  let w : R⟦X⟧ := ↑v⁻¹
  let : Invertible w := Units.invertible v⁻¹
  have hw : ⅟w = (v : R⟦X⟧) := rfl
  have huv : (v : R⟦X⟧) * w = 1 := v.mul_inv
  have heval : (v : R⟦X⟧) ^ (n + 1) + (f.reflect n).eval (v : R⟦X⟧) = 0 := by
    simpa only [g, eval_add, eval_pow, eval_X] using hgu
  have hreflect : (f.reflect n).eval (v : R⟦X⟧) * w ^ n = q.eval (b * w) := by
    simpa [hw, eval₂_id, f, eval_comp] using
      (eval₂_reflect_mul_pow (RingHom.id R⟦X⟧) w n f hf)
  have hq : q.eval (b * w) = -(v : R⟦X⟧) := by
    rw [← hreflect, eq_neg_of_add_eq_zero_right heval, neg_mul, pow_succ',
      mul_assoc, ← mul_pow, huv, one_pow, mul_one]
  have hz : p.eval (b * w + C a) = 0 := by
    rw [← p.taylor_eval (C a) (b * w), ← X_mul_divX_add (p.taylor (C a))]
    simp only [eval_add, eval_mul, eval_X, eval_C, taylor_coeff_zero]
    change b * w * q.eval (b * w) + b = 0
    rw [hq]
    rw [mul_neg, mul_assoc, mul_comm w, huv, mul_one, neg_add_cancel]
  refine ⟨b * w + C a, ⟨by simp [hb], hz⟩, ?_⟩
  intro z ⟨hz₀, hpz⟩
  let z₀ := b * w + C a
  have hz₀' : constantCoeff z₀ = a := by simp [z₀, hb]
  obtain ⟨c, hc⟩ := exists_mul_sq_add_linear_part_eq_eval_add p z₀ (z - z₀)
  rw [add_sub_cancel, hpz, show p.eval z₀ = 0 from hz, add_zero] at hc
  have hunit : IsUnit (c * (z - z₀) + p.derivative.eval z₀) := by
    apply isUnit_iff_constantCoeff.mpr
    rw [map_add, map_mul, map_sub, hz₀, hz₀', sub_self, mul_zero, zero_add,
      ← eval_map_apply, ← derivative_map, hz₀']
    exact hsimple
  have hprod : (c * (z - z₀) + p.derivative.eval z₀) * (z - z₀) = 0 := by
    rw [← hc]
    ring
  exact sub_eq_zero.mp ((hunit.mul_right_inj).mp (hprod.trans (mul_zero _).symm))

end PowerSeries

end

section

open Polynomial
open scoped PowerSeries Polynomial

namespace EulerianToeplitz

variable {K : Type*} [Field K]

private noncomputable def numeratorAt {A : Type*} [CommRing A]
    (f : K →+* A) (k : ℕ) (a x : A) : A[X] :=
  let v := (1 - C a * X) ^ (k + 2)
  let t := (X * (eulerian k).map f).comp (C a * X)
  v * t.reflect (k + 2) + (X - C a) ^ (k + 2) * (t + C x * v)

private theorem map_numeratorAt {A B : Type*} [CommRing A] [CommRing B]
    (f : K →+* A) (g : A →+* B) (k : ℕ) (a x : A) :
    (numeratorAt f k a x).map g = numeratorAt (g.comp f) k (g a) (g x) := by
  simp [numeratorAt, Polynomial.map_comp, map_map, ← reflect_map]

private theorem numeratorAt_id (k : ℕ) (a x : K) :
    numeratorAt (RingHom.id K) k a x = symbolNumerator k a x := by
  simp [numeratorAt, symbolNumerator, outerDen, innerDen, innerNumerator, tailNumerator]

/-- The exact numerator as a polynomial in z with coefficients in K[η]. -/
noncomputable def parameterNumerator (k : ℕ) (x : K) : K[X][X] :=
  numeratorAt C k (1 - X) (C x)

private theorem map_eval_parameterNumerator (k : ℕ) (x e : K) :
    (parameterNumerator k x).map (evalRingHom e) = symbolNumerator k (1 - e) x := by
  have hf : (evalRingHom e).comp (C : K →+* K[X]) = RingHom.id K := by
    ext c
    simp
  rw [parameterNumerator, map_numeratorAt, hf]
  simpa only [coe_evalRingHom, eval_sub, eval_one, eval_X, eval_C] using
    numeratorAt_id k (1 - e) x

/-- The exact numerator over K⟦η⟧, with damping parameter a = 1 - η. -/
noncomputable def formalNumerator (k : ℕ) (x : K) : K⟦X⟧[X] :=
  (parameterNumerator k x).map Polynomial.coeToPowerSeries.ringHom

private theorem formalNumerator_formula (k : ℕ) (x : K) :
    formalNumerator k x =
      let a : K⟦X⟧ := 1 - PowerSeries.X
      let v := (1 - C a * X) ^ (k + 2)
      let t := (X * (eulerian k).map PowerSeries.C).comp (C a * X)
      v * t.reflect (k + 2) + (X - C a) ^ (k + 2) *
        (t + C (PowerSeries.C x) * v) := by
  have hf : Polynomial.coeToPowerSeries.ringHom.comp (C : K →+* K[X]) =
      PowerSeries.C := by
    ext c
    simp
  rw [formalNumerator, parameterNumerator, map_numeratorAt, hf]
  simp [numeratorAt]

theorem map_constantCoeff_formalNumerator (k : ℕ) (x : K) :
    (formalNumerator k x).map PowerSeries.constantCoeff = symbolNumerator k 1 x := by
  have hf : PowerSeries.constantCoeff.comp
      (Polynomial.coeToPowerSeries.ringHom : K[X] →+* K⟦X⟧) = evalRingHom 0 := by
    ext c
    all_goals simp [Polynomial.coeToPowerSeries.ringHom_apply, PowerSeries.constantCoeff_X]
  rw [formalNumerator, map_map, hf, map_eval_parameterNumerator, sub_zero]

private theorem swapped_shifted_eq_comp [CharZero K] (k : ℕ) (x : K) :
    Bivariate.swap (shiftedSymbol k x) = (parameterNumerator k x).comp (1 + C X * X) := by
  have h (e : K) :
      (Bivariate.swap (shiftedSymbol k x)).map (evalRingHom e) =
        ((parameterNumerator k x).comp (1 + C X * X)).map (evalRingHom e) := by
    have hs : (shiftedSymbol k x).eval (C e) =
      (Bivariate.swap (shiftedSymbol k x)).map (evalRingHom e) := by
      have hh := Bivariate.aeval_eq_map_swap e (shiftedSymbol k x)
      rw [coe_mapAlgHom, coe_aeval_eq_evalRingHom] at hh
      change eval₂ (mapRingHom (RingHom.id K)) (C e) (shiftedSymbol k x) = _ at hh
      rwa [mapRingHom_id, eval₂_id] at hh
    rw [← hs, eval_shiftedSymbol, Polynomial.map_comp, map_eval_parameterNumerator]
    simp
  apply Polynomial.ext
  intro j
  apply Polynomial.funext
  intro e
  simpa only [coeff_map, coe_evalRingHom] using congrArg (fun p : K[X] => p.coeff j) (h e)

/-- Division by ηʳ after the exact substitution z = 1 + ηy, over K⟦η⟧. -/
theorem formalNumerator_near_factor [CharZero K] (k : ℕ) (x : K) :
    ∃ H : K⟦X⟧[X],
      (formalNumerator k x).comp (1 + C PowerSeries.X * X) =
        C (PowerSeries.X ^ (k + 2)) * H ∧
      H.map PowerSeries.constantCoeff = nearInitial k := by
  obtain ⟨H, hfac, h₀⟩ := shiftedSymbol_factor k x
  let f : K[X] →+* K⟦X⟧ := Polynomial.coeToPowerSeries.ringHom
  refine ⟨(Bivariate.swap H).map f, ?_, ?_⟩
  · have h := congrArg (fun P : K[X][X] => (Bivariate.swap P).map f) hfac
    rw [swapped_shifted_eq_comp, Polynomial.map_comp] at h
    simpa [formalNumerator, f, Bivariate.swap_Y, C_pow] using h
  · have h := Bivariate.aeval_eq_map_swap (0 : K) H
    rw [coe_mapAlgHom, coe_aeval_eq_evalRingHom] at h
    change eval₂ (mapRingHom (RingHom.id K)) (C (0 : K)) H = _ at h
    rw [mapRingHom_id, eval₂_id] at h
    have hf : PowerSeries.constantCoeff.comp f = evalRingHom 0 := by
      ext c
      all_goals simp [f, Polynomial.coeToPowerSeries.ringHom_apply, PowerSeries.constantCoeff_X]
    rw [map_map, hf, ← h, C_0, ← coeff_zero_eq_eval_zero, h₀]

private theorem natDegree_formalNumerator_le [CharZero K] (k : ℕ) (x : K) :
    (formalNumerator k x).natDegree ≤ (k + 2) + (k + 2) := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  have hz : (parameterNumerator k x).coeff j = 0 := by
    apply Polynomial.funext
    intro e
    have he := congrArg (fun p : K[X] => p.coeff j) (map_eval_parameterNumerator k x e)
    rw [coeff_map, coe_evalRingHom,
      coeff_eq_zero_of_natDegree_lt ((symbolNumerator_natDegree_le k (1 - e) x).trans_lt hj)] at he
    simpa using he
  simp [formalNumerator, coeff_map, hz]

private theorem formalNumerator_ne_zero (k : ℕ) (hk : Even (k + 2)) {x : K} (hx : x ≠ 0) :
    formalNumerator k x ≠ 0 := by
  intro hz
  have h := map_constantCoeff_formalNumerator k x
  rw [hz, Polynomial.map_zero, symbolNumerator_one k hk] at h
  apply hx
  simpa [distantFactor] using (congrArg (Polynomial.eval 0) h).symm

end EulerianToeplitz

end

section

open Polynomial
open scoped PowerSeries Polynomial

namespace EulerianToeplitz

variable {K : Type*} [Field K]

/-- The far branch above a separated simple root q of Qₓ. -/
private theorem lift_distant_root (k : ℕ) (hk : Even (k + 2)) (x : K) {q : K}
    (hq : (distantFactor k x).IsRoot q) (hq₁ : q ≠ 1)
    (hs : (distantFactor k x).derivative.eval q ≠ 0) :
    ∃! v : K⟦X⟧, PowerSeries.constantCoeff v = q ∧ (formalNumerator k x).eval v = 0 := by
  apply PowerSeries.existsUnique_eval_eq_zero_of_simple_root
  · rw [map_constantCoeff_formalNumerator, symbolNumerator_one k hk, eval_mul, hq.eq_zero,
      mul_zero]
  · rw [map_constantCoeff_formalNumerator, symbolNumerator_one k hk, derivative_mul,
      eval_add, eval_mul, eval_mul, hq.eq_zero, mul_zero, zero_add, eval_pow, eval_sub,
      eval_one, eval_X]
    exact (mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm hq₁))) hs).isUnit

/-- The formal outer pole `(1-η)⁻¹ = 1 + η + η² + ⋯`. -/
def outerPole (K : Type*) [Semiring K] : K⟦X⟧ := PowerSeries.mk 1

private theorem outerPole_mul_one_sub_X (K : Type*) [CommRing K] :
    outerPole K * (1 - PowerSeries.X) = 1 :=
  PowerSeries.mk_one_mul_one_sub_eq_one K

/-- The initially separated branches in the coordinates where their roots are simple. -/
structure RootBranches (k : ℕ) (x : K) (q y : Fin (k + 2) → K) where
  far : Fin (k + 2) → K⟦X⟧
  nearCoordinate : Fin (k + 2) → K⟦X⟧
  far_constant : ∀ i, PowerSeries.constantCoeff (far i) = q i
  nearCoordinate_constant : ∀ i, PowerSeries.constantCoeff (nearCoordinate i) = y i
  far_root : ∀ i, (formalNumerator k x).IsRoot (far i)
  near_root : ∀ i, (formalNumerator k x).IsRoot (1 + PowerSeries.X * nearCoordinate i)

namespace RootBranches

variable {k : ℕ} {x : K} {q y : Fin (k + 2) → K}

noncomputable def near (B : RootBranches k x q y) (i : Fin (k + 2)) : K⟦X⟧ :=
  1 + PowerSeries.X * B.nearCoordinate i

noncomputable def branch (B : RootBranches k x q y) :
    Fin (k + 2) ⊕ Fin (k + 2) → K⟦X⟧ := Sum.elim B.far B.near

@[simp] theorem near_constant (B : RootBranches k x q y) (i : Fin (k + 2)) :
    PowerSeries.constantCoeff (B.near i) = 1 := by simp [near]

@[simp] theorem near_coeff_one (B : RootBranches k x q y) (i : Fin (k + 2)) :
    PowerSeries.coeff 1 (B.near i) = y i := by
  rw [near, map_add, PowerSeries.coeff_succ_X_mul 0, PowerSeries.coeff_one,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, B.nearCoordinate_constant]
  simp

private theorem isRoot_branch (B : RootBranches k x q y) (i : Fin (k + 2) ⊕ Fin (k + 2)) :
    (formalNumerator k x).IsRoot (B.branch i) := by
  cases i with
  | inl i => exact B.far_root i
  | inr i => exact B.near_root i

theorem branch_injective (B : RootBranches k x q y) (hq : Function.Injective q)
    (hy : Function.Injective y) (hq₁ : ∀ i, q i ≠ 1) : Function.Injective B.branch := by
  intro i j hij
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      exact congrArg Sum.inl (hq ((B.far_constant i).symm.trans
        ((congrArg PowerSeries.constantCoeff hij).trans (B.far_constant j))))
    | inr j =>
      exact (hq₁ i ((B.far_constant i).symm.trans
        ((congrArg PowerSeries.constantCoeff hij).trans (B.near_constant j)))).elim
  | inr i =>
    cases j with
    | inl j =>
      exact (hq₁ j ((B.far_constant j).symm.trans
        ((congrArg PowerSeries.constantCoeff hij.symm).trans (B.near_constant i)))).elim
    | inr j =>
      exact congrArg Sum.inr (hy ((B.near_coeff_one i).symm.trans
        ((congrArg (PowerSeries.coeff 1) hij).trans (B.near_coeff_one j))))

variable [CharZero K]

/-- The root multiset consists of the two families, each with multiplicity one. -/
private theorem roots_eq (B : RootBranches k x q y) (hx : x ≠ 0) (hk : Even (k + 2))
    (hB : Function.Injective B.branch) :
    (formalNumerator k x).roots =
      (Finset.univ : Finset (Fin (k + 2) ⊕ Fin (k + 2))).val.map B.branch := by
  classical
  let s := (Finset.univ : Finset (Fin (k + 2) ⊕ Fin (k + 2))).val.map B.branch
  have hs : s.Nodup := Finset.univ.nodup.map hB
  have hle : s ≤ (formalNumerator k x).roots := by
    apply (Multiset.le_iff_subset hs).mpr
    intro z hz
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hz
    exact (mem_roots (formalNumerator_ne_zero k hk hx)).mpr (B.isRoot_branch i)
  apply (Multiset.eq_of_le_of_card_le hle ?_).symm
  have hd := (card_roots' (formalNumerator k x)).trans (natDegree_formalNumerator_le k x)
  simpa [s, Fintype.card_sum] using hd

/-- Exact numerator factorization over the formal power-series coefficient ring. -/
private theorem factorization (B : RootBranches k x q y) (hx : x ≠ 0) (hk : Even (k + 2))
    (hB : Function.Injective B.branch) :
    formalNumerator k x = C (formalNumerator k x).leadingCoeff *
      ∏ i, (X - C (B.branch i)) := by
  classical
  have hr := B.roots_eq hx hk hB
  have hcard : (formalNumerator k x).roots.card = (k + 2) + (k + 2) := by
    simp [hr, Fintype.card_sum]
  have hs : (formalNumerator k x).Splits := by
    apply splits_iff_card_roots.mpr
    have hl := card_roots' (formalNumerator k x)
    have hu := natDegree_formalNumerator_le k x
    omega
  calc
    formalNumerator k x = C (formalNumerator k x).leadingCoeff *
        (((formalNumerator k x).roots.map fun z => X - C z).prod) := hs.eq_prod_roots
    _ = _ := by rw [hr, Multiset.map_map]; rfl

end RootBranches

variable [CharZero K]

/-- The near coordinate is the unique formal solution with initial value y
after writing the numerator root as `z = 1 + ηw`. -/
private theorem lift_near_root (k : ℕ) (x : K) {y : K} (hy : (nearInitial k).IsRoot y) :
    ∃! w : K⟦X⟧, PowerSeries.constantCoeff w = y ∧
      (formalNumerator k x).eval (1 + PowerSeries.X * w) = 0 := by
  obtain ⟨H, hH, hH₀⟩ := formalNumerator_near_factor k x
  have hlift : ∃! w : K⟦X⟧, PowerSeries.constantCoeff w = y ∧ H.eval w = 0 := by
    apply PowerSeries.existsUnique_eval_eq_zero_of_simple_root
    · rw [hH₀]
      exact hy.eq_zero
    · rw [hH₀]
      exact (eval_derivative_nearInitial_ne_zero k hy).isUnit
  refine (existsUnique_congr (fun w => and_congr_right (fun _ => ?_))).mp hlift
  have h := congrArg (Polynomial.eval w) hH
  rw [eval_comp, eval_add, eval_one, eval_mul, eval_C, eval_X, eval_mul, eval_C] at h
  rw [h, mul_eq_zero]
  exact (or_iff_right (pow_ne_zero _ PowerSeries.X_ne_zero)).symm

/-- The exact near and far branches, indexed by their simple initial roots. -/
private theorem exists_rootBranches (k : ℕ) (hk : Even (k + 2)) (x : K)
    (q y : Fin (k + 2) → K)
    (hq : ∀ i, (distantFactor k x).IsRoot (q i))
    (hq₁ : ∀ i, q i ≠ 1)
    (hqs : ∀ i, (distantFactor k x).derivative.eval (q i) ≠ 0)
    (hy : ∀ i, (nearInitial k).IsRoot (y i)) :
    Nonempty (RootBranches k x q y) := by
  have hfar (i : Fin (k + 2)) := (lift_distant_root k hk x (hq i) (hq₁ i) (hqs i)).exists
  have hnear (i : Fin (k + 2)) := (lift_near_root k x (hy i)).exists
  choose F hF₀ hF using hfar
  choose N hN₀ hN using hnear
  exact ⟨⟨F, N, hF₀, hN₀, hF, hN⟩⟩

end EulerianToeplitz

end

section

open Polynomial
open scoped PowerSeries Polynomial LaurentSeries

namespace EulerianToeplitz

private theorem map_eulerian {K L : Type*} [Field K] [Field L]
    (f : K →+* L) (k : ℕ) : (eulerian (K := K) k).map f = eulerian (K := L) k := by
  induction k with
  | zero => simp [eulerian]
  | succ k ih => simp [eulerian, ← derivative_map, ih]

private theorem map_distantFactor {K L : Type*} [Field K] [Field L]
    (f : K →+* L) (k : ℕ) (x : K) :
    (distantFactor k x).map f = distantFactor k (f x) := by
  simp [distantFactor, map_eulerian]

/-- The real far labels can be taken in strictly increasing order for every x in
the small positive interval. The complex near labels are the distinct roots of F. -/
theorem exists_small_pos_rootBranches (k : ℕ) (hk : Even (k + 2)) :
    ∃ ε > (0 : ℝ), ∀ x ∈ Set.Ioo 0 ε,
      ∃ (q : Fin (k + 2) → ℝ) (y : Fin (k + 2) → ℂ),
        StrictMono q ∧ (∀ i, q i < 0) ∧
        Function.Injective y ∧ (∀ i, y i ≠ 1 ∧ y i ≠ -1) ∧
        Nonempty (RootBranches k (x : ℂ) (fun i => (q i : ℂ)) y) := by
  classical
  obtain ⟨ε, hε, hfar⟩ := distantFactor_small_pos_roots k hk
  refine ⟨ε, hε, ?_⟩
  intro x hx
  let Q : ℝ[X] := distantFactor k x
  let F : ℂ[X] := nearInitial k
  obtain ⟨hQc, hQd, hQneg⟩ := hfar x hx
  obtain ⟨hFc, hFd, hFp⟩ := nearInitial_roots (K := ℂ) k hk
  have hsQ : Q.roots.toFinset.card = k + 2 :=
    (Multiset.toFinset_card_eq_card_iff_nodup.mpr hQd).trans hQc
  have hsF : F.roots.toFinset.card = k + 2 :=
    (Multiset.toFinset_card_eq_card_iff_nodup.mpr hFd).trans hFc
  let q := Q.roots.toFinset.orderEmbOfFin hsQ
  let y := F.roots.toFinset.equivFinOfCardEq hsF |>.symm
  have hqmem (i : Fin (k + 2)) : q i ∈ Q.roots :=
    Multiset.mem_toFinset.mp (Q.roots.toFinset.orderEmbOfFin_mem hsQ i)
  have hymem (i : Fin (k + 2)) : (y i).val ∈ F.roots :=
    Multiset.mem_toFinset.mp (y i).property
  have hQ0 : Q ≠ 0 := by
    intro h
    change Q.roots.card = k + 2 at hQc
    simp [h] at hQc
  change Q.roots.Nodup at hQd
  have hqneg (i : Fin (k + 2)) : q i < 0 := hQneg _ (hqmem i)
  have hs (i : Fin (k + 2)) : Q.derivative.eval (q i) ≠ 0 := by
    intro hd
    have hm := (one_lt_rootMultiplicity_iff_isRoot hQ0).mpr
      ⟨isRoot_of_mem_roots (hqmem i), hd⟩
    have hn := Multiset.nodup_iff_count_le_one.mp hQd (q i)
    rw [count_roots] at hn
    omega
  have hf : Function.Injective Complex.ofRealHom := Complex.ofReal_injective
  have hmap : Q.map Complex.ofRealHom = distantFactor k (x : ℂ) :=
    map_distantFactor Complex.ofRealHom k x
  have hq1 (i : Fin (k + 2)) : (q i : ℂ) ≠ 1 := by
    intro h
    have h' : q i = 1 := hf (h.trans Complex.ofReal_one.symm)
    linarith [hqneg i]
  refine ⟨q, fun i => (y i).val, q.strictMono, hqneg, ?_,
    fun i => hFp _ (hymem i), ?_⟩
  · exact fun i j hij => y.injective (Subtype.ext hij)
  · apply exists_rootBranches k hk
    · intro i
      rw [← hmap, IsRoot.def]
      change (Q.map Complex.ofRealHom).eval (Complex.ofRealHom (q i)) = 0
      rw [eval_map_apply, (isRoot_of_mem_roots (hqmem i)).eq_zero, map_zero]
    · exact hq1
    · intro i
      rw [← hmap, derivative_map]
      change (Q.derivative.map Complex.ofRealHom).eval (Complex.ofRealHom (q i)) ≠ 0
      rw [eval_map_apply]
      exact (map_ne_zero_iff Complex.ofRealHom hf).2 (hs i)
    · exact fun i => isRoot_of_mem_roots (hymem i)

/-- The paper's leading scalar for the original numerator when its damping
parameter and diagonal parameter are nonzero. -/
private theorem leadingCoeff_symbolNumerator {K : Type*} [Field K] (k : ℕ)
    (hk : Even (k + 2)) {a x : K} (ha : a ≠ 0) (hx : x ≠ 0) :
    (symbolNumerator k a x).leadingCoeff = x * a ^ (k + 2) := by
  have hlin : (1 - C a * X : K[X]) = C (-a) * X + C 1 := by
    rw [map_neg, neg_mul, map_one]
    exact sub_eq_neg_add _ _
  have hl : (1 - C a * X : K[X]).natDegree = 1 := by
    rw [hlin, natDegree_linear (neg_ne_zero.mpr ha)]
  have hvdeg : (outerDen k a).natDegree = k + 2 := by
    simp [outerDen, natDegree_pow, hl]
  have hvcoeff : (outerDen k a).coeff (k + 2) = a ^ (k + 2) := by
    have h : (outerDen k a).leadingCoeff = a ^ (k + 2) := by
      rw [outerDen, leadingCoeff_pow, hlin, leadingCoeff_linear (neg_ne_zero.mpr ha), hk.neg_pow]
    rwa [← coeff_natDegree, hvdeg] at h
  have hucoeff : (innerDen k a).coeff (k + 2) = 1 := by
    rw [← innerDen_natDegree k a, coeff_natDegree, (innerDen_monic k a).leadingCoeff]
  have hleft : (outerDen k a * innerNumerator k a).natDegree < (k + 2) + (k + 2) := by
    have h := natDegree_mul_le (p := outerDen k a) (q := innerNumerator k a)
    have hn := innerNumerator_natDegree_le k a
    omega
  have htail := tailNumerator_natDegree_le k a
  have hright : (tailNumerator k a + C x * outerDen k a).natDegree ≤ k + 2 :=
    natDegree_add_le_of_degree_le (htail.trans (by omega))
      (natDegree_mul_le.trans (by simpa [hvdeg] using hvdeg.le))
  have htop : (symbolNumerator k a x).coeff ((k + 2) + (k + 2)) = x * a ^ (k + 2) := by
    rw [symbolNumerator, coeff_add, coeff_eq_zero_of_natDegree_lt hleft, zero_add,
      coeff_mul_add_eq_of_natDegree_le (innerDen_natDegree k a).le hright, hucoeff, one_mul,
      coeff_add, coeff_eq_zero_of_natDegree_lt (htail.trans_lt (by omega)), zero_add,
      coeff_C_mul, hvcoeff]
  have hd : (symbolNumerator k a x).natDegree = (k + 2) + (k + 2) :=
    le_antisymm (symbolNumerator_natDegree_le k a x)
      (le_natDegree_of_ne_zero (htop.symm ▸ mul_ne_zero hx (pow_ne_zero _ ha)))
  rw [leadingCoeff, hd, htop]

section Laurent

variable {K : Type*} [Field K]

local notation "ι" => HahnSeries.ofPowerSeries ℤ K

/-- The Laurent-field image of the integral numerator is the existing exact
Eulerian numerator at the formal damping factor (a=1-η). -/
private theorem map_formalNumerator_laurent (k : ℕ) (x : K) :
    (formalNumerator k x).map ι =
      symbolNumerator k (1 - ι PowerSeries.X) (ι (PowerSeries.C x)) := by
  have hc : (ι).comp (PowerSeries.C : K →+* K⟦X⟧) = algebraMap K K⸨X⸩ := by
    apply RingHom.ext
    intro c
    simp [RingHom.comp_apply, HahnSeries.ofPowerSeries_C, LaurentSeries.algebraMap_apply]
  have he : ((eulerian (K := K) k).map PowerSeries.C).map ι = eulerian (K := K⸨X⸩) k := by
    rw [map_map, hc, map_eulerian]
  rw [formalNumerator_formula]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_one, map_C, map_X, ← reflect_map, Polynomial.map_comp, he, map_sub, map_one,
    symbolNumerator, outerDen, innerDen, innerNumerator, tailNumerator]

theorem outerPole_laurent :
    ι (outerPole K) = (1 - ι PowerSeries.X)⁻¹ := by
  have h := congrArg ι (outerPole_mul_one_sub_X K)
  rw [map_mul, map_sub, map_one] at h
  exact eq_inv_of_mul_eq_one_left h

namespace RootBranches

variable {k : ℕ} {x : K} {q y : Fin (k + 2) → K}

/-- The complete set of roots over the Laurent field, with the paper's scalar
numerator and damping convention. -/
theorem laurent_factorization [CharZero K] (B : RootBranches k x q y) (hx : x ≠ 0)
    (hk : Even (k + 2)) (hB : Function.Injective B.branch) :
    symbolNumerator k (1 - ι PowerSeries.X) (ι (PowerSeries.C x)) =
      C (ι (PowerSeries.C x) * (1 - ι PowerSeries.X) ^ (k + 2)) *
        ∏ i, (X - C (ι (B.branch i))) := by
  have hi : Function.Injective ι := HahnSeries.ofPowerSeries_injective
  have hx' : ι (PowerSeries.C x) ≠ 0 := by
    apply (map_ne_zero_iff ι hi).2
    intro h
    apply hx
    simpa using (congrArg PowerSeries.constantCoeff h)
  have ha' : 1 - ι PowerSeries.X ≠ 0 := by
    have h₀ : (1 - PowerSeries.X : K⟦X⟧) ≠ 0 := by
      intro h
      have h' := congrArg (PowerSeries.constantCoeff (R := K)) h
      simpa using h'
    simpa only [map_sub, map_one] using (map_ne_zero_iff ι hi).2 h₀
  have hlead := leadingCoeff_symbolNumerator k hk ha' hx'
  rw [← map_formalNumerator_laurent, leadingCoeff_map_of_injective hi] at hlead
  rw [← map_formalNumerator_laurent, ← hlead]
  have h := congrArg (Polynomial.map ι) (B.factorization hx hk hB)
  simpa only [Polynomial.map_mul, map_C, Polynomial.map_prod, Polynomial.map_sub, map_X] using h

theorem laurent_branch_injective (B : RootBranches k x q y)
    (hq : Function.Injective q) (hy : Function.Injective y) (hq₁ : ∀ i, q i ≠ 1) :
    Function.Injective (fun i => ι (B.branch i)) :=
  HahnSeries.ofPowerSeries_injective.comp (B.branch_injective hq hy hq₁)

end RootBranches

end Laurent

end EulerianToeplitz

end

section

open scoped PowerSeries BigOperators

namespace EulerianToeplitz

variable {K : Type*} [Field K]
variable {k : ℕ} {x : K} {q y : Fin (k + 2) → K}

namespace RootBranches

private theorem near_sub_near (B : RootBranches k x q y) (i j : Fin (k + 2)) :
    B.near i - B.near j = PowerSeries.X * (B.nearCoordinate i - B.nearCoordinate j) := by
  unfold near
  ring

/-- The order of the near-near cross-product is exactly the number of ordered
cross pairs. Its normalized constant term retains the selected-minus-complement sign. -/
theorem near_cross_product (B : RootBranches k x q y) (hy : Function.Injective y)
    (S T : Finset (Fin (k + 2))) (hST : Disjoint S T) :
    ∃ U : K⟦X⟧, IsUnit U ∧
      (∏ i ∈ S, ∏ j ∈ T, (B.near i - B.near j)) =
        PowerSeries.X ^ (S.card * T.card) * U ∧
      PowerSeries.constantCoeff U = ∏ i ∈ S, ∏ j ∈ T, (y i - y j) := by
  let U : K⟦X⟧ := ∏ i ∈ S, ∏ j ∈ T, (B.nearCoordinate i - B.nearCoordinate j)
  have hU : PowerSeries.constantCoeff U = ∏ i ∈ S, ∏ j ∈ T, (y i - y j) := by
    simp [U, map_prod, B.nearCoordinate_constant]
  have hn : PowerSeries.constantCoeff U ≠ 0 := by
    rw [hU]
    refine Finset.prod_ne_zero_iff.mpr fun i hi => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    exact sub_ne_zero.mpr fun h => Finset.disjoint_left.mp hST hi ((hy h).symm ▸ hj)
  refine ⟨U, PowerSeries.isUnit_iff_constantCoeff.mpr hn.isUnit, ?_, hU⟩
  simp only [near_sub_near, Finset.prod_mul_distrib, Finset.prod_const, U]
  rw [← pow_mul, Nat.mul_comm T.card S.card]

/-- Oriented far/far and mixed cross differences have these constant terms. -/
theorem cross_constant (B : RootBranches k x q y) (i j : Fin (k + 2)) :
    PowerSeries.constantCoeff (B.far i - B.far j) = q i - q j ∧
      PowerSeries.constantCoeff (B.far i - B.near j) = q i - 1 ∧
      PowerSeries.constantCoeff (B.near i - B.far j) = 1 - q j := by
  simp [B.far_constant]

/-- After removing one factor of η from each near pole difference, the constants
are (1+y_i), (1-y_i), and (2), in the orientations used in the Day weights. -/
theorem near_pole_factors (B : RootBranches k x q y) (i : Fin (k + 2)) :
    B.near i - (1 - PowerSeries.X) = PowerSeries.X * (1 + B.nearCoordinate i) ∧
      outerPole K - B.near i = PowerSeries.X * (outerPole K - B.nearCoordinate i) ∧
      outerPole K - (1 - PowerSeries.X) = PowerSeries.X * (outerPole K + 1) ∧
      PowerSeries.constantCoeff (1 + B.nearCoordinate i) = 1 + y i ∧
      PowerSeries.constantCoeff (outerPole K - B.nearCoordinate i) = 1 - y i ∧
      PowerSeries.constantCoeff (outerPole K + 1) = 2 := by
  have ho : outerPole K - 1 = PowerSeries.X * outerPole K := by
    have h := outerPole_mul_one_sub_X K
    rw [mul_sub, mul_one, sub_eq_iff_eq_add] at h
    calc
      outerPole K - 1 = (1 + outerPole K * PowerSeries.X) - 1 :=
        congrArg (· - 1) h
      _ = _ := by ring
  have ho₀ : PowerSeries.constantCoeff (outerPole K) = 1 := by
    simp [outerPole, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  refine ⟨by unfold near; ring, ?_, ?_, ?_⟩
  · calc
      outerPole K - B.near i = (outerPole K - 1) - PowerSeries.X * B.nearCoordinate i := by
        unfold near
        ring
      _ = _ := by rw [ho, mul_sub]
  · calc
      outerPole K - (1 - PowerSeries.X) = (outerPole K - 1) + PowerSeries.X := by ring
      _ = _ := by rw [ho, mul_add, mul_one]
  simp [ho₀, B.nearCoordinate_constant, one_add_one_eq_two]

end RootBranches

end EulerianToeplitz

end
