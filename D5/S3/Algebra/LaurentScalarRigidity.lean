/- GID: D5/S3/Algebra/LaurentScalarRigidity
   generality: G
   mirror-B: D5/B/S3/Algebra/LaurentScalarRigidity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A quartic Laurent scalar determines the Laurent action. -/

module

public import OmegaBuild.Commands
public import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
public import Mathlib.Algebra.Polynomial.Eval.Irreducible
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.Localization.Submodule
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.Tactic.Ring

/-!
A bilateral recurrence of Laurent-polynomial values has a finite module of sequences.
The inverse shift is integral on this module. Its reversed annihilator excludes the
cubic factor of the forward relation by reduction at the constant coefficient.
-/

compile_only_with_mathlib

public section

noncomputable section

namespace LaurentScalarRigidity

open Polynomial
open LaurentPolynomial (T T_add T_pow T_mul)
open scoped LaurentPolynomial nonZeroDivisors

set_option autoImplicit false

section Recurrence

variable {R : Type*} [CommRing R]

private def recurrences (a b c q : R) : Submodule R (ℤ → R) where
  carrier := {f | ∀ n : ℤ, a * f (n + 1) + b * f (n + 2) + c * f (n + 3) + f (n + 4) = q * f n}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg n
    simp only [Set.mem_ofPred_eq] at hf hg
    simp only [Pi.add_apply, mul_add]
    rw [← hf n, ← hg n]
    ring
  smul_mem' := by
    intro r f hf n
    change ∀ n : ℤ, _ at hf
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [show q * (r * f n) = r * (q * f n) by ring, ← hf n]
    ring

private def shift (a b c q : R) (k : ℤ) : Module.End R (recurrences a b c q) where
  toFun f := ⟨fun n => f.val (n + k), fun n => by
    change a * f.val (n + 1 + k) + b * f.val (n + 2 + k) +
      c * f.val (n + 3 + k) + f.val (n + 4 + k) = q * f.val (n + k)
    simpa only [add_right_comm n] using f.property (n + k)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private instance shiftInvertible (a b c q : R) : Invertible (shift a b c q 1) where
  invOf := shift a b c q (-1)
  invOf_mul_self := by
    ext f n
    change f.val (n + -1 + 1) = f.val n
    exact congrArg f.val (by omega)
  mul_invOf_self := by
    ext f n
    change f.val (n + 1 + -1) = f.val n
    exact congrArg f.val (by omega)

private theorem shift_pow (a b c q : R) (m : ℕ) (f : recurrences a b c q) (n : ℤ) :
    ((shift a b c q 1 ^ m : Module.End R _) f).val n = f.val (n + m) := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ']
    change ((shift a b c q 1 ^ m : Module.End R _) f).val (n + 1) = _
    rw [ih]
    push_cast
    exact congrArg f.val (by omega)

private theorem recurrence_finite [IsDomain R] [IsNoetherianRing R]
    (a b c q : R) (hq : q ≠ 0) : Module.Finite R (recurrences a b c q) := by
  let initial : recurrences a b c q →ₗ[R] (Fin 4 → R) :=
    { toFun f := fun n => f.val n.val, map_add' := by intros; rfl,
      map_smul' := by intros; rfl }
  apply Module.Finite.of_injective initial
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro f hf
  change initial f = 0 at hf
  have hrec : ∀ n : ℤ, a * f.val (n + 1) + b * f.val (n + 2) +
      c * f.val (n + 3) + f.val (n + 4) = q * f.val n := f.property
  have window : ∀ n : ℤ, ∀ j : ℕ, j < 4 → f.val (n + j) = 0 := by
    intro n
    refine n.inductionOn' 0 ?_ ?_ ?_
    · intro j hj
      have h := congrFun hf ⟨j, hj⟩
      simpa [initial] using h
    · intro n hn ih
      have h₄ : f.val (n + 4) = 0 := by
        have h₀ : f.val n = 0 := by simpa using ih 0 (by decide)
        have h₁ : f.val (n + 1) = 0 := by simpa using ih 1 (by decide)
        have h₂ : f.val (n + 2) = 0 := by simpa using ih 2 (by decide)
        have h₃ : f.val (n + 3) = 0 := by simpa using ih 3 (by decide)
        simpa only [h₀, h₁, h₂, h₃, mul_zero, add_zero, zero_add] using hrec n
      intro j hj
      interval_cases j
      · simpa using ih 1 (by decide)
      · simpa [Int.add_assoc] using ih 2 (by decide)
      · simpa [Int.add_assoc] using ih 3 (by decide)
      · simpa [Int.add_assoc] using h₄
    · intro n hn ih
      have h₀ : f.val (n - 1) = 0 := by
        have h := hrec (n - 1)
        have h' : q * f.val (n - 1) = 0 := by
          rw [show n - 1 + 1 = n by omega, show n - 1 + 2 = n + 1 by omega,
            show n - 1 + 3 = n + 2 by omega, show n - 1 + 4 = n + 3 by omega] at h
          have h₀ : f.val n = 0 := by simpa using ih 0 (by decide)
          have h₁ : f.val (n + 1) = 0 := by simpa using ih 1 (by decide)
          have h₂ : f.val (n + 2) = 0 := by simpa using ih 2 (by decide)
          have h₃ : f.val (n + 3) = 0 := by simpa using ih 3 (by decide)
          simpa only [h₀, h₁, h₂, h₃, mul_zero, add_zero] using h.symm
        exact (mul_eq_zero.mp h').resolve_left hq
      intro j hj
      interval_cases j
      · simpa using h₀
      · simpa using ih 0 (by decide)
      · simpa [sub_eq_add_neg, Int.add_assoc] using ih 1 (by decide)
      · simpa [sub_eq_add_neg, Int.add_assoc] using ih 2 (by decide)
  apply Subtype.ext
  funext n
  simpa using window n 0 (by decide)

private theorem shift_relation (a b c q : R) :
    aeval (shift a b c q 1)
      (C a * X + C b * X ^ 2 + C c * X ^ 3 + X ^ 4 - C q) = 0 := by
  simp only [map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C]
  ext f n
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.zero_apply, Module.End.mul_apply,
    Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, Module.End.one_apply]
  change a * f.val (n + 1) + b * _ + c * _ + _ - q * f.val n = 0
  rw [shift_pow, shift_pow, shift_pow]
  exact sub_eq_zero.mpr (f.property n)

private theorem cancel_cubic [IsDomain R]
    {M : Type*} [AddCommGroup M] [Module R M] [Module.IsTorsionFree R M]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (s : Module.End R M) [Invertible s] [Module.Finite R M]
    (p d : R[X]) (hd : d.Monic) (hconst : ¬ IsUnit (d.coeff 0))
    (hirr : Irreducible (d.map (algebraMap R K))) (h : aeval s (p * d) = 0) :
    aeval s p = 0 := by
  obtain ⟨g, hg, hsg⟩ := LinearMap.exists_monic_and_aeval_eq_zero R (⅟s)
  let f := g.reverse
  have hf : aeval s f = 0 := by
    have hrev (N : ℕ) (P : R[X]) (hP : P.natDegree ≤ N) :
        aeval s (reflect N P) * (⅟s) ^ N = aeval (⅟s) P := by
      refine induction_with_natDegree_le
        (fun P => aeval s (reflect N P) * (⅟s) ^ N = aeval (⅟s) P) _ ?_ ?_ ?_ P hP
      · simp
      · intro n r _ hn
        simp only [revAt_le hn, reflect_C_mul_X_pow, map_mul, map_pow, aeval_X, aeval_C]
        conv in (⅟s) ^ N => rw [← Nat.sub_add_cancel hn]
        rw [pow_add, mul_assoc, ← mul_assoc (s ^ (N - n)), ← Commute.mul_pow (commute_invOf s),
          mul_invOf_self, one_pow, one_mul]
      · intros
        simp [*, add_mul]
    have hh := hrev g.natDegree g le_rfl
    rw [hsg] at hh
    change aeval s f * (⅟s) ^ g.natDegree = 0 at hh
    calc
      aeval s f = (aeval s f * (⅟s) ^ g.natDegree) * s ^ g.natDegree := by
        rw [mul_assoc, ← Commute.mul_pow (commute_invOf s).symm, invOf_mul_self, one_pow, mul_one]
      _ = 0 := by rw [hh, zero_mul]
  have hf₀ : f.coeff 0 = 1 := (coeff_zero_reverse g).trans hg
  let ι := algebraMap R K
  have hnd : ¬ d.map ι ∣ f.map ι := by
    intro hdiv
    obtain ⟨v, hv⟩ := (map_dvd_map ι (IsFractionRing.injective R K) hd).mp hdiv
    apply hconst
    rw [hv, Polynomial.mul_coeff_zero] at hf₀
    exact IsUnit.of_mul_eq_one _ hf₀
  obtain ⟨u, v, huv⟩ := hirr.coprime_iff_not_dvd.mpr hnd
  obtain ⟨r, hr, hru⟩ := IsLocalization.integerNormalization_spec R⁰ u
  obtain ⟨t, ht, htv⟩ := IsLocalization.integerNormalization_spec R⁰ v
  let u' := IsLocalization.integerNormalization R⁰ u
  let v' := IsLocalization.integerNormalization R⁰ v
  have hclear : (C t * u') * d + (C r * v') * f = C (r * t) := by
    apply Polynomial.map_injective ι (IsFractionRing.injective R K)
    simp only [Polynomial.map_add, Polynomial.map_mul, map_C, ι]
    rw [show u'.map ι = C (ι r) * u by simpa [u', ι, Algebra.smul_def] using hru,
      show v'.map ι = C (ι t) * v by simpa [v', ι, Algebra.smul_def] using htv]
    calc
      _ = (C (ι r) * C (ι t)) * (u * d.map ι + v * f.map ι) := by ring
      _ = _ := by rw [huv, mul_one, ← C_mul, ← map_mul]
  have hh := congrArg (fun z : R[X] => aeval s (z * p)) hclear
  rw [show ((C t * u') * d + (C r * v') * f) * p =
      (C t * u') * (p * d) + ((C r * v') * p) * f by ring] at hh
  simp only [map_add, map_mul, h, hf, mul_zero, add_zero, aeval_C] at hh
  ext m
  have hm := congrArg (fun L : Module.End R M => L m) hh
  have hrs : r * t ≠ 0 := mul_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp hr)
    (mem_nonZeroDivisors_iff_ne_zero.mp ht)
  exact (smul_eq_zero.mp (show (r * t) • (aeval s p) m = 0 from by
    simpa only [Module.End.mul_apply, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
      Module.End.one_apply, LinearMap.zero_apply, mul_smul] using hm.symm)).resolve_left hrs

end Recurrence

section Laurent

variable (F : Type*) [Field F]

local notation "L" => LaurentPolynomial F

private def cubic (a b c : F) : F[X][X] :=
  X ^ 3 + C (X + C c) * X ^ 2 + C (X ^ 2 + C c * X + C b) * X +
    C (X ^ 3 + C c * X ^ 2 + C b * X + C a)

private theorem cubic_monic (a b c : F) : (cubic F a b c).Monic := by
  unfold cubic
  apply monic_of_natDegree_le_of_coeff_eq_one 3
  · refine (natDegree_add_le _ _).trans (max_le ?_ (by rw [natDegree_C]; decide))
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
      exact (natDegree_C_mul_X_pow_le _ 2).trans (by decide : 2 ≤ 3)
    · simpa only [pow_one] using (natDegree_C_mul_X_pow_le
        (X ^ 2 + C c * X + C b : F[X]) 1).trans (by decide : 1 ≤ 3)
  · simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
    simp

/-- An arbitrary base-field-linear map commuting with the quartic also commutes with the
Laurent generator when the residual cubic is irreducible. -/
theorem map_T_one_smul {ι : Type*} (S : (ι → L) →ₗ[F] (ι → L)) (a b c : F)
    (hw : Irreducible (X ^ 3 + C c * X ^ 2 + C b * X + C a))
    (hS : ∀ m : ι → L, S ((T 4 + LaurentPolynomial.C c * T 3 +
      LaurentPolynomial.C b * T 2 + LaurentPolynomial.C a * T 1 : L) • m) =
      (T 4 + LaurentPolynomial.C c * T 3 + LaurentPolynomial.C b * T 2 +
        LaurentPolynomial.C a * T 1 : L) • S m) :
    ∀ m : ι → L, S ((T 1 : L) • m) = (T 1 : L) • S m := by
  classical
  let x : L := T 1
  let q : L := T 4 + LaurentPolynomial.C c * T 3 + LaurentPolynomial.C b * T 2 +
    LaurentPolynomial.C a * T 1
  let w : F[X] := X ^ 3 + C c * X ^ 2 + C b * X + C a
  let d : L[X] := (cubic F a b c).map Polynomial.toLaurent
  have : IsDomain L := IsLocalization.Away.isDomain L (X_ne_zero (R := F))
  have : IsNoetherianRing L :=
    IsLocalization.isNoetherianRing (.powers (X : F[X])) L inferInstance
  let K := FractionRing F[X]
  have hxK : IsUnit (algebraMap F[X] K X) :=
    isUnit_iff_ne_zero.mpr fun h => X_ne_zero ((IsFractionRing.injective F[X] K) (h.trans (map_zero _).symm))
  let φ : L →+* K := IsLocalization.Away.lift (S := L) X hxK
  let _ : Algebra L K := φ.toAlgebra
  have : IsScalarTower F[X] L K :=
    IsScalarTower.of_algebraMap_eq fun p => (IsLocalization.Away.lift_eq X hxK p).symm
  have : IsFractionRing L K :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (.powers (X : F[X])) L K
  have hd : d.Monic := (cubic_monic F a b c).map _
  have hq : q ≠ 0 := by
    have hx : (Polynomial.X * w).toLaurent = q := by
      simp only [w, map_mul, map_add, map_pow, toLaurent_X, toLaurent_C]
      change x * (x ^ 3 + LaurentPolynomial.C c * x ^ 2 +
        LaurentPolynomial.C b * x + LaurentPolynomial.C a) = q
      have ht (n : ℕ) : (T (n : ℤ) : L) = x ^ n := by
        dsimp [x]
        rw [T_pow]
        simp
      have ht₂ : (T 2 : L) = x ^ 2 := ht 2
      have ht₃ : (T 3 : L) = x ^ 3 := ht 3
      have ht₄ : (T 4 : L) = x ^ 4 := ht 4
      dsimp only [q]
      rw [ht₂, ht₃, ht₄, show (T 1 : L) = x from rfl]
      ring
    exact hx ▸ Polynomial.toLaurent_ne_zero.mpr (mul_ne_zero X_ne_zero hw.ne_zero)
  have hconst : ¬ IsUnit (d.coeff 0) := by
    have hd₀ : d.coeff 0 = w.toLaurent := by
      dsimp only [d]
      rw [coeff_map]
      congr 1
      simp only [cubic, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
      norm_num [w]
    rw [hd₀]
    intro hu
    obtain ⟨n, hn⟩ := (IsLocalization.Away.algebraMap_isUnit_iff
      (x := (X : F[X])) (S := L)).mp hu
    have hdiv := hw.prime.dvd_of_dvd_pow hn
    obtain ⟨e, he⟩ := hdiv
    have hdeg : w.natDegree ≤ 1 :=
      by simpa using natDegree_le_of_dvd (show w ∣ X from ⟨e, he⟩) X_ne_zero
    have hcoef : w.coeff 3 = 1 := by simp [w, coeff_add, coeff_C_mul, coeff_X_pow]
    rw [coeff_eq_zero_of_natDegree_lt (by omega : w.natDegree < 3)] at hcoef
    exact zero_ne_one hcoef
  have hirr : Irreducible (d.map (algebraMap L K)) := by
    change Irreducible (((cubic F a b c).map (algebraMap F[X] L)).map (algebraMap L K))
    rw [map_map, ← IsScalarTower.algebraMap_eq]
    apply (Monic.irreducible_iff_irreducible_map_fraction_map (cubic_monic F a b c)).mp
    apply Monic.irreducible_of_irreducible_map (evalRingHom (0 : F)) _ (cubic_monic F a b c)
    simpa [cubic] using hw
  have hfac : (X - C x) * d = C (LaurentPolynomial.C a) * X +
      C (LaurentPolynomial.C b) * X ^ 2 + C (LaurentPolynomial.C c) * X ^ 3 +
      X ^ 4 - C q := by
    have ht (n : ℕ) : (T (n : ℤ) : L) = x ^ n := by
      dsimp [x]
      rw [T_pow]
      simp
    have ht₂ := ht 2
    have ht₃ := ht 3
    have ht₄ := ht 4
    norm_num at ht₂ ht₃ ht₄
    simp only [d, cubic, q, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      map_X, map_C, map_add, map_mul, map_pow, toLaurent_X, toLaurent_C,
      ht₂, ht₃, ht₄, show (T 1 : L) = x from rfl]
    ring
  let a' := LaurentPolynomial.C a
  let b' := LaurentPolynomial.C b
  let c' := LaurentPolynomial.C c
  let _ := recurrence_finite a' b' c' q hq
  have hs := cancel_cubic (K := K) (shift a' b' c' q 1) (X - C x) d hd
    hconst hirr (by rw [hfac]; exact shift_relation a' b' c' q)
  have hs' : shift a' b' c' q 1 = algebraMap L _ x := by
    simpa [sub_eq_zero] using hs
  intro m
  funext i
  let l : (ι → L) →ₗ[L] L := LinearMap.proj i
  change l (S (x • m)) = l (x • S m)
  let z (n : ℤ) : L := l (S ((T n : L) • m))
  have hz : z ∈ recurrences a' b' c' q := by
    intro n
    have hexp : q * (T n : L) =
        a' * T (n + 1) + b' * T (n + 2) + c' * T (n + 3) + T (n + 4) := by
      dsimp [q, a', b', c']
      simp only [T_add]
      ring
    have h : l (S (q • ((T n : L) • m))) = l (q • S ((T n : L) • m)) :=
      congrArg l (hS ((T n : L) • m))
    rw [l.map_smul, ← mul_smul, hexp] at h
    have hC (k : F) (v : ι → L) : l (S ((LaurentPolynomial.C k : L) • v)) =
        LaurentPolynomial.C k * l (S v) := by
      calc
        l (S ((LaurentPolynomial.C k : L) • v)) = l (S (k • v)) := by
          rw [LaurentPolynomial.C_eq_algebraMap, algebraMap_smul]
        _ = l ((LaurentPolynomial.C k : L) • S v) := by
          rw [S.map_smul, LaurentPolynomial.C_eq_algebraMap, algebraMap_smul]
        _ = _ := l.map_smul _ _
    simpa only [add_smul, mul_smul, map_add, z, a', b', c', hC, smul_eq_mul] using h
  have h := congrArg (fun A : Module.End L (recurrences a' b' c' q) => (A ⟨z, hz⟩).val 0) hs'
  simpa [shift, x, z, Algebra.algebraMap_eq_smul_one] using h

end Laurent

end LaurentScalarRigidity
