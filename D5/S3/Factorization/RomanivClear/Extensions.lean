/- GID: D5/S3/Factorization/RomanivClear/Extensions
   generality: G
   mirror-B: D5/B/S3/Factorization/RomanivClear/Extensions
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Polynomial localizations preserve a comaximal obstruction. -/

module

public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots

/-! Polynomial localizations preserving a comaximal pair with no unit multiplier. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace D5.S3.Factorization.RomanivClear

open Polynomial

/-- Neither entry is a unit and no unit multiplier makes the comaximal pair a unit. -/
structure Obstruction {R : Type*} [CommRing R] (a b : R) : Prop where
  coprime : IsCoprime a b
  left_nonunit : ¬ IsUnit a
  right_nonunit : ¬ IsUnit b
  no_unitizer : ∀ u : R, IsUnit u → ¬ IsUnit (a + b * u)

variable {R : Type*} [CommRing R] [IsDomain R]

/-- The variable and its square plus one form an obstructing pair over any domain. -/
theorem polynomial_obstruction (A : Type*) [CommRing A] [IsDomain A] :
    Obstruction (X : A[X]) (X ^ 2 + 1) := by
  refine ⟨⟨-X, 1, by ring⟩, irreducible_X.not_isUnit, ?_, ?_⟩
  · intro hb
    have hdeg := natDegree_eq_zero_of_isUnit hb
    rw [← C_1, natDegree_X_pow_add_C] at hdeg
    omega
  · intro u hu h
    obtain ⟨u, hu, rfl⟩ := Polynomial.isUnit_iff.mp hu
    obtain ⟨v, _, hv⟩ := Polynomial.isUnit_iff.mp h
    have h₂ := congrArg (fun p : A[X] => p.coeff 2) hv
    simp [coeff_add, add_mul, coeff_X_pow] at h₂
    exact hu.ne_zero (by simpa [coeff_X] using h₂.symm)

/-- The constant-polynomial map into a localization at a single polynomial. -/
noncomputable def intoAway (P : R[X]) : R →+* Localization.Away P :=
  (algebraMap R[X] (Localization.Away P)).comp C

private theorem away_injective {P : R[X]} (hP : P ≠ 0) :
    Function.Injective (algebraMap R[X] (Localization.Away P)) :=
  IsLocalization.injective _ (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hP))

theorem intoAway_injective {P : R[X]} (hP : P ≠ 0) ⦃x y : R⦄
    (h : intoAway P x = intoAway P y) : x = y :=
  C_injective (away_injective hP h)

omit [IsDomain R] in
private theorem unit_numerator {P : R[X]} (U : Localization.Away P) (hU : IsUnit U) :
    ∃ (f : R[X]) (n : ℕ), U * algebraMap R[X] (Localization.Away P) (P ^ n) =
      algebraMap R[X] (Localization.Away P) f ∧ ∃ m : ℕ, f ∣ P ^ m := by
  obtain ⟨⟨f, p, n, hp⟩, h⟩ := IsLocalization.surj (Submonoid.powers P) U
  change P ^ n = p at hp
  rcases hp with rfl
  refine ⟨f, n, h, ?_⟩
  have hf : IsUnit (algebraMap R[X] (Localization.Away P) f) := h ▸
    hU.mul (by simpa only [map_pow] using
      (IsLocalization.Away.algebraMap_pow_isUnit (S := Localization.Away P) P n))
  simpa only [IsLocalization.algebraMap_isUnit_iff (Submonoid.powers P), Submonoid.mem_powers_iff,
    exists_exists_eq_and] using hf

private theorem constant_dvd_prime_power {a : R} {P : R[X]} (hP : Prime P)
    (hdeg : 0 < P.natDegree) (h : ∃ m : ℕ, C a ∣ P ^ m) : IsUnit a := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨r, _, ⟨u, hu⟩⟩ := (dvd_prime_pow hP m).mp hm
  have hdegrees := congrArg natDegree hu
  rw [natDegree_mul (fun hzero => by
    rw [hzero, zero_mul] at hu
    exact pow_ne_zero _ hP.ne_zero hu.symm) u.ne_zero, natDegree_C,
    natDegree_eq_zero_of_isUnit u.isUnit, add_zero, natDegree_pow] at hdegrees
  have hr : r = 0 := (Nat.mul_eq_zero.mp hdegrees.symm).resolve_right hdeg.ne'
  rw [hr, pow_zero] at hu
  exact isUnit_C.mp (isUnit_of_dvd_one ⟨u, hu.symm⟩)

private theorem prime_unit_numerator {P : R[X]} (hP : Prime P) (U : Localization.Away P)
    (hU : IsUnit U) :
    ∃ (u : R) (r n : ℕ), IsUnit u ∧
      U * algebraMap R[X] (Localization.Away P) (P ^ n) =
        algebraMap R[X] (Localization.Away P) (C u * P ^ r) := by
  obtain ⟨f, n, hf, m, hdvd⟩ := unit_numerator U hU
  obtain ⟨r, _, hr⟩ := (dvd_prime_pow hP m).mp hdvd
  obtain ⟨w, hw⟩ := hr.symm
  obtain ⟨u, hu, hwu⟩ := Polynomial.isUnit_iff.mp w.isUnit
  refine ⟨u, r, n, hu, ?_⟩
  have hpoly : C u * P ^ r = f := by rw [hwu, mul_comm]; exact hw
  rwa [hpoly]

private theorem eq_after_comp {P f g : R[X]} (hP : 0 < P.natDegree)
    (h : f.comp P = g.comp P) : f = g := by
  by_contra hfg
  have hz : (f - g).comp P = 0 := by rw [sub_comp, h, sub_self]
  have hdeg : (f - g).natDegree = 0 := by
    have hd := congrArg natDegree hz
    rw [natDegree_comp, natDegree_zero] at hd
    exact (Nat.mul_eq_zero.mp hd).resolve_right hP.ne'
  exact (sub_ne_zero.mpr hfg) (by
    rw [eq_C_of_natDegree_eq_zero hdeg] at hz ⊢
    simpa using hz)

private theorem obstruction_of_coefficients {a b u v : R} (h : Obstruction a b)
    (hu : IsUnit u) (hv : IsUnit v)
    (ha : a ≠ 0) (hb : b ≠ 0) (i j k : ℕ)
    (e : monomial i a + monomial j (b * u) =
      (monomial k v : R[X])) : False := by
  have hi := congrArg (fun p : R[X] => p.coeff i) e
  have hj := congrArg (fun p : R[X] => p.coeff j) e
  by_cases hij : i = j
  · subst j
    by_cases hik : i = k
    · subst k
      simp only [coeff_add, coeff_monomial, if_pos rfl] at hi
      exact h.no_unitizer u hu (hi ▸ hv)
    · simp [coeff_monomial, Ne.symm hik] at hi
      exact h.right_nonunit (h.coprime.symm.isUnit_of_dvd
        ⟨-u, by rw [mul_neg, eq_neg_of_add_eq_zero_left hi]⟩)
  · by_cases hik : i = k
    · subst k
      simp only [coeff_add, coeff_monomial, if_pos rfl, if_neg hij, zero_add] at hj
      exact hb ((mul_eq_zero.mp hj).resolve_right hu.ne_zero)
    · simp only [coeff_add, coeff_monomial, if_pos rfl, if_neg (Ne.symm hij),
        if_neg (Ne.symm hik), add_zero] at hi
      exact ha hi

private theorem clear_denominators {P : R[X]} (hP : P ≠ 0)
    {a b : R} {U V : Localization.Away P} {f g : R[X]} {n m : ℕ}
    (hf : U * algebraMap R[X] (Localization.Away P) (P ^ n) =
      algebraMap R[X] (Localization.Away P) f)
    (hg : V * algebraMap R[X] (Localization.Away P) (P ^ m) =
      algebraMap R[X] (Localization.Away P) g)
    (e : intoAway P a + intoAway P b * U = V) :
    C a * P ^ (n + m) + C b * f * P ^ m = g * P ^ n := by
  apply away_injective hP
  simp only [map_add, map_mul, pow_add]
  have ea : algebraMap R[X] (Localization.Away P) (C a) +
      algebraMap R[X] (Localization.Away P) (C b) * U = V := e
  calc
    _ = (algebraMap R[X] (Localization.Away P) (C a) +
        algebraMap R[X] (Localization.Away P) (C b) * U) *
        (algebraMap R[X] (Localization.Away P) (P ^ n) *
          algebraMap R[X] (Localization.Away P) (P ^ m)) := by
      rw [← hf]
      ring
    _ = _ := by rw [ea, ← hg]; ring

/-- Localization at a prime polynomial of positive degree preserves the obstruction. -/
theorem Obstruction.primeAway {a b : R} (h : Obstruction a b)
    {P : R[X]} (hP : Prime P) (hdeg : 0 < P.natDegree) :
    Obstruction (intoAway P a) (intoAway P b) := by
  have reflect : ∀ x : R, IsUnit (intoAway P x) → IsUnit x := by
    intro x hx
    apply constant_dvd_prime_power hP hdeg
    obtain ⟨_, ⟨n, rfl⟩, hdvd⟩ :=
      (IsLocalization.algebraMap_isUnit_iff (Submonoid.powers P)).mp
        (show IsUnit (algebraMap R[X] (Localization.Away P) (C x)) from hx)
    exact ⟨n, hdvd⟩
  refine ⟨h.coprime.map _, fun ha => h.left_nonunit (reflect a ha),
    fun hb => h.right_nonunit (reflect b hb), ?_⟩
  intro U hU hV
  generalize hVdef : intoAway P a + intoAway P b * U = V at hV
  obtain ⟨u, r, n, hu, hf⟩ := prime_unit_numerator hP U hU
  obtain ⟨v, s, m, hv, hg⟩ := prime_unit_numerator hP V hV
  have e := clear_denominators hP.ne_zero hf hg hVdef
  refine obstruction_of_coefficients h hu hv ?_ ?_ (n + m) (r + m) (s + n) ?_
  · intro ha
    have one := h.coprime
    rw [ha, isCoprime_zero_left] at one
    exact h.right_nonunit one
  · intro hb
    have one := h.coprime
    rw [hb, isCoprime_zero_right] at one
    exact h.left_nonunit one
  · apply eq_after_comp hdeg
    rw [add_comp, monomial_comp, monomial_comp, monomial_comp, map_mul]
    rw [pow_add P r m, pow_add P s n]
    simpa only [mul_assoc] using e

omit [IsDomain R] in
private theorem coeff_at_bound (f : R[X]) (n : ℕ) (h : f.natDegree ≤ n) :
    f.coeff n = if f.natDegree = n then f.leadingCoeff else 0 := by
  split
  · rename_i hn
    rw [← hn, coeff_natDegree]
  · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_ne h (by assumption))

private theorem obstruction_of_leading_coefficients {a b : R} (h : Obstruction a b)
    {p q r : R[X]} (hp : p.leadingCoeff = a)
    {u v : R} (hu : IsUnit u) (hv : IsUnit v)
    (hq : q.leadingCoeff = b * u) (hr : r.leadingCoeff = v)
    (e : p + q = r) : False := by
  let n := max p.natDegree (max q.natDegree r.natDegree)
  have hp' : p.natDegree ≤ n := le_max_left _ _
  have hq' : q.natDegree ≤ n := (le_max_left _ _).trans (le_max_right _ _)
  have hr' : r.natDegree ≤ n := (le_max_right _ _).trans (le_max_right _ _)
  have ht : p.natDegree = n ∨ q.natDegree = n ∨ r.natDegree = n := by
    dsimp [n]
    omega
  have hc := congrArg (fun f : R[X] => f.coeff n) e
  simp only [coeff_add, coeff_at_bound p n hp', coeff_at_bound q n hq',
    coeff_at_bound r n hr', hp, hq, hr] at hc
  split at hc <;> split at hc <;> split at hc
  · exact h.no_unitizer u hu (hc ▸ hv)
  · exact h.right_nonunit (h.coprime.symm.isUnit_of_dvd
      ⟨-u, by simpa only [mul_neg] using eq_neg_of_add_eq_zero_left hc⟩)
  · exact h.left_nonunit ((add_zero a).symm ▸ hc.symm ▸ hv)
  · simp only [add_zero] at hc
    exact h.right_nonunit (isCoprime_zero_left.mp (hc ▸ h.coprime))
  · simp only [zero_add] at hc
    exact h.right_nonunit (isUnit_iff_dvd_one.mpr (dvd_trans ⟨u, hc.symm⟩ hv.dvd))
  · simp only [zero_add] at hc
    exact h.left_nonunit (isCoprime_zero_right.mp ((mul_eq_zero.mp hc).resolve_right hu.ne_zero ▸
      h.coprime))
  · simp only [zero_add] at hc
    exact hv.ne_zero hc.symm
  · tauto

/-- Localization at a monic polynomial preserves the obstruction. -/
theorem Obstruction.monicAway {a b : R} (h : Obstruction a b)
    {P : R[X]} (hP : P.Monic) :
    Obstruction (intoAway P a) (intoAway P b) := by
  have reflect : ∀ x : R, IsUnit (intoAway P x) → IsUnit x := by
    intro x hx
    obtain ⟨_, ⟨n, rfl⟩, hdvd⟩ :=
      (IsLocalization.algebraMap_isUnit_iff (Submonoid.powers P)).mp
        (show IsUnit (algebraMap R[X] (Localization.Away P) (C x)) from hx)
    simpa using (hP.pow n).isUnit_leadingCoeff_of_dvd hdvd
  refine ⟨h.coprime.map _, fun ha => h.left_nonunit (reflect a ha),
    fun hb => h.right_nonunit (reflect b hb), ?_⟩
  intro U hU hV
  generalize hVdef : intoAway P a + intoAway P b * U = V at hV
  obtain ⟨f, n, hf, i, hfi⟩ := unit_numerator U hU
  obtain ⟨g, m, hg, j, hgj⟩ := unit_numerator V hV
  refine obstruction_of_leading_coefficients h (u := f.leadingCoeff) (v := g.leadingCoeff)
    ?_ ((hP.pow i).isUnit_leadingCoeff_of_dvd hfi)
    ((hP.pow j).isUnit_leadingCoeff_of_dvd hgj) ?_ ?_
    (clear_denominators hP.ne_zero hf hg hVdef)
  all_goals simp [leadingCoeff_mul, (hP.pow _).leadingCoeff]

end D5.S3.Factorization.RomanivClear
