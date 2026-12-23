/- GID: D5/S0/Certificates/Polynomials/GreenfieldCBRefutation
   generality: I
   mirror-B: D5/B/S0/Certificates/Polynomials/GreenfieldCBRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: [mathlib/module/Mathlib.Algebra.MvPolynomial.Equiv, mathlib/module/Mathlib.Algebra.Polynomial.Monic, mathlib/module/Mathlib.Data.Nat.Factorization.Basic]
   utility: kind=certified-instance; basis=refutes=gid:D5/S0/Certificates/Polynomials/GreenfieldCBRefutation.claim; result=D5/S0/Certificates/Polynomials/GreenfieldCBRefutation.result; claim=D5/S0/Certificates/Polynomials/GreenfieldCBRefutation.claim
   digest: Refutes Greenfield–Greenfield Conjecture 1 with the polynomial n² + 2. -/

import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.Certificates.Polynomials.GreenfieldCBRefutation

/-- A pairing of the first `2*k` terms, indexed by `i+1` for `i < 2*k`.
The partner map exchanges the two entries of each pair. -/
def CBAt (f : ℕ → ℤ) (k : ℕ) : Prop :=
  ∃ partner : ℕ → ℕ, ∀ i < 2 * k,
    partner i < 2 * k ∧ partner (partner i) = i ∧ partner i ≠ i ∧
      Nat.Prime ((f (i + 1) + f (partner i + 1)).toNat)

/-- Definition 2 of Greenfield–Greenfield. -/
def EventuallyCB (f : ℕ → ℤ) : Prop :=
  ∃ K : ℕ, ∀ k > K, CBAt f k

noncomputable def pairSum (f : Polynomial ℤ) : MvPolynomial (Fin 2) ℤ :=
  Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 0) f +
    Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 1) f

/-- The nonnegative gcd of the coefficients, computed on the nonzero support. -/
noncomputable def coefficientGCD (p : MvPolynomial (Fin 2) ℤ) : ℕ :=
  p.support.gcd fun m => (p.coeff m).natAbs

/-- The full equivalence in Conjecture 1, using irreducibility in `ℤ[x,y]`. -/
def claim : Prop :=
  ∀ f : Polynomial ℤ, (∀ n : ℕ, 0 < n → 0 < f.eval (n : ℤ)) →
    (EventuallyCB (fun n => f.eval (n : ℤ)) ↔
      Irreducible (pairSum f) ∧ coefficientGCD (pairSum f) = 1)

noncomputable def counterexample : Polynomial ℤ :=
  Polynomial.X ^ 2 + Polynomial.C 2

private theorem counterexample_eval (n : ℕ) :
    counterexample.eval (n : ℤ) = (n : ℤ) ^ 2 + 2 := by
  simp [counterexample]

private noncomputable def twoSquaresPlusFour (R : Type*) [CommRing R] :
    MvPolynomial (Fin 2) R :=
  MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + MvPolynomial.C 4

private theorem counterexample_pairSum :
    pairSum counterexample = MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + MvPolynomial.C 4 := by
  simp [pairSum, counterexample]
  ring

private theorem twoSquaresPlusFour_irreducible (R : Type*) [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] : Irreducible (twoSquaresPlusFour R) := by
  let e := MvPolynomial.finSuccEquiv R 1
  let c : MvPolynomial (Fin 1) R := MvPolynomial.X 0 ^ 2 + MvPolynomial.C 4
  have he : e (twoSquaresPlusFour R) = Polynomial.X ^ 2 + Polynomial.C c := by
    have hx : e (MvPolynomial.X 0) = Polynomial.X := MvPolynomial.finSuccEquiv_X_zero
    have hy : e (MvPolynomial.X 1) = Polynomial.C (MvPolynomial.X 0) :=
      MvPolynomial.finSuccEquiv_X_succ (j := (0 : Fin 1))
    have hc : e (MvPolynomial.C 4) = Polynomial.C (MvPolynomial.C 4) := by
      simp only [e, MvPolynomial.finSuccEquiv_apply, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
    rw [twoSquaresPlusFour, map_add, map_add, map_pow, map_pow, hx, hy, hc,
      ← Polynomial.C_pow, add_assoc, ← Polynomial.C_add]
  apply (MulEquiv.irreducible_iff e).mp
  rw [he]
  have hm : (Polynomial.X ^ 2 + Polynomial.C c).Monic :=
    Polynomial.monic_X_pow_add_C c (by decide)
  have hd : (Polynomial.X ^ 2 + Polynomial.C c).natDegree = 2 :=
    Polynomial.natDegree_X_pow_add_C
  -- A factorization would specialize at y = 0 to opposite constants with product 4.
  by_contra h
  obtain ⟨a, b, hab, hsum⟩ := (hm.not_irreducible_iff_exists_add_mul_eq_coeff hd).mp h
  have hab' : c = a * b := by simpa [Polynomial.coeff_X_pow] using hab
  have hsum' : 0 = a + b := by simpa [Polynomial.coeff_X_pow, Polynomial.coeff_C] using hsum
  let ev : MvPolynomial (Fin 1) R →+* R := MvPolynomial.eval fun _ => 0
  have hprod : (4 : R) = ev a * ev b := by
    simpa [ev, c] using congrArg ev hab'
  have hadd : 0 = ev a + ev b := by
    simpa using congrArg ev hsum'
  have hb : ev b = -ev a := by linarith
  rw [hb] at hprod
  nlinarith [sq_nonneg (ev a)]

private theorem counterexample_irreducible : Irreducible (pairSum counterexample) := by
  rw [counterexample_pairSum]
  exact twoSquaresPlusFour_irreducible ℤ

private theorem counterexample_coefficientGCD : coefficientGCD (pairSum counterexample) = 1 := by
  let m : Fin 2 →₀ ℕ := Finsupp.single 0 2
  have hcoeff : (pairSum counterexample).coeff m = 1 := by
    have hm1 : Finsupp.single (1 : Fin 2) 2 ≠ m := by
      intro h
      have := congrArg (fun p : Fin 2 →₀ ℕ => p 0) h
      simp [m] at this
    rw [counterexample_pairSum]
    simp [MvPolynomial.coeff_X_pow, m, hm1]
  have hmem : m ∈ (pairSum counterexample).support := by
    simp [MvPolynomial.mem_support_iff, hcoeff]
  have hdvd := Finset.gcd_dvd (f := fun u => ((pairSum counterexample).coeff u).natAbs) hmem
  rw [hcoeff] at hdvd
  exact Nat.dvd_one.mp hdvd

private theorem three_dvd_square_add_two {n : ℕ} (h : ¬ 3 ∣ n) : 3 ∣ n ^ 2 + 2 := by
  rw [Nat.dvd_iff_mod_eq_zero] at h ⊢
  rw [Nat.add_mod, Nat.pow_mod]
  have hr : n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hr with hr | hr <;> simp [hr]

private theorem counterexample_prime_sum_not_both {i j : ℕ}
    (hp : Nat.Prime ((counterexample.eval ((i + 1 : ℕ) : ℤ) +
      counterexample.eval ((j + 1 : ℕ) : ℤ)).toNat))
    (hi : ¬ 3 ∣ i + 1) : 3 ∣ j + 1 := by
  by_contra hj
  have hdvd := Nat.dvd_add (three_dvd_square_add_two hi) (three_dvd_square_add_two hj)
  have heval : (counterexample.eval ((i + 1 : ℕ) : ℤ) +
      counterexample.eval ((j + 1 : ℕ) : ℤ)).toNat =
        ((i + 1) ^ 2 + 2) + ((j + 1) ^ 2 + 2) := by
    rw [counterexample_eval, counterexample_eval, ← Int.natCast_pow, ← Int.natCast_pow]
    exact_mod_cast Int.toNat_natCast (((i + 1) ^ 2 + 2) + ((j + 1) ^ 2 + 2))
  rw [heval] at hp
  rcases (Nat.dvd_prime hp).mp hdvd with h | h
  · omega
  · omega

private theorem counterexample_no_prefix (k : ℕ) (hk : 0 < k) :
    ¬ CBAt (fun n => counterexample.eval (n : ℤ)) k := by
  rintro ⟨partner, hp⟩
  let multiples := (Finset.range (2 * k)).filter fun i => 3 ∣ i + 1
  let nonmultiples := (Finset.range (2 * k)).filter fun i => ¬ 3 ∣ i + 1
  have hcard : multiples.card = 2 * k / 3 := Nat.card_multiples _ _
  have hsum : multiples.card + nonmultiples.card = 2 * k := by
    simpa only [multiples, nonmultiples, Finset.card_range] using
      Finset.card_filter_add_card_filter_not (s := Finset.range (2 * k)) (p := fun i => 3 ∣ i + 1)
  have hle : nonmultiples.card ≤ multiples.card := by
    -- Every nonmultiple would have to be paired with a distinct multiple.
    apply Finset.card_le_card_of_injOn partner
    · intro i hi
      have hi' := Finset.mem_filter.mp hi
      have hpair := hp i (Finset.mem_range.mp hi'.1)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hpair.1, counterexample_prime_sum_not_both hpair.2.2.2 hi'.2⟩
    · intro i hi j hj hij
      have hindex {a} (ha : a ∈ nonmultiples) : a < 2 * k :=
        Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      calc
        i = partner (partner i) := (hp i (hindex hi)).2.1.symm
        _ = partner (partner j) := congrArg partner hij
        _ = j := (hp j (hindex hj)).2.1
  omega

private theorem counterexample_not_eventuallyCB :
    ¬ EventuallyCB (fun n => counterexample.eval (n : ℤ)) := by
  rintro ⟨K, hK⟩
  exact counterexample_no_prefix (K + 1) (Nat.succ_pos K) (hK _ (Nat.lt_succ_self K))

/-- The published equivalence fails for the polynomial `X ^ 2 + 2`. -/
theorem result : ¬ claim := by
  intro h
  have hpos (n : ℕ) (_ : 0 < n) : 0 < counterexample.eval (n : ℤ) := by
    rw [counterexample_eval]
    positivity
  exact counterexample_not_eventuallyCB
    ((h counterexample hpos).mpr ⟨counterexample_irreducible, counterexample_coefficientGCD⟩)

end D5.S0.Certificates.Polynomials.GreenfieldCBRefutation
