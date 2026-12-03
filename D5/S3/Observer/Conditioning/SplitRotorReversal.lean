/- GID: D5/S3/Observer/Conditioning/SplitRotorReversal
   generality: G
   mirror-B: D5/B/S3/Observer/Conditioning/SplitRotorReversal
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: One unsigned throat reading determines all signed split Gaussian rotor counts up to their simultaneous reversal. -/
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.RingTheory.Multiplicity
import Mathlib.Tactic

noncomputable section
open scoped BigOperators ComplexConjugate
namespace D5.S3.Observer.Conditioning.SplitRotorReversal

/-- Gaussian factors in both orientations belong to distinct prime classes. -/
structure Split {k : ℕ} (π : Fin k → GaussianInt) : Prop where
  prime : ∀ i, Prime (π i)
  distinct : ∀ i j, i ≠ j → ¬Associated (π i) (π j)
  across : ∀ i j, ¬Associated (π i) (star (π j))

private theorem Split.conjugatePrime {k : ℕ} {π : Fin k → GaussianInt} (h : Split π)
    (i : Fin k) : Prime (star (π i)) :=
  (MulEquiv.prime_iff (starRingAut : RingAut GaussianInt)).2 (h.prime i)

/-- The oriented Gaussian numerator used to compare two phase fractions. -/
def code {k : ℕ} (π : Fin k → GaussianInt) (n : Fin k → ℤ) : GaussianInt :=
  ∏ j, (π j) ^ (n j).toNat * (star (π j)) ^ (-n j).toNat

/-- Complex phase of the product of the Gaussian prime/conjugate rotors. -/
def phase {k : ℕ} (π : Fin k → GaussianInt) (n : Fin k → ℤ) : ℂ :=
  (code π n : ℂ) / (code π (-n) : ℂ)

/-- Unsigned throat reading of the two real plane components. -/
def throat {k : ℕ} (π : Fin k → GaussianInt) (n : Fin k → ℤ) : ℝ :=
  1/2 + |(phase π n).re * (phase π n).im|

private theorem code_ne {k : ℕ} {π : Fin k → GaussianInt} (h : Split π) (n : Fin k → ℤ) :
    code π n ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => mul_ne_zero
      (pow_ne_zero _ (h.prime j).ne_zero) (pow_ne_zero _ (h.conjugatePrime j).ne_zero)

private theorem star_code {k : ℕ} (π : Fin k → GaussianInt) (n : Fin k → ℤ) :
    star (code π n) = code π (-n) := by
  simp [code, star_prod, mul_comm]

private theorem conjugate_phase {k : ℕ} (π : Fin k → GaussianInt) (n : Fin k → ℤ) :
    conj (phase π n) = phase π (-n) := by
  simp only [phase, map_div₀, ← GaussianInt.toComplex_star, star_code]

private theorem phase_norm {k : ℕ} {π : Fin k → GaussianInt} (h : Split π) (n : Fin k → ℤ) :
    Complex.normSq (phase π n) = 1 := by
  rw [phase, ← star_code, GaussianInt.toComplex_star, Complex.normSq_div, Complex.normSq_conj]
  exact div_self (Complex.normSq_eq_zero.not.mpr (GaussianInt.toComplex_eq_zero.not.mpr (code_ne h n)))

private theorem fourth_real (z : ℂ) (hz : Complex.normSq z = 1) :
    (z^4).re = 1 - 8*(z.re*z.im)^2 := by
  have hn : z.re*z.re + z.im*z.im = 1 := hz
  simp only [show 4=2+2 by decide, pow_add, pow_two, Complex.mul_re, Complex.mul_im]
  nlinarith only [congrArg (fun x : ℝ => x*x) hn]

private theorem fourth_eq {z w : ℂ} (hz : Complex.normSq z=1) (hw : Complex.normSq w=1)
    (hh : |z.re*z.im| = |w.re*w.im|) : z^4=w^4 ∨ z^4=conj (w^4) := by
  have hs : (z.re*z.im)^2=(w.re*w.im)^2 := by
    exact (sq_eq_sq_iff_abs_eq_abs _ _).mpr hh
  have hr : (z^4).re=(w^4).re := by rw [fourth_real z hz, fourth_real w hw, hs]
  have zn : Complex.normSq (z^4)=1 := by simp [map_pow,hz]
  have wn : Complex.normSq (w^4)=1 := by simp [map_pow,hw]
  change (z^4).re*(z^4).re+(z^4).im*(z^4).im=1 at zn
  change (w^4).re*(w^4).re+(w^4).im*(w^4).im=1 at wn
  rw [hr] at zn
  have hi : ((z^4).im)^2=((w^4).im)^2 := by nlinarith only [zn,wn]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hi with h | h
  · exact Or.inl (Complex.ext hr h)
  · exact Or.inr (Complex.ext hr h)

private theorem code_order {k : ℕ} {π : Fin k → GaussianInt} (h : Split π)
    (n : Fin k → ℤ) (i : Fin k) : emultiplicity (π i) (code π n) = (n i).toNat := by
  classical
  rw [code, Finset.emultiplicity_prod (h.prime i), Finset.sum_eq_single i]
  · rw [emultiplicity_mul (h.prime i), emultiplicity_pow_self_of_prime (h.prime i),
      emultiplicity_pow (h.prime i), emultiplicity_eq_zero.mpr
        (fun d => h.across i i ((h.prime i).irreducible.dvd_irreducible_iff_associated
          (h.conjugatePrime i).irreducible |>.mp d))]
    simp
  · intro j _ hj
    have h₁ : ¬π i ∣ π j := fun d => h.distinct i j (Ne.symm hj)
      (((h.prime i).irreducible.dvd_irreducible_iff_associated (h.prime j).irreducible).mp d)
    have h₂ : ¬π i ∣ star (π j) := fun d => h.across i j
      (((h.prime i).irreducible.dvd_irreducible_iff_associated (h.conjugatePrime j).irreducible).mp d)
    rw [emultiplicity_mul (h.prime i), emultiplicity_pow (h.prime i),
      emultiplicity_pow (h.prime i), emultiplicity_eq_zero.mpr h₁, emultiplicity_eq_zero.mpr h₂]
    simp
  · simp

private theorem fourth_injective {k : ℕ} {π : Fin k → GaussianInt} (h : Split π)
    {n m : Fin k → ℤ} (heq : phase π n ^ 4 = phase π m ^ 4) : n=m := by
  simp only [phase,div_pow] at heq
  have nd (a : Fin k → ℤ) : (code π a : ℂ)^4 ≠ 0 :=
    pow_ne_zero _ (GaussianInt.toComplex_eq_zero.not.mpr (code_ne h a))
  have cross := (div_eq_div_iff (nd (-n)) (nd (-m))).mp heq
  have cg : code π n ^ 4 * code π (-m) ^ 4 = code π m ^ 4 * code π (-n) ^ 4 := by
    apply GaussianInt.toComplex_injective
    simpa only [map_mul,map_pow] using cross
  funext i
  have hv := congrArg (emultiplicity (π i)) cg
  simp only [emultiplicity_mul (h.prime i), emultiplicity_pow (h.prime i),
    code_order h, Pi.neg_apply] at hv
  have hv' : 4*(n i).toNat + 4*(-m i).toNat = 4*(m i).toNat + 4*(-n i).toNat := by exact_mod_cast hv
  omega

/-- A finite list of Gaussian elements together with its length. -/
abbrev Menu := Σ k : ℕ, Fin k → GaussianInt

/-- The observation with its finite menu supplied as a parameter. -/
def reading (menu : Menu) (n : Fin menu.1 → ℤ) : ℝ := throat menu.2 n

/-- Exactly the two globally reversed signed count vectors have the same throat
reading for a menu of separated oriented Gaussian prime classes. -/
theorem same_throat_iff (menu : Menu) (n m : Fin menu.1 → ℤ) (h : Split menu.2) :
    reading menu n=reading menu m ↔ n=m ∨ n= -m := by
  obtain ⟨k,π⟩ := menu
  change throat π n=throat π m ↔ n=m ∨ n= -m
  constructor
  · intro he
    rcases fourth_eq (phase_norm h n) (phase_norm h m) (add_left_cancel he) with one | two
    · exact Or.inl (fourth_injective h one)
    · rw [map_pow,conjugate_phase] at two
      exact Or.inr (fourth_injective h two)
  · rintro (rfl | rfl)
    · rfl
    · simp [throat, ← conjugate_phase π m]

end D5.S3.Observer.Conditioning.SplitRotorReversal
