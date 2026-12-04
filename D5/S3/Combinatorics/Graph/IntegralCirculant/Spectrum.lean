/- GID: D5/S3/Combinatorics/Graph/IntegralCirculant/Spectrum
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/IntegralCirculant/Spectrum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The adjacency-root multiset has a totient-weighted integer Ramanujan expansion. -/

import D5.S3.Arith.RoldanCirculantEnergyP2Q3
import Mathlib.Data.Nat.Factorization.Divisors
import Mathlib.Data.Finset.NatDivisors
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

noncomputable section
open Finset Matrix Polynomial
open scoped BigOperators

namespace SoSpectral
open D5.S3.Arith.RoldanCirculantEnergyP2Q3 D5.S3.Analytic.Certified.FiniteRamanujanDivisorIdentity

/-- Ordinary adjacency spectrum, with the algebraic multiplicities of the real roots. -/
def ordinarySpectrum (n : ℕ) (D : Finset ℕ) : Multiset ℝ :=
  (adjacency n D).charpoly.roots

def ramanujanValue (n : ℕ) (D : Finset ℕ) (k : ℕ) : ℝ :=
  (∑ d ∈ D, ramanujanSum (n / d) k).re

private theorem ramanujanValue_gcd (n : ℕ) [NeZero n] (D : Finset ℕ)
    (hD : D ⊆ n.divisors) (k : ℕ) :
    ramanujanValue n D k = ramanujanValue n D (n.gcd k) := by
  unfold ramanujanValue
  congr 1
  apply Finset.sum_congr rfl
  intro d hd
  have hdn := Nat.dvd_of_mem_divisors (hD hd)
  have hd0 := Nat.pos_of_mem_divisors (hD hd)
  exact D5.S3.Arith.RoldanCirculantEnergyP2Q3.ramanujan_gcd_of_dvd (n / d) n k
    (Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) hdn) hd0) (Nat.div_dvd_of_dvd hdn)

/-- A Fourier term for every frequency, including repeated eigenvalues. -/
private theorem ordinarySpectrum_fourier (n : ℕ) [NeZero n] (D : Finset ℕ)
    (hD : D ⊆ n.divisors) :
    ordinarySpectrum n D =
      ∑ j : ZMod n, ({ramanujanValue n D j.val} : Multiset ℝ) := by
  let b : ZMod n → ℝ := fun k => if n.gcd k.val ∈ D then 1 else 0
  have hcp : (adjacency n D).charpoly =
      ∏ j : ZMod n, (X - C (ramanujanValue n D j.val)) := by
    rw [D5.S3.Arith.RoldanCirculantEnergyP2Q3.adjacency_reindex, Matrix.charpoly_reindex,
      D5.S3.Quantum.Matrix.CirculantCharpoly.real_circulant_charpoly n b (D5.S3.Arith.RoldanCirculantEnergyP2Q3.gcdRow_even n D)]
    apply Finset.prod_congr rfl
    intro j _
    rw [show ZMod.dft (fun k => (b k : ℂ)) j =
      ∑ d ∈ D, ramanujanSum (n / d) j.val from gcdRow_dft_ramanujan n D hD j]
    rfl
  unfold ordinarySpectrum
  rw [hcp]
  have hr := Polynomial.roots_multiset_prod_X_sub_C
    ((Finset.univ : Finset (ZMod n)).val.map (fun j => ramanujanValue n D j.val))
  simpa only [Finset.prod, Finset.sum, Multiset.map_map, Function.comp_def] using
    hr.trans (Multiset.sum_map_singleton _).symm

/-- The Ramanujan sum spectrum grouped by frequency gcd. Every class contributes its
totient multiplicity, including classes that give the same eigenvalue. -/
theorem ordinarySpectrum_divisors (n : ℕ) [NeZero n] (D : Finset ℕ)
    (hD : D ⊆ n.divisors) :
    ordinarySpectrum n D =
      ∑ g ∈ n.divisors, (Nat.totient (n / g)) • ({ramanujanValue n D g} : Multiset ℝ) := by
  rw [ordinarySpectrum_fourier n D hD]
  let f : ℕ → Multiset ℝ := fun i => {ramanujanValue n D (n.gcd i)}
  calc
    _ = ∑ j : ZMod n, f j.val := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [f, ramanujanValue_gcd n D hD j.val]
    _ = ∑ j : Fin n, f j.val := by
      exact (Fintype.sum_equiv (ZMod.finEquiv n).toEquiv _ _ (fun j => by
        change f j.val = f (ZMod.finEquiv n j).val
        rw [D5.S3.ConceptDynamics.Coding.CountedOrderTypeGyration.finEquiv_eq_natCast, ZMod.val_natCast_of_lt j.isLt])).symm
    _ = ∑ j ∈ range n, f j := Fin.sum_univ_eq_sum_range f n
    _ = _ := by
      have hg (j : ℕ) (_ : j ∈ range n) : n.gcd j ∈ n.divisors :=
        Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, NeZero.ne n⟩
      rw [← sum_fiberwise_of_maps_to hg f]
      apply Finset.sum_congr rfl
      intro g hg
      rw [Nat.totient_div_of_dvd (Nat.dvd_of_mem_divisors hg), ← Finset.sum_const]
      apply Finset.sum_congr rfl
      intro j hj
      simp only [f, (mem_filter.mp hj).2]

end SoSpectral

noncomputable section
open Finset
open scoped BigOperators Pointwise
namespace SoSpectral
open D5.S3.Analytic.Certified.FiniteRamanujanDivisorIdentity D5.S3.Arith.Robin.ForwardKernel.PrimeMomentTransfer.FiniteSieve.RamanujanSums D5.S3.Arith.RoldanCirculantEnergyP2Q3

/-- Reindex a divisor sum on a coprime product by the two divisor coordinates. -/
theorem sum_divisors_coprime {α : Type*} [AddCommMonoid α] {m n : ℕ}
    (h : m.Coprime n) (f : ℕ → α) :
    (∑ d ∈ (m * n).divisors, f d) =
      ∑ i ∈ m.divisors, ∑ j ∈ n.divisors, f (i * j) := by
  rw [Nat.divisors_mul, Finset.mul_def, Finset.sum_image h.mul_injOn_divisors,
    Finset.sum_product' (f := fun i j => f (i * j))]

/-- In a coprime product, each Ramanujan factor sees only its own frequency coordinate. -/
theorem ramanujan_coprime_tensor {m n u v i j : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmn : m.Coprime n) (hu : u ∣ m) (hv : v ∣ n) (hi : i ∣ m) (hj : j ∣ n) :
    ramanujanSum (u * v) (i * j) = ramanujanSum u i * ramanujanSum v j := by
  rw [ramanujan_multiplicative _ _ _ (hmn.of_dvd hu hv),
    ramanujan_gcd_of_dvd u u (i * j) (Nat.pos_of_dvd_of_pos hu hm) (dvd_refl _),
    ramanujan_gcd_of_dvd v v (i * j) (Nat.pos_of_dvd_of_pos hv hn) (dvd_refl _)]
  have h₁ : u.gcd (i * j) = u.gcd i := by
    simpa [Nat.gcd_comm, Nat.mul_comm] using (hmn.of_dvd hu hj).symm.gcd_mul_left_cancel i
  have h₂ : v.gcd (i * j) = v.gcd j := by
    simpa [Nat.gcd_comm] using (hmn.of_dvd hi hv).gcd_mul_left_cancel j
  rw [h₁, h₂,
    ← ramanujan_gcd_of_dvd u u i (Nat.pos_of_dvd_of_pos hu hm) (dvd_refl _),
    ← ramanujan_gcd_of_dvd v v j (Nat.pos_of_dvd_of_pos hv hn) (dvd_refl _)]

theorem ramanujanValue_eq_sum (n : ℕ) (D : Finset ℕ) (hD : D ⊆ n.divisors)
    (k : ℕ) :
    ramanujanValue n D k =
      (∑ d ∈ n.divisors, if d ∈ D then ramanujanSum (n / d) k else 0).re := by
  unfold ramanujanValue
  congr 1
  rw [← Finset.sum_filter]
  have hs : n.divisors.filter (· ∈ D) = D := by
    ext d
    simp only [mem_filter]
    exact ⟨And.right, fun hd => ⟨hD hd, hd⟩⟩
  rw [hs]

/-- Ordinary spectrum of every divisor-selected circulant of coprime product order.
The eigenvalues use tensor-product entries, and the frequencies use product weights. -/
theorem ordinarySpectrum_coprime_tensor (m n : ℕ) [NeZero (m * n)]
    (hmn : m.Coprime n) (D : Finset ℕ) (hD : D ⊆ (m * n).divisors) :
    ordinarySpectrum (m * n) D =
      ∑ i ∈ m.divisors, ∑ j ∈ n.divisors,
        (Nat.totient (m / i) * Nat.totient (n / j)) •
          ({(∑ a ∈ m.divisors, ∑ b ∈ n.divisors, if a * b ∈ D then
              ramanujanSum (m / a) i * ramanujanSum (n / b) j else 0).re} : Multiset ℝ) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (fun h => NeZero.ne (m * n) (by simp [h]))
  have hn : 0 < n := Nat.pos_of_ne_zero (fun h => NeZero.ne (m * n) (by simp [h]))
  rw [ordinarySpectrum_divisors (m * n) D hD, sum_divisors_coprime hmn]
  apply sum_congr rfl
  intro i hi
  have hi' := Nat.dvd_of_mem_divisors hi
  apply sum_congr rfl
  intro j hj
  have hj' := Nat.dvd_of_mem_divisors hj
  rw [← Nat.div_mul_div_comm hi' hj',
    Nat.totient_mul (hmn.of_dvd (Nat.div_dvd_of_dvd hi') (Nat.div_dvd_of_dvd hj')),
    ramanujanValue_eq_sum _ _ hD, sum_divisors_coprime hmn]
  congr 3
  apply sum_congr rfl
  intro a ha
  have ha' := Nat.dvd_of_mem_divisors ha
  apply sum_congr rfl
  intro b hb
  have hb' := Nat.dvd_of_mem_divisors hb
  rw [← Nat.div_mul_div_comm ha' hb',
    ramanujan_coprime_tensor hm hn hmn (Nat.div_dvd_of_dvd ha')
      (Nat.div_dvd_of_dvd hb') hi' hj']

end SoSpectral

open Finset Matrix Polynomial
open scoped BigOperators ArithmeticFunction.Moebius ArithmeticFunction.zeta
namespace SoSpectral
open D5.S3.Analytic.Certified.FiniteRamanujanDivisorIdentity D5.S3.Arith.RoldanCirculantEnergyP2Q3

def intRam (m g : ℕ) : ℤ :=
  ∑ xy ∈ m.divisorsAntidiagonal, μ xy.1 * (if xy.2 ∣ g then (xy.2 : ℤ) else 0)

theorem intRam_cast {m : ℕ} (hm : 0 < m) (g : ℕ) :
    (intRam m g : ℂ) = ramanujanSum m g := by
  have h := ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp
    (fun d hd => sum_ramanujanSum_divisors d g hd)
  push_cast [intRam]
  exact h m hm

def intValue (n : ℕ) (D : Finset ℕ) (g : ℕ) : ℤ :=
  ∑ d ∈ D, intRam (n / d) g

def intSpectrum (n : ℕ) (D : Finset ℕ) : Multiset ℤ :=
  ∑ g ∈ n.divisors, (Nat.totient (n / g)) • ({intValue n D g} : Multiset ℤ)

private def castHom : Multiset ℤ →+ Multiset ℝ where
  toFun := Multiset.map (Int.cast (R := ℝ))
  map_zero' := Multiset.map_zero _
  map_add' := Multiset.map_add _

theorem intValue_cast {n : ℕ} (hn : 0 < n) (D : Finset ℕ) (hD : D ⊆ n.divisors) (g : ℕ) :
    (intValue n D g : ℝ) = ramanujanValue n D g := by
  have h : (intValue n D g : ℂ) = ∑ d ∈ D, ramanujanSum (n / d) g := by
    push_cast [intValue]
    apply sum_congr rfl
    intro d hd
    rw [intRam_cast (Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors (hD hd)))
      (Nat.pos_of_mem_divisors (hD hd)))]
  simpa [ramanujanValue] using congrArg Complex.re h

theorem ordinarySpectrum_eq_intSpectrum {n : ℕ} (hn : 0 < n) (D : Finset ℕ)
    (hD : D ⊆ n.divisors) :
    ordinarySpectrum n D = (intSpectrum n D).map (Int.cast (R := ℝ)) := by
  let : NeZero n := ⟨hn.ne'⟩
  rw [ordinarySpectrum_divisors n D hD]
  change _ = castHom (intSpectrum n D)
  rw [intSpectrum, map_sum]
  apply sum_congr rfl
  intro g hg
  rw [map_nsmul]
  change _ = _ • (Multiset.map (Int.cast (R := ℝ)) ({intValue n D g} : Multiset ℤ))
  rw [Multiset.map_singleton, intValue_cast hn D hD]

theorem intRam_le_totient {u : ℕ} (hu : 0 < u) (g : ℕ) :
    intRam u g ≤ u.totient := by
  have h : (intRam u g : ℝ) ≤ (u.totient : ℝ) := by
    have he := congrArg Complex.re (intRam_cast hu g)
    rw [Complex.intCast_re] at he
    rw [he, ramanujanSum, Complex.re_sum, Nat.totient_eq_card_coprime]
    calc
      _ ≤ ∑ _a ∈ (range u).filter (fun a => a.Coprime u), (1 : ℝ) := by
        apply sum_le_sum
        intro a ha
        refine (Complex.re_le_norm _).trans_eq ?_
        have he : (2 * ↑Real.pi * Complex.I * ((a : ℂ) * g / u)) =
            ((2 * Real.pi * a * g / u : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [he, Complex.norm_exp_ofReal_mul_I]
      _ = _ := by simp [Nat.coprime_comm]
  exact_mod_cast h

theorem intRam_at_multiple {u g : ℕ} (hu : 0 < u) (hg : u ∣ g) :
    intRam u g = u.totient := by
  have he := intRam_cast hu g
  rw [ramanujan_gcd_of_dvd u u g hu (dvd_refl _), Nat.gcd_eq_left hg,
    ← show ramanujanSum u 0 = ramanujanSum u u by
      simpa only [Nat.gcd_zero_right] using ramanujan_gcd_of_dvd u u 0 hu (dvd_refl _)] at he
  rw [ramanujanSum] at he
  rw [Nat.totient_eq_card_coprime]
  have he' := congrArg Complex.re he
  simp only [Complex.intCast_re, Nat.cast_zero, mul_zero, zero_div,
    Complex.exp_zero, sum_const, nsmul_eq_mul, mul_one] at he'
  simp_rw [Nat.coprime_comm] at he'
  exact_mod_cast he'

def rowDegree (n : ℕ) (D : Finset ℕ) : ℤ :=
  ∑ d ∈ D, (Nat.totient (n / d) : ℤ)

theorem intValue_bounds {n : ℕ} (hn : 0 < n) (D : Finset ℕ) (hD : D ⊆ n.divisors) (g : ℕ) :
    rowDegree n D - n ≤ intValue n D g ∧ intValue n D g ≤ rowDegree n D := by
  have hle (S : Finset ℕ) (hS : S ⊆ n.divisors) : intValue n S g ≤ rowDegree n S := by
    apply sum_le_sum
    intro d hd
    exact intRam_le_totient (Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors (hS hd)))
      (Nat.pos_of_mem_divisors (hS hd))) g
  refine ⟨?_, hle D hD⟩
  have htotal : 0 ≤ intValue n n.divisors g := by
    unfold intValue
    rw [Nat.sum_div_divisors n (fun d => intRam d g)]
    have h : ((∑ d ∈ n.divisors, intRam d g : ℤ) : ℂ) = ∑ d ∈ n.divisors, ramanujanSum d g := by
      push_cast
      apply sum_congr rfl
      intro d hd
      exact intRam_cast (Nat.pos_of_mem_divisors hd) _
    rw [sum_ramanujanSum_divisors n g hn] at h
    by_cases hn' : n ∣ g
    · simp only [hn', ite_true] at h
      have he : (∑ d ∈ n.divisors, intRam d g) = (n : ℤ) := by exact_mod_cast h
      rw [he]
      positivity
    · simp only [hn', ite_false] at h
      have he : (∑ d ∈ n.divisors, intRam d g) = 0 := by exact_mod_cast h
      rw [he]
  have hdeg : rowDegree n n.divisors = n := by
    unfold rowDegree
    rw [Nat.sum_div_divisors n (fun d => (d.totient : ℤ)), ← Nat.cast_sum, Nat.sum_totient]
  have hc := hle (n.divisors \ D) (sdiff_subset)
  have ha : intValue n (n.divisors \ D) g + intValue n D g = intValue n n.divisors g :=
    sum_sdiff hD
  have hb : rowDegree n (n.divisors \ D) + rowDegree n D = rowDegree n n.divisors :=
    sum_sdiff hD
  omega

theorem rowDegree_nonneg_le {n : ℕ} (D : Finset ℕ) (hD : D ⊆ n.divisors) :
    0 ≤ rowDegree n D ∧ rowDegree n D ≤ n := by
  have hsum : rowDegree n n.divisors = n := by
    unfold rowDegree
    rw [Nat.sum_div_divisors n (fun d => (d.totient : ℤ)), ← Nat.cast_sum, Nat.sum_totient]
  constructor
  · exact sum_nonneg (fun d _ => by positivity)
  · rw [← hsum]
    exact sum_le_sum_of_subset_of_nonneg hD (fun d _ _ => by positivity)

theorem intValue_top {n : ℕ} (hn : 0 < n) (D : Finset ℕ) (hD : D ⊆ n.divisors) :
    intValue n D n = rowDegree n D := by
  apply sum_congr rfl
  intro d hd
  have hdn := Nat.dvd_of_mem_divisors (hD hd)
  exact intRam_at_multiple (Nat.div_pos (Nat.le_of_dvd hn hdn) (Nat.pos_of_mem_divisors (hD hd)))
    (Nat.div_dvd_of_dvd hdn)

end SoSpectral

open Finset
open scoped BigOperators Pointwise
namespace SoSpectral

def spectrumInjective (n : ℕ) : Prop :=
  ∀ ⦃D E : Finset ℕ⦄, D ⊆ n.properDivisors → E ⊆ n.properDivisors →
    ordinarySpectrum n D = ordinarySpectrum n E → D = E

theorem proper_subset_divisors {n : ℕ} (hn : 0 < n) :
    n.properDivisors ⊆ n.divisors :=
  fun _ hd => Nat.mem_divisors.mpr ⟨(Nat.mem_properDivisors.mp hd).1, hn.ne'⟩

def divisorSlice (m : ℕ) (D : Finset ℕ) (b : ℕ) : Finset ℕ :=
  m.divisors.filter (fun a => a * b ∈ D)

theorem intRam_tensor {m n u v i j : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmn : m.Coprime n) (hu : u ∣ m) (hv : v ∣ n) (hi : i ∣ m) (hj : j ∣ n) :
    intRam (u * v) (i * j) = intRam u i * intRam v j := by
  have hu' := Nat.pos_of_dvd_of_pos hu hm
  have hv' := Nat.pos_of_dvd_of_pos hv hn
  have h := ramanujan_coprime_tensor hm hn hmn hu hv hi hj
  rw [← intRam_cast (mul_pos hu' hv'), ← intRam_cast hu', ← intRam_cast hv', ← Int.cast_mul] at h
  exact_mod_cast h

theorem intValue_tensor {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : m.Coprime n)
    (D : Finset ℕ) (hD : D ⊆ (m * n).divisors) {i j : ℕ} (hi : i ∣ m) (hj : j ∣ n) :
    intValue (m * n) D (i * j) =
      ∑ b ∈ n.divisors, intRam (n / b) j * intValue m (divisorSlice m D b) i := by
  have hd : ((m * n).divisors.filter (· ∈ D)) = D := by
    ext d
    exact mem_filter.trans ⟨And.right, fun h => ⟨hD h, h⟩⟩
  unfold intValue
  conv_lhs => rw [← hd, sum_filter, sum_divisors_coprime hmn, sum_comm]
  apply sum_congr rfl
  intro b hb
  rw [divisorSlice, sum_filter, mul_sum]
  apply sum_congr rfl
  intro a ha
  split_ifs with hab
  · have ha' := Nat.dvd_of_mem_divisors ha
    have hb' := Nat.dvd_of_mem_divisors hb
    rw [← Nat.div_mul_div_comm ha' hb', intRam_tensor hm hn hmn
      (Nat.div_dvd_of_dvd ha') (Nat.div_dvd_of_dvd hb') hi hj, mul_comm]
  · simp

def tensorLayer (m n : ℕ) (D : Finset ℕ) (j : ℕ) : Multiset ℤ :=
  ∑ i ∈ m.divisors, Nat.totient (m / i) •
    ({intValue (m * n) D (i * j)} : Multiset ℤ)

theorem intSpectrum_layers {m n : ℕ} (hmn : m.Coprime n) (D : Finset ℕ) :
    intSpectrum (m * n) D =
      ∑ j ∈ n.divisors, Nat.totient (n / j) • tensorLayer m n D j := by
  rw [intSpectrum, sum_divisors_coprime hmn, sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [tensorLayer, smul_sum]
  apply sum_congr rfl
  intro i hi
  have hi' := Nat.dvd_of_mem_divisors hi
  have hj' := Nat.dvd_of_mem_divisors hj
  rw [← Nat.div_mul_div_comm hi' hj',
    Nat.totient_mul (hmn.of_dvd (Nat.div_dvd_of_dvd hi') (Nat.div_dvd_of_dvd hj'))]
  simp only [mul_nsmul]

theorem degree_eq_of_intSpectrum_eq {n : ℕ} (hn : 0 < n) {D E : Finset ℕ}
    (hD : D ⊆ n.divisors) (hE : E ⊆ n.divisors)
    (hs : intSpectrum n D = intSpectrum n E) :
    rowDegree n D = rowDegree n E := by
  have hmem (S : Finset ℕ) (hS : S ⊆ n.divisors) :
      rowDegree n S ∈ intSpectrum n S := by
    unfold intSpectrum
    apply Multiset.mem_sum.mpr
    refine ⟨n, Nat.mem_divisors.mpr ⟨dvd_refl _, hn.ne'⟩, ?_⟩
    rw [intValue_top hn S hS, Nat.div_self hn, Nat.totient_one, one_nsmul]
    simp
  have hle {S : Finset ℕ} (hS : S ⊆ n.divisors) {x : ℤ} (hx : x ∈ intSpectrum n S) :
      x ≤ rowDegree n S := by
    obtain ⟨i, _, hi⟩ := Multiset.mem_sum.mp hx
    have he := Multiset.mem_singleton.mp (Multiset.mem_of_mem_nsmul hi)
    exact he ▸ (intValue_bounds hn S hS i).2
  exact le_antisymm (hle hE (hs ▸ hmem D hD)) (hle hD (hs.symm ▸ hmem E hE))

private def mapSpectral {α β : Type*} (f : α → β) : Multiset α →+ Multiset β where
  toFun := Multiset.map f
  map_zero' := Multiset.map_zero _
  map_add' := Multiset.map_add _

theorem map_weighted {α β ι : Type*} (f : α → β) (s : Finset ι) (w : ι → ℕ) (v : ι → α) :
    (∑ i ∈ s, w i • ({v i} : Multiset α)).map f =
      ∑ i ∈ s, w i • ({f (v i)} : Multiset β) := by
  change mapSpectral f _ = _
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_nsmul]
  exact congrArg (w i • ·) (Multiset.map_singleton _ _)

theorem card_weighted {α ι : Type*} (s : Finset ι) (w : ι → ℕ) (v : ι → α) :
    (∑ i ∈ s, w i • ({v i} : Multiset α)).card = ∑ i ∈ s, w i := by
  change Multiset.cardHom _ = _
  rw [map_sum]
  simp only [Multiset.cardHom_apply, Multiset.card_nsmul, Multiset.card_singleton, mul_one]

end SoSpectral
