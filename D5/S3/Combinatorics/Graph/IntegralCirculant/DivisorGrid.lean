/- GID: D5/S3/Combinatorics/Graph/IntegralCirculant/DivisorGrid
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/IntegralCirculant/DivisorGrid
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The twelve Ramanujan rows give the adjacency spectrum of every eleven-bit proper-divisor mask. -/

import D5.S3.Arith.RoldanCirculantEnergyP2Q3
import Mathlib.Data.Nat.Factorization.Divisors
import Mathlib.Data.Finset.NatDivisors
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import D5.S3.Combinatorics.Graph.IntegralCirculant.Certificate
import Batteries.Data.Nat.Lemmas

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

end
end

open Finset
open scoped BigOperators Pointwise
namespace SoSpectral
open D5.S3.Analytic.Certified.FiniteRamanujanDivisorIdentity D5.S3.Arith.Robin.ForwardKernel.PrimeMomentTransfer.FiniteSieve.RamanujanSums D5.S3.Arith.RoldanCirculantEnergyP2Q3

private theorem localEntry_eq_ramanujan {p : ℕ} (hp : p.Prime) (i a : ℕ) :
    (localEntry p i a : ℂ) = ramanujanSum (p ^ a) (p ^ i) := by
  rcases a with _ | a
  · simp [localEntry, ramanujan_one]
  rw [D5.S3.Arith.RoldanCirculantEnergyP2Q3.ramanujan_prime_power_values p _ a hp]
  simp only [Nat.pow_dvd_pow_iff_le_right hp.one_lt, localEntry, Nat.succ_ne_zero,
    ite_false, Nat.add_sub_cancel]
  by_cases h₁ : a + 1 ≤ i
  · simp only [h₁, ite_true, Nat.totient_prime_pow_succ hp]
    push_cast [Nat.cast_sub hp.one_lt.le]
    ring
  · by_cases h₂ : a ≤ i
    · have he : a = i := by omega
      subst a
      simp
    · have hne : a ≠ i := by omega
      simp [h₁, h₂, hne]

theorem localEntry_top_eq_totient {p i a : ℕ} (hp : p.Prime) (ha : a ≤ i) :
    localEntry p i a = Nat.totient (p ^ a) := by
  rcases a with _ | a
  · simp [localEntry]
  simp [localEntry, ha, Nat.totient_prime_pow_succ hp, Nat.cast_sub hp.one_lt.le, mul_comm]

def gridDivisor (p q r : ℕ) (x : Index) : ℕ :=
  p ^ x.1 * q ^ x.2.1 * r ^ x.2.2

def gridWeight (p q r : ℕ) (x : Index) : ℕ :=
  (entry p q r (2, 1, 1) (2 - x.1, 1 - x.2.1, 1 - x.2.2)).toNat

def gridValue (p q r : ℕ) (D : Finset ℕ) (x : Index) : ℤ :=
  ((indices.drop 1).map fun y =>
    if gridDivisor p q r (2 - y.1, 1 - y.2.1, 1 - y.2.2) ∈ D
    then entry p q r x y else 0).sum

private theorem coprime_product {p q r a b c : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpr : p ≠ r) (hqr : q ≠ r) :
    (p ^ a * q ^ b).Coprime (r ^ c) :=
  Nat.coprime_mul_iff_left.mpr
    ⟨((Nat.coprime_primes hp hr).mpr hpr).pow a c,
     ((Nat.coprime_primes hq hr).mpr hqr).pow b c⟩

private theorem sum_divisors_grid {α : Type*} [AddCommMonoid α] {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (f : ℕ → α) :
    (∑ d ∈ (p ^ 2 * q * r).divisors, f d) =
      ∑ i ∈ range 3, ∑ j ∈ range 2, ∑ k ∈ range 2, f (gridDivisor p q r (i, j, k)) := by
  have h₁ : (p ^ 2 * q).Coprime r := by
    simpa using coprime_product (a := 2) (b := 1) (c := 1) hp hq hr hpr hqr
  have h₂ : (p ^ 2).Coprime q := ((Nat.coprime_primes hp hq).mpr hpq).pow_left _
  have h (h₁ : (p ^ 2 * q ^ 1).Coprime (r ^ 1)) (h₂ : (p ^ 2).Coprime (q ^ 1)) :
      (∑ d ∈ (p ^ 2 * q ^ 1 * r ^ 1).divisors, f d) =
        ∑ i ∈ range 3, ∑ j ∈ range 2, ∑ k ∈ range 2, f (gridDivisor p q r (i, j, k)) := by
    rw [sum_divisors_coprime h₁, sum_divisors_coprime h₂, Nat.sum_divisors_prime_pow hp]
    simp only [Nat.sum_divisors_prime_pow hq, Nat.sum_divisors_prime_pow hr, gridDivisor]
  simpa using h (by simpa using h₁) (by simpa using h₂)

private theorem div_grid {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (x : Index)
    (h₁ : x.1 ≤ 2) (h₂ : x.2.1 ≤ 1) (h₃ : x.2.2 ≤ 1) :
    p ^ 2 * q * r / gridDivisor p q r x =
      gridDivisor p q r (2 - x.1, 1 - x.2.1, 1 - x.2.2) := by
  symm
  apply Nat.eq_div_of_mul_eq_right (mul_pos (mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _))
    (pow_pos hr.pos _)).ne'
  unfold gridDivisor
  simp only
  calc
    _ = (p ^ (2 - x.1) * p ^ x.1) * (q ^ (1 - x.2.1) * q ^ x.2.1) *
      (r ^ (1 - x.2.2) * r ^ x.2.2) := by ring
    _ = _ := by rw [Nat.pow_sub_mul_pow _ h₁, Nat.pow_sub_mul_pow _ h₂,
      Nat.pow_sub_mul_pow _ h₃, pow_one, pow_one]

private theorem entry_eq_ramanujan {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (x y : Index)
    (hx₁ : x.1 ≤ 2) (hx₂ : x.2.1 ≤ 1) (hx₃ : x.2.2 ≤ 1)
    (hy₁ : y.1 ≤ 2) (hy₂ : y.2.1 ≤ 1) (hy₃ : y.2.2 ≤ 1) :
    (entry p q r x y : ℂ) = ramanujanSum (gridDivisor p q r y) (gridDivisor p q r x) := by
  have h₁ : (p ^ 2 * q ^ 1).Coprime (r ^ 1) :=
    coprime_product hp hq hr hpr hqr
  have h₂ : (p ^ 2).Coprime (q ^ 1) :=
    ((Nat.coprime_primes hp hq).mpr hpq).pow _ _
  unfold gridDivisor entry
  rw [ramanujan_coprime_tensor (mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _))
    (pow_pos hr.pos _) h₁
    (mul_dvd_mul (Nat.pow_dvd_pow _ hy₁) (Nat.pow_dvd_pow _ hy₂)) (Nat.pow_dvd_pow _ hy₃)
    (mul_dvd_mul (Nat.pow_dvd_pow _ hx₁) (Nat.pow_dvd_pow _ hx₂)) (Nat.pow_dvd_pow _ hx₃),
    ramanujan_coprime_tensor (pow_pos hp.pos _) (pow_pos hq.pos _) h₂
      (Nat.pow_dvd_pow _ hy₁) (Nat.pow_dvd_pow _ hy₂)
      (Nat.pow_dvd_pow _ hx₁) (Nat.pow_dvd_pow _ hx₂)]
  simp only [Int.cast_mul, localEntry_eq_ramanujan hp, localEntry_eq_ramanujan hq,
    localEntry_eq_ramanujan hr]

private theorem gridWeight_eq {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (x : Index)
    (hx₁ : x.1 ≤ 2) (hx₂ : x.2.1 ≤ 1) (hx₃ : x.2.2 ≤ 1) :
    gridWeight p q r x = Nat.totient (p ^ 2 * q * r / gridDivisor p q r x) := by
  rw [div_grid hp hq hr x hx₁ hx₂ hx₃]
  unfold gridWeight gridDivisor entry
  simp only
  rw [Nat.totient_mul (coprime_product hp hq hr hpr hqr),
    Nat.totient_mul (((Nat.coprime_primes hp hq).mpr hpq).pow _ _),
    localEntry_top_eq_totient hp (Nat.sub_le ..),
    localEntry_top_eq_totient hq (Nat.sub_le ..),
    localEntry_top_eq_totient hr (Nat.sub_le ..)]
  norm_cast

private theorem indices_sum {α : Type*} [AddCommMonoid α] (f : Index → α) :
    (indices.map f).sum = ∑ i ∈ range 3, ∑ j ∈ range 2, ∑ k ∈ range 2, f (i, j, k) := by
  simp only [indices, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    List.append_nil, List.map_append, List.sum_append, List.sum_cons, List.sum_nil,
    Finset.sum_range_succ, Finset.sum_range_zero]
  ac_rfl

private theorem coord_bounds {x : Index} (hx : x ∈ indices) :
    x.1 ≤ 2 ∧ x.2.1 ≤ 1 ∧ x.2.2 ≤ 1 := by
  simp only [indices, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map] at hx
  obtain ⟨i, hi, j, hj, k, hk, rfl⟩ := hx
  change i ≤ 2 ∧ j ≤ 1 ∧ k ≤ 1
  omega

private theorem ramanujanValue_grid {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (D : Finset ℕ)
    (hD : D ⊆ (p ^ 2 * q * r).properDivisors) (x : Index)
    (hx₁ : x.1 ≤ 2) (hx₂ : x.2.1 ≤ 1) (hx₃ : x.2.2 ≤ 1) :
    ramanujanValue (p ^ 2 * q * r) D (gridDivisor p q r x) = gridValue p q r D x := by
  let n := p ^ 2 * q * r
  have hn : 0 < n := mul_pos (mul_pos (pow_pos hp.pos _) hq.pos) hr.pos
  have hD' : D ⊆ n.divisors := fun d hd => Nat.mem_divisors.mpr
    ⟨(Nat.mem_properDivisors.mp (hD hd)).1, hn.ne'⟩
  have hnD : n ∉ D := fun h => (Nat.mem_properDivisors.mp (hD h)).2.false
  rw [ramanujanValue_eq_sum _ _ hD']
  let f : Index → ℂ := fun y =>
    if gridDivisor p q r y ∈ D then
      ramanujanSum (n / gridDivisor p q r y) (gridDivisor p q r x) else 0
  rw [sum_divisors_grid hp hq hr hpq hpr hqr (fun d =>
    if d ∈ D then ramanujanSum (n / d) (gridDivisor p q r x) else 0)]
  change (∑ i ∈ range 3, ∑ j ∈ range 2, ∑ k ∈ range 2, f (i, j, k)).re = _
  have hreflect :
      (∑ i ∈ range 3, ∑ j ∈ range 2, ∑ k ∈ range 2, f (i, j, k)) =
      ∑ i ∈ range 3, ∑ j ∈ range 2, ∑ k ∈ range 2, f (2 - i, 1 - j, 1 - k) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub]
    ac_rfl
  rw [hreflect, ← indices_sum (fun y => f (2 - y.1, 1 - y.2.1, 1 - y.2.2))]
  have hterm (y : Index) (hy : y ∈ indices) :
      f (2 - y.1, 1 - y.2.1, 1 - y.2.2) =
        ((if gridDivisor p q r (2 - y.1, 1 - y.2.1, 1 - y.2.2) ∈ D
          then entry p q r x y else 0 : ℤ) : ℂ) := by
    obtain ⟨hy₁, hy₂, hy₃⟩ := coord_bounds hy
    unfold f
    split_ifs with h
    · rw [div_grid hp hq hr _ (Nat.sub_le ..) (Nat.sub_le ..) (Nat.sub_le ..)]
      simp only [Nat.sub_sub_self hy₁, Nat.sub_sub_self hy₂, Nat.sub_sub_self hy₃]
      exact (entry_eq_ramanujan hp hq hr hpq hpr hqr x y hx₁ hx₂ hx₃ hy₁ hy₂ hy₃).symm
    · simp
  rw [List.map_congr_left hterm]
  let g : Index → ℤ := fun y =>
    if gridDivisor p q r (2 - y.1, 1 - y.2.1, 1 - y.2.2) ∈ D then entry p q r x y else 0
  change ((indices.map (Int.cast (R := ℂ) ∘ g)).sum).re = _
  rw [← List.map_map, ← Int.cast_list_sum, Complex.intCast_re]
  unfold gridValue
  have hzero : gridDivisor p q r (2, 1, 1) ∉ D := by
    simpa [n, gridDivisor] using hnD
  have hz : g (0, 0, 0) = 0 := ite_eq_right hzero
  change (↑(g (0, 0, 0) + ((indices.drop 1).map g).sum) : ℝ) =
    ↑(((indices.drop 1).map g).sum)
  rw [hz, zero_add]

/-- All proper divisor sets are evaluated by the same 12-row tensor used by the
finite checker. The columns are indexed by the modulus of the Ramanujan sum. -/
private theorem ordinarySpectrum_prime_grid {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (D : Finset ℕ)
    (hD : D ⊆ (p ^ 2 * q * r).properDivisors) :
    ordinarySpectrum (p ^ 2 * q * r) D =
      (indices.map fun x => gridWeight p q r x •
        ({(gridValue p q r D x : ℝ)} : Multiset ℝ)).sum := by
  have hn : 0 < p ^ 2 * q * r := mul_pos (mul_pos (pow_pos hp.pos _) hq.pos) hr.pos
  let : NeZero (p ^ 2 * q * r) := ⟨hn.ne'⟩
  have hD' : D ⊆ (p ^ 2 * q * r).divisors := fun d hd => Nat.mem_divisors.mpr
    ⟨(Nat.mem_properDivisors.mp (hD hd)).1, hn.ne'⟩
  rw [ordinarySpectrum_divisors _ D hD', sum_divisors_grid hp hq hr hpq hpr hqr]
  let f : Index → Multiset ℝ := fun x =>
    (p ^ 2 * q * r / gridDivisor p q r x).totient •
      {ramanujanValue (p ^ 2 * q * r) D (gridDivisor p q r x)}
  change (∑ i ∈ range 3, ∑ j ∈ range 2, ∑ k ∈ range 2, f (i, j, k)) = _
  rw [← indices_sum f]
  unfold f
  congr 1
  apply List.map_congr_left
  intro x hx
  obtain ⟨hx₁, hx₂, hx₃⟩ := coord_bounds hx
  rw [gridWeight_eq hp hq hr hpq hpr hqr x hx₁ hx₂ hx₃,
    ramanujanValue_grid hp hq hr hpq hpr hqr D hD x hx₁ hx₂ hx₃]

end SoSpectral

open Finset
open scoped BigOperators Pointwise
namespace SoSpectral

private def maskColumns (p q r : ℕ) : List ℕ :=
  (indices.drop 1).map fun y => gridDivisor p q r (2 - y.1, 1 - y.2.1, 1 - y.2.2)

private theorem columns_length (p q r : ℕ) : (maskColumns p q r).length = 11 := rfl

def divisorMask (p q r : ℕ) (D : Finset ℕ) : ℕ :=
  Nat.ofBits (fun i : Fin 11 => decide ((maskColumns p q r)[i.val]'(by
    rw [columns_length]; exact i.isLt) ∈ D))

private theorem divisorMask_lt (p q r : ℕ) (D : Finset ℕ) : divisorMask p q r D < 2048 :=
  Nat.ofBits_lt_two_pow _

private theorem mask_at {p q r : ℕ} (D : Finset ℕ) {y : Index} {i : ℕ}
    (h : (y, i) ∈ (indices.drop 1).zipIdx) :
    (divisorMask p q r D).testBit i =
      decide (gridDivisor p q r (2 - y.1, 1 - y.2.1, 1 - y.2.2) ∈ D) := by
  have hi : i < (indices.drop 1).length := by simpa using List.snd_lt_of_mem_zipIdx h
  have hy : y = (indices.drop 1)[i] := by simpa using List.fst_eq_of_mem_zipIdx h
  subst y
  unfold divisorMask
  rw [Nat.testBit_ofBits_lt _ _ (show i < 11 from hi)]
  simp only [maskColumns, List.getElem_map]

private theorem column_complete {p q r d : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hd : d ∈ (p ^ 2 * q * r).properDivisors) :
    ∃ y ∈ indices.drop 1, gridDivisor p q r (2 - y.1, 1 - y.2.1, 1 - y.2.2) = d := by
  have hdv : d ∈ (p ^ 2 * q ^ 1 * r ^ 1).divisors := by
    simp only [pow_one]
    exact Nat.mem_divisors.mpr
      ⟨(Nat.mem_properDivisors.mp hd).1, (mul_pos (mul_pos (pow_pos hp.pos _) hq.pos) hr.pos).ne'⟩
  rw [Nat.divisors_mul, Nat.divisors_mul] at hdv
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp hdv
  obtain ⟨c, hc, e, he, rfl⟩ := Finset.mem_mul.mp ha
  obtain ⟨i, hi, rfl⟩ := (Nat.mem_divisors_prime_pow hp 2).mp hc
  obtain ⟨j, hj, rfl⟩ := (Nat.mem_divisors_prime_pow hq 1).mp he
  obtain ⟨k, hk, rfl⟩ := (Nat.mem_divisors_prime_pow hr 1).mp hb
  refine ⟨(2-i, 1-j, 1-k), ?_, ?_⟩
  · have hn := (Nat.mem_properDivisors.mp hd).2
    have hntop : ¬(i = 2 ∧ j = 1 ∧ k = 1) := by
      rintro ⟨rfl, rfl, rfl⟩
      simp only [pow_one, lt_self_iff_false] at hn
    interval_cases i <;> interval_cases j <;> interval_cases k <;>
      first | exact (hntop ⟨rfl, rfl, rfl⟩).elim | decide
  · simp only [gridDivisor, Nat.sub_sub_self hi, Nat.sub_sub_self hj, Nat.sub_sub_self hk]

private theorem divisorMask_injective {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    {D E : Finset ℕ} (hD : D ⊆ (p ^ 2 * q * r).properDivisors)
    (hE : E ⊆ (p ^ 2 * q * r).properDivisors)
    (h : divisorMask p q r D = divisorMask p q r E) : D = E := by
  ext d
  by_cases hd : d ∈ (p ^ 2 * q * r).properDivisors
  · obtain ⟨y, hy, rfl⟩ := column_complete hp hq hr hd
    have hy' : y ∈ ((indices.drop 1).zipIdx).map Prod.fst := by
      rwa [List.zipIdx_map_fst]
    obtain ⟨⟨z, i⟩, hzi, rfl⟩ := List.mem_map.mp hy'
    exact decide_eq_decide.mp ((mask_at D hzi).symm.trans
      ((congrArg (fun m : ℕ => m.testBit i) h).trans (mask_at E hzi)))
  · exact ⟨fun h => (hd (hD h)).elim, fun h => (hd (hE h)).elim⟩

private theorem gridValue_mask (p q r : ℕ) (D : Finset ℕ) (x : Index) :
    gridValue p q r D x =
      (((indices.drop 1).zipIdx.map fun (y, i) =>
        if (divisorMask p q r D).testBit i then entry p q r x y else 0)).sum := by
  unfold gridValue
  conv_lhs => rw [← List.zipIdx_map_fst 0 (indices.drop 1), List.map_map]
  congr 1
  apply List.map_congr_left
  rintro ⟨y, i⟩ h
  simp only [Function.comp_def, mask_at D h, decide_eq_true_eq]

private def castMultiset : Multiset ℤ →+ Multiset ℝ where
  toFun := Multiset.map (Int.cast (R := ℝ))
  map_zero' := Multiset.map_zero _
  map_add' := Multiset.map_add _

private theorem expand_as_sum (values : List (Int × Nat)) :
    (↑(expand values) : Multiset ℤ) =
      (values.map fun (z, count) => count • ({z} : Multiset ℤ)).sum := by
  induction values with
  | nil => rfl
  | cons pair tail ih =>
    rcases pair with ⟨z, count⟩
    change Multiset.replicate count z + (↑(expand tail) : Multiset ℤ) =
      count • {z} + (tail.map fun (a, w) => w • ({a} : Multiset ℤ)).sum
    rw [ih, Multiset.nsmul_singleton]

private theorem ordinarySpectrum_mask {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (D : Finset ℕ)
    (hD : D ⊆ (p ^ 2 * q * r).properDivisors) :
    ordinarySpectrum (p ^ 2 * q * r) D =
      (↑(expand (rows p q r (divisorMask p q r D))) : Multiset ℤ).map
        (Int.cast (R := ℝ)) := by
  rw [ordinarySpectrum_prime_grid hp hq hr hpq hpr hqr D hD, expand_as_sum]
  change _ = castMultiset _
  rw [map_list_sum, List.map_map]
  unfold rows
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  simp only [Function.comp_def, castMultiset, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    Multiset.nsmul_singleton, Multiset.map_replicate, gridWeight, gridValue_mask]

/-- One exact mask checker discharges all proper divisor sets in an order. -/
theorem spectrum_injective_of_mask_injective {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hinj : ∀ {a b : ℕ}, a < 2048 → b < 2048 →
      (↑(expand (rows p q r a)) : Multiset ℤ) = ↑(expand (rows p q r b)) → a = b)
    {D E : Finset ℕ} (hD : D ⊆ (p ^ 2 * q * r).properDivisors)
    (hE : E ⊆ (p ^ 2 * q * r).properDivisors)
    (hs : ordinarySpectrum (p ^ 2 * q * r) D = ordinarySpectrum (p ^ 2 * q * r) E) :
    D = E := by
  rw [ordinarySpectrum_mask hp hq hr hpq hpr hqr _ hD,
    ordinarySpectrum_mask hp hq hr hpq hpr hqr _ hE] at hs
  exact divisorMask_injective hp hq hr hD hE (hinj (divisorMask_lt ..) (divisorMask_lt ..)
    (Multiset.map_injective Int.cast_injective hs))

end SoSpectral
