/- GID: D5/S3/Algebra/CommutativeAlgebra/FullDimensionSpecialFiberIncidence
   generality: G
   mirror-B: D5/B/S3/Algebra/CommutativeAlgebra/FullDimensionSpecialFiberIncidence
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Full-dimensional components meet a minimal component of a principal fiber. -/

module

public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Spectrum.Prime.LTSeries

/-! Full-dimensional components of an affine algebra meet a minimal component of
the fiber at a regular parameter whenever the parameter is a nonunit on the component. -/

public section

namespace D5.S3.Algebra.CommutativeAlgebra.FullDimensionSpecialFiberIncidence

open Ideal

set_option autoImplicit false

private theorem polynomial_maximal_height (k : Type*) [Field k] (ι : Type*) [Finite ι]
    (M : Ideal (MvPolynomial ι k)) [M.IsMaximal] :
    (M.height : WithBot ℕ∞) = ringKrullDim (MvPolynomial ι k) := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih =>
    let f := (MvPolynomial.renameEquiv k e).toRingEquiv
    let N := M.comap f
    have : N.IsMaximal := Ideal.comap_isMaximal_of_equiv f
    rw [← f.height_comap M, ih N, ringKrullDim_eq_of_ringEquiv f]
  | h_empty =>
    have h := M.height_le_ringKrullDim_of_isPrime
    simp [ringKrullDim_eq_zero_of_field] at h ⊢
    exact h
  | @h_option σ _ ih =>
    let f := (MvPolynomial.optionEquivLeft k σ).toRingEquiv
    let N := M.map f
    have : N.IsMaximal := Ideal.map_isMaximal_of_equiv f
    let p := N.comap Polynomial.C
    have : p.IsMaximal := Polynomial.isMaximal_comap_C_of_isJacobsonRing N
    have : N.LiesOver p := ⟨rfl⟩
    rw [← f.height_map M, ringKrullDim_eq_of_ringEquiv f]
    change (N.height : WithBot ℕ∞) = ringKrullDim (Polynomial (MvPolynomial σ k))
    rw [Polynomial.height_eq_height_add_one p N, WithBot.coe_add, WithBot.coe_one,
      ih p, Polynomial.ringKrullDim_of_isNoetherianRing]

theorem affine_domain_maximal_height (k B : Type*) [Field k] [CommRing B]
    [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]
    (M : Ideal B) [M.IsMaximal] :
    (M.height : WithBot ℕ∞) = ringKrullDim B := by
  obtain ⟨n, f, hf, hi⟩ := exists_integral_inj_algHom_of_fg k B
  let S := MvPolynomial (Fin n) k
  let : Algebra S B := f.toRingHom.toAlgebra
  let : FaithfulSMul S B := (faithfulSMul_iff_algebraMap_injective S B).mpr hf
  let : Algebra.IsIntegral S B := ⟨hi⟩
  let : Algebra.HasGoingDown S B := inferInstance
  let p := M.under S
  have : p.IsMaximal := Ideal.isMaximal_under_of_isIntegral_of_isMaximal M
  have hpdim := polynomial_maximal_height k (Fin n) p
  obtain ⟨l, hl, hlen⟩ := p.exists_ltSeries_length_eq_height
  have : M.LiesOver l.last.asIdeal := by rw [hl]; exact ⟨rfl⟩
  obtain ⟨L, hL, hlast, _⟩ := M.exists_ltSeries_of_hasGoingDown l
  have hheight : (p.height : WithBot ℕ∞) ≤ M.height := by
    have h := Order.length_le_height_last (p := L)
    rw [hlast, ← PrimeSpectrum.height_eq_orderHeight, hL, hlen] at h
    exact WithBot.coe_le_coe.mpr h
  have hdim : ringKrullDim B ≤ ringKrullDim S :=
    Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap S B))
      (fun a b hab => Ideal.IsIntegral.under_lt_under hab)
  exact le_antisymm M.height_le_ringKrullDim_of_isPrime
    (hdim.trans (hpdim.symm.le.trans hheight))

/-- A minimal prime of full dimension meets a minimal prime over a regular
parameter, if the parameter is a nonunit on that component. -/
theorem exists_minimalPrime_span_singleton_le_of_full_dimension
    (k A : Type*) [Field k] [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    (t : A) (ht : t ∈ nonZeroDivisors A)
    (P : Ideal A) (hP : P ∈ minimalPrimes A)
    (hdim : ringKrullDim (A ⧸ P) = ringKrullDim A)
    (hnonunit : ¬ IsUnit (Ideal.Quotient.mk P t)) :
    ∃ Q : Ideal A, Q ∈ (Ideal.span ({t} : Set A)).minimalPrimes ∧ P ≤ Q := by
  let : P.IsPrime := hP.isPrime
  let : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  let B := A ⧸ P
  let u : B := Ideal.Quotient.mk P t
  obtain ⟨M, hM, hu⟩ := (Ideal.span ({u} : Set B)).exists_le_maximal
    (Ideal.span_singleton_eq_top.not.mpr hnonunit)
  let : M.IsMaximal := hM
  have hheight := affine_domain_maximal_height k B M
  obtain ⟨l, hlast, hlen⟩ := M.exists_ltSeries_length_eq_height
  obtain ⟨q, hq, hqlen, _, _⟩ :=
    PrimeSpectrum.exist_ltSeries_mem_one_of_mem_last l
      (show u ∈ l.last.asIdeal from hlast ▸ hu (Ideal.mem_span_singleton_self u))
  let s : LTSeries (PrimeSpectrum A) :=
    q.map (PrimeSpectrum.comap (Ideal.Quotient.mk P))
      (RingHom.strictMono_comap_of_surjective Ideal.Quotient.mk_surjective)
  have hslen : (s.length : WithBot ℕ∞) = ringKrullDim A := by
    change (q.length : WithBot ℕ∞) = _
    rw [← hqlen, ← hdim, ← hheight]
    exact congrArg (fun x : ℕ∞ => (x : WithBot ℕ∞)) hlen
  have hsmax : (s.length : ℕ∞) = Order.height s.last := by
    apply le_antisymm Order.length_le_height_last
    apply WithBot.coe_le_coe.mp
    rw [show (((s.length : ℕ∞) : WithBot ℕ∞)) = ringKrullDim A from hslen]
    exact Order.height_le_krullDim _
  let Q := (s 1).asIdeal
  have hQprime : Q.IsPrime := (s 1).isPrime
  have htQ : t ∈ Q := hq
  have hQheight : Q.height ≤ 1 := by
    rw [PrimeSpectrum.height_eq_orderHeight (s 1),
      Order.height_eq_index_of_length_eq_height_last hsmax]
    have hi : (1 : Fin (s.length + 1)).val ≤ 1 := by
      rw [Fin.val_one']
      exact Nat.mod_le _ _
    exact_mod_cast hi
  refine ⟨Q, Ideal.mem_minimalPrimes_of_height_le
    ((Ideal.span_singleton_le_iff_mem Q).mpr htQ)
    (hQheight.trans (Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors ht)), ?_⟩
  calc
    P = RingHom.ker (Ideal.Quotient.mk P) := Ideal.mk_ker.symm
    _ ≤ Q := Ideal.ker_le_comap (Ideal.Quotient.mk P)

end D5.S3.Algebra.CommutativeAlgebra.FullDimensionSpecialFiberIncidence
