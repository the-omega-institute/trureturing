/- GID: D5/S3/Combinatorics/Graph/Coloring/BinaryTreeEnumerator/PolynomialAlgebra
   generality: G
   mirror-B: none(waiver:internal-proof-support)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The prime-divisibility argument for a mixed root. -/


import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
section

open Polynomial

namespace D5.S3.Combinatorics.Graph.Coloring.BinaryTreeEnumerator

variable {R : Type*} [CommRing R] [IsDomain R]

/-- An elementary form of Eisenstein's argument at the leading coefficient. -/
private theorem not_product_of_positive_degree
    {p t : R} {w a b : R[X]}
    (hp : Prime p) (ht : ¬p ∣ t) (hw : ¬p ∣ w.leadingCoeff)
    (ha : 0 < a.natDegree) (hb : 0 < b.natDegree) :
    C t + X * C p * w ≠ a * b := by
  intro h
  let I : Ideal R := Ideal.span {p}
  have : I.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  let q : R →+* R ⧸ I := Ideal.Quotient.mk I
  have qzero (r : R) : q r = 0 ↔ p ∣ r := by
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  have ht' : q t ≠ 0 := fun ht' => ht ((qzero t).mp ht')
  have hq (p' : R) (h' : p ∣ p') : q p' = 0 := (qzero p').mpr h'
  have hprod : a.map q * b.map q = C (q t) := by
    simpa [Polynomial.map_add, Polynomial.map_mul, hq p dvd_rfl] using
      congrArg (Polynomial.map q) h.symm
  have hab : a.map q * b.map q ≠ 0 := by simpa [hprod]
  have hqa : a.map q ≠ 0 := fun e => hab (by rw [e, zero_mul])
  have hqb : b.map q ≠ 0 := fun e => hab (by rw [e, mul_zero])
  have hdegrees : (a.map q).natDegree + (b.map q).natDegree = 0 := by
    rw [← natDegree_mul hqa hqb, hprod, natDegree_C]
  have hlead (u : R[X]) (hu : 0 < u.natDegree) (hm : (u.map q).natDegree = 0) :
      p ∣ u.leadingCoeff := by
    apply (qzero _).mp
    change q (u.coeff u.natDegree) = 0
    rw [← coeff_map]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  obtain ⟨c, hc⟩ := hlead a ha (by omega)
  obtain ⟨d, hd⟩ := hlead b hb (by omega)
  have hw0 : w ≠ 0 := fun e => hw (by simp [e])
  have hg0 : C p * w ≠ 0 := mul_ne_zero (C_ne_zero.mpr hp.ne_zero) hw0
  have hdegree : degree (C t) < degree (X * (C p * w)) := by
    rw [degree_mul, degree_X, degree_eq_natDegree hg0]
    refine degree_C_le.trans_lt ?_
    change (↑(0 : ℕ) : WithBot ℕ) < ↑(1 + (C p * w).natDegree)
    exact_mod_cast (show 0 < 1 + (C p * w).natDegree by omega)
  have hleading : (C t + X * C p * w).leadingCoeff = p * w.leadingCoeff := by
    rw [mul_assoc, leadingCoeff_add_of_degree_lt hdegree, leadingCoeff_mul,
      leadingCoeff_X, one_mul, leadingCoeff_mul, leadingCoeff_C]
  have he : p * w.leadingCoeff = p * (p * (c*d)) := by
    rw [← hleading, h, leadingCoeff_mul, hc, hd]
    ring
  exact hw ⟨c*d, mul_left_cancel₀ hp.ne_zero he⟩

private theorem prepend_map_ne_zero
    [WfDvdMonoid R] (E : R →+* R[X])
    (hconstant : ∀ r, (E r).coeff 0 = r)
    {p t : R} (hp : Prime p) (ht : t ≠ 0)
    (hcoef : ∃ n, ¬p ∣ (E p).coeff n) :
    (E t).map (Ideal.Quotient.mk (Ideal.span {p})) ≠ 0 := by
  let I : Ideal R := Ideal.span {p}
  have : I.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  let q : R →+* R ⧸ I := Ideal.Quotient.mk I
  have qzero (r : R) : q r = 0 ↔ p ∣ r := by
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  obtain ⟨u,he,hu⟩ :=
    (hp.finiteMultiplicity_iff_ne_zero.mpr ht).exists_eq_pow_mul_and_not_dvd
  change (E t).map q ≠ 0
  rw [he, map_mul, map_pow, Polynomial.map_mul, Polynomial.map_pow]
  obtain ⟨n, hnd⟩ := hcoef
  have hp' : (E p).map q ≠ 0 := by
    intro he
    have hz := congrArg (fun f : (R ⧸ I)[X] => f.coeff n) he
    rw [coeff_map, coeff_zero] at hz
    exact hnd ((qzero _).mp hz)
  have hu' : (E u).map q ≠ 0 := by
    intro he
    have hz := congrArg (fun f : (R ⧸ I)[X] => f.coeff 0) he
    rw [coeff_map, hconstant, coeff_zero] at hz
    exact hu ((qzero u).mp hz)
  exact mul_ne_zero (pow_ne_zero _ hp') hu'

theorem irreducible_of_mixed_root
    [WfDvdMonoid R] (E : R →+* R[X])
    (hconstant : ∀ r, (E r).coeff 0 = r)
    {p t : R} {w : R[X]} (hp : Prime p) (ht : t ≠ 0) (htu : ¬ IsUnit t)
    (hform : E t = C t + X * C p * w)
    (hcoef : ∃ n, ¬p ∣ (E p).coeff n)
    (hw : ¬p ∣ w.leadingCoeff)
    (hdegree : ∀ a b : R, t = a * b → ¬ IsUnit a → ¬ IsUnit b →
      0 < (E a).natDegree ∧ 0 < (E b).natDegree) :
    Irreducible t := by
  refine ⟨htu, ?_⟩
  intro a b hab
  by_contra h
  push Not at h
  have hnot : ¬p ∣ t := by
    intro hpt
    have hnonzero := prepend_map_ne_zero E hconstant hp ht hcoef
    let I : Ideal R := Ideal.span {p}
    let q : R →+* R ⧸ I := Ideal.Quotient.mk I
    change (E t).map q ≠ 0 at hnonzero
    have qzero (r : R) (hr : p ∣ r) : q r = 0 := by
      apply (Ideal.Quotient.eq_zero_iff_mem).2
      exact Ideal.mem_span_singleton.mpr hr
    exact hnonzero (by simp [hform, Polynomial.map_add, Polynomial.map_mul,
      qzero p dvd_rfl, qzero t hpt])
  obtain ⟨ha,hb⟩ := hdegree a b hab h.1 h.2
  apply not_product_of_positive_degree hp hnot hw ha hb
  rw [← hform, ← map_mul, ← hab]

end D5.S3.Combinatorics.Graph.Coloring.BinaryTreeEnumerator

end
