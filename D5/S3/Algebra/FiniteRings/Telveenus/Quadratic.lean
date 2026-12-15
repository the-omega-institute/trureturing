/- GID: D5/S3/Algebra/FiniteRings/Telveenus/Quadratic
   generality: G
   mirror-B: D5/B/S3/Algebra/FiniteRings/Telveenus/Quadratic
   mirror-E: none(waiver:no-computational-evidence)
   anchors: [mathlib/module/Mathlib.Algebra.Polynomial.Eval.Coeff, mathlib/module/Mathlib.Algebra.QuadraticAlgebra.Basic, mathlib/module/Mathlib.Algebra.Ring.Pi, mathlib/module/Mathlib.Data.ZMod.QuotientRing, mathlib/module/Mathlib.GroupTheory.Index, mathlib/module/Mathlib.RingTheory.ZMod.LocalRing, mathlib/module/Mathlib.SetTheory.Cardinal.Finite]
   utility: none
   digest: The Chinese remainder theorem decomposes Telveenus's quadratic algebra into prime-power factors, each with a coefficient reduction map. -/

import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Pi
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.GroupTheory.Index
import Mathlib.RingTheory.ZMod.LocalRing
import Mathlib.SetTheory.Cardinal.Finite

/-! The quadratic algebra, its CRT, and prime-power coefficient reduction. -/

namespace D5.S3.Algebra.FiniteRings.Telveenus.Quadratic

abbrev S (n : ℕ) := QuadraticAlgebra (ZMod n) (-3) 0

abbrev Factor {n : ℕ} (p : n.primeFactors) := S ((p : ℕ) ^ n.factorization p)

variable {n : ℕ} (hn : n ≠ 0)

include hn in
theorem factorization_pos (p : n.primeFactors) : 0 < n.factorization p :=
  (Nat.prime_of_mem_primeFactors p.property).factorization_pos_of_dvd hn
    (Nat.dvd_of_mem_primeFactors p.property)

private def mapQuadratic {R T : Type*} [CommSemiring R] [CommSemiring T]
    (φ : R →+* T) (a b : R) {a' b' : T} (ha : φ a = a') (hb : φ b = b') :
    QuadraticAlgebra R a b →+* QuadraticAlgebra T a' b' := by
  subst a'
  subst b'
  exact QuadraticAlgebra.mapRingHom φ a b

private theorem mapQuadratic_apply {R T : Type*} [CommSemiring R] [CommSemiring T]
    (φ : R →+* T) (a b : R) {a' b' : T} (ha : φ a = a') (hb : φ b = b')
    (x : QuadraticAlgebra R a b) :
    mapQuadratic φ a b ha hb x = ⟨φ x.re, φ x.im⟩ := by
  subst a'
  subst b'
  rfl

include hn in
private noncomputable def scalarCoord (p : n.primeFactors) :
    ZMod n →+* ZMod ((p : ℕ) ^ n.factorization p) :=
  (Pi.evalRingHom (fun q : n.primeFactors => ZMod ((q : ℕ) ^ n.factorization q)) p).comp
    (ZMod.equivPi n hn).toRingHom

include hn in
/-- The quadratic lift of one scalar CRT coordinate. -/
noncomputable def coordRingHom (p : n.primeFactors) : S n →+* Factor p :=
  mapQuadratic (scalarCoord hn p) (-3) 0
    (by rw [map_neg, map_ofNat (scalarCoord hn p) 3]) (map_zero _)

theorem coordRingHom_apply (p : n.primeFactors) (x : S n) :
    coordRingHom hn p x = ⟨ZMod.equivPi n hn x.re p, ZMod.equivPi n hn x.im p⟩ := by
  rw [coordRingHom, mapQuadratic_apply]
  unfold scalarCoord
  rfl

include hn in
/-- The quadratic CRT, obtained by applying the scalar CRT to both coordinates. -/
noncomputable def equivPi : S n ≃+* ∀ p : n.primeFactors, Factor p :=
  RingEquiv.ofBijective (RingHom.pi (coordRingHom hn)) (by
    constructor
    · intro x y h
      apply QuadraticAlgebra.ext
      · apply (ZMod.equivPi n hn).injective
        funext p
        simpa only [RingHom.pi_apply, coordRingHom_apply] using
          congrArg (fun z : ∀ q : n.primeFactors, Factor q => (z p).re) h
      · apply (ZMod.equivPi n hn).injective
        funext p
        simpa only [RingHom.pi_apply, coordRingHom_apply] using
          congrArg (fun z : ∀ q : n.primeFactors, Factor q => (z p).im) h
    · intro y
      refine ⟨⟨(ZMod.equivPi n hn).symm (fun p => (y p).re),
        (ZMod.equivPi n hn).symm (fun p => (y p).im)⟩, ?_⟩
      funext p
      apply QuadraticAlgebra.ext
      · simpa only [RingHom.pi_apply, coordRingHom_apply] using
          congrFun ((ZMod.equivPi n hn).apply_symm_apply (fun q => (y q).re)) p
      · simpa only [RingHom.pi_apply, coordRingHom_apply] using
          congrFun ((ZMod.equivPi n hn).apply_symm_apply (fun q => (y q).im)) p)

theorem equivPi_apply (p : n.primeFactors) (x : S n) :
    equivPi hn x p = coordRingHom hn p x :=
  rfl

theorem card (m : ℕ) : Nat.card (S m) = m ^ 2 := by
  calc
    Nat.card (S m) = Nat.card (ZMod m × ZMod m) :=
      Nat.card_congr (QuadraticAlgebra.equivProd (-3 : ZMod m) 0)
    _ = m ^ 2 := by rw [Nat.card_prod, Nat.card_zmod, pow_two]

end D5.S3.Algebra.FiniteRings.Telveenus.Quadratic

namespace D5.S3.Algebra.FiniteRings.Telveenus.Reduction

/-- Reduction from modulus `p ^ e` to modulus `p`. -/
def coefficientReduction (p e : ℕ) (he : 0 < e) : ZMod (p ^ e) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p he.ne') (ZMod p)

theorem coefficientReduction_surjective (p e : ℕ) (he : 0 < e) :
    Function.Surjective (coefficientReduction p e he) :=
  ZMod.castHom_surjective (dvd_pow_self p he.ne')

theorem coefficientReduction_isLocalHom (p e : ℕ) [NeZero p] (he : 0 < e) :
    IsLocalHom (coefficientReduction p e he) :=
  ZMod.isLocalHom_castHom_pow he.ne'

theorem coefficientReduction_eq_zero_iff (p e : ℕ) [NeZero p] (he : 0 < e)
    (x : ZMod (p ^ e)) : coefficientReduction p e he x = 0 ↔ (p : ZMod (p ^ e)) ∣ x := by
  letI : NeZero (p ^ e) := ⟨pow_ne_zero e (NeZero.ne p)⟩
  constructor
  · intro hx
    rw [coefficientReduction, ZMod.castHom_apply, ZMod.cast_eq_val,
      ZMod.natCast_eq_zero_iff] at hx
    obtain ⟨k, hk⟩ := hx
    refine ⟨(k : ZMod (p ^ e)), ?_⟩
    calc
      x = (x.val : ZMod (p ^ e)) := (ZMod.natCast_zmod_val x).symm
      _ = (p : ZMod (p ^ e)) * k := by rw [hk, Nat.cast_mul]
  · rintro ⟨k, rfl⟩
    rw [map_mul, map_natCast, ZMod.natCast_self, zero_mul]

theorem coefficientReduction_ker (p e : ℕ) [NeZero p] (he : 0 < e) :
    RingHom.ker (coefficientReduction p e he) =
      Ideal.span ({(p : ZMod (p ^ e))} : Set (ZMod (p ^ e))) := by
  refine SetLike.ext fun x => ?_
  rw [RingHom.mem_ker, Ideal.mem_span_singleton, coefficientReduction_eq_zero_iff p e he]

theorem coefficientReduction_ker_pow (p e : ℕ) [NeZero p] (he : 0 < e) :
    RingHom.ker (coefficientReduction p e he) ^ e = ⊥ := by
  rw [coefficientReduction_ker p e he, Ideal.span_singleton_pow, Ideal.span_singleton_eq_bot]
  exact ZMod.natCast_pow_eq_zero_of_le p (le_refl e)

/-- Use the named target parameters while keeping coefficientwise application definitional. -/
private def mapQuadratic {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) {a b : R} {a' b' : S} (ha : f a = a') (hb : f b = b') :
    QuadraticAlgebra R a b →+* QuadraticAlgebra S a' b' :=
  (show QuadraticAlgebra R a b →+* QuadraticAlgebra S a' b' from by
    subst a'
    subst b'
    exact QuadraticAlgebra.mapRingHom f a b).copy
      (fun z => ⟨f z.re, f z.im⟩) (by subst a'; subst b'; rfl)

/-- Apply reduction modulo `p` to both coordinates of the quadratic algebra. -/
def quadReduction (p e : ℕ) (he : 0 < e) : Quadratic.S (p ^ e) →+* Quadratic.S p :=
  mapQuadratic (coefficientReduction p e he) (a := -3) (b := 0) (a' := -3) (b' := 0)
    (by simp only [map_neg, map_ofNat]) (map_zero _)

@[simp]
theorem quadReduction_re (p e : ℕ) (he : 0 < e) (z : Quadratic.S (p ^ e)) :
    (quadReduction p e he z).re = coefficientReduction p e he z.re :=
  rfl

@[simp]
theorem quadReduction_im (p e : ℕ) (he : 0 < e) (z : Quadratic.S (p ^ e)) :
    (quadReduction p e he z).im = coefficientReduction p e he z.im :=
  rfl

theorem quadReduction_surjective (p e : ℕ) (he : 0 < e) :
    Function.Surjective (quadReduction p e he) := by
  intro z
  obtain ⟨x, hx⟩ := coefficientReduction_surjective p e he z.re
  obtain ⟨y, hy⟩ := coefficientReduction_surjective p e he z.im
  exact ⟨⟨x, y⟩, QuadraticAlgebra.ext hx hy⟩

@[simp]
theorem quadReduction_norm (p e : ℕ) (he : 0 < e) (z : Quadratic.S (p ^ e)) :
    (quadReduction p e he z).norm = coefficientReduction p e he z.norm := by
  simp only [QuadraticAlgebra.norm_def, quadReduction_re, quadReduction_im,
    map_add, map_sub, map_mul, map_zero, map_neg, map_ofNat]

theorem quadReduction_isLocalHom (p e : ℕ) [NeZero p] (he : 0 < e) :
    IsLocalHom (quadReduction p e he) where
  map_nonunit z hz := by
    letI : IsLocalHom (coefficientReduction p e he) := coefficientReduction_isLocalHom p e he
    apply QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr
    apply (isUnit_map_iff (coefficientReduction p e he) z.norm).mp
    rw [← quadReduction_norm p e he z]
    exact QuadraticAlgebra.isUnit_iff_norm_isUnit.mp hz

end D5.S3.Algebra.FiniteRings.Telveenus.Reduction
