/- GID: D5/S3/QuadraticForms/EvolutionAlgebras/Q43KummerMultiplicationDescent
   generality: G
   mirror-B: D5/B/S3/QuadraticForms/EvolutionAlgebras/Q43KummerMultiplicationDescent
   mirror-E: none(waiver:algebraically-proved)
   anchors: []
   utility: none
   digest: Equivariant affine Kummer multiplication descends to a normalized unit cocycle. -/

import D5.S3.QuadraticForms.EvolutionAlgebras.KummerFibreRealization
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Descent of multiplication in Kummer coordinates

The two copies of each universal fibre point over the tensor square differ
by a root of unity. Independent equivariance therefore gives the equalizer
equation for the normalized multiplication coordinate. The power basis
extracts its scalar without requiring a point of either fibre over the base.
-/

set_option autoImplicit false

noncomputable section

open Polynomial
open scoped Polynomial TensorProduct

namespace D5.S3.QuadraticForms.EvolutionAlgebras.Q43KummerMultiplicationDescent

open KummerFibreRealization (Data mulFibre)

universe u v w

variable {K : Type u} {Q : Type v} [CommRing K] [Group Q] {m : ℕ}

/-- The algebra of a fibre with prescribed constant `a`. -/
abbrev FibreAlgebra (m : ℕ) (a : Kˣ) := AdjoinRoot (X ^ (m - 1) - C (a : K))

/-- A point in the Kummer coordinate of a fibre. -/
abbrev FibrePoint (m : ℕ) (a : Kˣ) (S : Type w) [CommRing S] [Algebra K S] :=
  {z : Sˣ // z ^ (m - 1) = Units.map (algebraMap K S) a}

private abbrev root (m : ℕ) (a : Kˣ) : FibreAlgebra m a := AdjoinRoot.root _

variable {S : Type w} [CommRing S] [Algebra K S]

private theorem point_power {a : Kˣ} (f : FibreAlgebra m a →ₐ[K] S) :
    f (root m a) ^ (m - 1) = algebraMap K S (a : K) := by
  have h := AdjoinRoot.aeval_algHom_eq_zero (X ^ (m - 1) - C (a : K)) f
  simpa [root, sub_eq_zero] using h

private def toPoint {a : Kˣ} (hm : 1 < m) (f : FibreAlgebra m a →ₐ[K] S) :
    FibrePoint m a S := by
  have h : IsUnit (f (root m a)) :=
    (isUnit_pow_iff (by omega : m - 1 ≠ 0)).mp
      (by rw [point_power f]; exact a.isUnit.map (algebraMap K S))
  refine ⟨h.unit, Units.ext ?_⟩
  change (h.unit : S) ^ (m - 1) = algebraMap K S (a : K)
  rw [h.unit_spec, point_power f]

private theorem toPoint_coe {a : Kˣ} (hm : 1 < m) (f : FibreAlgebra m a →ₐ[K] S) :
    ((toPoint hm f).val : S) = f (root m a) := by
  unfold toPoint
  exact IsUnit.unit_spec _

/-- Evaluation at the root, with inverse given by the adjoining universal property. -/
def fibreEquiv {a : Kˣ} (hm : 1 < m) :
    (FibreAlgebra m a →ₐ[K] S) ≃ FibrePoint m a S where
  toFun := toPoint hm
  invFun z := AdjoinRoot.liftAlgHom _ (Algebra.ofId K S) z.val.val
    (by simpa [sub_eq_zero] using congrArg Units.val z.property)
  left_inv f := AdjoinRoot.algHom_ext (by
    change AdjoinRoot.liftAlgHom _ (Algebra.ofId K S) _ _ (root m a) = _
    rw [AdjoinRoot.liftAlgHom_root, toPoint_coe])
  right_inv z := Subtype.ext (Units.ext (by
    rw [toPoint_coe, AdjoinRoot.liftAlgHom_root]))

/-- The map of fibre points induced by a map of coefficient algebras. -/
def mapPoint {T : Type*} [CommRing T] [Algebra K T] (f : S →ₐ[K] T)
    {a : Kˣ} (z : FibrePoint m a S) : FibrePoint m a T :=
  ⟨Units.map f.toRingHom z.val, by
    rw [← map_pow, z.property]
    exact Units.ext (f.commutes _)⟩

/-- Affine fibre multiplication, expressed contravariantly on coordinate rings. -/
abbrev AffineMultiplication (m : ℕ) (s : Q → Kˣ) :=
  ∀ q r, FibreAlgebra m (s (q * r)) →ₐ[K]
    (FibreAlgebra m (s q) ⊗[K] FibreAlgebra m (s r))

variable {s : Q → Kˣ}

open Algebra.TensorProduct (includeLeft includeRight)

private def pair {A B : Type*} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (f : A →ₐ[K] S) (g : B →ₐ[K] S) : A ⊗[K] B →ₐ[K] S :=
  Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)

@[simp] private theorem pair_left {A B : Type*}
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (f : A →ₐ[K] S) (g : B →ₐ[K] S) (x : A) :
    pair f g ((includeLeft : A →ₐ[K] A ⊗[K] B) x) = f x := by
  simp [pair, Algebra.TensorProduct.includeLeft_apply]

@[simp] private theorem pair_right {A B : Type*}
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (f : A →ₐ[K] S) (g : B →ₐ[K] S) (x : B) : pair f g (includeRight x) = g x := by
  simp [pair, Algebra.TensorProduct.includeRight_apply]

/-- The operation on points of a pair of fibres induced by the affine map. -/
def productPoint (M : AffineMultiplication m s) (hm : 1 < m) {q r : Q}
    (x : FibrePoint m (s q) S) (y : FibrePoint m (s r) S) :
    FibrePoint m (s (q * r)) S :=
  fibreEquiv hm ((pair ((fibreEquiv hm).symm x) ((fibreEquiv hm).symm y)).comp (M q r))

/-- Scaling by an element of the group of roots of unity over the coefficient algebra. -/
def scale {a : Kˣ} (x : FibrePoint m a S) (t : Sˣ) (ht : t ^ (m - 1) = 1) :
    FibrePoint m a S :=
  ⟨t * x.val, by rw [mul_pow, ht, one_mul, x.property]⟩

/-- The normalized coordinate of the identity section. -/
def identityPoint (hs : s 1 = 1) : FibrePoint m (s 1) S :=
  ⟨1, by simp [hs]⟩

/-- Equivariance under independent roots of unity, associativity and identity
in normalized coordinates. The law is tested on coefficient algebras in the
universe of the base, which contains all universal algebras used in descent. -/
structure Laws (M : AffineMultiplication m s) (hm : 1 < m) (hs : s 1 = 1) : Prop where
  equivariant {A : Type u} [CommRing A] [Algebra K A] {q r : Q}
    (x : FibrePoint m (s q) A) (y : FibrePoint m (s r) A)
    (a b : Aˣ) (ha : a ^ (m - 1) = 1) (hb : b ^ (m - 1) = 1) :
    (productPoint M hm (scale x a ha) (scale y b hb)).val =
      a * b * (productPoint M hm x y).val
  assoc {A : Type u} [CommRing A] [Algebra K A] {q r t : Q}
    (x : FibrePoint m (s q) A) (y : FibrePoint m (s r) A) (z : FibrePoint m (s t) A) :
    (productPoint M hm (productPoint M hm x y) z).val =
      (productPoint M hm x (productPoint M hm y z)).val
  one_left {A : Type u} [CommRing A] [Algebra K A] {q : Q}
    (x : FibrePoint m (s q) A) :
    (productPoint M hm (identityPoint hs) x).val = x.val
  one_right {A : Type u} [CommRing A] [Algebra K A] {q : Q}
    (x : FibrePoint m (s q) A) :
    (productPoint M hm x (identityPoint hs)).val = x.val

private def quotientPoint (M : AffineMultiplication m s) (hm : 1 < m) {q r : Q}
    (x : FibrePoint m (s q) S) (y : FibrePoint m (s r) S) : Sˣ :=
  (productPoint M hm x y).val / (x.val * y.val)

variable {M : AffineMultiplication m s} {hm : 1 < m} {hs : s 1 = 1}

private theorem quotient_constant (h : Laws M hm hs) {A : Type u}
    [CommRing A] [Algebra K A] {q r : Q}
    (x x' : FibrePoint m (s q) A) (y y' : FibrePoint m (s r) A) :
    quotientPoint M hm x' y' = quotientPoint M hm x y := by
  let a := x'.val / x.val
  let b := y'.val / y.val
  have ha : a ^ (m - 1) = 1 := by simp [a, div_pow, x.property, x'.property]
  have hb : b ^ (m - 1) = 1 := by simp [b, div_pow, y.property, y'.property]
  have hx : scale x a ha = x' := Subtype.ext (by simp [scale, a])
  have hy : scale y b hb = y' := Subtype.ext (by simp [scale, b])
  have he := h.equivariant x y a b ha hb
  rw [hx, hy] at he
  have hxy : a * b * (x.val * y.val) = x'.val * y'.val := by
    calc
      _ = (a * x.val) * (b * y.val) := by ac_rfl
      _ = _ := by simp [a, b]
  rw [quotientPoint, quotientPoint, he, ← hxy]
  exact mul_div_mul_left_eq_div _ _ _

private theorem eval_mapPoint {T : Type*} [CommRing T] [Algebra K T]
    (f : S →ₐ[K] T) {a : Kˣ} (x : FibrePoint m a S) :
    (fibreEquiv hm).symm (mapPoint f x) = f.comp ((fibreEquiv hm).symm x) := by
  apply AdjoinRoot.algHom_ext
  simp only [fibreEquiv, Equiv.coe_fn_symm_mk, AdjoinRoot.liftAlgHom_root, AlgHom.comp_apply]
  rfl

private theorem product_val {q r : Q}
    (x : FibrePoint m (s q) S) (y : FibrePoint m (s r) S) :
    ((productPoint M hm x y).val : S) =
      pair ((fibreEquiv hm).symm x) ((fibreEquiv hm).symm y) (M q r (root m (s (q * r)))) :=
  toPoint_coe hm ((pair ((fibreEquiv hm).symm x) ((fibreEquiv hm).symm y)).comp (M q r))

private theorem quotient_natural {T : Type*} [CommRing T] [Algebra K T]
    (f : S →ₐ[K] T) {q r : Q} (x : FibrePoint m (s q) S) (y : FibrePoint m (s r) S) :
    quotientPoint M hm (mapPoint f x) (mapPoint f y) =
      Units.map f.toRingHom (quotientPoint M hm x y) := by
  have hp : pair (f.comp ((fibreEquiv hm).symm x)) (f.comp ((fibreEquiv hm).symm y)) =
      f.comp (pair ((fibreEquiv hm).symm x) ((fibreEquiv hm).symm y)) := by
    apply Algebra.TensorProduct.ext
    · apply AlgHom.ext
      intro a
      simp [pair]
    · apply AlgHom.ext
      intro b
      simp [pair]
  have hmul : (productPoint M hm (mapPoint f x) (mapPoint f y)).val =
      Units.map f.toRingHom (productPoint M hm x y).val := by
    apply Units.ext
    change ((productPoint M hm (mapPoint f x) (mapPoint f y)).val : T) =
      f (↑(productPoint M hm x y).val)
    rw [product_val, product_val, eval_mapPoint, eval_mapPoint, hp, AlgHom.comp_apply]
  rw [quotientPoint, quotientPoint, hmul, _root_.map_div, map_mul]
  rfl

variable [Nontrivial K]

/-- The constant coefficient in the finite basis of powers of the root. -/
private def constantCoefficient (positive : 1 < m) (a : Kˣ) : FibreAlgebra m a →ₗ[K] K :=
  let npos := Nat.sub_pos_of_lt positive
  let hp : (X ^ (m - 1) - C (a : K)).Monic := monic_X_pow_sub_C _ npos.ne'
  let zeroIndex : Fin (X ^ (m - 1) - C (a : K)).natDegree :=
    ⟨0, (natDegree_X_pow_sub_C (r := (a : K))).symm ▸ npos⟩
  (AdjoinRoot.powerBasis' hp).basis.coord zeroIndex

@[simp] private theorem constantCoefficient_one (hm : 1 < m) (a : Kˣ) :
    constantCoefficient hm a 1 = 1 := by
  have atZero {p : K[X]} (b : PowerBasis K (AdjoinRoot p)) (i : Fin b.dim) (hi : i.val = 0) :
      b.basis.coord i 1 = 1 := by
    have hb : b.basis i = 1 := by rw [b.basis_eq_pow, hi, pow_zero]
    rw [← hb]
    simp only [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
  exact atZero _ _ rfl

private abbrev PairAlgebra (s : Q → Kˣ) (q r : Q) :=
  FibreAlgebra m (s q) ⊗[K] FibreAlgebra m (s r)

private def pairCoefficient (hm : 1 < m) (q r : Q) : PairAlgebra (m := m) s q r →ₗ[K] K :=
  (TensorProduct.lid K K).toLinearMap.comp
    (TensorProduct.map (constantCoefficient hm (s q)) (constantCoefficient hm (s r)))

omit [Group Q] in
@[simp] private theorem pairCoefficient_one (q r : Q) :
    pairCoefficient (s := s) hm q r 1 = 1 := by
  simp [pairCoefficient, Algebra.TensorProduct.one_def]

omit [Nontrivial K] in
private theorem retract_left {A : Type u} [CommRing A] [Algebra K A]
    (ε : A →ₗ[K] K) (x : A) :
    (TensorProduct.lid K A) (TensorProduct.map ε (LinearMap.id : A →ₗ[K] A)
      ((includeLeft : A →ₐ[K] A ⊗[K] A) x)) = algebraMap K A (ε x) := by
  simp [Algebra.TensorProduct.includeLeft_apply, Algebra.smul_def]

omit [Nontrivial K] in
private theorem retract_right {A : Type u} [CommRing A] [Algebra K A]
    (ε : A →ₗ[K] K) (hε : ε 1 = 1) (x : A) :
    (TensorProduct.lid K A) (TensorProduct.map ε (LinearMap.id : A →ₗ[K] A)
      ((includeRight : A →ₐ[K] A ⊗[K] A) x)) = x := by
  simp [Algebra.TensorProduct.includeRight_apply, hε]

omit [Nontrivial K] in
private theorem algebraMap_injective_of_retract {A : Type u} [CommRing A] [Algebra K A]
    (ε : A →ₗ[K] K) (hε : ε 1 = 1) : Function.Injective (algebraMap K A) := by
  have hleft (a : K) : ε (algebraMap K A a) = a := by
    have ha : algebraMap K A a = a • (1 : A) := by rw [Algebra.smul_def, mul_one]
    rw [ha, map_smul, hε, smul_eq_mul, mul_one]
  exact Function.LeftInverse.injective hleft

private def universalLeft (hm : 1 < m) (q r : Q) :
    FibrePoint m (s q) (PairAlgebra (m := m) s q r) :=
  fibreEquiv hm includeLeft

private def universalRight (hm : 1 < m) (q r : Q) :
    FibrePoint m (s r) (PairAlgebra (m := m) s q r) :=
  fibreEquiv hm includeRight

private def universalQuotient (M : AffineMultiplication m s) (hm : 1 < m) (q r : Q) :
    (PairAlgebra (m := m) s q r)ˣ :=
  quotientPoint M hm (universalLeft hm q r) (universalRight hm q r)

private theorem scalar_eq (h : Laws M hm hs) (q r : Q) :
    algebraMap K (PairAlgebra (m := m) s q r)
      (pairCoefficient (s := s) hm q r (universalQuotient M hm q r).val) =
      (universalQuotient M hm q r).val := by
  let A := PairAlgebra (m := m) s q r
  let l : A →ₐ[K] A ⊗[K] A := includeLeft
  let r' : A →ₐ[K] A ⊗[K] A := includeRight
  let x := universalLeft (s := s) hm q r
  let y := universalRight (s := s) hm q r
  have hq := quotient_constant h (mapPoint r' x) (mapPoint l x) (mapPoint r' y) (mapPoint l y)
  rw [quotient_natural, quotient_natural] at hq
  have he : l (universalQuotient M hm q r).val = r' (universalQuotient M hm q r).val :=
    congrArg Units.val hq
  let ε := pairCoefficient (s := s) hm q r
  have he' := congrArg (fun x => (TensorProduct.lid K A)
    (TensorProduct.map ε (LinearMap.id : A →ₗ[K] A) x)) he
  exact (retract_left ε _).symm.trans (he'.trans (retract_right ε (pairCoefficient_one q r) _))

omit [Nontrivial K] in
private theorem quotient_pow {q r : Q} (x : FibrePoint m (s q) S) (y : FibrePoint m (s r) S) :
    (quotientPoint M hm x y) ^ (m - 1) =
      Units.map (algebraMap K S) (s (q * r) / (s q * s r)) := by
  rw [quotientPoint, div_pow, mul_pow, (productPoint M hm x y).property, x.property, y.property,
    _root_.map_div, map_mul]

private theorem scalar_power (h : Laws M hm hs) (q r : Q) :
    (pairCoefficient (s := s) hm q r (universalQuotient M hm q r).val) ^ (m - 1) =
      ((s (q * r) / (s q * s r) : Kˣ) : K) := by
  apply algebraMap_injective_of_retract (pairCoefficient (s := s) hm q r) (pairCoefficient_one q r)
  rw [map_pow, scalar_eq h]
  exact congrArg Units.val (quotient_pow (M := M) (hm := hm)
    (universalLeft hm q r) (universalRight hm q r))

private def scalar (h : Laws M hm hs) (q r : Q) : Kˣ :=
  ((isUnit_pow_iff (by omega : m - 1 ≠ 0)).mp
    ((scalar_power h q r).symm ▸ (s (q * r) / (s q * s r)).isUnit)).unit

private theorem scalar_val (h : Laws M hm hs) (q r : Q) :
    (scalar h q r : K) = pairCoefficient (s := s) hm q r (universalQuotient M hm q r).val :=
  IsUnit.unit_spec _

private theorem quotient_formula (h : Laws M hm hs) {q r : Q}
    (x : FibrePoint m (s q) S) (y : FibrePoint m (s r) S) :
    quotientPoint M hm x y = Units.map (algebraMap K S) (scalar h q r) := by
  let f := (fibreEquiv hm).symm x
  let g := (fibreEquiv hm).symm y
  let F := pair f g
  have hl : mapPoint F (universalLeft (s := s) hm q r) = x := by
    apply (fibreEquiv hm).symm.injective
    rw [eval_mapPoint, universalLeft, Equiv.symm_apply_apply]
    exact AlgHom.ext (pair_left f g)
  have hr : mapPoint F (universalRight (s := s) hm q r) = y := by
    apply (fibreEquiv hm).symm.injective
    rw [eval_mapPoint, universalRight, Equiv.symm_apply_apply]
    exact AlgHom.ext (pair_right f g)
  have hn := quotient_natural (M := M) (hm := hm) F
    (universalLeft (s := s) hm q r) (universalRight (s := s) hm q r)
  rw [hl, hr] at hn
  apply hn.trans
  apply Units.ext
  change F (universalQuotient M hm q r).val = algebraMap K S (scalar h q r : K)
  rw [scalar_val, ← F.commutes, scalar_eq h]

private theorem product_formula (h : Laws M hm hs) {q r : Q}
    (x : FibrePoint m (s q) S) (y : FibrePoint m (s r) S) :
    (productPoint M hm x y).val = x.val * y.val * Units.map (algebraMap K S) (scalar h q r) := by
  rw [← quotient_formula h x y]
  rw [quotientPoint, mul_div_cancel]

omit [Nontrivial K] in
private theorem units_injective_of_retract {A : Type u} [CommRing A] [Algebra K A]
    (ε : A →ₗ[K] K) (hε : ε 1 = 1) :
    Function.Injective (Units.map (algebraMap K A).toMonoidHom) :=
  fun _ _ h => Units.ext (algebraMap_injective_of_retract ε hε (congrArg Units.val h))

/-- The descended constants with their normalization, cocycle and power equations. -/
def descend (h : Laws M hm hs) : Data K Q m where
  s := s
  c := scalar h
  s_one := hs
  one_left q := by
    let A := FibreAlgebra m (s q)
    let x : FibrePoint m (s q) A := fibreEquiv hm (AlgHom.id K A)
    have hx := h.one_left x
    rw [product_formula h] at hx
    apply units_injective_of_retract (constantCoefficient hm (s q))
      (constantCoefficient_one hm (s q))
    rw [map_one]
    apply mul_left_cancel (a := x.val)
    change x.val * Units.map (algebraMap K A).toMonoidHom _ = x.val * 1
    simpa [identityPoint] using hx
  one_right q := by
    let A := FibreAlgebra m (s q)
    let x : FibrePoint m (s q) A := fibreEquiv hm (AlgHom.id K A)
    have hx := h.one_right x
    rw [product_formula h] at hx
    apply units_injective_of_retract (constantCoefficient hm (s q))
      (constantCoefficient_one hm (s q))
    rw [map_one]
    apply mul_left_cancel (a := x.val)
    change x.val * Units.map (algebraMap K A).toMonoidHom _ = x.val * 1
    simpa [identityPoint] using hx
  law q r t := by
    let B := PairAlgebra (m := m) s q r
    let A := B ⊗[K] FibreAlgebra m (s t)
    let x : FibrePoint m (s q) A := mapPoint includeLeft (universalLeft hm q r)
    let y : FibrePoint m (s r) A := mapPoint includeLeft (universalRight hm q r)
    let z : FibrePoint m (s t) A := fibreEquiv hm includeRight
    let ε : A →ₗ[K] K := (TensorProduct.lid K K).toLinearMap.comp
      (TensorProduct.map (pairCoefficient hm q r) (constantCoefficient hm (s t)))
    have hε : ε 1 = 1 := by
      change (TensorProduct.lid K K)
        (TensorProduct.map (pairCoefficient hm q r) (constantCoefficient hm (s t))
          (1 ⊗ₜ[K] 1)) = 1
      simp
    have ha := h.assoc x y z
    simp only [product_formula h] at ha
    apply units_injective_of_retract ε hε
    simp only [map_mul]
    apply mul_left_cancel (a := x.val * y.val * z.val)
    let c (p k : Q) := Units.map (algebraMap K A).toMonoidHom (scalar h p k)
    change (x.val * y.val * z.val) * (c q r * c (q * r) t) =
      (x.val * y.val * z.val) * (c r t * c q (r * t))
    calc
      _ = x.val * y.val * c q r * z.val * c (q * r) t := by ac_rfl
      _ = x.val * (y.val * z.val * c r t) * c q (r * t) := ha
      _ = _ := by ac_rfl
  power q r := Units.ext ((congrArg (· ^ (m - 1)) (scalar_val h q r)).trans (scalar_power h q r))

/-- Evaluation in Kummer coordinates carries affine multiplication to the
descended multiplication over every coefficient algebra. -/
theorem fibre_mul (h : Laws M hm hs) {q r : Q}
    (f : FibreAlgebra m (s q) →ₐ[K] S) (g : FibreAlgebra m (s r) →ₐ[K] S) :
    fibreEquiv hm ((Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)).comp (M q r)) =
      mulFibre (descend h) (algebraMap K S) (fibreEquiv hm f) (fibreEquiv hm g) := by
  have hp := product_formula h (fibreEquiv hm f) (fibreEquiv hm g)
  simp only [productPoint, Equiv.symm_apply_apply] at hp
  exact Subtype.ext hp

end D5.S3.QuadraticForms.EvolutionAlgebras.Q43KummerMultiplicationDescent
