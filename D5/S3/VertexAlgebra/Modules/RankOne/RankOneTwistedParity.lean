/- GID: D5/S3/VertexAlgebra/Modules/RankOne/RankOneTwistedParity
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/Modules/RankOne/RankOneTwistedParity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Literal rank-one twisted oscillator parity sectors. -/

import D5.S3.VertexAlgebra.HalfFock.LatticeHalfFockOddCyclicExtraction
import Batteries.Tactic.OpenPrivate

/-! Parity irreducibility on one normalized coordinate of the actual half-Fock model. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace D5.S3.VertexAlgebra.RankOneTwistedParity

open LatticeGeneratingFieldLocality LatticeHalfFock LatticeHalfFockChargedTensorCoefficients
open LatticeHalfFockCorrectedField LatticeHalfFockFockNormalField LatticeHalfFockFiniteCorrection
open LatticeHalfFockCorrectedConformal (current_charged_zero_identity current_identity_coefficient)
open MvPolynomial
open scoped BigOperators TensorProduct

open private pair_enumeration polynomialField_one shiftField_zero
  current_singleton_identity_current tensorPair_eq_local tensorPair_finite_local
  from D5.S3.VertexAlgebra.LatticeHalfFockCorrectedConformal

noncomputable section

/-- The charge-zero quadratic state of source weight `r+2`. -/
def quadraticSource (D : LatticeData) (i : Fin D.rank) (r : ℕ) : Carrier D :=
  Finsupp.single 0 (X (i,r) * X (i,0))

private theorem quadratic_corr (D : LatticeData) (i : Fin D.rank) (r : ℕ) :
    Corr D 0 (X (i,r) * X (i,0)) =
      Finsupp.single 0 (X (i,r) * X (i,0)) +
        Finsupp.single (r+2) (C (pairScalar (r+1) 1 * (D.G i i : ℂ))) := by
  have h := Corr_monomial_enumeration D 0 _ [(i,r), (i,0)]
    (pair_enumeration D (i,r) (i,0))
  rw [show monomial (Finsupp.single (i,r) 1 + Finsupp.single (i,0) 1) (1 : ℂ) =
    X (i,r) * X (i,0) by simp [MvPolynomial.X]] at h
  rw [h]
  have word : correctionWord D 0 [(i,r), (i,0)] =
      X (some (i,r)) * X (some (i,0)) +
        C (pairScalar (r+1) 1 * (D.G i i : ℂ)) * X none ^ (r+2) := by
    rw [correctionWord_matching]
    simp [labelledRemainders, correctionWord, insertion, singletonPolynomial,
      bilinear, pairPolynomial, sourceWeight]
  rw [word, map_add, map_mul, map_mul, map_pow,
    optionEquivLeft_X_some, optionEquivLeft_X_some, optionEquivLeft_C,
    optionEquivLeft_X_none, map_add, ← Polynomial.C_mul]
  congr 1
  apply Finsupp.ext
  intro n
  change (Polynomial.C (C (pairScalar (r+1) 1 * (D.G i i : ℂ))) *
    Polynomial.X ^ (r+2)).coeff n = _
  rw [Polynomial.coeff_C_mul_X_pow]
  simp only [Finsupp.single_apply, eq_comm]

private theorem quadratic_field (D : LatticeData) (hu : IsUnit D.G.det)
    (i : Fin D.rank) (r : ℕ) :
    correctedField D hu (quadraticSource D i r) =
      singletonLinear D hu (i,r) (tensorCurrentField D (ActualGround D hu) i) +
        (pairScalar (r+1) 1 * (D.G i i : ℂ)) •
          shiftField D hu (r+2) FieldNormalProduct.identityField := by
  rw [quadraticSource, correctedField, Finsupp.lsum_single]
  change correctedSum D hu 0 (Corr D 0 (X (i,r) * X (i,0))) = _
  rw [quadratic_corr, map_add]
  simp only [correctedSum, Finsupp.lsum_single, LinearMap.comp_apply, shiftField_zero]
  rw [polynomialField_X_mul,
    show (X (i,0) : Oscillator D) = X (i,0) * 1 by rw [mul_one],
    polynomialField_X_mul, polynomialField_one, current_charged_zero_identity,
    current_singleton_identity_current]
  rw [show C (pairScalar (r+1) 1 * (D.G i i : ℂ)) =
      (pairScalar (r+1) 1 * (D.G i i : ℂ)) • (1 : Oscillator D) by
    rw [MvPolynomial.smul_eq_C_mul, mul_one]]
  rw [map_smul, polynomialField_one, current_charged_zero_identity, map_smul]

/-- The actual quadratic coefficient is a normal pair sum plus a scalar contraction.
The doubled exponent corresponds to twisted mode sum `m` and source weight `r+2`. -/
theorem quadratic_coefficient (D : LatticeData) (hu : IsUnit D.G.det)
    (i : Fin D.rank) (r : ℕ) (m : ℤ) (v : ActualTensor D hu) :
    (correctedField D hu (quadraticSource D i r)).coeff (-2*(m+r+2)) v =
      (∑ᶠ k : ℤ, jetScalar r k •
        tensorPair D (ActualGround D hu) i i k (m-k-1) v) +
      (if m = 0 then (pairScalar (r+1) 1 * (D.G i i : ℂ)) • v else 0) := by
  rw [quadratic_field]
  simp only [map_add, Pi.add_apply, LinearMap.add_apply, map_smul, Pi.smul_apply,
    LinearMap.smul_apply]
  rw [singletonLinear_coefficient, shiftField_coefficient_public, current_identity_coefficient]
  have hz : -2 * (m + (r : ℤ) + 2) + 2 * ((r+2 : ℕ) : ℤ) = 0 ↔ m = 0 := by
    push_cast
    omega
  simp only [hz, smul_ite, smul_zero]
  congr 1
  apply finsum_congr
  intro k
  have hp : (-2 * (m + (r : ℤ) + 2) + 2*k + 2*(r : ℤ) + 3) % 2 = 1 := by omega
  have hk : (-(-2 * (m + (r : ℤ) + 2) + 2*k + 2*(r : ℤ) + 3) - 3) / 2 = m-k-1 := by omega
  simp only [flatTerm, flatCoefficient, jetCurrent, tensorCurrentField,
    HVertexOperator.coeff_of_coeff, currentCoeff, ite_eq_left hp, hk, tensorPair_eq_local]
  split_ifs <;> simp [Module.End.mul_apply, tensorCurrent]

private def jetNode (k : ℤ) : ℂ := -(k : ℂ) - 3/2

private theorem jet_step (k : ℤ) (r : ℕ) :
    jetNode k * jetScalar r k =
      (r+1 : ℂ) * jetScalar (r+1) k + (r : ℂ) * jetScalar r k := by
  unfold jetScalar
  rw [Finset.prod_range_succ, Nat.factorial_succ]
  push_cast
  have h : (r.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
  have h' : (r+1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
  unfold jetNode
  field_simp [h, h']
  ring

/-- The finite interpolation argument of LatticeOddSourceGeneration with the
native half-integer jet weights. -/
private theorem summand_mem_of_jet_moments {V : Type*} [AddCommGroup V] [Module ℂ V]
    (W : Submodule ℂ V) (f : ℤ → V) (s : Finset ℤ)
    (hs : Function.support f ⊆ s)
    (hmem : ∀ r : ℕ, (∑ k ∈ s, jetScalar r k • f k) ∈ W) (t : ℤ) :
    f t ∈ W := by
  classical
  by_cases ht : t ∈ s
  · let moment (g : ℤ → ℂ) (r : ℕ) : V :=
      ∑ k ∈ s, (g k * jetScalar r k) • f k
    have step (g : ℤ → ℂ) (c : ℂ) (hg : ∀ r, moment g r ∈ W) (r : ℕ) :
        moment (fun k => (jetNode k - c) * g k) r ∈ W := by
      have he : moment (fun k => (jetNode k - c) * g k) r =
          (r+1 : ℂ) • moment g (r+1) + ((r : ℂ)-c) • moment g r := by
        unfold moment
        simp only [Finset.smul_sum, ← Finset.sum_add_distrib, smul_smul]
        apply Finset.sum_congr rfl
        intro k _
        rw [← add_smul]
        congr 1
        linear_combination g k * jet_step k r
      rw [he]
      exact W.add_mem (W.smul_mem _ (hg _)) (W.smul_mem _ (hg _))
    have prod_mem (u : Finset ℤ) :
        ∀ r, moment (fun k => ∏ j ∈ u, (jetNode k - jetNode j)) r ∈ W := by
      induction u using Finset.induction_on with
      | empty => simpa [moment] using hmem
      | @insert j u hj ih =>
        simp only [Finset.prod_insert hj]
        exact step _ (jetNode j) ih
    let weight (k : ℤ) : ℂ := ∏ j ∈ s.erase t, (jetNode k - jetNode j)
    have hzero (k : ℤ) (hk : k ∈ s) (hne : k ≠ t) : weight k = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, hk⟩) (sub_self _)
    have hinj : Function.Injective jetNode := by
      intro a b hab
      apply Int.cast_injective (α := ℂ)
      unfold jetNode at hab
      linear_combination -hab
    have hn : weight t ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro j hj
      exact sub_ne_zero.mpr (fun hh => (Finset.mem_erase.mp hj).1 (hinj hh).symm)
    have h := prod_mem (s.erase t) 0
    change moment weight 0 ∈ W at h
    simp only [moment, jetScalar, Finset.range_zero, Finset.prod_empty, Nat.factorial_zero,
      Nat.cast_one, div_one, mul_one] at h
    rw [Finset.sum_eq_single_of_mem t ht (fun k hk hne => by rw [hzero k hk hne, zero_smul])] at h
    exact (W.smul_mem_iff hn).mp h
  · have hz : f t = 0 := by
      by_contra h
      exact ht (hs h)
    exact hz ▸ W.zero_mem

/-- Stability under the native charge-zero quadratic coefficients on all inputs. -/
def QuadraticStable (D : LatticeData) (hu : IsUnit D.G.det) (i : Fin D.rank)
    (W : Submodule ℂ (ActualTensor D hu)) : Prop :=
  ∀ (r : ℕ) (m : ℤ) (v : ActualTensor D hu), v ∈ W →
    (correctedField D hu (quadraticSource D i r)).coeff (-2*(m+r+2)) v ∈ W

private theorem normalPair_mem_of_coefficients (D : LatticeData) (hu : IsUnit D.G.det) (i : Fin D.rank)
    (W : Submodule ℂ (ActualTensor D hu)) (k l : ℤ) (v : ActualTensor D hu) (hv : v ∈ W)
    (hcoeff : ∀ (r : ℕ) (m : ℤ),
      (correctedField D hu (quadraticSource D i r)).coeff (-2*(m+r+2)) v ∈ W) :
    tensorPair D (ActualGround D hu) i i k l v ∈ W := by
  classical
  let m := k+l+1
  let f (a : ℤ) := tensorPair D (ActualGround D hu) i i a (m-a-1) v
  let s := (tensorPair_finite_local D hu i i m v).toFinset
  have hs : Function.support f ⊆ s := by simp [s, f]
  have hm (r : ℕ) : (∑ a ∈ s, jetScalar r a • f a) ∈ W := by
    have h := hcoeff r m
    rw [quadratic_coefficient] at h
    have hc : (if m = 0 then (pairScalar (r+1) 1 * (D.G i i : ℂ)) • v else 0) ∈ W := by
      split_ifs
      · exact W.smul_mem _ hv
      · exact W.zero_mem
    rw [← finsum_eq_sum_of_support_subset _ (fun a ha => hs (by
      change f a ≠ 0
      exact fun hz => ha (by simp [hz])))]
    exact (W.add_mem_iff_left hc).mp h
  have h := summand_mem_of_jet_moments W f s hs hm k
  simpa only [f, m, show k+l+1-k-1 = l by omega] using h

/-- Undoing normal ordering adds a scalar multiple of the input. -/
private theorem currentPair_mem_of_coefficients (D : LatticeData) (hu : IsUnit D.G.det) (i : Fin D.rank)
    (W : Submodule ℂ (ActualTensor D hu)) (k l : ℤ) (v : ActualTensor D hu) (hv : v ∈ W)
    (hcoeff : ∀ (r : ℕ) (m : ℤ),
      (correctedField D hu (quadraticSource D i r)).coeff (-2*(m+r+2)) v ∈ W) :
    tensorCurrent D (ActualGround D hu) i k
      (tensorCurrent D (ActualGround D hu) i l v) ∈ W := by
  have hp := normalPair_mem_of_coefficients D hu i W k l v hv hcoeff
  rw [tensorPair_eq_local] at hp
  by_cases hk : k < 0
  · simpa only [ite_eq_left hk, Module.End.mul_apply] using hp
  · rw [ite_eq_right hk, Module.End.mul_apply] at hp
    let c : ℂ := if k+l+1 = 0 then frequency k * (D.G i i : ℂ) else 0
    have hcomm (u : ActualTensor D hu) :
        tensorCurrent D (ActualGround D hu) i k (tensorCurrent D (ActualGround D hu) i l u) -
          tensorCurrent D (ActualGround D hu) i l (tensorCurrent D (ActualGround D hu) i k u) =
          c • u := by
      apply (ActualTensorGroundIntersection.coordinates D hu).injective
      funext b
      simp only [tensorCurrent, map_sub, Pi.sub_apply, map_smul, Pi.smul_apply,
        ActualTensorGroundIntersection.coordinates_tensorEnd]
      simpa only [c, ite_smul, zero_smul] using
        current_heisenberg_apply D i i k l (ActualTensorGroundIntersection.coordinates D hu u b)
    rw [sub_eq_iff_eq_add.mp (hcomm v)]
    exact W.add_mem (W.smul_mem _ hv) hp

/-- Pointwise extraction on every actual tensor. The copy of the input accounts
for the scalar contraction and the scalar commutator. -/
theorem currentPair_mem_span (D : LatticeData) (hu : IsUnit D.G.det) (i : Fin D.rank)
    (k l : ℤ) (v : ActualTensor D hu) :
    tensorCurrent D (ActualGround D hu) i k
      (tensorCurrent D (ActualGround D hu) i l v) ∈
      Submodule.span ℂ (insert v (Set.range (fun rm : ℕ × ℤ =>
        (correctedField D hu (quadraticSource D i rm.1)).coeff (-2*(rm.2+rm.1+2)) v))) := by
  apply currentPair_mem_of_coefficients D hu i _ k l v
  · exact Submodule.subset_span (Set.mem_insert _ _)
  · intro r m
    exact Submodule.subset_span (Set.mem_insert_of_mem _ ⟨(r,m), rfl⟩)

theorem currentPair_mem (D : LatticeData) (hu : IsUnit D.G.det) (i : Fin D.rank)
    (W : Submodule ℂ (ActualTensor D hu)) (hW : QuadraticStable D hu i W)
    (k l : ℤ) (v : ActualTensor D hu) (hv : v ∈ W) :
    tensorCurrent D (ActualGround D hu) i k
      (tensorCurrent D (ActualGround D hu) i l v) ∈ W :=
  currentPair_mem_of_coefficients D hu i W k l v hv (fun r m => hW r m v hv)

/- The finite derivative-word descent follows LatticeHalfFockOddCyclicExtraction.
   Here each polynomial has a single fixed ground factor. -/

abbrev Fock := MvPolynomial ℕ ℂ

/-- The normalized variable is the application of the normalized creation mode. -/
def coordinate (D : LatticeData) (i : Fin D.rank) (a : ℂ) : Fock →ₐ[ℂ] Oscillator D :=
  aeval (fun n => a • (X (i,n) : Oscillator D))

def put (D : LatticeData) (hu : IsUnit D.G.det) (i : Fin D.rank) (a : ℂ)
    (g : ActualGround D hu) : Fock →ₗ[ℂ] ActualTensor D hu where
  toFun p := coordinate D i a p ⊗ₜ[ℂ] g
  map_add' p q := by simp [TensorProduct.add_tmul]
  map_smul' c p := by simp [TensorProduct.smul_tmul']

private theorem coordinate_injective (D : LatticeData) (i : Fin D.rank) (a : ℂ)
    (ha : a ≠ 0) : Function.Injective (coordinate D i a) := by
  classical
  let retract : Oscillator D →ₐ[ℂ] Fock :=
    aeval (fun x => if x.1 = i then a⁻¹ • (X x.2 : Fock) else 0)
  have h : retract.comp (coordinate D i a) = AlgHom.id ℂ Fock := by
    ext n
    simp [coordinate, retract, smul_smul, ha]
  have hl : Function.LeftInverse retract (coordinate D i a) :=
    fun p => DFunLike.congr_fun h p
  exact hl.injective

theorem put_injective (D : LatticeData) (hu : IsUnit D.G.det) (i : Fin D.rank) (a : ℂ)
    (ha : a ≠ 0) (g : ActualGround D hu) (hg : g ≠ 0) :
    Function.Injective (put D hu i a g) := by
  obtain ⟨b, hb⟩ : ∃ b, g b ≠ 0 := by
    by_contra! h
    exact hg (funext h)
  intro p q hpq
  apply coordinate_injective D i a ha
  have h := congrArg (fun t => ActualTensorGroundIntersection.coordinates D hu t b) hpq
  change ActualTensorGroundIntersection.coordinates D hu (coordinate D i a p ⊗ₜ[ℂ] g) b =
    ActualTensorGroundIntersection.coordinates D hu (coordinate D i a q ⊗ₜ[ℂ] g) b at h
  rw [ActualTensorGroundIntersection.coordinates_tmul,
    ActualTensorGroundIntersection.coordinates_tmul] at h
  exact (smul_right_injective _ hb) h

/-- The signed label k denotes physical frequency k+1/2. -/
def oscillator (k : ℤ) : Module.End ℂ Fock :=
  if k < 0 then LinearMap.mulLeft ℂ (X (-k-1).toNat)
  else frequency k • (pderiv k.toNat).toLinearMap

private theorem annihilate_coordinate (D : LatticeData) (i : Fin D.rank) (a : ℂ)
    (hn : a * (a * (D.G i i : ℂ)) = 1) (k : ℕ) (p : Fock) :
    a • LatticeActualAnnihilation.annihilate D i k (coordinate D i a p) =
      coordinate D i a (pderiv k p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp [coordinate, MvPolynomial.algebraMap_eq, ← LatticeActualAnnihilation.annihilation_apply]
  | add p q hp hq => simpa only [map_add, smul_add, Derivation.map_add] using congrArg₂ (· + ·) hp hq
  | mul_X p n ih =>
    rw [map_mul, LatticeActualAnnihilation.annihilate_mul, smul_add,
      pderiv_mul, map_add, map_mul, map_mul, ← ih, smul_mul_assoc]
    congr 1
    rw [← mul_smul_comm]
    congr 1
    simp only [coordinate, aeval_X, map_smul, LatticeActualAnnihilation.annihilate_X, pderiv_X]
    by_cases h : k = n
    · simp [h, smul_smul, hn]
    · simp [h, Ne.symm h]

/-- Single normalized currents act on the literal polynomial and leave the ground unchanged. -/
theorem normalized_current (D : LatticeData) (hu : IsUnit D.G.det) (i : Fin D.rank)
    (a : ℂ) (hn : a * (a * (D.G i i : ℂ)) = 1) (g : ActualGround D hu)
    (k : ℤ) (p : Fock) :
    a • tensorCurrent D (ActualGround D hu) i k (put D hu i a g p) =
      put D hu i a g (oscillator k p) := by
  simp only [put, LinearMap.coe_mk, AddHom.coe_mk, tensorCurrent, tensorEnd,
    TensorProduct.map_tmul, LinearMap.id_apply]
  rw [TensorProduct.smul_tmul']
  apply congrArg (fun q : Oscillator D => q ⊗ₜ[ℂ] g)
  by_cases hk : k < 0
  · simp [current, oscillator, hk, coordinate, LinearMap.mulLeft_apply]
  · simp only [current, oscillator, hk, ite_false, LinearMap.smul_apply,
      Derivation.coeFn_coe, map_smul]
    rw [smul_comm a, annihilate_coordinate D i a hn]

private theorem frequency_nat_ne_zero (n : ℕ) : frequency (n : ℤ) ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  simp [frequency] at hr
  exact (ne_of_gt (by positivity : 0 < (n : ℝ) + 2⁻¹)) hr

private theorem pderivPair_mem (S : Submodule ℂ Fock)
    (h : ∀ k l (p : Fock), p ∈ S → oscillator k (oscillator l p) ∈ S)
    (k l : ℕ) (p : Fock) (hp : p ∈ S) : pderiv k (pderiv l p) ∈ S := by
  have hm := h k l p hp
  simp only [oscillator, Int.natCast_nonneg,
    not_lt.mpr, ite_false, LinearMap.smul_apply, Int.toNat_natCast,
    LinearMap.map_smul, Derivation.coeFn_coe, smul_smul] at hm
  exact (S.smul_mem_iff (mul_ne_zero (frequency_nat_ne_zero k) (frequency_nat_ne_zero l))).mp hm

private theorem mulPderiv_mem (S : Submodule ℂ Fock)
    (h : ∀ k l (p : Fock), p ∈ S → oscillator k (oscillator l p) ∈ S)
    (k l : ℕ) (p : Fock) (hp : p ∈ S) : X k * pderiv l p ∈ S := by
  have hm := h (-(k : ℤ)-1) l p hp
  have hk : -(-(k : ℤ)-1)-1 = k := by omega
  simpa [oscillator, show -(k : ℤ)-1 < 0 by omega, hk, not_lt.mpr (Int.natCast_nonneg l),
    LinearMap.mulLeft_apply, mul_smul_comm, S.smul_mem_iff (frequency_nat_ne_zero l)] using hm

private theorem mulPair_mem (S : Submodule ℂ Fock)
    (h : ∀ k l (p : Fock), p ∈ S → oscillator k (oscillator l p) ∈ S)
    (k l : ℕ) (p : Fock) (hp : p ∈ S) : X k * (X l * p) ∈ S := by
  have hidx (n : ℕ) : -(-(n : ℤ)-1)-1 = n := by omega
  simpa [oscillator, show ∀ n : ℕ, -(n : ℤ)-1 < 0 by omega, hidx, LinearMap.mulLeft_apply]
    using h (-(k : ℤ)-1) (-(l : ℤ)-1) p hp

/-- The parity of a monomial is its total number of creation operators modulo two. -/
def polynomialParity (e : ℕ) : Submodule ℂ Fock where
  carrier := {p | ∀ d, d.degree % 2 ≠ e → p.coeff d = 0}
  zero_mem' := by simp
  add_mem' := by
    intro p q hp hq d hd
    change (p+q).coeff d = 0
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp d hd, hq d hd, add_zero]
  smul_mem' := by
    intro c p hp d hd
    change (c • p).coeff d = 0
    rw [coeff_smul, hp d hd, smul_zero]

private def derivativeWord : List ℕ → Fock → Fock
  | [], p => p
  | k :: w, p => pderiv k (derivativeWord w p)

private def exponent (w : List ℕ) : ℕ →₀ ℕ := Multiset.toFinsupp (w : Multiset ℕ)

private theorem exponent_cons (k : ℕ) (w : List ℕ) :
    exponent (k :: w) = Finsupp.single k 1 + exponent w := by
  change Multiset.toFinsupp (k ::ₘ (w : Multiset ℕ)) = _
  rw [← Multiset.singleton_add, Multiset.toFinsupp_add, Multiset.toFinsupp_singleton]
  rfl

private theorem exponent_degree (w : List ℕ) : (exponent w).degree = w.length := by
  induction w with
  | nil => simp [exponent]
  | cons k w ih => simp [exponent_cons, ih, Nat.add_comm]

private theorem coeff_derivativeWord (w : List ℕ) (p : Fock) (d : ℕ →₀ ℕ) :
    (derivativeWord w p).coeff d ≠ 0 ↔ p.coeff (d + exponent w) ≠ 0 := by
  induction w generalizing d with
  | nil => simp [derivativeWord, exponent]
  | cons k w ih =>
    rw [derivativeWord, coeff_pderiv, mul_ne_zero_iff, and_iff_left
      (show (d k : ℂ)+1 ≠ 0 by exact_mod_cast Nat.add_one_ne_zero (d k)),
      ih, exponent_cons, add_assoc]

private theorem derivativeWord_mem (S : Submodule ℂ Fock)
    (h : ∀ k l (p : Fock), p ∈ S → oscillator k (oscillator l p) ∈ S)
    (w : List ℕ) (hw : w.length % 2 = 0) (p : Fock) (hp : p ∈ S) :
    derivativeWord w p ∈ S := by
  induction w using List.twoStepInduction with
  | nil => exact hp
  | singleton k => simp at hw
  | cons_cons k l w ih _ =>
    exact pderivPair_mem S h k l _ (ih (by simp only [List.length_cons] at hw; omega))

private theorem exponent_occurrences (d : ℕ →₀ ℕ) :
    exponent (Finsupp.toMultiset d).toList = d := by
  simp [exponent]

private theorem extract_seed (S : Submodule ℂ Fock) (e : ℕ) (he : e < 2)
    (hS : S ≠ ⊥) (hparity : S ≤ polynomialParity e)
    (h : ∀ k l (p : Fock), p ∈ S → oscillator k (oscillator l p) ∈ S) :
    (if e = 0 then 1 else X 0) ∈ S := by
  classical
  obtain ⟨p, hp, hp0⟩ := S.ne_bot_iff.mp hS
  obtain ⟨d, hd, hmax⟩ := Finset.exists_max_image p.support Finsupp.degree
    (MvPolynomial.support_nonempty.mpr hp0)
  have hde : d.degree % 2 = e := by
    by_contra hn
    exact mem_support_iff.mp hd (hparity hp d hn)
  have extract (q t : ℕ →₀ ℕ) (hsplit : q+t = d) (ht : t.degree = e) :
      ∃ u ∈ S, u.coeff t ≠ 0 ∧ ∀ b, u.coeff b ≠ 0 → b.degree = e := by
    let w := (Finsupp.toMultiset q).toList
    have hq : exponent w = q := exponent_occurrences q
    have hdegrees : q.degree + e = d.degree := by
      simpa only [map_add, ht] using congrArg Finsupp.degree hsplit
    have hw : w.length % 2 = 0 := by
      rw [← exponent_degree, hq]
      omega
    refine ⟨derivativeWord w p, derivativeWord_mem S h w hw p hp, ?_, ?_⟩
    · apply (coeff_derivativeWord w p t).mpr
      simpa only [hq, add_comm t q, hsplit] using mem_support_iff.mp hd
    · intro b hb
      have hmem := derivativeWord_mem S h w hw p hp
      have hodd : b.degree % 2 = e := by
        by_contra hn
        exact hb (hparity hmem b hn)
      have bound := hmax _ (mem_support_iff.mpr ((coeff_derivativeWord _ _ _).mp hb))
      rw [hq, map_add] at bound
      omega
  by_cases he0 : e = 0
  · obtain ⟨u, hu, hcoef, hdeg⟩ := extract d 0 (add_zero _) (by simp [he0])
    have huC : u = C (u.coeff 0) := by
      ext b
      by_cases hb : b = 0
      · subst b
        simp
      · rw [coeff_C_of_ne_zero hb]
        by_contra hn
        exact hb ((Finsupp.degree_eq_zero_iff b).mp ((hdeg b hn).trans he0))
    rw [ite_eq_left he0]
    rw [huC, show C (u.coeff 0) = u.coeff 0 • (1 : Fock) by simp [smul_eq_C_mul]] at hu
    exact (S.smul_mem_iff hcoef).mp hu
  · have he1 : e = 1 := by omega
    have hd0 : d ≠ 0 := by
      intro hz
      simp [hz, he1] at hde
    obtain ⟨k, hk⟩ := Finsupp.support_nonempty_iff.mpr hd0
    obtain ⟨u, hu, hcoef, hdeg⟩ :=
      extract (d - Finsupp.single k 1) (Finsupp.single k 1)
        (Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.mp hk)) (by simp [he1])
    have hpderiv : pderiv k u = C (u.coeff (Finsupp.single k 1)) := by
      ext b
      rw [coeff_pderiv]
      by_cases hb : b = 0
      · subst b
        simp
      · rw [coeff_C_of_ne_zero hb]
        have hc : u.coeff (b + Finsupp.single k 1) = 0 := by
          by_contra hn
          have hb' := hdeg _ hn
          rw [map_add, Finsupp.degree_single, he1] at hb'
          exact hb ((Finsupp.degree_eq_zero_iff b).mp (by omega))
        rw [hc, zero_mul]
    have hm := mulPderiv_mem S h 0 k u hu
    rw [hpderiv, mul_comm, C_mul'] at hm
    rw [ite_eq_right he0]
    exact (S.smul_mem_iff hcoef).mp hm

private theorem generate_of_seed (S : Submodule ℂ Fock) (e : ℕ)
    (h : ∀ k l (p : Fock), p ∈ S → oscillator k (oscillator l p) ∈ S)
    (hseed : (if e = 0 then 1 else X 0) ∈ S) : polynomialParity e ≤ S := by
  classical
  have wordMem (w : List ℕ) (hw : w.length % 2 = e) :
      (w.map (fun k => (X k : Fock))).prod ∈ S := by
    induction w using List.twoStepInduction with
    | nil =>
      have he : e = 0 := by simpa using hw.symm
      simpa [he] using hseed
    | singleton k =>
      have he : e = 1 := by simpa using hw.symm
      have hx : (X 0 : Fock) ∈ S := by simpa [he] using hseed
      simpa using mulPderiv_mem S h k 0 (X 0) hx
    | cons_cons k l w ih _ =>
      exact mulPair_mem S h k l _ (ih (by simp only [List.length_cons] at hw; omega))
  intro p hp
  rw [p.as_sum]
  apply S.sum_mem
  intro d hd
  have he : d.degree % 2 = e := by
    by_contra hn
    exact mem_support_iff.mp hd (hp d hn)
  let w := (Finsupp.toMultiset d).toList
  have hwd : exponent w = d := exponent_occurrences d
  have hm : (w.map (fun k => (X k : Fock))).prod = monomial d 1 := by
    rw [← hwd]
    induction w with
    | nil => simp [exponent]
    | cons k w ih =>
      rw [List.map_cons, List.prod_cons, ih, exponent_cons]
      simp [MvPolynomial.X, monomial_mul_monomial]
  have hmS : monomial d (1 : ℂ) ∈ S := hm ▸ wordMem w (by rwa [← exponent_degree, hwd])
  have hs := S.smul_mem (p.coeff d) hmS
  rw [smul_monomial, smul_eq_mul, mul_one] at hs
  exact hs

/-- Both parity sectors are generated from the vector extracted from any nonzero
subspace stable under all pairs of signed modes. -/
theorem polynomial_irreducible (S : Submodule ℂ Fock) (e : ℕ) (he : e < 2)
    (hS : S ≠ ⊥) (hparity : S ≤ polynomialParity e)
    (h : ∀ k l (p : Fock), p ∈ S → oscillator k (oscillator l p) ∈ S) :
    (if e = 0 then 1 else X 0) ∈ S ∧ S = polynomialParity e :=
  let hseed := extract_seed S e he hS hparity h
  ⟨hseed, le_antisymm hparity (generate_of_seed S e h hseed)⟩

/-- A word in the untwisted negative modes of the chosen coordinate. -/
def coordinateWord (D : LatticeData) (i : Fin D.rank) (w : List ℕ) : Oscillator D :=
  (w.map (fun n => (X (i,n) : Oscillator D))).prod

/-- Precisely the linear span of even oscillator words at charge zero. Rescaling
the coordinate by a nonzero scalar gives the same span. -/
def evenHeisenberg (D : LatticeData) (i : Fin D.rank) : Submodule ℂ (Carrier D) :=
  Submodule.span ℂ {v | ∃ w : List ℕ, w.length % 2 = 0 ∧
    v = Finsupp.single 0 (coordinateWord D i w)}

theorem quadraticSource_mem (D : LatticeData) (i : Fin D.rank) (r : ℕ) :
    quadraticSource D i r ∈ evenHeisenberg D i :=
  Submodule.subset_span ⟨[r,0], by simp, by simp [quadraticSource, coordinateWord]⟩

/-- Stability for the integer modes of the actual even rank-one Heisenberg sources. -/
def EvenStable (D : LatticeData) (hu : IsUnit D.G.det) (i : Fin D.rank)
    (W : Submodule ℂ (ActualTensor D hu)) : Prop :=
  ∀ (s : Carrier D), s ∈ evenHeisenberg D i → ∀ (m : ℤ) (v : ActualTensor D hu), v ∈ W →
    (correctedField D hu s).coeff (2*m) v ∈ W

/-- The literal rank-one twisted parity sector on a single ground line. -/
def sector (D : LatticeData) (hu : IsUnit D.G.det) (i : Fin D.rank) (a : ℂ)
    (g : ActualGround D hu) (e : ℕ) : Submodule ℂ (ActualTensor D hu) :=
  (polynomialParity e).map (put D hu i a g)

/-- Any nonzero stable subspace of either rank-one parity sector contains the
appropriate lowest vector and equals the whole sector. -/
theorem irreducible (D : LatticeData) (hu : IsUnit D.G.det) (i : Fin D.rank) (a : ℂ)
    (hn : a * (a * (D.G i i : ℂ)) = 1) (g : ActualGround D hu) (hg : g ≠ 0)
    (e : ℕ) (he : e < 2) (W : Submodule ℂ (ActualTensor D hu))
    (hW : W ≠ ⊥) (hparity : W ≤ sector D hu i a g e) (hstable : EvenStable D hu i W) :
    put D hu i a g (if e = 0 then 1 else X 0) ∈ W ∧ W = sector D hu i a g e := by
  let P := put D hu i a g
  let S := W.comap P
  have ha : a ≠ 0 := by
    intro hz
    simp [hz] at hn
  have hinj := put_injective D hu i a ha g hg
  have hquad : QuadraticStable D hu i W := by
    intro r m v hv
    have key := hstable _ (quadraticSource_mem D i r) (-(m+r+2)) v hv
    simpa only [mul_neg, neg_mul] using key
  have hS : S ≠ ⊥ := by
    obtain ⟨v, hv, hv0⟩ := W.ne_bot_iff.mp hW
    obtain ⟨p, _, rfl⟩ := Submodule.mem_map.mp (hparity hv)
    refine S.ne_bot_iff.mpr ⟨p, hv, ?_⟩
    intro hp
    exact hv0 (by simp [hp])
  have hSpar : S ≤ polynomialParity e := by
    intro p hp
    obtain ⟨q, hq, heq⟩ := Submodule.mem_map.mp (hparity (show P p ∈ W from hp))
    exact hinj heq ▸ hq
  have hpairs (k l : ℤ) (p : Fock) (hp : p ∈ S) : oscillator k (oscillator l p) ∈ S := by
    change P (oscillator k (oscillator l p)) ∈ W
    dsimp only [P]
    rw [← normalized_current D hu i a hn g k, ← normalized_current D hu i a hn g l, map_smul]
    exact W.smul_mem a (W.smul_mem a (currentPair_mem D hu i W hquad k l _ hp))
  obtain ⟨hseed, heq⟩ := polynomial_irreducible S e he hS hSpar hpairs
  refine ⟨hseed, le_antisymm hparity ?_⟩
  intro v hv
  obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp hv
  exact show p ∈ S from heq.symm ▸ hp

private theorem oscillator_parity (k : ℤ) (p : Fock) (e : ℕ)
    (hp : p ∈ polynomialParity e) : oscillator k p ∈ polynomialParity ((e+1)%2) := by
  classical
  intro d hd
  by_cases hk : k < 0
  · simp only [oscillator, ite_eq_left hk, LinearMap.mulLeft_apply, coeff_X_mul']
    split_ifs with h
    · apply hp
      have hsplit := Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.mp h)
      have hdeg := congrArg Finsupp.degree hsplit
      rw [map_add, Finsupp.degree_single] at hdeg
      omega
    · rfl
  · simp only [oscillator, ite_eq_right hk, LinearMap.smul_apply,
      Derivation.coeFn_coe, coeff_smul, coeff_pderiv]
    rw [show p.coeff (d + Finsupp.single k.toNat 1) = 0 by
      apply hp
      rw [map_add, Finsupp.degree_single]
      omega]
    simp

private theorem jet_sector (D : LatticeData) (hu : IsUnit D.G.det) (i : Fin D.rank)
    (a : ℂ) (hn : a * (a * (D.G i i : ℂ)) = 1) (g : ActualGround D hu)
    (n : ℕ) (k : ℤ) (e : ℕ) (v : ActualTensor D hu)
    (hv : v ∈ sector D hu i a g e) :
    jetCurrent D hu (i,n) k v ∈ sector D hu i a g ((e+1)%2) := by
  have ha : a ≠ 0 := by
    intro hz
    simp [hz] at hn
  obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp hv
  have h : a • tensorCurrent D (ActualGround D hu) i k (put D hu i a g p) ∈
      sector D hu i a g ((e+1)%2) := by
    rw [normalized_current D hu i a hn g]
    exact Submodule.mem_map.mpr ⟨_, oscillator_parity k p e hp, rfl⟩
  exact (sector D hu i a g _).smul_mem _ (((sector D hu i a g _).smul_mem_iff ha).mp h)

private theorem normal_word_sector (D : LatticeData) (hu : IsUnit D.G.det) (i : Fin D.rank)
    (a : ℂ) (hn : a * (a * (D.G i i : ℂ)) = 1) (g : ActualGround D hu)
    (w : List (Index D)) (hw : ∀ x ∈ w, x.1 = i)
    (d : ℤ) (e : ℕ) (he : e < 2) (v : ActualTensor D hu) (hv : v ∈ sector D hu i a g e) :
    (wordField D hu FieldNormalProduct.identityField w).coeff d v ∈
      sector D hu i a g ((e+w.length)%2) := by
  have term (w : List (Index D)) (hw : ∀ x ∈ w, x.1 = i)
      (modes : ModeTuple D w) (d : ℤ) (e : ℕ) (he : e < 2) (v : ActualTensor D hu)
      (hv : v ∈ sector D hu i a g e) :
      flatCoefficient D hu FieldNormalProduct.identityField w modes d v ∈
        sector D hu i a g ((e+w.length)%2) := by
    induction w generalizing e d v with
    | nil =>
      rw [flatCoefficient, current_identity_coefficient]
      simp only [List.length_nil, add_zero, Nat.mod_eq_of_lt he]
      split_ifs
      · exact hv
      · exact Submodule.zero_mem _
    | cons x w ih =>
      rcases x with ⟨j,n⟩
      have hji : j = i := hw _ (List.mem_cons_self)
      subst j
      have ht : ∀ x ∈ w, x.1 = i := fun x hx => hw x (List.mem_cons_of_mem _ hx)
      let d' := d + 2 * modes.1 + 2 * (n : ℤ) + 3
      simp only [flatCoefficient]
      split_ifs
      · rw [Module.End.mul_apply]
        have h := jet_sector D hu i a hn g n modes.1 ((e+w.length)%2)
          (flatCoefficient D hu FieldNormalProduct.identityField w modes.2 d' v)
          (ih ht modes.2 d' e he v hv)
        rwa [show ((e+w.length)%2+1)%2 = (e+((i,n)::w).length)%2 by simp only [List.length_cons]; omega] at h
      · rw [Module.End.mul_apply]
        have h := ih ht modes.2 d' ((e+1)%2) (by omega) _ (jet_sector D hu i a hn g n modes.1 e v hv)
        rwa [show ((e+1)%2+w.length)%2 = (e+((i,n)::w).length)%2 by simp only [List.length_cons]; omega] at h
  rw [wordField_coefficient]
  rw [finsum_eq_sum _ (flatTerm_finite D hu FieldNormalProduct.identityField w d v)]
  exact (sector D hu i a g _).sum_mem (fun m _ => term w hw m d e he v hv)

private def rawWord (D : LatticeData) (w : List (Index D)) : Oscillator D :=
  (w.map (fun x => (X x : Oscillator D))).prod

private theorem normal_polynomial_word (D : LatticeData) (hu : IsUnit D.G.det)
    (w : List (Index D)) : polynomialField D hu 0 (rawWord D w) =
      wordField D hu FieldNormalProduct.identityField w := by
  induction w with
  | nil =>
    rw [show rawWord D [] = 1 by rfl, polynomialField_one, current_charged_zero_identity]
    apply HVertexOperator.coeff_inj
    funext d
    apply LinearMap.ext
    intro v
    rw [wordField_coefficient]
    change FieldNormalProduct.identityField.coeff d v =
      ∑ᶠ _ : Unit, FieldNormalProduct.identityField.coeff d v
    exact (finsum_unique (fun _ : Unit => FieldNormalProduct.identityField.coeff d v)).symm
  | cons x w ih =>
    simp only [rawWord, List.map_cons, List.prod_cons] at *
    rw [polynomialField_X_mul, ih, wordField_cons_singleton]

/-- A correction monomial with an explicit shift and a word of oscillator variables. -/
private def correctionRow (D : LatticeData) (s : ℕ) (w : List (Index D)) :
    CorrectionPolynomial D :=
  (w.map (fun x => (X (some x) : CorrectionPolynomial D))).prod * X none ^ s

private def correctionRows (D : LatticeData) (i : Fin D.rank) (e : ℕ) :
    Submodule ℂ (CorrectionPolynomial D) :=
  Submodule.span ℂ {q | ∃ (s : ℕ) (w : List (Index D)),
    (∀ x ∈ w, x.1 = i) ∧ w.length % 2 = e ∧ q = correctionRow D s w}

private theorem correctionRows_insert (D : LatticeData) (i : Fin D.rank) (x : Index D)
    (hx : x.1 = i) (e : ℕ) (q : CorrectionPolynomial D)
    (hq : q ∈ correctionRows D i e) :
    X (some x) * q ∈ correctionRows D i ((e+1)%2) := by
  let F := LinearMap.mulLeft ℂ (X (some x) : CorrectionPolynomial D)
  have h : correctionRows D i e ≤ (correctionRows D i ((e+1)%2)).comap F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s,w,hw,he,rfl⟩
    apply Submodule.subset_span
    refine ⟨s,x::w,?_,?_,?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · exact hw y hy
    · simp only [List.length_cons]
      omega
    · simp [F, correctionRow, mul_assoc]
  exact h hq

private theorem correctionRows_pair (D : LatticeData) (i : Fin D.rank) (x y : Index D)
    (e : ℕ) (q : CorrectionPolynomial D) (hq : q ∈ correctionRows D i e) :
    pairPolynomial D x y * q ∈ correctionRows D i e := by
  let F := LinearMap.mulLeft ℂ (pairPolynomial D x y)
  have h : correctionRows D i e ≤ (correctionRows D i e).comap F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s,w,hw,he,rfl⟩
    have hr : correctionRow D (sourceWeight D x + sourceWeight D y + s) w ∈ correctionRows D i e :=
      Submodule.subset_span ⟨_, w, hw, he, rfl⟩
    have hm := (correctionRows D i e).smul_mem
      (pairScalar (sourceWeight D x) (sourceWeight D y) * (D.G x.1 y.1 : ℂ)) hr
    change pairPolynomial D x y * correctionRow D s w ∈ correctionRows D i e
    simpa [correctionRow, pairPolynomial, pow_add, smul_eq_C_mul, mul_assoc, mul_left_comm] using hm
  exact h hq

private theorem remainder_coordinate (D : LatticeData) (w : List (Index D)) (i : Fin D.rank)
    (hw : ∀ x ∈ w, x.1 = i) (u : Index D × List (Index D))
    (hu : u ∈ labelledRemainders D w) :
    ∀ x ∈ u.2, x.1 = i := by
  induction w generalizing u with
  | nil => simp [labelledRemainders] at hu
  | cons y w ih =>
    simp only [labelledRemainders, List.mem_cons, List.mem_map] at hu
    rcases hu with rfl | ⟨z,hz,rfl⟩
    · exact fun x hx => hw x (List.mem_cons_of_mem _ hx)
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hw _ (List.mem_cons_self)
      · exact ih (fun x hx => hw x (List.mem_cons_of_mem _ hx)) z hz x hx

private theorem correctionWord_rows (D : LatticeData) (i : Fin D.rank)
    (w : List (Index D)) (hw : ∀ x ∈ w, x.1 = i) :
    correctionWord D 0 w ∈ correctionRows D i (w.length%2) := by
  suffices h : ∀ n, ∀ w : List (Index D), w.length = n →
      (∀ x ∈ w, x.1 = i) → correctionWord D 0 w ∈ correctionRows D i (w.length%2) by
    exact h w.length w rfl hw
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w hn hw
    cases w with
    | nil =>
      exact Submodule.subset_span ⟨0, [], by simp, rfl, by simp [correctionRow, correctionWord]⟩
    | cons x w =>
      rw [correctionWord_matching, show singletonPolynomial D 0 x = 0 by
        simp [singletonPolynomial, bilinear], add_zero]
      apply (correctionRows D i _).add_mem
      · have ht := ih w.length (by simp [List.length_cons] at hn; omega) w rfl (fun y hy => hw y (List.mem_cons_of_mem _ hy))
        have h := correctionRows_insert D i x (hw _ (List.mem_cons_self)) _ _ ht
        rwa [show (w.length%2+1)%2 = (x::w).length%2 by simp only [List.length_cons]; omega] at h
      · apply (correctionRows D i _).list_sum_mem
        intro q hq
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hq
        have hlen := (labelledRemainders_size D w u hu).1
        have ht := ih u.2.length (by simp only [List.length_cons] at hn; omega) u.2 rfl
          (remainder_coordinate D w i (fun y hy => hw y (List.mem_cons_of_mem _ hy)) u hu)
        have h := correctionRows_pair D i x u.1 _ _ ht
        rwa [show u.2.length%2 = (x::w).length%2 by simp only [List.length_cons]; omega] at h

private theorem correctionRow_shift (D : LatticeData) (s : ℕ) (w : List (Index D)) :
    shiftCoefficients D (optionEquivLeft ℂ (Index D) (correctionRow D s w)) =
      Finsupp.single s (rawWord D w) := by
  have hprod : optionEquivLeft ℂ (Index D)
      ((w.map (fun x => (X (some x) : CorrectionPolynomial D))).prod) =
        Polynomial.C (rawWord D w) := by
    induction w with
    | nil => simp [rawWord]
    | cons x w ih =>
      simp only [List.map_cons, List.prod_cons, map_mul, optionEquivLeft_X_some, ih]
      rw [← map_mul]
      rfl
  rw [correctionRow, map_mul, map_pow, optionEquivLeft_X_none, hprod]
  apply Finsupp.ext
  intro n
  change (Polynomial.C (rawWord D w) * Polynomial.X ^ s).coeff n = _
  rw [Polynomial.coeff_C_mul_X_pow]
  simp only [Finsupp.single_apply, eq_comm]

private theorem Corr_rawWord (D : LatticeData) (w : List (Index D)) :
    Corr D 0 (rawWord D w) =
      shiftCoefficients D (optionEquivLeft ℂ (Index D) (correctionWord D 0 w)) := by
  let p := Multiset.toFinsupp (w : Multiset (Index D))
  have hw : w.Perm (LatticeAllStateField.occurrences D p) := by
    apply Multiset.coe_eq_coe.mp
    simp [p, LatticeAllStateField.occurrences]
  have h := (hw.map (fun x => (X x : Oscillator D))).prod_eq
  rw [LatticeAllStateField.occurrences_product] at h
  rw [show rawWord D w = monomial p 1 from h]
  exact Corr_monomial_enumeration D 0 p w hw

/-- Every integer coefficient of an even charge-zero rank-one field preserves
the fixed ground line and the selected oscillator parity. -/
theorem even_field_preserves_sector (D : LatticeData) (hu : IsUnit D.G.det) (i : Fin D.rank)
    (a : ℂ) (hn : a * (a * (D.G i i : ℂ)) = 1) (g : ActualGround D hu)
    (e : ℕ) (he : e < 2) (s : Carrier D) (hs : s ∈ evenHeisenberg D i)
    (d : ℤ) (v : ActualTensor D hu) (hv : v ∈ sector D hu i a g e) :
    (correctedField D hu s).coeff d v ∈ sector D hu i a g e := by
  let E : NativeField D hu →ₗ[ℂ] ActualTensor D hu :=
    { toFun F := F.coeff d v
      map_add' F G := by simp
      map_smul' c F := by simp }
  let Cfield : CorrectionPolynomial D →ₗ[ℂ] ActualTensor D hu :=
    E.comp ((correctedSum D hu 0).comp ((shiftCoefficients D).comp
      (optionEquivLeft ℂ (Index D)).toLinearMap))
  have hrows : correctionRows D i 0 ≤ (sector D hu i a g e).comap Cfield := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t,w,hw,hp,rfl⟩
    change (correctedSum D hu 0 (shiftCoefficients D
      (optionEquivLeft ℂ (Index D) (correctionRow D t w)))).coeff d v ∈ sector D hu i a g e
    rw [correctionRow_shift]
    simp only [correctedSum, Finsupp.lsum_single, LinearMap.comp_apply]
    rw [shiftField_coefficient_public, normal_polynomial_word]
    have h := normal_word_sector D hu i a hn g w hw (d+2*(t : ℤ)) e he v hv
    rwa [Nat.add_mod, hp, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt he] at h
  have hall : evenHeisenberg D i ≤ (sector D hu i a g e).comap (E.comp (correctedField D hu)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,hw,rfl⟩
    let z : List (Index D) := w.map (fun n => (i,n))
    have hz : ∀ x ∈ z, x.1 = i := by simp [z]
    have hp : z.length % 2 = 0 := by simpa [z] using hw
    have hc := correctionWord_rows D i z hz
    rw [hp] at hc
    have hzword : coordinateWord D i w = rawWord D z := by
      simp [coordinateWord, rawWord, z, List.map_map, Function.comp_def]
    change (correctedField D hu (Finsupp.single 0 (coordinateWord D i w))).coeff d v ∈
      sector D hu i a g e
    rw [hzword]
    rw [correctedField, Finsupp.lsum_single]
    change (correctedSum D hu 0 (Corr D 0 (rawWord D z))).coeff d v ∈ _
    rw [Corr_rawWord]
    exact hrows hc
  exact hall hs

theorem evenHeisenberg_fixed (D : LatticeData) (i : Fin D.rank)
    (s : Carrier D) (hs : s ∈ evenHeisenberg D i) : LatticeInvolution.theta D s = s := by
  let T : Submodule ℂ (Carrier D) :=
    LinearMap.ker ((LatticeInvolution.theta D).toLinearMap - LinearMap.id)
  have h : evenHeisenberg D i ≤ T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,hw,rfl⟩
    change LatticeInvolution.thetaLinear D (Finsupp.single 0 (coordinateWord D i w)) -
      Finsupp.single 0 (coordinateWord D i w) = 0
    have hsign : (-1 : ℂ)^w.length = 1 := (Nat.even_iff.mpr hw).neg_one_pow
    let z : List (Index D) := w.map (fun n => (i,n))
    have hword : LatticeInvolution.sigma D (coordinateWord D i w) = coordinateWord D i w := by
      have h := LatticeInvolution.sigma_word_product D z
      simpa [coordinateWord, z, List.map_map, Function.comp_def, hsign] using h
    rw [LatticeInvolution.theta_single, neg_zero, hword, sub_self]
  exact sub_eq_zero.mp (h hs)

theorem sector_ne_bot (D : LatticeData) (hu : IsUnit D.G.det) (i : Fin D.rank) (a : ℂ)
    (ha : a ≠ 0) (g : ActualGround D hu) (hg : g ≠ 0) (e : ℕ) (he : e < 2) :
    sector D hu i a g e ≠ ⊥ := by
  classical
  let seed : Fock := if e = 0 then 1 else X 0
  have hs : seed ∈ polynomialParity e := by
    intro d hd
    by_cases he0 : e = 0
    · have hd0 : d ≠ 0 := by
        intro hz
        exact hd (by simp [hz, he0])
      simp [seed, he0, coeff_one, Ne.symm hd0]
    · have he1 : e = 1 := by omega
      have hd1 : d ≠ Finsupp.single 0 1 := by
        intro hz
        exact hd (by simp [hz, he1])
      simp [seed, he0, coeff_X, Ne.symm hd1]
  have h0 : seed ≠ 0 := by
    by_cases h : e = 0 <;> simp [seed, h]
  refine (sector D hu i a g e).ne_bot_iff.mpr
    ⟨put D hu i a g seed, Submodule.mem_map.mpr ⟨seed, hs, rfl⟩, ?_⟩
  intro hz
  apply h0
  apply put_injective D hu i a ha g hg
  simpa using hz

#print axioms quadratic_coefficient
#print axioms currentPair_mem_span
#print axioms currentPair_mem
#print axioms polynomial_irreducible
#print axioms irreducible
#print axioms even_field_preserves_sector
#print axioms evenHeisenberg_fixed
#print axioms sector_ne_bot

end
end D5.S3.VertexAlgebra.RankOneTwistedParity
