/- GID: D5/S3/FiniteGroups/GroupAlgebra/OddPrimeJetTop
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/GroupAlgebra/OddPrimeJetTop
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Unrestricted Frobenius top maps embedded in the actual original kernel. -/
import D5.S3.FiniteGroups.GroupAlgebra.OddPrimeJetRadicalGroup

/-! The linearized coordinate supplier is adapted upstream CFSG mathematics;
its attribution and license remain in FiniteJetCoefficients. -/
set_option autoImplicit false
noncomputable section
namespace D5.S3.FiniteGroups.GroupAlgebra.OddPrimeJetTop
open Polynomial Module OddPrimeJetDeformation OddPrimeJetCommutant
open OddPrimeJetRadical OddPrimeJetRadicalGroup OddPrimeJetGroup FiniteJetCoefficients
open scoped BigOperators
universe u
variable {p : ℕ} [Fact p.Prime] [Fact (2 < p)]
variable {K : Type u} [Field K] [Algebra (ZMod p) K]
local notation "F" => ZMod p
local notation "V" => Polynomial.degreeLT K p
variable (q : K →ₗ[F] K)

variable (hq : q 1 = 0)
private theorem top_commutes (T : K →ₗ[F] K) : commutesOriginal q (topMap T) := by
  apply (actual_commutant_normal_form q hq _).mpr
  refine ⟨0,T,rfl,?_⟩
  simp [toeplitzDegree, scalarMap]

private def topElement (T : K →ₗ[F] K) : (commutantAlgebra q) := ⟨topMap T, top_commutes q hq T⟩

private theorem topElement_mul (T U : K →ₗ[F] K) :
    topElement q hq T * topElement q hq U = 0 :=
  Subtype.ext (top_top T U)

private theorem topElement_add (T U : K →ₗ[F] K) :
    topElement q hq (T+U) = topElement q hq T + topElement q hq U :=
  Subtype.ext (topMap_add T U)

private theorem topElement_zero : topElement q hq 0 = 0 := by
  apply Subtype.ext
  ext v
  simp [topElement, topMap]

private def topUnit (T : K →ₗ[F] K) : (commutantAlgebra (p := p) q)ˣ where
  val := 1 + topElement q hq T
  inv := 1 - topElement q hq T
  val_inv := by
    simp only [mul_sub, add_mul, one_mul, mul_one, topElement_mul]
    abel
  inv_val := by
    simp only [sub_mul, mul_add, one_mul, mul_one, topElement_mul]
    abel

private def topUnitsHom : Multiplicative (K →ₗ[F] K) →* (commutantAlgebra (p := p) q)ˣ where
  toFun T := topUnit q hq T.toAdd
  map_one' := by apply Units.ext; simp [topUnit, topElement_zero]
  map_mul' T U := by
    apply Units.ext
    change 1 + topElement q hq (T.toAdd + U.toAdd) =
      (1 + topElement q hq T.toAdd) * (1 + topElement q hq U.toAdd)
    rw [topElement_add]
    simp only [mul_add, add_mul, one_mul, mul_one, topElement_mul]
    abel

/-- The actual embedding T ↦ (1+top(T),identity original label). -/
def topEmbedding : Multiplicative (K →ₗ[F] K) →* (project q).ker :=
  (commutantUnitsEquiv q).toMonoidHom.comp (topUnitsHom q hq)

private theorem topEmbedding_injective : Function.Injective (topEmbedding q hq) := by
  intro T U h
  have he := (commutantUnitsEquiv q).injective h
  have hv := congrArg (fun x : (commutantAlgebra (p := p) q)ˣ => (x.val : Module.End F V)) he
  change 1 + topMap T.toAdd = 1 + topMap U.toAdd at hv
  have ht := add_left_cancel hv
  have ht' : toeplitzDegree (p := p) (0 : Fin p → K) T.toAdd =
      toeplitzDegree 0 U.toAdd := by
    simpa [toeplitzDegree, scalarMap] using ht
  have H := (toeplitzDegree_injective 0 0 rfl rfl T.toAdd U.toAdd ht').2
  exact congrArg Multiplicative.ofAdd H

variable [Fintype K] {n : ℕ} (hn : 1 ≤ n) (hK : Fintype.card K = p^n)

private def linearizedMap : (Fin n → K) →ₗ[K] (K →ₗ[F] K) where
  toFun a := ∑ i, a i • frobLinear (p := p) (K := K) i.val
  map_add' a b := by simp [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c a := by simp [Finset.smul_sum, mul_smul]

private theorem linearizedMap_apply (a : Fin n → K) (x : K) :
    linearizedMap (p := p) a x = ∑ i, a i * x^(p^i.val) := by
  simp [linearizedMap, frobLinear_apply]

private def linearizedEquiv : (Fin n → K) ≃ₗ[K] (K →ₗ[F] K) :=
  LinearEquiv.ofBijective (linearizedMap (p := p) (K := K)) ⟨by
    intro a b h
    apply (linearized_coordinates hn hK (linearizedMap (p := p) a)).unique
    · exact linearizedMap_apply a
    · intro x
      rw [h, linearizedMap_apply], by
    intro T
    obtain ⟨a,ha,_⟩ := linearized_coordinates hn hK T
    refine ⟨a, ?_⟩
    ext x
    exact (linearizedMap_apply a x).trans (ha x).symm⟩

/-- W0 is precisely the sum of the nonidentity Frobenius summands. -/
def offDiagonal : Submodule K (K →ₗ[F] K) :=
  LinearMap.ker ((LinearMap.proj (⟨0, by omega⟩ : Fin n)).comp
    (linearizedEquiv hn hK).symm.toLinearMap)

/-- The subgroup consists of actual original-pair operators 1+top(T), T in W0. -/
def offDiagonalTop : Subgroup (project q).ker :=
  ((offDiagonal hn hK).toAddSubgroup.toSubgroup).map (topEmbedding q hq)

private def zeroHeadEquiv {m : ℕ} :
    {a : Fin (m+1) → K // a 0 = 0} ≃ (Fin m → K) where
  toFun a := Fin.tail a.val
  invFun a := ⟨Fin.cons 0 a, rfl⟩
  left_inv a := by
    apply Subtype.ext
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact a.property.symm
    · rfl
  right_inv a := rfl

private def offDiagonalCoordinates : offDiagonal hn hK ≃
    {a : Fin n → K // a ⟨0, by omega⟩ = 0} :=
  (linearizedEquiv hn hK).symm.toEquiv.subtypeEquiv (by intro T; rfl)

/-- The non-scalar Frobenius top maps have the required exact order in the actual kernel. -/
theorem offDiagonalTop_cardinality :
    Nat.card (offDiagonalTop q hq hn hK) = p^(n*(n-1)) := by
  have hmap : Nat.card (offDiagonalTop q hq hn hK) = Nat.card (offDiagonal hn hK) := by
    exact (Nat.card_congr
      ((offDiagonal hn hK).toAddSubgroup.toSubgroup.equivMapOfInjective
        (topEmbedding q hq) (topEmbedding_injective q hq))).symm
  rw [hmap, Nat.card_congr (offDiagonalCoordinates hn hK)]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Nat.card_congr (zeroHeadEquiv (K := K) (m := m)), Nat.card_fun,
    Nat.card_fin, Nat.card_eq_fintype_card (α := K), hK, ← Nat.pow_mul]
  simp

private def scalarConjugate (a : Kˣ) (T : K →ₗ[F] K) : K →ₗ[F] K :=
  (fieldScalar (a : K)).comp (T.comp (fieldScalar ((a⁻¹ : Kˣ) : K)))

private def character (a : Kˣ) (i : Fin n) : K :=
  (a : K) * (((a⁻¹ : Kˣ) : K)) ^ (p ^ i.val)

private theorem linearized_conjugate (a : Kˣ) (b : Fin n → K) :
    scalarConjugate a (linearizedMap (p := p) b) =
      linearizedMap (fun i => character (p := p) a i * b i) := by
  ext x
  change (a : K) * (linearizedMap (p := p) b (((a⁻¹ : Kˣ) : K)*x)) = _
  simp only [linearizedMap_apply, mul_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  dsimp [character]
  ring

private theorem inverse_conjugate (a : Kˣ) (T : K →ₗ[F] K) :
    (linearizedEquiv hn hK).symm (scalarConjugate a T) =
      fun i => character (p := p) a i * (linearizedEquiv hn hK).symm T i := by
  apply (linearizedEquiv hn hK).injective
  rw [LinearEquiv.apply_symm_apply]
  have he : linearizedMap (p := p) ((linearizedEquiv hn hK).symm T) = T :=
    (linearizedEquiv hn hK).apply_symm_apply T
  rw [← he, linearized_conjugate]
  rfl

/-- Scalar-conjugation differences contain no identity-Frobenius coefficient. -/
theorem scalar_difference_mem (a : Kˣ) (T : K →ₗ[F] K) :
    scalarConjugate a T - T ∈ offDiagonal hn hK := by
  change (linearizedEquiv hn hK).symm (scalarConjugate a T - T) ⟨0, by omega⟩ = 0
  rw [map_sub, inverse_conjugate]
  simp [character]

private theorem exists_full_character : ∃ a : Kˣ,
    ∀ i : Fin n, i.val ≠ 0 → character (p := p) a i - 1 ≠ 0 := by
  obtain ⟨a,ha⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Kˣ)
  have hcard : Nat.card Kˣ = p^n-1 := by
    rw [Nat.card_units, Nat.card_eq_fintype_card (α := K), hK]
  refine ⟨a, ?_⟩
  intro i hi hz
  have hp : p.Prime := Fact.out
  have he : character (p := p) a i = 1 := sub_eq_zero.mp hz
  have hm : 1 < p^i.val := by
    exact Nat.one_lt_pow (by omega) hp.one_lt
  have hlt : p^i.val-1 < orderOf a := by
    rw [ha,hcard]
    have hpow : p^i.val < p^n := Nat.pow_lt_pow_right hp.one_lt i.isLt
    omega
  have hne : a^(p^i.val-1) ≠ 1 := pow_ne_one_of_lt_orderOf (by omega) hlt
  apply hne
  have he' : (a : K) / (a : K)^(p^i.val) = 1 := by
    simpa [character, inv_pow, div_eq_mul_inv] using he
  have hpow : a^(p^i.val) = a := by
    apply Units.ext
    exact ((div_eq_one_iff_eq (pow_ne_zero _ a.ne_zero)).mp he').symm
  apply mul_right_cancel (b := a)
  rw [one_mul, ← pow_succ, show p^i.val-1+1 = p^i.val by omega, hpow]

/-- Every off-diagonal top map is a scalar-conjugation difference, with one scalar
working simultaneously for every nonidentity Frobenius summand. -/
theorem offDiagonal_scalar_difference : ∃ a : Kˣ,
    ∀ T ∈ offDiagonal hn hK, ∃ S : K →ₗ[F] K, scalarConjugate a S - S = T := by
  obtain ⟨a,ha⟩ := exists_full_character hK
  refine ⟨a, ?_⟩
  intro T hT
  let c := (linearizedEquiv hn hK).symm T
  have hc : c ⟨0, by omega⟩ = 0 := hT
  let b : Fin n → K := fun i => c i / (character (p := p) a i - 1)
  refine ⟨linearizedEquiv hn hK b, ?_⟩
  apply (linearizedEquiv hn hK).symm.injective
  rw [map_sub, inverse_conjugate, LinearEquiv.symm_apply_apply]
  funext i
  change character (p := p) a i * b i - b i = c i
  by_cases hi : i.val = 0
  · have he : i = (⟨0, by omega⟩ : Fin n) := Fin.ext hi
    subst i
    simp [b, hc]
  · dsimp [b]
    field_simp [ha i hi]
    ring

#print axioms scalar_difference_mem
#print axioms offDiagonal_scalar_difference

#print axioms offDiagonalTop_cardinality
end D5.S3.FiniteGroups.GroupAlgebra.OddPrimeJetTop
