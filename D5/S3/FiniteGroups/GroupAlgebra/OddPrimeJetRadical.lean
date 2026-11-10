/- GID: D5/S3/FiniteGroups/GroupAlgebra/OddPrimeJetRadical
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/GroupAlgebra/OddPrimeJetRadical
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.RingTheory.Ideal.Operations]
   utility: none
   digest: The actual leading-zero commutant ideal and its principal units. -/
import D5.S3.FiniteGroups.GroupAlgebra.OddPrimeJetCommutant
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The ideal and unit group are subobjects of the actual endomorphism algebra.
The scalar coordinates are divided degrees, with leading index p-1. -/
set_option autoImplicit false
noncomputable section
namespace D5.S3.FiniteGroups.GroupAlgebra.OddPrimeJetRadical
open Polynomial Module OddPrimeJetDeformation OddPrimeJetCommutant
open scoped BigOperators
universe u
variable {p : ℕ} [Fact p.Prime] [Fact (2 < p)]
variable {K : Type u} [Field K] [Algebra (ZMod p) K]
local notation "F" => ZMod p
local notation "V" => Polynomial.degreeLT K p
local notation "D" => derivativeEnd (p := p) (K := K)

/-- The actual prime-field-linear commutant, with composition as multiplication. -/
def commutantAlgebra (q : K →ₗ[F] K) : Subalgebra F (Module.End F V) where
  carrier := {X | commutesOriginal q X}
  zero_mem' := by intro g v; simp
  one_mem' := by intro g v; rfl
  add_mem' := by intro X Y hX hY g v; simp [hX g v, hY g v]
  mul_mem' := by intro X Y hX hY g v; exact (congrArg X (hY g v)).trans (hX g (Y v))
  algebraMap_mem' := by intro a g v; simp

variable (q : K →ₗ[F] K) (hq : q 1 = 0)

def leadingScalar (q : K →ₗ[F] K) (x : commutantAlgebra q) : K := coefficientZero (x.val (constantLinear 1))


private theorem constant_action (X : (commutantAlgebra q)) (z : K) :
    X.val (constantLinear z) = constantLinear (leadingScalar q X * z) := by
  obtain ⟨c,T,hc,he⟩ := (actual_commutant_normal_form q hq X.val).mp X.property
  have hlead : leadingScalar q X = c (leadingIndex (p := p)) := by
    simp [leadingScalar, he, toeplitzDegree_constant, coefficientZero, constantLinear]
  rw [he, toeplitzDegree_constant, hlead]

/-- Restriction to the constant line gives the actual leading ring homomorphism. -/
def leadingHom : (commutantAlgebra q) →+* K where
  toFun := leadingScalar q
  map_one' := by simp [leadingScalar, coefficientZero, constantLinear]
  map_zero' := by simp [leadingScalar]
  map_add' X Y := by simp [leadingScalar]
  map_mul' X Y := by
    change coefficientZero (X.val (Y.val (constantLinear 1))) = _
    rw [constant_action q hq Y, mul_one, constant_action q hq X]
    simp [coefficientZero, constantLinear]

/-- The leading-zero ideal of the actual commutant. -/
def radical : Ideal (commutantAlgebra q) := (leadingHom q hq).ker

private theorem radical_constants (X : (commutantAlgebra q)) (hX : X ∈ radical q hq) (z : K) :
    X.val (constantLinear z) = 0 := by
  rw [constant_action q hq]
  change leadingScalar q X = 0 at hX
  simp [hX]

private theorem commutes_derivative (X : (commutantAlgebra q)) (v : V) : X.val (D v) = D (X.val v) :=
  ((actual_commutant_generated_bridge q hq X.val).mp X.property).1 v

private theorem radical_normal_form (X : (commutantAlgebra q)) (hX : X ∈ radical q hq) :
    ∃ (c : Fin p → K) (T : K →ₗ[F] K), c 0 = 0 ∧
      c (leadingIndex (p := p)) = 0 ∧ X.val = toeplitzDegree c T := by
  obtain ⟨c,T,hc,he⟩ := (actual_commutant_normal_form q hq X.val).mp X.property
  refine ⟨c,T,hc,?_,he⟩
  change leadingScalar q X = 0 at hX
  simpa [leadingScalar, he, toeplitzDegree_constant, coefficientZero, constantLinear] using hX

/-- The leading-zero ideal is commutative even though its ambient algebra need not be. -/
theorem radical_commute (X Y : (commutantAlgebra q)) (hX : X ∈ radical q hq) (hY : Y ∈ radical q hq) :
    Commute X Y := by
  obtain ⟨c,T,hc,hcl,heX⟩ := radical_normal_form q hq X hX
  obtain ⟨d,U,hd,hdl,heY⟩ := radical_normal_form q hq Y hY
  change X * Y = Y * X
  apply Subtype.ext
  change X.val * Y.val = Y.val * X.val
  rw [heX, heY, toeplitzDegree_mul, toeplitzDegree_mul]
  have hf : productFamily c d = productFamily d c := by
    funext j
    unfold productFamily
    rw [Finset.sum_comm]
    simp only [add_comm, mul_comm]
  have ht : topConvolution c d = topConvolution d c := by
    unfold topConvolution
    rw [Finset.sum_comm]
    simp only [add_comm, mul_comm]
  have hs : fieldScalar (p := p) (0 : K) = 0 := by ext z; simp [fieldScalar]
  simp only [productTop, hcl, hdl, hs, LinearMap.zero_comp, LinearMap.comp_zero,
    zero_add, add_zero, hf, ht]

/-- Each actual radical element is p-nilpotent, using the derivative-filtration supplier. -/
theorem radical_element_pow (X : (commutantAlgebra q)) (hX : X ∈ radical q hq) : X ^ p = 0 := by
  apply Subtype.ext
  exact nilpotent_of_constants_zero X.val (commutes_derivative q hq X)
    (radical_constants q hq X hX)

private def vanishingIdeal (r : ℕ) : Ideal (commutantAlgebra q) where
  carrier := {X | ∀ v : V, (D ^ r) v = 0 → X.val v = 0}
  zero_mem' := by intro v hv; rfl
  add_mem' := by intro X Y hX hY v hv; simp [hX v hv, hY v hv]
  smul_mem' := by intro X Y hY v hv; change X.val (Y.val v) = 0; rw [hY v hv, map_zero]

private theorem radical_pow_vanish (r : ℕ) :
    radical q hq ^ r ≤ vanishingIdeal q r := by
  induction r with
  | zero =>
      intro X hX v hv
      change v = 0 at hv
      rw [hv, map_zero]
  | succ r ih =>
      rw [Ideal.IsTwoSided.pow_succ]
      apply Ideal.mul_le.mpr
      intro X hX Y hY v hv
      have hYv : D (Y.val v) = 0 := by
        rw [← commutes_derivative q hq Y]
        apply ih hY
        simpa only [pow_succ, Module.End.mul_apply] using hv
      have he : Y.val v = constantLinear ((Y.val v : K[X]).coeff 0) :=
        Subtype.ext (derivative_kernel _ hYv)
      change X.val (Y.val v) = 0
      rw [he, radical_constants q hq X hX]

/-- Joint ideal-power nilpotence, rather than only elementwise p-nilpotence. -/
theorem radical_pow_eq_bot : radical q hq ^ p = ⊥ := by
  apply le_antisymm _ bot_le
  intro X hX
  change X = 0
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  apply radical_pow_vanish q hq p hX
  rw [derivative_pow_prime]
  rfl

/-- Principal units inside the units of the actual commutant algebra. -/
def principalUnits : Subgroup Cˣ :=
  ((leadingHom q hq).toMonoidHom.unitsMap).ker

private theorem principalUnits_sub_one (x : principalUnits q hq) :
    (x.val : (commutantAlgebra q)) - 1 ∈ radical q hq := by
  change leadingHom q hq ((x.val : (commutantAlgebra q)) - 1) = 0
  have h : leadingHom q hq (x.val : (commutantAlgebra q)) = 1 :=
    congrArg (fun z : Kˣ => (z : K)) x.property
  simp [h]

/-- All principal units commute as actual invertible endomorphisms. -/
theorem principalUnits_commute (x y : principalUnits q hq) : x * y = y * x := by
  apply Subtype.ext
  apply Units.ext
  have h := radical_commute q hq ((x.val : (commutantAlgebra q)) - 1) ((y.val : (commutantAlgebra q)) - 1)
    (principalUnits_sub_one q hq x) (principalUnits_sub_one q hq y)
  have he := h.eq
  simp only [sub_mul, mul_sub, one_mul, mul_one] at he
  change (x.val : (commutantAlgebra q)) * (y.val : (commutantAlgebra q)) = (y.val : (commutantAlgebra q)) * (x.val : (commutantAlgebra q))
  have he' : (x.val : (commutantAlgebra q)) * (y.val : (commutantAlgebra q)) + (-(x.val : (commutantAlgebra q)) - (y.val : (commutantAlgebra q)) + 1) =
      (y.val : (commutantAlgebra q)) * (x.val : (commutantAlgebra q)) + (-(x.val : (commutantAlgebra q)) - (y.val : (commutantAlgebra q)) + 1) := by
    convert he using 1 <;> abel
  exact add_right_cancel he'

/-- The principal units have exponent dividing p, for every odd prime including three. -/
theorem principalUnits_pow (x : principalUnits q hq) : x ^ p = 1 := by
  letI : Nontrivial V := ⟨⟨constantLinear 1, 0, by
    intro h
    have he := congrArg (fun v : V => (v : K[X]).coeff 0) h
    simpa [constantLinear] using he⟩⟩
  letI : CharP K p := charP_of_injective_algebraMap (algebraMap F K).injective p
  letI : CharP (Module.End F V) p := inferInstance
  letI : CharP (commutantAlgebra q) p := inferInstance
  apply Subtype.ext
  apply Units.ext
  change (x.val : (commutantAlgebra q)) ^ p = 1
  have hn := radical_element_pow q hq ((x.val : (commutantAlgebra q)) - 1) (principalUnits_sub_one q hq x)
  have he := add_pow_char_of_commute p (Commute.one_left ((x.val : (commutantAlgebra q)) - 1))
  simpa only [one_add_sub_cancel, one_pow, hn, add_zero] using he

private def principalOfRadical (j : radical q hq) : principalUnits q hq := by
  have hn : IsNilpotent (j.val : (commutantAlgebra q)) := ⟨p, radical_element_pow q hq j.val j.property⟩
  let h := hn.isUnit_one_add
  refine ⟨h.unit, ?_⟩
  apply Units.ext
  change leadingHom q hq (h.unit : (commutantAlgebra q)) = 1
  rw [h.unit_spec, map_add, map_one]
  have hj : leadingHom q hq j.val = 0 := j.property
  rw [hj, add_zero]

private def principalRadicalEquiv : principalUnits q hq ≃ radical q hq where
  toFun x := ⟨(x.val : (commutantAlgebra q)) - 1, principalUnits_sub_one q hq x⟩
  invFun := principalOfRadical q hq
  left_inv x := by
    apply Subtype.ext
    apply Units.ext
    change ((principalOfRadical q hq ⟨(x.val : (commutantAlgebra q)) - 1, _⟩).val : (commutantAlgebra q)) = (x.val : (commutantAlgebra q))
    simp only [principalOfRadical, IsUnit.unit_spec, add_sub_cancel]
    abel
  right_inv j := by
    apply Subtype.ext
    change ((principalOfRadical q hq j).val : (commutantAlgebra q)) - 1 = j.val
    simp only [principalOfRadical, IsUnit.unit_spec]
    abel

private theorem leading_coordinates (X : (commutantAlgebra q)) :
    leadingScalar q X = ((coordinatesEquiv q hq) ⟨X.val, X.property⟩).1.val
      (leadingIndex (p := p)) := by
  let z := (coordinatesEquiv q hq) ⟨X.val, X.property⟩
  have he := congrArg Subtype.val ((coordinatesEquiv q hq).symm_apply_apply
    (⟨X.val, X.property⟩ : {Y : Module.End F V // commutesOriginal q Y}))
  change toeplitzDegree z.1.val z.2 = X.val at he
  simp [leadingScalar, ← he, toeplitzDegree_constant, coefficientZero, constantLinear]

private def radicalCoordinatesEquiv : radical q hq ≃
    {z : {c : Fin p → K // c 0 = 0} × (K →ₗ[F] K) //
      z.1.val (leadingIndex (p := p)) = 0} :=
  (coordinatesEquiv q hq).subtypeEquiv (by
    intro X
    change leadingScalar q (⟨X.val,X.property⟩ : (commutantAlgebra q)) = 0 ↔ _
    rw [leading_coordinates q hq])

private def freeCoordinatesEquiv :
    {z : {c : Fin p → K // c 0 = 0} × (K →ₗ[F] K) //
      z.1.val (leadingIndex (p := p)) = 0} ≃
    (Fin (p-2) → K) × (K →ₗ[F] K) where
  toFun z := (fun i => z.val.1.val ⟨i.val+1, by have hp : 2 < p := Fact.out; omega⟩,
    z.val.2)
  invFun z := ⟨(⟨fun j => if h0 : j = 0 then 0
      else if ht : j = leadingIndex (p := p) then 0
      else z.1 ⟨j.val-1, by
        have hp : 2 < p := Fact.out
        have hj := j.isLt
        have h0' : j.val ≠ 0 := fun h => h0 (Fin.ext h)
        have ht' : j.val ≠ p-1 := fun h => ht (Fin.ext h)
        omega⟩, by simp⟩, z.2), by
    have ht : leadingIndex (p := p) ≠ (0 : Fin p) := by
      intro h
      have hp : 2 < p := Fact.out
      have he := congrArg Fin.val h
      dsimp [leadingIndex] at he
      omega
    simp [ht]⟩
  left_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      funext j
      dsimp
      split_ifs with h0 ht
      · simpa only [h0] using z.val.1.property.symm
      · simpa only [ht] using z.property.symm
      · apply congrArg z.val.1.val
        apply Fin.ext
        have hj : j.val ≠ 0 := fun h => h0 (Fin.ext h)
        simp only [Fin.val_mk]
        omega
    · rfl
  right_inv z := by
    apply Prod.ext
    · funext i
      have h0 : (⟨i.val+1, by have hp : 2 < p := Fact.out; omega⟩ : Fin p) ≠ 0 := by
        intro h
        have he := congrArg Fin.val h
        simp at he
      have ht : (⟨i.val+1, by have hp : 2 < p := Fact.out; omega⟩ : Fin p) ≠
          leadingIndex (p := p) := by
        intro h
        have hi := i.isLt
        have he := congrArg Fin.val h
        dsimp [leadingIndex] at he
        omega
      dsimp
      simp [h0, ht]
    · rfl

/-- The exact order counts all unrestricted prime-field-linear top maps. -/
theorem principalUnits_cardinality [Fintype K] {n : ℕ}
    (hK : Fintype.card K = p ^ n) :
    Nat.card (principalUnits q hq) = p ^ (n * (p-2) + n*n) := by
  have hdim : Module.finrank F K = n :=
    Nat.pow_right_injective (Fact.out : p.Prime).one_lt
      ((FiniteField.pow_finrank_eq_card p K).trans hK)
  have htop : Nat.card (K →ₗ[F] K) = p^(n*n) := by
    rw [Module.natCard_eq_pow_finrank (K := F),
      Module.finrank_linearMap (R := F) (S := F), hdim,
      Nat.card_eq_fintype_card (α := F), ZMod.card]
  rw [Nat.card_congr (principalRadicalEquiv q hq),
    Nat.card_congr (radicalCoordinatesEquiv q hq),
    Nat.card_congr (freeCoordinatesEquiv (p := p) (K := K)),
    Nat.card_prod, Nat.card_fun, Nat.card_fin,
    Nat.card_eq_fintype_card (α := K), hK, htop, ← Nat.pow_mul, ← Nat.pow_add]

#print axioms radical_commute
#print axioms radical_element_pow
#print axioms radical_pow_eq_bot
#print axioms principalUnits_commute
#print axioms principalUnits_pow
#print axioms principalUnits_cardinality

end D5.S3.FiniteGroups.GroupAlgebra.OddPrimeJetRadical
