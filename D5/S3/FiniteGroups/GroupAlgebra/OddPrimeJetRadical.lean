/- GID: D5/S3/FiniteGroups/GroupAlgebra/OddPrimeJetRadical
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/GroupAlgebra/OddPrimeJetRadical
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.RingTheory.Ideal.Operations]
   utility: none
   digest: The actual leading-zero commutant ideal and its principal units. -/
import D5.S3.FiniteGroups.GroupAlgebra.OddPrimeJetCommutant
import Mathlib.RingTheory.Ideal.Operations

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
local notation "C" => commutantAlgebra q

private def leading (X : C) : K := coefficientZero (X.val (constantLinear 1))

private theorem constant_action (X : C) (z : K) :
    X.val (constantLinear z) = constantLinear (leading q X * z) := by
  obtain ⟨c,T,hc,he⟩ := (actual_commutant_normal_form q hq X.val).mp X.property
  have hlead : leading q X = c (leadingIndex (p := p)) := by
    simp [leading, he, toeplitzDegree_constant, coefficientZero, constantLinear]
  rw [he, toeplitzDegree_constant, hlead]

/-- Restriction to the constant line gives the actual leading ring homomorphism. -/
def leadingHom : C →+* K where
  toFun := leading q
  map_one' := by simp [leading, coefficientZero, constantLinear]
  map_zero' := by simp [leading]
  map_add' X Y := by simp [leading]
  map_mul' X Y := by
    change coefficientZero (X.val (Y.val (constantLinear 1))) = _
    rw [constant_action q hq Y, mul_one, constant_action q hq X]
    simp [coefficientZero, constantLinear]

/-- The leading-zero ideal of the actual commutant. -/
def radical : Ideal C := (leadingHom q hq).ker

private theorem radical_constants (X : C) (hX : X ∈ radical q hq) (z : K) :
    X.val (constantLinear z) = 0 := by
  rw [constant_action q hq]
  change leading q X = 0 at hX
  simp [hX]

private theorem commutes_derivative (X : C) (v : V) : X.val (D v) = D (X.val v) :=
  ((actual_commutant_generated_bridge q hq X.val).mp X.property).1 v

private theorem radical_normal_form (X : C) (hX : X ∈ radical q hq) :
    ∃ (c : Fin p → K) (T : K →ₗ[F] K), c 0 = 0 ∧
      c (leadingIndex (p := p)) = 0 ∧ X.val = toeplitzDegree c T := by
  obtain ⟨c,T,hc,he⟩ := (actual_commutant_normal_form q hq X.val).mp X.property
  refine ⟨c,T,hc,?_,he⟩
  change leading q X = 0 at hX
  simpa [leading, he, toeplitzDegree_constant, coefficientZero, constantLinear] using hX

/-- The leading-zero ideal is commutative even though its ambient algebra need not be. -/
theorem radical_commute (X Y : C) (hX : X ∈ radical q hq) (hY : Y ∈ radical q hq) :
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
theorem radical_element_pow (X : C) (hX : X ∈ radical q hq) : X ^ p = 0 := by
  apply Subtype.ext
  exact nilpotent_of_constants_zero X.val (commutes_derivative q hq X)
    (radical_constants q hq X hX)

private def vanishingIdeal (r : ℕ) : Ideal C where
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
      rw [Ideal.pow_succ]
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
    (x.val : C) - 1 ∈ radical q hq := by
  change leadingHom q hq ((x.val : C) - 1) = 0
  have h : leadingHom q hq (x.val : C) = 1 :=
    congrArg (fun z : Kˣ => (z : K)) x.property
  simp [h]

/-- All principal units commute as actual invertible endomorphisms. -/
theorem principalUnits_commute (x y : principalUnits q hq) : x * y = y * x := by
  apply Subtype.ext
  apply Units.ext
  have h := radical_commute q hq ((x.val : C) - 1) ((y.val : C) - 1)
    (principalUnits_sub_one q hq x) (principalUnits_sub_one q hq y)
  have he := h.eq
  simp only [sub_mul, mul_sub, one_mul, mul_one] at he
  change (x.val : C) * (y.val : C) = (y.val : C) * (x.val : C)
  linear_combination he

/-- The principal units have exponent dividing p, for every odd prime including three. -/
theorem principalUnits_pow (x : principalUnits q hq) : x ^ p = 1 := by
  letI : CharP K p := charP_of_injective_algebraMap (algebraMap F K).injective p
  letI : CharP (Module.End F V) p := inferInstance
  letI : CharP C p := inferInstance
  apply Subtype.ext
  apply Units.ext
  change (x.val : C) ^ p = 1
  have hn := radical_element_pow q hq ((x.val : C) - 1) (principalUnits_sub_one q hq x)
  have he := add_pow_char_of_commute (Commute.one_left ((x.val : C) - 1))
  simpa only [one_add_sub_cancel, one_pow, hn, add_zero] using he

end D5.S3.FiniteGroups.GroupAlgebra.OddPrimeJetRadical
