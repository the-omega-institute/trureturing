/- GID: D5/S3/QuadraticForms/CubicHeisenbergPairing
   generality: G
   mirror-B: D5/B/S3/QuadraticForms/CubicHeisenbergPairing
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.Quotient.Bilinear]
   utility: none
   digest: Cubic integral coinvariants carry a nondegenerate alternating ternary pairing. -/

module

public import Mathlib.LinearAlgebra.Quotient.Bilinear
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
The original integral form and cubic isometry determine the pairing; no
alternating form or radical identity is assumed. This constructs the paired
coinvariant module, not a concrete Leech automorphism or a representation of
its central extension. All helper identities are consumed by `native_bridge`.
proof_shape: native_bridge: content
admission_basis: escape-witness
escape_witness: Integral adjoint cancellation identifies the exact radical,
and the resulting bilinear map is lifted through both quotient variables.
-/

public section

namespace D5.S3.QuadraticForms.CubicHeisenbergPairing

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {L : Type*} [AddCommGroup L]
variable (B : LinearMap.BilinForm ℤ L) (g : L ≃ₗ[ℤ] L)

/-- The integral difference operator. -/
def difference : L →ₗ[ℤ] L := LinearMap.id - g.toLinearMap

/-- The integral candidate adjoint, equal to `1-g²`. -/
def adjointDifference : L →ₗ[ℤ] L :=
  LinearMap.id - g.toLinearMap.comp g.toLinearMap

/-- The native coinvariant carrier. -/
abbrev Coinvariants := L ⧸ LinearMap.range (difference g)

/-- Perfectness modulo three, expressed entirely in the integral lattice. -/
def PerfectModThree : Prop :=
  ∀ x : L, (∀ y : L, (3 : ℤ) ∣ B x y) → ∃ z : L, x = (3 : ℤ) • z

/-- An integral duality supplies perfectness modulo three without choosing a basis. -/
theorem perfect_mod_three_of_unimodular (hu : Function.Bijective B) :
    PerfectModThree B := by
  intro x hx
  have hf (y : L) : 3 * (B x y / 3) = B x y := Int.mul_ediv_cancel' (hx y)
  let f : L →ₗ[ℤ] ℤ :=
    { toFun := fun y => B x y / 3
      map_add' := by
        intro y z
        apply mul_left_cancel₀ (by norm_num : (3 : ℤ) ≠ 0)
        rw [mul_add, hf, hf, hf, map_add]
      map_smul' := by
        intro a y
        change B x (a • y) / 3 = a * (B x y / 3)
        apply mul_left_cancel₀ (by norm_num : (3 : ℤ) ≠ 0)
        calc
          3 * (B x (a • y) / 3) = B x (a • y) := hf _
          _ = a * B x y := by simp
          _ = a * (3 * (B x y / 3)) := congrArg (a * ·) (hf y).symm
          _ = 3 * (a * (B x y / 3)) := by ring }
  obtain ⟨z, hz⟩ := hu.surjective f
  refine ⟨z, hu.injective ?_⟩
  ext y
  rw [map_smul, LinearMap.smul_apply, LinearMap.congr_fun hz y]
  exact (hf y).symm

private lemma cube (hc : ∀ x, x + g x + g (g x) = 0) (x : L) :
    g (g (g x)) = x := by
  have h₁ := hc x
  have h₂ := hc (g x)
  have he : g (g (g x)) - x = 0 := by
    calc
      _ = (g x + g (g x) + g (g (g x))) - (x + g x + g (g x)) := by abel
      _ = 0 := by rw [h₁, h₂]; simp
  exact sub_eq_zero.mp he

private lemma adjoint_difference_difference
    (hc : ∀ x, x + g x + g (g x) = 0) (x : L) :
    adjointDifference g (difference g x) = (3 : ℤ) • x := by
  simp only [adjointDifference, difference, LinearMap.sub_apply,
    LinearMap.id_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, map_sub, cube g hc]
  have h : g (g x) = -(x + g x) := eq_neg_of_add_eq_zero_right (hc x)
  rw [h]
  simp only [show (3 : ℤ) = 1 + 1 + 1 by decide,
    add_smul, one_smul]
  abel

private lemma difference_square (hc : ∀ x, x + g x + g (g x) = 0) (x : L) :
    difference g (difference g x) = (-3 : ℤ) • g x := by
  simp only [difference, LinearMap.sub_apply, LinearMap.id_apply, LinearEquiv.coe_coe, map_sub]
  have h : g (g x) = -(x + g x) := eq_neg_of_add_eq_zero_right (hc x)
  rw [h]
  simp only [show (3 : ℤ) = 1 + 1 + 1 by decide,
    add_smul, neg_smul, one_smul]
  abel

private lemma difference_adjoint (hc : ∀ x, x + g x + g (g x) = 0) (x : L) :
    difference g (adjointDifference g x) = (3 : ℤ) • x := by
  simp only [adjointDifference, difference, LinearMap.sub_apply,
    LinearMap.id_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, map_sub, cube g hc]
  have h : g (g x) = -(x + g x) := eq_neg_of_add_eq_zero_right (hc x)
  rw [h]
  simp only [show (3 : ℤ) = 1 + 1 + 1 by decide,
    add_smul, one_smul]
  abel

private lemma adjoint_in_range (x : L) :
    adjointDifference g x = difference g (x + g x) := by
  simp only [adjointDifference, difference, LinearMap.sub_apply,
    LinearMap.id_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, map_add]
  abel

private lemma move_isometry
    (hc : ∀ x, x + g x + g (g x) = 0)
    (hi : ∀ x y, B (g x) (g y) = B x y) (x y : L) :
    B (g x) y = B x (g (g y)) := by
  simpa only [cube g hc] using hi x (g (g y))

private lemma difference_pair
    (hc : ∀ x, x + g x + g (g x) = 0)
    (hi : ∀ x y, B (g x) (g y) = B x y) (x y : L) :
    B (difference g x) (difference g y) = 3 * B x y := by
  have h := congrArg (B x) (hc y)
  simp only [map_add, map_zero] at h
  simp only [difference, LinearMap.sub_apply, LinearMap.id_apply,
    map_sub, LinearMap.sub_apply, LinearEquiv.coe_coe, hi, move_isometry B g hc hi]
  linear_combination -h

private lemma three_zero : (3 : ZMod 3) = 0 := by decide

/-- The integral pairing exponent reduced modulo three. Bakalov–Kac's
commutator with the positive primitive root uses its negative. -/
def primaryPair : L →ₗ[ℤ] L →ₗ[ℤ] ZMod 3 where
  toFun x :=
    { toFun := fun y => (B (difference g x) y : ZMod 3)
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

private lemma primary_left_range
    (hc : ∀ x, x + g x + g (g x) = 0) :
    LinearMap.range (difference g) ≤ (primaryPair B g).ker := by
  rintro _ ⟨x, rfl⟩
  ext y
  simp [primaryPair, difference_square g hc, three_zero]

private lemma primary_right_range
    (hc : ∀ x, x + g x + g (g x) = 0)
    (hi : ∀ x y, B (g x) (g y) = B x y) :
    LinearMap.range (difference g) ≤ (primaryPair B g).flip.ker := by
  rintro _ ⟨y, rfl⟩
  ext x
  simp [primaryPair, LinearMap.flip_apply, difference_pair B g hc hi, three_zero]

/-- The actual bilinear map on the integral coinvariant quotient. -/
def quotientPair (hc : ∀ x, x + g x + g (g x) = 0)
    (hi : ∀ x y, B (g x) (g y) = B x y) :=
  (primaryPair B g).liftQ₂ _ _ (primary_left_range B g hc)
    (primary_right_range B g hc hi)

private lemma skew
    (hs : ∀ x y, B x y = B y x)
    (hc : ∀ x, x + g x + g (g x) = 0)
    (hi : ∀ x y, B (g x) (g y) = B x y) (x y : L) :
    primaryPair B g x y + primaryPair B g y x = 0 := by
  have h := congrArg (B x) (hc y)
  simp only [map_add, map_zero] at h
  have he : B (difference g x) y + B (difference g y) x = 3 * B x y := by
    simp only [difference, LinearMap.sub_apply, LinearMap.id_apply,
      map_sub, LinearMap.sub_apply, LinearEquiv.coe_coe]
    rw [hs y x, hs (g y) x, move_isometry B g hc hi]
    linear_combination -h
  have hz := congrArg (fun n : ℤ => (n : ZMod 3)) he
  simpa [primaryPair, three_zero] using hz

private lemma alternating
    (hs : ∀ x y, B x y = B y x)
    (hc : ∀ x, x + g x + g (g x) = 0)
    (hi : ∀ x y, B (g x) (g y) = B x y) (x : L) :
    primaryPair B g x x = 0 := by
  have h := skew B g hs hc hi x x
  have hz : (2 : ZMod 3) * primaryPair B g x x = 0 := by
    simpa only [two_mul] using h
  exact (mul_eq_zero.mp hz).resolve_left (by decide)

private lemma radical [Module.IsTorsionFree ℤ L]
    (hc : ∀ x, x + g x + g (g x) = 0)
    (hp : PerfectModThree B) (x : L) :
    (∀ y, primaryPair B g x y = 0) ↔ x ∈ LinearMap.range (difference g) := by
  constructor
  · intro hx
    obtain ⟨z, hz⟩ := hp (difference g x) (fun y =>
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp (hx y))
    have he := congrArg (adjointDifference g) hz
    rw [adjoint_difference_difference g hc, map_zsmul] at he
    have hxz := smul_right_injective L (by norm_num : (3 : ℤ) ≠ 0) he
    exact ⟨z + g z, (adjoint_in_range g z).symm.trans hxz.symm⟩
  · intro hx y
    exact LinearMap.congr_fun (primary_left_range B g hc hx) y

/-- The cubic integral sewing input gives a descended, alternating,
nondegenerate ternary pairing, with the positive sum whose negative occurs
in the Bakalov–Kac commutator exponent. -/
theorem native_bridge [Module.IsTorsionFree ℤ L]
    (hs : ∀ x y, B x y = B y x)
    (hc : ∀ x, x + g x + g (g x) = 0)
    (hi : ∀ x y, B (g x) (g y) = B x y)
    (hp : PerfectModThree B) :
    (∀ x, adjointDifference g (difference g x) = (3 : ℤ) • x ∧
      difference g (adjointDifference g x) = (3 : ℤ) • x ∧
      difference g (difference g x) = (-3 : ℤ) • g x) ∧
    (∀ x y, primaryPair B g x y =
      ((B (g x) y + 2 * B (g (g x)) y : ℤ) : ZMod 3)) ∧
    (∀ x y, primaryPair B g x y + primaryPair B g y x = 0) ∧
    (∀ x, primaryPair B g x x = 0) ∧
    (∀ x, (∀ y, primaryPair B g x y = 0) ↔
      x ∈ LinearMap.range (difference g)) ∧
    (∀ x y a b, primaryPair B g (x + difference g a) (y + difference g b) =
      primaryPair B g x y) ∧
    (∀ q : Coinvariants g, (3 : ℤ) • q = 0) ∧
    (∀ x y, quotientPair B g hc hi (Submodule.Quotient.mk x)
      (Submodule.Quotient.mk y) = primaryPair B g x y) ∧
    (∀ q : Coinvariants g, quotientPair B g hc hi q q = 0) ∧
    (∀ q : Coinvariants g, (∀ r, quotientPair B g hc hi q r = 0) → q = 0) := by
  refine ⟨fun x => ⟨adjoint_difference_difference g hc x,
    difference_adjoint g hc x, difference_square g hc x⟩, ?_,
    skew B g hs hc hi, alternating B g hs hc hi, radical B g hc hp, ?_, ?_,
    fun _ _ => rfl, ?_, ?_⟩
  · intro x y
    have h := congrArg (fun z => B z y) (hc x)
    simp only [map_add, LinearMap.add_apply, map_zero, LinearMap.zero_apply] at h
    have he : B (difference g x) y - (B (g x) y + 2 * B (g (g x)) y) =
        -3 * (B (g x) y + B (g (g x)) y) := by
      simp only [difference, LinearMap.sub_apply, LinearMap.id_apply, LinearEquiv.coe_coe, map_sub]
      linear_combination h
    have hz := congrArg (fun n : ℤ => (n : ZMod 3)) he
    simpa [primaryPair, three_zero, sub_eq_zero] using hz
  · intro x y a b
    have hl := LinearMap.congr_fun (primary_left_range B g hc
      (LinearMap.mem_range_self (difference g) a)) y
    have hr (z : L) : primaryPair B g z (difference g b) = 0 :=
      LinearMap.congr_fun (primary_right_range B g hc hi
      (LinearMap.mem_range_self (difference g) b)) z
    simp only [map_add, LinearMap.add_apply]
    rw [hr, hr, hl]
    simp
  · intro q
    induction q using Submodule.Quotient.induction_on with
    | _ x =>
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact ⟨adjointDifference g x, difference_adjoint g hc x⟩
  · intro q
    induction q using Submodule.Quotient.induction_on with
    | _ x => exact alternating B g hs hc hi x
  · intro q hq
    induction q using Submodule.Quotient.induction_on with
    | _ x =>
      rw [Submodule.Quotient.mk_eq_zero]
      exact (radical B g hc hp x).mp (fun y => hq (Submodule.Quotient.mk y))

#print axioms native_bridge
#print axioms perfect_mod_three_of_unimodular

end D5.S3.QuadraticForms.CubicHeisenbergPairing
