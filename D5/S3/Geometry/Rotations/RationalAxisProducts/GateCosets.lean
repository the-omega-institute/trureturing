/- GID: D5/S3/Geometry/Rotations/RationalAxisProducts/GateCosets
   generality: I
   mirror-B: D5/B/S3/Geometry/Rotations/RationalAxisProducts/GateCosets
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The finest gate-invariant relation containing first axis fibres is a coset partition. -/

/-
admission_basis: escape-witness
action_coset: content.  escape_witness: twice a rotor is an integer quaternion of norm `4`, so its
  class is a product of axis rotations and disappears on the right.
isLeast_gate_invariant: content.  escape_witness: the right translations that preserve an
  equivalence relation form a subgroup, and the first gate conjugates the rotations about the
  first axis into those about the second.
Direct frozen dependencies: `action`, `rotor`, `left`, `right` and the private `rotor_norm` of
  D5.S3.Quantum.AURICOmega.HurwitzGateRelation; `doubledRotor` of
  D5.S3.Quantum.AURICOmega.HurwitzChiralParity.
-/

import D5.S3.Geometry.Rotations.RationalAxisProducts.ProjectiveQuaternions
import D5.S3.Geometry.Rotations.RationalAxisProducts.AxisSubgroup
import D5.S3.Geometry.Rotations.RationalAxisProducts.AxisGeneration
import Batteries.Tactic.OpenPrivate
import D5.S3.Quantum.AURICOmega.HurwitzGateRelation
import Mathlib.Tactic

/-!
# The Hurwitz gates and the cosets of the axis group

A Hurwitz gate sends a rational quaternion `q` to `u q v̄`, where `u` and `v` are two of the eight
quaternions `(1 ± i ± j ± k) / 2`.  The class of `(1 + i + j + k) / 2` permutes the coordinate axes
cyclically.  An equivalence relation that contains the fibres of the first axis and is respected by
the gates therefore contains the fibres of all axes, and so all cosets of `axisGroup`.
-/

set_option autoImplicit false

namespace D5.S3.Geometry.Rotations.RationalAxisProducts.GateCosets

open Quaternion
open D5.S3.Quantum.AURICOmega.HurwitzGateRelation (Spin Gate left right rotor action)
open D5.S3.Quantum.AURICOmega.HurwitzChiralParity (doubledRotor)
open private rotor_norm from
  D5.S3.Quantum.AURICOmega.HurwitzGateRelation
open ProjectiveQuaternions
open private clsQ_mul clsQ_smul clsQ_star clsQ_surjective clsQ_mem_torus mem_torus_iff
   cls_mem_supportedOn from
  D5.S3.Geometry.Rotations.RationalAxisProducts.ProjectiveQuaternions
open private clsQ_conj axisGroup_eq_sup_of_two from
  D5.S3.Geometry.Rotations.RationalAxisProducts.AxisSubgroup
open private axisGroup_eq_supportedOn from
  D5.S3.Geometry.Rotations.RationalAxisProducts.AxisGeneration

/-! ### The gates on classes -/

private lemma rotor_ne_zero (u : Spin) : rotor u ≠ 0 := by
  intro h
  have h1 := rotor_norm u
  rw [h, map_zero] at h1
  exact zero_ne_one h1

/-- The gate `g` multiplies a class by `[u]` on the left and by `[v]⁻¹` on the right, where `u` and
`v` are its two rotors. -/
private lemma clsQ_action (g : Gate) {q : ℍ[ℚ]} (hq : q ≠ 0) :
    clsQ (action g q) = clsQ (rotor (left g)) * clsQ q * (clsQ (rotor (right g)))⁻¹ := by
  have hb : star (rotor (right g)) ≠ 0 := star_ne_zero.mpr (rotor_ne_zero _)
  rw [← clsQ_star, ← clsQ_mul (rotor_ne_zero _) hq,
    ← clsQ_mul (mul_ne_zero (rotor_ne_zero _) hq) hb]
  rfl

private lemma normSq_doubledRotor :
    ∀ a b c : Bool, (doubledRotor a b c).re ^ 2 + (doubledRotor a b c).imI ^ 2 +
      (doubledRotor a b c).imJ ^ 2 + (doubledRotor a b c).imK ^ 2 = 4 := by
  decide

/-- The class of a rotor lies in `axisGroup`: twice the rotor is an integer quaternion of norm `4`.
-/
private lemma clsQ_rotor_mem (u : Spin) : clsQ (rotor u) ∈ axisGroup := by
  obtain ⟨z, hz⟩ : ∃ z, z = doubledRotor (u.val / 4 == 0) (u.val / 2 % 2 == 0) (u.val % 2 == 0) :=
    ⟨_, rfl⟩
  have hr : rotor u = (1 / 2 : ℚ) • toQ z := by
    rw [hz]; ext <;> simp [rotor, toQ] <;> ring
  have hN : normSq z = 4 := by
    rw [normSq_def', hz]; exact normSq_doubledRotor _ _ _
  have hz0 : z ≠ 0 := by
    intro h; rw [h, map_zero] at hN; norm_num at hN
  rw [hr, clsQ_smul (show (1 / 2 : ℚ) ≠ 0 by norm_num), ← cls, axisGroup_eq_supportedOn]
  refine cls_mem_supportedOn hz0 fun l hl hd => ?_
  rw [hN] at hd
  have h4 : l ∣ 2 ^ 2 := by exact_mod_cast hd
  have h2 : l = 2 := (Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp (hl.dvd_of_dvd_pow h4)
  change l % 4 ≠ 3
  omega

/-- Conjugation by the class of `(1 + i + j + k) / 2` carries the first axis to the second. -/
private lemma torus_one_eq_conj {y : ProjQuat} (hy : y ∈ torus 1) :
    ∃ u ∈ torus 0, y = clsQ (rotor 0) * u * (clsQ (rotor 0))⁻¹ := by
  obtain ⟨a, c, -, rfl⟩ := (mem_torus_iff 1 y).mp hy
  refine ⟨clsQ ((a : ℍ[ℚ]) + c • axis 0), clsQ_mem_torus 0 a c, clsQ_conj (rotor_ne_zero _) ?_⟩
  ext <;> simp [rotor, doubledRotor, axis] <;> ring

/-! ### Gate-invariant equivalence relations -/

/-- The right translations preserving an equivalence relation. -/
private def transSubgroup (r : Setoid ProjQuat) : Subgroup ProjQuat where
  carrier := {u | ∀ x, r x (x * u)}
  one_mem' := fun x => by simp
  mul_mem' := fun {u v} hu hv x => by
    have := r.trans' (hu x) (hv (x * u))
    rwa [mul_assoc] at this
  inv_mem' := fun {u} hu x => by
    have := hu (x * u⁻¹)
    rw [inv_mul_cancel_right] at this
    exact r.symm' this

/-- **The gates move the cosets of the axis group.**  The Hurwitz gate with left rotor `u` and right
rotor `v` sends `q` to `u q v̄`.  On the left cosets of `axisGroup` it acts as left multiplication
by `[u]`; the right rotor has no effect. -/
theorem action_coset (g : Gate) {q : ℍ[ℚ]} (hq : q ≠ 0) :
    (clsQ (action g q) : ProjQuat ⧸ axisGroup) =
      ((clsQ (rotor (left g)) * clsQ q : ProjQuat) : ProjQuat ⧸ axisGroup) := by
  rw [clsQ_action g hq, QuotientGroup.eq]
  have e : (clsQ (rotor (left g)) * clsQ q * (clsQ (rotor (right g)))⁻¹)⁻¹ *
      (clsQ (rotor (left g)) * clsQ q) = clsQ (rotor (right g)) := by group
  rw [e]
  exact clsQ_rotor_mem _

/-- **The coarsening forced by the gates.**  Consider the equivalence relations on classes of
nonzero rational quaternions that identify `x` with `x u` for every rational rotation `u` about the
first axis and that are preserved by all `64` Hurwitz gates.  The finest of them is the partition
into left cosets of the group generated by the rational rotations about the three axes. -/
theorem isLeast_gate_invariant :
    IsLeast {r : Setoid ProjQuat | (∀ x, ∀ u ∈ torus 0, r x (x * u)) ∧
        ∀ g : Gate, ∀ q q' : ℍ[ℚ], q ≠ 0 → q' ≠ 0 → r (clsQ q) (clsQ q') →
          r (clsQ (action g q)) (clsQ (action g q'))}
      (QuotientGroup.leftRel axisGroup) := by
  have hU0 : torus 0 ≤ axisGroup := le_sup_left.trans le_sup_left
  refine ⟨⟨fun x u hu => ?_, fun g q q' hq hq' h => ?_⟩, fun r ⟨hr1, hr2⟩ => ?_⟩
  · rw [QuotientGroup.leftRel_apply, inv_mul_cancel_left]
    exact hU0 hu
  · rw [QuotientGroup.leftRel_apply] at h ⊢
    have hc := clsQ_rotor_mem (right g)
    rw [clsQ_action g hq, clsQ_action g hq']
    have : (clsQ (rotor (left g)) * clsQ q * (clsQ (rotor (right g)))⁻¹)⁻¹ *
        (clsQ (rotor (left g)) * clsQ q' * (clsQ (rotor (right g)))⁻¹) =
        clsQ (rotor (right g)) * ((clsQ q)⁻¹ * clsQ q') * (clsQ (rotor (right g)))⁻¹ := by group
    rw [this]
    exact axisGroup.mul_mem (axisGroup.mul_mem hc h) (axisGroup.inv_mem hc)
  · have h0 : torus 0 ≤ transSubgroup r := fun u hu x => hr1 x u hu
    have h1 : torus 1 ≤ transSubgroup r := by
      intro y hy x
      obtain ⟨u, hu, rfl⟩ := torus_one_eq_conj hy
      obtain ⟨q, hq, hqx⟩ := clsQ_surjective ((clsQ (rotor 0))⁻¹ * x * clsQ (rotor 0))
      obtain ⟨q', hq', hqx'⟩ := clsQ_surjective ((clsQ (rotor 0))⁻¹ * x * clsQ (rotor 0) * u)
      have h := hr2 0 q q' hq hq' (by rw [hqx, hqx']; exact hr1 _ u hu)
      rw [clsQ_action 0 hq, clsQ_action 0 hq', hqx, hqx'] at h
      have hl : left 0 = 0 := rfl
      have hr : right 0 = 0 := rfl
      rw [hl, hr] at h
      have e1 : clsQ (rotor 0) * ((clsQ (rotor 0))⁻¹ * x * clsQ (rotor 0)) *
          (clsQ (rotor 0))⁻¹ = x := by group
      have e2 : clsQ (rotor 0) * ((clsQ (rotor 0))⁻¹ * x * clsQ (rotor 0) * u) *
          (clsQ (rotor 0))⁻¹ = x * (clsQ (rotor 0) * u * (clsQ (rotor 0))⁻¹) := by group
      rwa [e1, e2] at h
    have hP : axisGroup ≤ transSubgroup r := by
      rw [axisGroup_eq_sup_of_two.1]; exact sup_le h0 h1
    intro x y h
    rw [QuotientGroup.leftRel_apply] at h
    have := hP h x
    rwa [mul_inv_cancel_left] at this

end D5.S3.Geometry.Rotations.RationalAxisProducts.GateCosets
