/- GID: D5/S3/Geometry/UnitQuaternions/Holonomy/StrictReunion/FrameGeometry
   generality: I
   mirror-B: none(waiver:evidence-not-specified-by-formal-manifest)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Strict native reunion quarter-turns, signed three-cycles, cube generation and sharp chord loss. -/

import D5.S3.Geometry.UnitQuaternions.Holonomy.StrictReunion.OrthogonalTransport
import D5.S3.Geometry.UnitQuaternions.Holonomy.OctantTraceFrame
import Mathlib.Algebra.QuaternionBasis
import Mathlib.Algebra.Group.Submonoid.Operations
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.LinearCombination

/-! The direct and stitched native gates agree at a strict reunion.
Their tangent comparisons are a quarter-turn and a signed three-cycle in one
oriented body frame.

[Book statement](https://github.com/the-omega-institute/trureturing-books/blob/719dd3eb22d671cc519ee57d769e3bee50bddaeb/books/quantum-geometry/en/ch38-s18-taiji-clifford-hopf-and-sixty-four-hexagram-fractran-gates.md#prop-ch38-native-reunion-frames).
[Author's exact tangent calculation](https://github.com/the-omega-institute/trureturing-books/issues/6142#issuecomment-7432761916).
-/

open scoped Quaternion Matrix

open D5.S3.Geometry.UnitQuaternions.Holonomy.OctantTraceFrame

namespace D5.S3.Geometry.UnitQuaternions.Holonomy.StrictReunion

namespace Chord

noncomputable section

def sumChord (sign x y z : ℝ) : ℝ :=
  2 * (x^2 + y^2) + 3 * (x^2 + y^2 + z^2) - (-x + sign*y - z)^2

private theorem chord_quadratic_identity {sign x y z : ℝ} (hs : sign^2 = 1) :
    sumChord sign x y z - (x^2 + y^2 + z^2) =
      2*(-x - sign*y)^2 + (-x + sign*y + z)^2 := by
  unfold sumChord
  linear_combination (-4*y^2) * hs

private theorem sharp_unit_chord
    {sign x y z : ℝ} (hs : sign^2 = 1) (hv : x^2 + y^2 + z^2 = 1) :
    1 ≤ sumChord sign x y z ∧
      (sumChord sign x y z = 1 ↔ -x = sign*y ∧ z = 2*x) := by
  have hid := chord_quadratic_identity (x := x) (y := y) (z := z) hs
  rw [hv] at hid
  constructor
  · have hnonneg : 0 ≤ 2*(-x - sign*y)^2 + (-x + sign*y + z)^2 := by positivity
    linarith only [hid, hnonneg]
  constructor
  · intro he
    rw [he, sub_self] at hid
    have hfirst : (-x - sign*y)^2 = 0 := by
      nlinarith only [hid, sq_nonneg (-x - sign*y), sq_nonneg (-x + sign*y + z)]
    have hsecond : (-x + sign*y + z)^2 = 0 := by
      nlinarith only [hid, sq_nonneg (-x - sign*y), sq_nonneg (-x + sign*y + z)]
    have hfirst' : -x - sign*y = 0 := by exact sq_eq_zero_iff.mp hfirst
    have hsecond' : -x + sign*y + z = 0 := by exact sq_eq_zero_iff.mp hsecond
    constructor <;> linarith only [hfirst', hsecond']
  · rintro ⟨ha,hb⟩
    have ha' : -x - sign*y = 0 := by linarith only [ha]
    have hb' : -x + sign*y + z = 0 := by linarith only [ha,hb]
    simp only [ha', hb', zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero] at hid
    exact sub_eq_zero.mp hid

private theorem unit_chord_equality_exists {sign : ℝ} (hs : sign^2 = 1) :
    ∃ x y z : ℝ, x^2 + y^2 + z^2 = 1 ∧ sumChord sign x y z = 1 := by
  let r : ℝ := Real.sqrt 6
  have hr : r^2 = 6 := Real.sq_sqrt (by norm_num)
  have hr₀ : r ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<6)).ne'
  have hv : (-1/r)^2 + (sign/r)^2 + (-2/r)^2 = 1 := by
    rw [div_pow, div_pow, div_pow, hr, hs]
    norm_num
  refine ⟨-1/r, sign/r, -2/r, hv, (sharp_unit_chord hs hv).2.mpr ⟨?_,?_⟩⟩
  · rw [← mul_div_assoc, ← pow_two, hs, neg_div, neg_neg]
  · ring

end

end Chord

namespace Coordinates

def axisI : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
def axisJ : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
def imaginary (x y z : ℝ) : ℍ[ℝ] := ⟨0, x, y, z⟩

private theorem adapted_middle_rotor {u v : ℍ[ℝ]} (hu : u.re = 1/2) (hv : v.re = 1/2)
    (hn : Quaternion.normSq u = 1) (hm : (axisI * u).re = 1/2)
    (heq : axisI * u = axisJ * v) :
    ∃ sign : ℝ, sign^2 = 1 ∧ u = ⟨1/2, -1/2, sign/2, -1/2⟩ := by
  have hi := hm
  simp [axisI] at hi
  have hk := congrArg (fun q : ℍ[ℝ] => q.imJ) heq
  simp [axisI, axisJ] at hk
  have hI : u.imI = -1/2 := by linarith only [hi]
  have hK : u.imK = -1/2 := by linarith only [hk,hv]
  rw [Quaternion.normSq_def', hu, hI, hK] at hn
  refine ⟨2*u.imJ, ?_, ?_⟩
  · nlinarith only [hn]
  · apply Quaternion.ext
    exact hu
    exact hI
    change u.imJ = (2 * u.imJ) / 2
    ring
    exact hK

private theorem adapted_gate_action {sign : ℝ} (hs : sign^2 = 1) (x y z : ℝ) :
    let u : ℍ[ℝ] := ⟨1/2, -1/2, sign/2, -1/2⟩
    u * imaginary x y z * star u =
      if sign = 1 then imaginary z (-x) (-y) else imaginary y z x := by
  have hcases : sign = 1 ∨ sign = -1 := by
    have hm : (sign-1)*(sign+1) = 0 := by nlinarith only [hs]
    rcases mul_eq_zero.mp hm with he | he
    · exact Or.inl (sub_eq_zero.mp he)
    · exact Or.inr (by linarith only [he])
  rcases hcases with rfl | rfl <;>
    dsimp only <;> norm_num <;>
    apply Quaternion.ext <;>
    simp [imaginary] <;> ring

end Coordinates

namespace Cube

abbrev M := Matrix Axis Axis ℤ

def quarter : M := !![0,-1,0; 1,0,0; 0,0,1]

def cycle (positive : Bool) : M :=
  if positive then !![0,0,1; -1,0,0; 0,-1,0] else !![0,1,0; 0,0,1; 1,0,0]

private theorem quarter_cube : quarter = rotation (true,1,true,false) := by
  decide +kernel

private theorem cycle_cube (positive : Bool) :
    cycle positive = rotation (false, if positive then 2 else 1, false, positive) := by
  cases positive <;> decide +kernel

private theorem relative_half_turn (positive : Bool) :
    let R := quarterᵀ * cycle positive
    R * R = 1 ∧ R.trace = -1 := by
  cases positive <;> decide +kernel

def word (positive : Bool) (r : Reference) : M :=
  let G := cycle positive
  let L := quarter
  (if r.2.2.1 then L^2 else 1) * (if r.2.2.2 then G * L^2 * G^2 else 1) *
    ((if r.1 then L else 1) * G^r.2.1.val)

private theorem rotation_has_word (positive : Bool) (r : Reference) :
    ∃ t : Reference, word positive t = rotation r := by
  suffices h : ∀ (b : Bool) (r : Reference), ∃ t : Reference, word b t = rotation r from h positive r
  decide +kernel

private theorem word_in_generated_monoid (positive : Bool) (r : Reference) :
    word positive r ∈ Submonoid.closure ({quarter, cycle positive} : Set M) := by
  let S := Submonoid.closure ({quarter, cycle positive} : Set M)
  have hL : quarter ∈ S := Submonoid.subset_closure (by simp)
  have hG : cycle positive ∈ S := Submonoid.subset_closure (by simp)
  have ha : (if r.2.2.1 then quarter^2 else 1) ∈ S := by
    split <;> [exact pow_mem hL _; exact S.one_mem]
  have hb : (if r.2.2.2 then cycle positive * quarter^2 * cycle positive^2 else 1) ∈ S := by
    split
    · exact S.mul_mem (S.mul_mem hG (pow_mem hL _)) (pow_mem hG _)
    · exact S.one_mem
  have hc : (if r.1 then quarter else 1) ∈ S := by
    split <;> [exact hL; exact S.one_mem]
  exact S.mul_mem (S.mul_mem ha hb) (S.mul_mem hc (pow_mem hG _))


end Cube

namespace Cube

private def productReference (a b : Reference) : Reference :=
  let p := column a.1 a.2.1
  let reversed (i : Axis) : Bool := decide (rowSign a.1 a.2.2 i *
    rowSign b.1 b.2.2 (p i) = -1)
  (Bool.xor a.1 b.1, column b.1 b.2.1 a.2.1, reversed 0, reversed 1)

private theorem rotation_product_reference (a b : Reference) :
    rotation (productReference a b) = rotation a * rotation b := by
  suffices h : ∀ a b : Reference, rotation (productReference a b) = rotation a * rotation b
    from h a b
  decide +kernel

def cubeRotations : Submonoid M where
  carrier := Set.range rotation
  one_mem' := by
    refine ⟨(false, 0, false, false), ?_⟩
    decide +kernel
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨productReference a b, rotation_product_reference a b⟩

private theorem quarter_cycle_generate_cube (positive : Bool) :
    Submonoid.closure ({quarter, cycle positive} : Set M) = cubeRotations := by
  apply le_antisymm
  · apply Submonoid.closure_le.mpr
    intro R h
    rcases Set.mem_insert_iff.mp h with rfl | h
    · exact ⟨(true,1,true,false), quarter_cube.symm⟩
    · obtain rfl := Set.mem_singleton_iff.mp h
      exact ⟨(false, if positive then 2 else 1, false, positive), (cycle_cube positive).symm⟩
  · rintro R ⟨r, rfl⟩
    obtain ⟨t, ht⟩ := rotation_has_word positive r
    rw [← ht]
    exact word_in_generated_monoid positive t

private theorem cube_labels_unique : Function.Injective rotation ∧ Fintype.card Reference = 24 :=
  ⟨signed_axis_references.2.1, by decide⟩


end Cube

noncomputable section

open Coordinates Chord Cube

def gate (left right q : Q) : Q := left * q * star right

def gateReturn (left middle v : Q) : Q :=
  star left * middle * left * v * star middle

private theorem mul_star_unit {q : Q} (hq : Quaternion.normSq q = 1) :
    q * star q = 1 := by simpa only [hq, Quaternion.coe_one] using q.self_mul_star

private theorem star_mul_unit {q : Q} (hq : Quaternion.normSq q = 1) :
    star q * q = 1 := by simpa only [hq, Quaternion.coe_one] using q.star_mul_self

private theorem re_cyclic (q v : Q) : (q*v).re = (v*q).re := by
  simp only [Quaternion.re_mul]
  ring

private theorem strict_gate_frame {left middle right q₀ : Q}
    (hu : Quaternion.normSq q₀ = 1)
    (hm : Quaternion.normSq middle = 1) (hc : Quaternion.normSq right = 1)
    (hleft : left.re = 1/2)
    (hreunion : gate middle right (gate left middle q₀) = gate left right q₀) :
    let q₁ := gate left middle q₀
    let q₂ := gate left right q₀
    let B := star q₀ * q₁
    let D := star q₀ * q₂
    B * middle = D * right ∧ (B * middle).re = 1/2 ∧
      (∀ x : Q, Quaternion.normSq left = 1 →
        gateReturn left middle (q₀*x) = q₀ * (middle*x*star middle)) := by
  dsimp only
  let m := left*q₀
  let q₁ := gate left middle q₀
  let q₂ := gate left right q₀
  have h₁ : q₁*middle = m := by
    simp only [q₁, gate, mul_assoc, star_mul_unit hm, mul_one, m]
  have h₂ : q₂*right = m := by
    simp only [q₂, gate, mul_assoc, star_mul_unit hc, mul_one, m]
  have h₁' : middle*q₁ = m := by
    have h := congrArg (fun x : Q => x*right) hreunion
    simpa only [gate, mul_assoc, star_mul_unit hc, mul_one, q₁, m] using h
  have hcomm : middle*m = m*middle := by
    calc
      middle*m = middle*(q₁*middle) := by rw [h₁]
      _ = m*middle := by rw [← mul_assoc,h₁']
  refine ⟨?_, ?_, ?_⟩
  · change star q₀ * q₁ * middle = star q₀ * q₂ * right
    rw [mul_assoc, mul_assoc, h₁, h₂]
  · change (star q₀ * q₁ * middle).re = _
    rw [mul_assoc, h₁, re_cyclic, show m * star q₀ = left by
      dsimp only [m]
      rw [mul_assoc,mul_star_unit hu,mul_one],hleft]
  · intro x hunit
    calc
      gateReturn left middle (q₀*x) = star left * (middle*m) * x * star middle := by
        unfold gateReturn m
        simp only [mul_assoc]
      _ = q₀ * (middle*x*star middle) := by
        rw [hcomm]
        have hr : star left * m = q₀ := by
          change star left * (left * q₀) = q₀
          rw [← mul_assoc, star_mul_unit hunit, one_mul]
        rw [← mul_assoc (star left) m middle, hr]
        simp only [mul_assoc]

private theorem adapted_axis_square {B : Q} (h : B.re = 0) (hB : Quaternion.normSq B = 1) :
    B*B = -1 := by
  have hstar := Quaternion.star_eq_neg.mpr h
  have hunit : B * star B = 1 := by simpa only [hB, Quaternion.coe_one] using B.self_mul_star
  rw [hstar,mul_neg] at hunit
  exact neg_eq_iff_eq_neg.mp hunit

private theorem adapted_axes_anticommute {B D : Q}
    (hpB : B.re = 0) (hpD : D.re = 0) (hBD : (B*D).re = 0) :
    D*B = -(B*D) := by
  have hk := Quaternion.star_eq_neg.mpr hBD
  rwa [star_mul, Quaternion.star_eq_neg.mpr hpB, Quaternion.star_eq_neg.mpr hpD, neg_mul_neg] at hk

def adaptedBasis (B D : Q) (hpB : B.re = 0) (hpD : D.re = 0)
    (hnB : Quaternion.normSq B = 1) (hnD : Quaternion.normSq D = 1) (hBD : (B*D).re = 0) :
    QuaternionAlgebra.Basis Q (-1 : ℝ) 0 (-1) where
  i := B
  j := D
  k := B*D
  i_mul_i := by simpa using adapted_axis_square hpB hnB
  j_mul_j := by simpa using adapted_axis_square hpD hnD
  i_mul_j := rfl
  j_mul_i := by simpa using adapted_axes_anticommute hpB hpD hBD

section

variable {B D : Q} (hpB : B.re = 0) (hpD : D.re = 0)
    (hnB : Quaternion.normSq B = 1) (hnD : Quaternion.normSq D = 1) (hBD : (B*D).re = 0)

local notation "φ" => QuaternionAlgebra.Basis.liftHom (adaptedBasis B D hpB hpD hnB hnD hBD)

private theorem adapted_frame_map_re (q : Q) : (φ q).re = q.re := by
  change ((q.re : Q) + q.imI • B + q.imJ • D + q.imK • (B*D)).re = q.re
  simp only [Quaternion.re_add, Quaternion.re_coe, Quaternion.re_smul,
    hpB, hpD, hBD, smul_zero, add_zero]

private theorem adapted_frame_map_star (q : Q) : φ (star q) = star (φ q) := by
  change (((star q).re : ℝ) : Q) + (star q).imI • B + (star q).imJ • D +
    (star q).imK • (B*D) = star ((q.re : Q) + q.imI • B + q.imJ • D + q.imK • (B*D))
  apply Quaternion.ext <;>
    simp only [Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
      Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul,
      Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
      Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imJ_coe, Quaternion.imK_coe,
      hpB, hpD, hBD, zero_add, smul_eq_mul] <;> ring

private theorem adapted_frame_norm (q : Q) : Quaternion.normSq (φ q) = Quaternion.normSq q := by
  rw [Quaternion.normSq_def, ← adapted_frame_map_star hpB hpD hnB hnD hBD,
    ← map_mul, adapted_frame_map_re hpB hpD hnB hnD hBD, ← Quaternion.normSq_def]

private theorem adapted_frame_injective : Function.Injective φ := by
  intro p q h
  have hz : φ (p-q) = 0 := by rw [map_sub,h,sub_self]
  have hn := adapted_frame_norm hpB hpD hnB hnD hBD (p-q)
  rw [hz,map_zero] at hn
  exact sub_eq_zero.mp (Quaternion.normSq_eq_zero.mp hn.symm)

end

section

variable {B D : Q} (hpB : B.re = 0) (hpD : D.re = 0)
    (hnB : Quaternion.normSq B = 1) (hnD : Quaternion.normSq D = 1) (hBD : (B*D).re = 0)

local notation "φ" => QuaternionAlgebra.Basis.liftHom (adaptedBasis B D hpB hpD hnB hnD hBD)

def adaptedFrame : Q ≃ₐ[ℝ] Q := by
  let f : Q →ₐ[ℝ] Q := φ
  have h : Function.Injective f := adapted_frame_injective hpB hpD hnB hnD hBD
  have hsurj : Function.Surjective f := by
    let f' : Q →ₗ[ℝ] Q := f.toLinearMap
    exact LinearMap.surjective_of_injective (f := f') h
  exact AlgEquiv.ofBijective f ⟨h,hsurj⟩

private theorem adapted_axis_images :
    φ Coordinates.axisI = B ∧ φ Coordinates.axisJ = D := by
  change ((0 : Q) + (1:ℝ) • B + (0:ℝ) • D + (0:ℝ) • (B*D) = B) ∧
    ((0 : Q) + (0:ℝ) • B + (1:ℝ) • D + (0:ℝ) • (B*D) = D)
  simp

end

private theorem strict_body_axes {p q r : Q}
    (hp : Quaternion.normSq p = 1) (hq : Quaternion.normSq q = 1) (hr : Quaternion.normSq r = 1)
    (hPQ : pairing p q = 0) (hPR : pairing p r = 0) (hQR : pairing q r = 0) :
    let B := star p * q
    let D := star p * r
    B.re = 0 ∧ D.re = 0 ∧ Quaternion.normSq B = 1 ∧ Quaternion.normSq D = 1 ∧ (B*D).re = 0 := by
  let B := star p*q
  let D := star p*r
  have hB : B.re = 0 := hPQ
  have hD : D.re = 0 := hPR
  have hpp : p * star p = 1 := by simpa only [hp, Quaternion.coe_one] using p.self_mul_star
  have hprod : star B * D = star q * r := by
    simp only [B,D,star_mul,star_star,mul_assoc,← mul_assoc p, hpp, one_mul]
  refine ⟨hB, hD, ?_, ?_, ?_⟩
  · simp [map_mul, Quaternion.normSq_star,hp,hq]
  · simp [map_mul, Quaternion.normSq_star,hp,hr]
  · have h : (star B * D).re = 0 := by rw [hprod]; exact hQR
    rw [Quaternion.star_eq_neg.mpr hB, neg_mul, Quaternion.re_neg, neg_eq_zero] at h
    exact h

private theorem pairing_unit_mul {u : Q} (hu : Quaternion.normSq u = 1) (a b : Q) :
    pairing (u*a) (u*b) = pairing a b := by
  unfold pairing
  rw [star_mul]
  simp only [mul_assoc, ← mul_assoc (star u), star_mul_unit hu, one_mul]

private theorem strict_frame_third_axis {p q r : Q}
    (hp : Quaternion.normSq p = 1) (hq : Quaternion.normSq q = 1) (hr : Quaternion.normSq r = 1)
    (hpq : pairing p q = 0) (hpr : pairing p r = 0) (hqr : pairing q r = 0) :
    let B := star p*q
    let D := star p*r
    let h := p*(B*D)
    Quaternion.normSq h = 1 ∧ pairing p h = 0 ∧ pairing q h = 0 ∧ pairing r h = 0 := by
  dsimp only
  let B := star p*q
  let D := star p*r
  obtain ⟨hB,hD,hnB,hnD,hBD⟩ := strict_body_axes hp hq hr hpq hpr hqr
  change B.re = 0 at hB
  change D.re = 0 at hD
  change Quaternion.normSq B = 1 at hnB
  change Quaternion.normSq D = 1 at hnD
  change (B*D).re = 0 at hBD
  have hq' : p*B = q := by simp only [B, ← mul_assoc, mul_star_unit hp,one_mul]
  have hr' : p*D = r := by simp only [D, ← mul_assoc, mul_star_unit hp,one_mul]
  change Quaternion.normSq (p*(B*D)) = 1 ∧ pairing p (p*(B*D)) = 0 ∧
    pairing q (p*(B*D)) = 0 ∧ pairing r (p*(B*D)) = 0
  refine ⟨by simp [map_mul,hp,hnB,hnD], ?_, ?_, ?_⟩
  · calc
      pairing p (p*(B*D)) = pairing (p*1) (p*(B*D)) := by rw [mul_one]
      _ = pairing 1 (B*D) := pairing_unit_mul hp _ _
      _ = 0 := by simpa only [pairing,star_one,one_mul] using hBD
  · rw [← hq', pairing_unit_mul hp]
    unfold pairing
    rw [← mul_assoc,star_mul_unit hnB,one_mul]
    exact hD
  · rw [← hr', pairing_unit_mul hp]
    change (star D * (B*D)).re = 0
    rw [re_cyclic (star D) (B*D),mul_assoc,mul_star_unit hnD,mul_one]
    exact hB

private theorem strict_frame_rotors {left middle right q₀ : Q}
    (hl : Quaternion.normSq left = 1) (hm : Quaternion.normSq middle = 1)
    (hr : Quaternion.normSq right = 1) (h₀ : Quaternion.normSq q₀ = 1)
    (hleft : left.re = 1/2) (hmiddle : middle.re = 1/2) (hright : right.re = 1/2)
    (hreunion : gate middle right (gate left middle q₀) = gate left right q₀)
    (h01 : pairing q₀ (gate left middle q₀) = 0)
    (h02 : pairing q₀ (gate left right q₀) = 0)
    (h12 : pairing (gate left middle q₀) (gate left right q₀) = 0) :
    let q₁ := gate left middle q₀
    let q₂ := gate left right q₀
    let B := star q₀ * q₁
    let D := star q₀ * q₂
    let h := q₀ * (B*D)
    ∃ (s : ℝ) (F : Q ≃ₐ[ℝ] Q),
      s^2 = 1 ∧ (∀ v, Quaternion.normSq (F v) = Quaternion.normSq v) ∧
      (∀ v, (F v).re = v.re) ∧ (∀ v, F (star v) = star (F v)) ∧
      F axisI = B ∧ F axisJ = D ∧
      (∀ x y z : ℝ, gateReturn left middle (q₀ * F (imaginary x y z)) =
        q₀ * F (if s = 1 then imaginary z (-x) (-y) else imaginary y z x)) ∧
      loopTransport q₀ q₁ q₂ q₁ = q₂ ∧ loopTransport q₀ q₁ q₂ q₂ = -q₁ ∧
      loopTransport q₀ q₁ q₂ h = h := by
  dsimp only
  let q₁ := gate left middle q₀
  let q₂ := gate left right q₀
  let B := star q₀ * q₁
  let D := star q₀ * q₂
  have h₁ : Quaternion.normSq q₁ = 1 := by
    simp only [q₁,gate,map_mul,Quaternion.normSq_star,hl,hm,h₀,one_mul]
  have h₂ : Quaternion.normSq q₂ = 1 := by
    simp only [q₂,gate,map_mul,Quaternion.normSq_star,hl,hr,h₀,one_mul]
  obtain ⟨hB,hD,hnB,hnD,hBD⟩ := strict_body_axes h₀ h₁ h₂ h01 h02 h12
  change B.re = 0 at hB
  change D.re = 0 at hD
  change Quaternion.normSq B = 1 at hnB
  change Quaternion.normSq D = 1 at hnD
  change (B*D).re = 0 at hBD
  let F := adaptedFrame hB hD hnB hnD hBD
  have hFre (v : Q) : (F v).re = v.re := adapted_frame_map_re hB hD hnB hnD hBD v
  have hFnorm (v : Q) : Quaternion.normSq (F v) = Quaternion.normSq v :=
    adapted_frame_norm hB hD hnB hnD hBD v
  have hFstar (v : Q) : F (star v) = star (F v) := adapted_frame_map_star hB hD hnB hnD hBD v
  have haxes : F axisI = B ∧ F axisJ = D := adapted_axis_images hB hD hnB hnD hBD
  let middle' := F.symm middle
  let right' := F.symm right
  have hm' : F middle' = middle := F.apply_symm_apply middle
  have hr' : F right' = right := F.apply_symm_apply right
  obtain ⟨hmodel, hreal, hreturn⟩ := strict_gate_frame h₀ hm hr hleft hreunion
  have hm're : middle'.re = 1/2 := by rw [← hFre middle',hm',hmiddle]
  have hr're : right'.re = 1/2 := by rw [← hFre right',hr',hright]
  have hm'norm : Quaternion.normSq middle' = 1 := by rw [← hFnorm middle',hm',hm]
  have hre' : (axisI * middle').re = 1/2 := by
    rw [← hFre (axisI * middle'),map_mul,haxes.1,hm']
    exact hreal
  have hmodel' : axisI * middle' = axisJ * right' := F.injective (by
    rw [map_mul,map_mul,haxes.1,haxes.2,hm',hr']
    exact hmodel)
  obtain ⟨s, hs, hmiddleBody⟩ := adapted_middle_rotor hm're hr're hm'norm hre' hmodel'
  obtain ⟨_, hh0, hh1, hh2⟩ := strict_frame_third_axis h₀ h₁ h₂ h01 h02 h12
  refine ⟨s,F,hs,hFnorm,hFre,hFstar,haxes.1,haxes.2,?_,loop_transport_actions h₀ h₁ h₂ h01 h02 h12 hh0 hh1 hh2⟩
  intro x y z
  rw [hreturn _ hl]
  congr 1
  rw [← hm',← hFstar,← map_mul,← map_mul]
  congr 1
  rw [hmiddleBody]
  exact adapted_gate_action hs x y z

private theorem sign_cases {s : ℝ} (hs : s^2 = 1) : s = 1 ∨ s = -1 := by
  have hz : (s - 1)*(s + 1) = 0 := by nlinarith only [hs]
  exact (mul_eq_zero.mp hz).imp sub_eq_zero.mp (fun h => by linarith only [h])

def readQuarter (x y z : ℝ) : Q := imaginary (-y) x z

def readCycle (s x y z : ℝ) : Q :=
  if s = 1 then imaginary z (-x) (-y) else imaginary y z x

private theorem coordinate_chord_formula {s : ℝ} (hs : s^2 = 1) (x y z : ℝ) :
    Quaternion.normSq (readQuarter x y z - imaginary x y z) +
      Quaternion.normSq (readCycle s x y z - imaginary x y z) =
      Chord.sumChord s x y z := by
  have h := sign_cases hs
  rcases h with rfl | rfl <;>
    simp only [readQuarter,readCycle,imaginary,Quaternion.normSq_def',Quaternion.re_sub,
      Quaternion.imI_sub,Quaternion.imJ_sub,Quaternion.imK_sub,
      Chord.sumChord] <;>
    norm_num <;> ring

private theorem coordinate_unit_axis_overlap {s : ℝ} (hs : s^2 = 1) :
    let h := imaginary 0 0 1
    let g := imaginary (-1 / Real.sqrt 3) (s / Real.sqrt 3) (-1 / Real.sqrt 3)
    Quaternion.normSq h = 1 ∧ Quaternion.normSq g = 1 ∧ (pairing h g)^2 = 1/3 ∧
      readQuarter 0 0 1 = h ∧
      readCycle s (-1 / Real.sqrt 3) (s / Real.sqrt 3) (-1 / Real.sqrt 3) = g := by
  dsimp only
  have hx : (Real.sqrt (3 : ℝ))^2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨by norm_num [imaginary,Quaternion.normSq_def'], ?_, ?_, by simp [readQuarter], ?_⟩
  · simp only [imaginary,Quaternion.normSq_def',zero_pow (by decide : (2 : ℕ) ≠ 0),
      zero_add,div_pow,hx,hs]
    norm_num
  · simp only [pairing_coordinates,imaginary,zero_mul,zero_add,one_mul,div_pow,hx]
    norm_num
  · rcases sign_cases hs with rfl | rfl <;> norm_num [readCycle,imaginary]
    constructor <;> ring


private theorem quarter_trace : quarter.trace = 1 := by decide +kernel

private theorem cycle_trace (positive : Bool) : (cycle positive).trace = 0 := by
  cases positive <;> decide +kernel

private theorem cube_trace_cosines (positive : Bool) :
    (((quarter.trace : ℤ) : ℝ)-1)/2 = Real.cos (Real.pi/2) ∧
    ((((cycle positive).trace : ℤ) : ℝ)-1)/2 = Real.cos (2*Real.pi/3) ∧
    ((((quarterᵀ * cycle positive).trace : ℤ) : ℝ)-1)/2 = Real.cos Real.pi := by
  have hπ : 2*Real.pi/3 = Real.pi - Real.pi/3 := by ring
  rw [quarter_trace,cycle_trace, (relative_half_turn positive).2]
  norm_num [hπ, Real.cos_sub, Real.cos_pi_div_three]

private theorem imaginary_decomposed (x y z : ℝ) :
    imaginary x y z = x • axisI + y • axisJ + z • (axisI*axisJ) := by
  apply Quaternion.ext <;> simp [imaginary,axisI,axisJ]

private theorem adapted_tangent_coordinates {p q r : Q} (hp : Quaternion.normSq p = 1)
    (F : Q ≃ₐ[ℝ] Q) (hI : F axisI = star p*q) (hJ : F axisJ = star p*r) (x y z : ℝ) :
    p * F (imaginary x y z) = x • q + y • r + z • (p*((star p*q)*(star p*r))) := by
  have hp' : p*star p = 1 := by simpa only [hp,Quaternion.coe_one] using p.self_mul_star
  rw [imaginary_decomposed, map_add,map_add, map_smul,map_smul,map_smul,map_mul,hI,hJ]
  simp only [mul_add,mul_smul_comm,← mul_assoc p (star p),hp',one_mul]

private theorem loop_transport_is_quarter {p q r : Q} (hp : Quaternion.normSq p = 1)
    (F : Q ≃ₐ[ℝ] Q) (hI : F axisI = star p*q) (hJ : F axisJ = star p*r)
    (hq : loopTransport p q r q = r) (hr : loopTransport p q r r = -q)
    (hh : loopTransport p q r (p*((star p*q)*(star p*r))) = p*((star p*q)*(star p*r)))
    (x y z : ℝ) :
    loopTransport p q r (p * F (imaginary x y z)) = p * F (readQuarter x y z) := by
  rw [adapted_tangent_coordinates hp F hI hJ]
  change (loopTransportLinear p q r) _ = p * F (imaginary (-y) x z)
  rw [adapted_tangent_coordinates hp F hI hJ]
  simp only [map_add,map_smul]
  change x • loopTransport p q r q + y • loopTransport p q r r +
    z • loopTransport p q r (p*((star p*q)*(star p*r))) =
    (-y) • q + x • r + z • (p*((star p*q)*(star p*r)))
  rw [hq,hr,hh,smul_neg,neg_smul,add_comm (x • r)]

private theorem pure_coordinates {p : Q} (hp : Quaternion.normSq p = 1)
    (F : Q ≃ₐ[ℝ] Q) (hFre : ∀ x, (F x).re = x.re) {v : Q} (hv : pairing p v = 0) :
    ∃ x y z : ℝ, v = p * F (imaginary x y z) := by
  let a := F.symm (star p*v)
  have hFa : F a = star p*v := F.apply_symm_apply _
  have ha : a.re = 0 := by rw [← hFre a,hFa]; exact hv
  have he : imaginary a.imI a.imJ a.imK = a := by
    apply Quaternion.ext <;> simp [imaginary,ha]
  have hp' : p*star p = 1 := by simpa only [hp,Quaternion.coe_one] using p.self_mul_star
  refine ⟨a.imI,a.imJ,a.imK,?_⟩
  rw [he,hFa,← mul_assoc,hp',one_mul]

private theorem translated_pairing {p : Q} (hp : Quaternion.normSq p = 1) (F : Q ≃ₐ[ℝ] Q)
    (hFre : ∀ x, (F x).re = x.re) (hFstar : ∀ x, F (star x) = star (F x)) (x y : Q) :
    pairing (p*F x) (p*F y) = pairing x y := by
  have h : star p*p = 1 := by simpa only [hp,Quaternion.coe_one] using p.star_mul_self
  unfold pairing
  rw [star_mul,mul_assoc,← mul_assoc (star p),h,one_mul,← hFstar,← map_mul,hFre]

private theorem translated_chord {p : Q} (hp : Quaternion.normSq p = 1) (F : Q ≃ₐ[ℝ] Q)
    (hFnorm : ∀ x, Quaternion.normSq (F x) = Quaternion.normSq x) (x y : Q) :
    Quaternion.normSq (p*F x - p*F y) = Quaternion.normSq (x-y) := by
  rw [← mul_sub,← map_sub,map_mul,hp,one_mul,hFnorm]

private theorem strict_reunion_sharp_chord {left middle right q₀ : Q}
    (hl : Quaternion.normSq left = 1) (hm : Quaternion.normSq middle = 1)
    (hr : Quaternion.normSq right = 1) (h₀ : Quaternion.normSq q₀ = 1)
    (hleft : left.re = 1/2) (hmiddle : middle.re = 1/2) (hright : right.re = 1/2)
    (hreunion : gate middle right (gate left middle q₀) = gate left right q₀)
    (h01 : pairing q₀ (gate left middle q₀) = 0)
    (h02 : pairing q₀ (gate left right q₀) = 0)
    (h12 : pairing (gate left middle q₀) (gate left right q₀) = 0) :
    let q₁ := gate left middle q₀
    let q₂ := gate left right q₀
    let L := loopTransport q₀ q₁ q₂
    let G := gateReturn left middle
    let loss := fun v => Quaternion.normSq (L v-v) + Quaternion.normSq (G v-v)
    (∀ v, pairing q₀ v = 0 → Quaternion.normSq v = 1 → 1 ≤ loss v) ∧
    (∃ v, pairing q₀ v = 0 ∧ Quaternion.normSq v = 1 ∧ loss v = 1) := by
  dsimp only
  let q₁ := gate left middle q₀
  let q₂ := gate left right q₀
  let L := loopTransport q₀ q₁ q₂
  let G := gateReturn left middle
  let loss := fun v => Quaternion.normSq (L v-v) + Quaternion.normSq (G v-v)
  obtain ⟨s,F,hs,hFnorm,hFre,hFstar,hI,hJ,hG,hL₁,hL₂,hL₃⟩ :=
    strict_frame_rotors hl hm hr h₀ hleft hmiddle hright hreunion h01 h02 h12
  have hread (x y z : ℝ) : loss (q₀*F (imaginary x y z)) = sumChord s x y z := by
    unfold loss L G
    rw [loop_transport_is_quarter h₀ F hI hJ hL₁ hL₂ hL₃ x y z,hG]
    rw [translated_chord h₀ F hFnorm,translated_chord h₀ F hFnorm]
    exact coordinate_chord_formula hs x y z
  have hnorm (x y z : ℝ) : Quaternion.normSq (q₀*F (imaginary x y z)) = x^2+y^2+z^2 := by
    rw [map_mul,h₀,one_mul,hFnorm]
    simp [imaginary,Quaternion.normSq_def']
  refine ⟨?_,?_⟩
  · intro v hv hvn
    obtain ⟨x,y,z,rfl⟩ := pure_coordinates h₀ F hFre hv
    rw [hnorm] at hvn
    change 1 ≤ loss _
    rw [hread]
    exact (sharp_unit_chord hs hvn).1
  · obtain ⟨x,y,z,hn,he⟩ := unit_chord_equality_exists hs
    refine ⟨q₀*F (imaginary x y z),?_,(hnorm x y z).trans hn,?_⟩
    · calc
        pairing q₀ (q₀*F (imaginary x y z)) =
            pairing (q₀*F 1) (q₀*F (imaginary x y z)) := by rw [map_one,mul_one]
        _ = pairing 1 (imaginary x y z) := translated_pairing h₀ F hFre hFstar _ _
        _ = 0 := by simp [pairing,imaginary]
    · exact (hread x y z).trans he

def matrixAction (A : M) (v : Axis → ℝ) : Axis → ℝ :=
  (A.map (Int.castRingHom ℝ)).mulVec v

def tangentVector (p : Q) (F : Q ≃ₐ[ℝ] Q) (v : Axis → ℝ) : Q :=
  p*F (imaginary (v 0) (v 1) (v 2))

private theorem quarter_coordinates (v : Axis → ℝ) :
    matrixAction quarter v = ![-v 1, v 0, v 2] := by
  ext j
  fin_cases j <;> norm_num [matrixAction,quarter,Matrix.mulVec,dotProduct,Fin.sum_univ_three]

private theorem cycle_coordinates (positive : Bool) (v : Axis → ℝ) :
    matrixAction (cycle positive) v =
    if positive then ![v 2,-v 0,-v 1] else ![v 1,v 2,v 0] := by
  cases positive <;> ext j <;> fin_cases j <;>
    norm_num [matrixAction,cycle,Matrix.mulVec,dotProduct,Fin.sum_univ_three]

private theorem strict_reunion_rotation_matrices {left middle right q₀ : Q}
    (hl : Quaternion.normSq left = 1) (hm : Quaternion.normSq middle = 1)
    (hr : Quaternion.normSq right = 1) (h₀ : Quaternion.normSq q₀ = 1)
    (hleft : left.re = 1/2) (hmiddle : middle.re = 1/2) (hright : right.re = 1/2)
    (hreunion : gate middle right (gate left middle q₀) = gate left right q₀)
    (h01 : pairing q₀ (gate left middle q₀) = 0)
    (h02 : pairing q₀ (gate left right q₀) = 0)
    (h12 : pairing (gate left middle q₀) (gate left right q₀) = 0) :
    let L := loopTransport q₀ (gate left middle q₀) (gate left right q₀)
    let G := gateReturn left middle
    let loss := fun v => Quaternion.normSq (L v-v) + Quaternion.normSq (G v-v)
    ∃ (F : Q ≃ₐ[ℝ] Q) (positive : Bool),
      (∀ v, Quaternion.normSq (F v) = Quaternion.normSq v) ∧
      (∀ v, (F v).re = v.re) ∧ (∀ v, F (star v) = star (F v)) ∧
      (∀ v, L (tangentVector q₀ F v) = tangentVector q₀ F (matrixAction quarter v)) ∧
      (∀ v, G (tangentVector q₀ F v) = tangentVector q₀ F (matrixAction (cycle positive) v)) ∧
      (Submonoid.closure ({quarter, cycle positive} : Set M) : Set M) = Set.range rotation ∧
      Function.Injective rotation ∧ Fintype.card Reference = 24 ∧
      (((quarter.trace : ℤ) : ℝ)-1)/2 = Real.cos (Real.pi/2) ∧
      ((((cycle positive).trace : ℤ) : ℝ)-1)/2 = Real.cos (2*Real.pi/3) ∧
      ((((quarterᵀ * cycle positive).trace : ℤ) : ℝ)-1)/2 = Real.cos Real.pi ∧
      (∀ x y z : ℝ, x^2+y^2+z^2 = 1 →
        (loss (q₀ * F (imaginary x y z)) = 1 ↔
          -x = (if positive then 1 else -1) * y ∧ z = 2*x)) := by
  dsimp only
  obtain ⟨s,F,hs,hFnorm,hFre,hFstar,hI,hJ,hG,hL₁,hL₂,hL₃⟩ :=
    strict_frame_rotors hl hm hr h₀ hleft hmiddle hright hreunion h01 h02 h12
  let b := decide (s=1)
  have hcos := cube_trace_cosines b
  refine ⟨F,b,hFnorm,hFre,hFstar,?_,?_,?_,cube_labels_unique.1,cube_labels_unique.2,
    hcos.1,hcos.2.1,hcos.2.2,?_⟩
  · intro v
    rw [quarter_coordinates]
    exact loop_transport_is_quarter h₀ F hI hJ hL₁ hL₂ hL₃ (v 0) (v 1) (v 2)
  · intro v
    rw [cycle_coordinates]
    by_cases h : s=1
    · simpa [tangentVector,b,h] using hG (v 0) (v 1) (v 2)
    · simpa [tangentVector,b,h] using hG (v 0) (v 1) (v 2)
  · rw [quarter_cycle_generate_cube b]
    rfl
  · intro x y z hunit
    have hsign : (if b then (1 : ℝ) else -1) = s := by
      have factor : (s - 1) * (s + 1) = 0 := by nlinarith only [hs]
      rcases mul_eq_zero.mp factor with h | h
      · have he : s = 1 := by linarith only [h]
        simp [b,he]
      · have he : s = -1 := by linarith only [h]
        norm_num [b,he]
    rw [hsign,loop_transport_is_quarter h₀ F hI hJ hL₁ hL₂ hL₃ x y z,hG]
    rw [translated_chord h₀ F hFnorm,translated_chord h₀ F hFnorm]
    change (Quaternion.normSq (readQuarter x y z - imaginary x y z) +
      Quaternion.normSq (readCycle s x y z - imaginary x y z) = 1 ↔
      -x = s * y ∧ z = 2 * x)
    rw [coordinate_chord_formula hs]
    exact (sharp_unit_chord hs hunit).2

private theorem strict_reunion_unit_axes {left middle right q₀ : Q}
    (hl : Quaternion.normSq left = 1) (hm : Quaternion.normSq middle = 1)
    (hr : Quaternion.normSq right = 1) (h₀ : Quaternion.normSq q₀ = 1)
    (hleft : left.re = 1/2) (hmiddle : middle.re = 1/2) (hright : right.re = 1/2)
    (hreunion : gate middle right (gate left middle q₀) = gate left right q₀)
    (h01 : pairing q₀ (gate left middle q₀) = 0)
    (h02 : pairing q₀ (gate left right q₀) = 0)
    (h12 : pairing (gate left middle q₀) (gate left right q₀) = 0) :
    let L := loopTransport q₀ (gate left middle q₀) (gate left right q₀)
    let G := gateReturn left middle
    ∃ h g : Q, pairing q₀ h = 0 ∧ pairing q₀ g = 0 ∧
      Quaternion.normSq h = 1 ∧ Quaternion.normSq g = 1 ∧
      L h = h ∧ G g = g ∧ (pairing h g)^2 = 1/3 := by
  dsimp only
  obtain ⟨s,F,hs,hFnorm,hFre,hFstar,hI,hJ,hG,hL₁,hL₂,hL₃⟩ :=
    strict_frame_rotors hl hm hr h₀ hleft hmiddle hright hreunion h01 h02 h12
  let h := imaginary 0 0 1
  let g := imaginary (-1 / Real.sqrt 3) (s / Real.sqrt 3) (-1 / Real.sqrt 3)
  obtain ⟨hh,hg,hov,hfix,gfix⟩ := coordinate_unit_axis_overlap hs
  have htangent (w : Q) (hw : w.re = 0) : pairing q₀ (q₀*F w) = 0 := by
    calc
      pairing q₀ (q₀*F w) = pairing (q₀*F 1) (q₀*F w) := by rw [map_one,mul_one]
      _ = pairing 1 w := translated_pairing h₀ F hFre hFstar 1 w
      _ = 0 := by simpa only [pairing,star_one,one_mul] using hw
  refine ⟨q₀*F h,q₀*F g,htangent h rfl,htangent g rfl,?_,?_,?_,?_,?_⟩
  · rw [map_mul,h₀,one_mul,hFnorm]
    exact hh
  · rw [map_mul,h₀,one_mul,hFnorm]
    exact hg
  · rw [show h = imaginary 0 0 1 from rfl,loop_transport_is_quarter h₀ F hI hJ hL₁ hL₂ hL₃]
    rw [hfix]
  · rw [show g = imaginary (-1 / Real.sqrt 3) (s / Real.sqrt 3) (-1 / Real.sqrt 3) from rfl,hG]
    change q₀ * F (readCycle s (-1 / Real.sqrt 3) (s / Real.sqrt 3) (-1 / Real.sqrt 3)) = _
    rw [gfix]
  · rw [translated_pairing h₀ F hFre hFstar]
    exact hov

theorem strict_reunion_frames {left middle right q₀ : Q}
    (hleft : Quaternion.normSq left = 1 ∧ left.re = 1/2)
    (hmiddle : Quaternion.normSq middle = 1 ∧ middle.re = 1/2)
    (hright : Quaternion.normSq right = 1 ∧ right.re = 1/2)
    (h₀ : Quaternion.normSq q₀ = 1)
    (hreunion : gate middle right (gate left middle q₀) = gate left right q₀)
    (h01 : pairing q₀ (gate left middle q₀) = 0)
    (h02 : pairing q₀ (gate left right q₀) = 0)
    (h12 : pairing (gate left middle q₀) (gate left right q₀) = 0) :
    let q₁ := gate left middle q₀
    let q₂ := gate left right q₀
    let L := loopTransport q₀ q₁ q₂
    let G := gateReturn left middle
    let loss := fun v => Quaternion.normSq (L v-v) + Quaternion.normSq (G v-v)
    (∃ (F : Q ≃ₐ[ℝ] Q) (positive : Bool),
      (∀ v, Quaternion.normSq (F v) = Quaternion.normSq v) ∧
      (∀ v, (F v).re = v.re) ∧
      (∀ v, L (tangentVector q₀ F v) = tangentVector q₀ F (matrixAction quarter v)) ∧
      (∀ v, G (tangentVector q₀ F v) = tangentVector q₀ F (matrixAction (cycle positive) v)) ∧
      (Submonoid.closure ({quarter, cycle positive} : Set M) : Set M) = Set.range rotation ∧
      Function.Injective rotation ∧ Fintype.card Reference = 24 ∧
      (((quarter.trace : ℤ) : ℝ)-1)/2 = Real.cos (Real.pi/2) ∧
      ((((cycle positive).trace : ℤ) : ℝ)-1)/2 = Real.cos (2*Real.pi/3) ∧
      ((((quarterᵀ * cycle positive).trace : ℤ) : ℝ)-1)/2 = Real.cos Real.pi ∧
      (∀ x y z : ℝ, x^2+y^2+z^2 = 1 →
        (loss (q₀ * F (imaginary x y z)) = 1 ↔
          -x = (if positive then 1 else -1) * y ∧ z = 2*x))) ∧
    (∃ h g, pairing q₀ h = 0 ∧ pairing q₀ g = 0 ∧
      Quaternion.normSq h = 1 ∧ Quaternion.normSq g = 1 ∧
      L h = h ∧ G g = g ∧ (pairing h g)^2 = 1/3) ∧
    (∀ v, pairing q₀ v = 0 → Quaternion.normSq v = 1 → 1 ≤ loss v) ∧
    (∃ v, pairing q₀ v = 0 ∧ Quaternion.normSq v = 1 ∧ loss v = 1) := by
  dsimp only
  obtain ⟨F,b,hFnorm,hFre,_,hL,hG,hcube,hinj,hcard,hθ⟩ :=
    strict_reunion_rotation_matrices hleft.1 hmiddle.1 hright.1 h₀
      hleft.2 hmiddle.2 hright.2 hreunion h01 h02 h12
  refine ⟨⟨F,b,hFnorm,hFre,hL,hG,hcube,hinj,hcard,hθ⟩,?_,?_⟩
  · exact strict_reunion_unit_axes hleft.1 hmiddle.1 hright.1 h₀
      hleft.2 hmiddle.2 hright.2 hreunion h01 h02 h12
  · exact strict_reunion_sharp_chord hleft.1 hmiddle.1 hright.1 h₀
      hleft.2 hmiddle.2 hright.2 hreunion h01 h02 h12

end

end D5.S3.Geometry.UnitQuaternions.Holonomy.StrictReunion
