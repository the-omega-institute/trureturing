/- GID: D5/S3/Quantum/AURICOmega/Subdivision/FaceResidue
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/Subdivision/FaceResidue
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: When the face multiplier has residue 2 in a commutative ring and the coordinate residues sum to zero, the backward face reading multiplies the residues by 2 or by -2 with a rotation at each step; for odd moduli it never reaches a vertex or the centre. -/

import D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
The backward face reading `faceStep θ` of `MirrorLineAddress` is followed through residues. Let
`A` be a subring of `ℝ` containing `θ` and the coordinates, and let `φ : A →+* k` be a ring
homomorphism into a commutative ring with `φ θ = 2`. If the residues of the coordinates sum to
zero, the corner step multiplies all three residues by `2`, since `x - y - z` has residue `2 x`
when the sum vanishes, and the central step multiplies them by `-2` and rotates them cyclically.
So after `n` steps the residues are the initial ones rotated `j` times and multiplied by
`(-1) ^ j * 2 ^ n`, and their sum stays zero.

When `2` is not a zero divisor in `k`, the factor `(-1) ^ j * 2 ^ n` can be cancelled. A vertex
has two vanishing coordinates, so all three residues vanish there; the centre has three equal
coordinates, so the residues are equal there. Hence a direction whose residues sum to zero and
are not all zero never reaches a vertex, and one whose residues are not all equal never reaches
the centre.

For integer coordinates and a real multiplier `θ`, the residue map is obtained by descending
`g ↦ g(2) mod m` along evaluation at `θ`; this needs that `m` divides `g(2)` for every integer
polynomial `g` vanishing at `θ`, and for odd `m` the number `2` is a unit modulo `m`.
-/

namespace D5.S3.Quantum.AURICOmega.Subdivision.FaceResidue

open D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress Polynomial

section Residue

variable {k : Type*} [CommRing k]

/-- Cyclic rotation of a triple: `(a, b, c) ↦ (c, a, b)`. -/
def rot (r : k × k × k) : k × k × k := (r.2.2, r.1, r.2.1)

variable {A : Subring ℝ}

/-- When the multiplier has residue `2` and the residues of the coordinates sum to zero, after
`n` steps of the face reading the coordinates stay in `A`, their residues still sum to zero, and
the residues are the initial ones rotated `j` times and multiplied by `(-1) ^ j * 2 ^ n`, where
`j` counts the central steps. -/
theorem exists_residue_eq (φ : A →+* k) {θ : A} (hθ : φ θ = 2) {x y z : A}
    (hsum : φ x + φ y + φ z = 0) (n : ℕ) :
    ∃ (x' y' z' : A) (j : ℕ),
      (faceStep θ)^[n] ((x : ℝ), (y : ℝ), (z : ℝ)) = ((x' : ℝ), (y' : ℝ), (z' : ℝ)) ∧
      φ x' + φ y' + φ z' = 0 ∧
      (φ x', φ y', φ z') = ((-1) ^ j * 2 ^ n : k) • rot^[j] (φ x, φ y, φ z) := by
  induction n with
  | zero => exact ⟨x, y, z, 0, rfl, hsum, by simp⟩
  | succ n ih =>
    obtain ⟨a, b, c, j, he, hs, hR⟩ := ih
    rcases hv : rot^[j] (φ x, φ y, φ z) with ⟨v1, v2, v3⟩
    rw [hv] at hR
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at hR
    obtain ⟨ha, hb, hc⟩ := hR
    rw [Function.iterate_succ_apply', he]
    unfold faceStep
    dsimp only
    split_ifs
    · refine ⟨a - b - c, θ * b, θ * c, j, by push_cast; rfl, ?_, ?_⟩
      · simp only [map_sub, map_mul, hθ]; linear_combination hs
      · rw [hv]
        simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq, map_sub, map_mul, hθ]
        refine ⟨?_, ?_, ?_⟩
        · linear_combination (2 : k) * ha - hs
        · linear_combination (2 : k) * hb
        · linear_combination (2 : k) * hc
    · refine ⟨θ * a, b - a - c, θ * c, j, by push_cast; rfl, ?_, ?_⟩
      · simp only [map_sub, map_mul, hθ]; linear_combination hs
      · rw [hv]
        simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq, map_sub, map_mul, hθ]
        refine ⟨?_, ?_, ?_⟩
        · linear_combination (2 : k) * ha
        · linear_combination (2 : k) * hb - hs
        · linear_combination (2 : k) * hc
    · refine ⟨θ * a, θ * b, c - a - b, j, by push_cast; rfl, ?_, ?_⟩
      · simp only [map_sub, map_mul, hθ]; linear_combination hs
      · rw [hv]
        simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq, map_sub, map_mul, hθ]
        refine ⟨?_, ?_, ?_⟩
        · linear_combination (2 : k) * ha
        · linear_combination (2 : k) * hb
        · linear_combination (2 : k) * hc - hs
    · refine ⟨a + b - c, b + c - a, c + a - b, j + 1, by push_cast; rfl, ?_, ?_⟩
      · simp only [map_sub, map_add]; linear_combination hs
      · rw [Function.iterate_succ_apply', hv]
        simp only [rot, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq, map_sub, map_add]
        refine ⟨?_, ?_, ?_⟩
        · linear_combination hs - (2 : k) * hc
        · linear_combination hs - (2 : k) * ha
        · linear_combination hs - (2 : k) * hb

omit [CommRing k] in
/-- A triple whose rotation `rot^[j]` vanishes vanishes. -/
private theorem rot_iterate_eq_zero [Zero k] {r : k × k × k} (j : ℕ) (h : rot^[j] r = 0) :
    r = 0 := by
  induction j generalizing r with
  | zero => exact h
  | succ j ih =>
    have := ih (r := rot r) (by rwa [Function.iterate_succ_apply] at h)
    obtain ⟨r1, r2, r3⟩ := r
    simp only [rot, Prod.mk_eq_zero] at this ⊢
    exact ⟨this.2.1, this.2.2, this.1⟩

omit [CommRing k] in
/-- A triple whose rotation `rot^[j]` has three equal entries has three equal entries. -/
private theorem rot_iterate_all_eq {r : k × k × k} (j : ℕ)
    (h : (rot^[j] r).1 = (rot^[j] r).2.1 ∧ (rot^[j] r).2.1 = (rot^[j] r).2.2) :
    r.1 = r.2.1 ∧ r.2.1 = r.2.2 := by
  induction j generalizing r with
  | zero => exact h
  | succ j ih =>
    have := ih (r := rot r) (by rwa [Function.iterate_succ_apply] at h)
    obtain ⟨r1, r2, r3⟩ := r
    simp only [rot] at this ⊢
    exact ⟨this.2, by rw [← this.2, ← this.1]⟩

/-- When `2` is not a zero divisor, the factor `(-1) ^ j * 2 ^ n` cancels. -/
private theorem unit_mul_eq_zero (h2 : ∀ a : k, 2 * a = 0 → a = 0) (j n : ℕ) {a : k}
    (h : ((-1) ^ j * 2 ^ n : k) * a = 0) : a = 0 := by
  induction n with
  | zero =>
    have : ((-1) ^ j : k) * (((-1) ^ j * 2 ^ 0 : k) * a) = a := by
      rw [pow_zero, mul_one, ← mul_assoc, ← pow_two, ← pow_mul, mul_comm j 2, pow_mul]; simp
    rw [← this, h, mul_zero]
  | succ n ih =>
    apply ih
    apply h2
    rw [← h]; ring

/-- If the multiplier has residue `2`, `2` is not a zero divisor in `k`, and the residues of the
coordinates sum to zero and are not all zero, then the face reading never reaches a vertex. -/
theorem faceStep_not_isVertex_of_residue (φ : A →+* k) (h2 : ∀ a : k, 2 * a = 0 → a = 0)
    {θ : A} (hθ : φ θ = 2) {x y z : A} (hsum : φ x + φ y + φ z = 0)
    (hne : ¬ (φ x = 0 ∧ φ y = 0 ∧ φ z = 0)) (n : ℕ) :
    ¬ IsVertex ((faceStep θ)^[n] ((x : ℝ), (y : ℝ), (z : ℝ))) := by
  obtain ⟨a, b, c, j, he, hs, hR⟩ := exists_residue_eq φ hθ hsum n
  rw [he]
  intro hv
  have e0 : ∀ u : A, (u : ℝ) = 0 → φ u = 0 := fun u hu => by
    have : u = 0 := Subtype.ext hu
    rw [this, map_zero]
  have hall : φ a = 0 ∧ φ b = 0 ∧ φ c = 0 := by
    rcases hv with ⟨h1, h2'⟩ | ⟨h1, h2'⟩ | ⟨h1, h2'⟩
    · have ha := e0 a h1; have hb := e0 b h2'
      exact ⟨ha, hb, by linear_combination hs - ha - hb⟩
    · have ha := e0 a h1; have hc := e0 c h2'
      exact ⟨ha, by linear_combination hs - ha - hc, hc⟩
    · have hb := e0 b h1; have hc := e0 c h2'
      exact ⟨by linear_combination hs - hb - hc, hb, hc⟩
  rcases hv' : rot^[j] (φ x, φ y, φ z) with ⟨v1, v2, v3⟩
  rw [hv', hall.1, hall.2.1, hall.2.2] at hR
  simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at hR
  have h0 : rot^[j] (φ x, φ y, φ z) = 0 := by
    rw [hv']
    simp only [Prod.mk_eq_zero]
    exact ⟨unit_mul_eq_zero h2 j n hR.1.symm, unit_mul_eq_zero h2 j n hR.2.1.symm,
      unit_mul_eq_zero h2 j n hR.2.2.symm⟩
  have := rot_iterate_eq_zero j h0
  simp only [Prod.mk_eq_zero] at this
  exact hne this

/-- If the multiplier has residue `2`, `2` is not a zero divisor in `k`, and the residues of the
coordinates sum to zero and are not all equal, then the face reading never reaches the centre. -/
theorem faceStep_not_isCentre_of_residue (φ : A →+* k) (h2 : ∀ a : k, 2 * a = 0 → a = 0)
    {θ : A} (hθ : φ θ = 2) {x y z : A} (hsum : φ x + φ y + φ z = 0)
    (hne : ¬ (φ x = φ y ∧ φ y = φ z)) (n : ℕ) :
    ¬ IsCentre ((faceStep θ)^[n] ((x : ℝ), (y : ℝ), (z : ℝ))) := by
  obtain ⟨a, b, c, j, he, -, hR⟩ := exists_residue_eq φ hθ hsum n
  rw [he]
  intro hc
  obtain ⟨h1, h2'⟩ := hc
  have hab : a = b := Subtype.ext h1
  have hbc : b = c := Subtype.ext h2'
  rcases hv' : rot^[j] (φ x, φ y, φ z) with ⟨v1, v2, v3⟩
  rw [hv', hab, hbc] at hR
  simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at hR
  obtain ⟨e1, e2, e3⟩ := hR
  have h12 : v1 = v2 :=
    sub_eq_zero.1 (unit_mul_eq_zero h2 j n (by rw [mul_sub, ← e1, ← e2, sub_self]))
  have h23 : v2 = v3 :=
    sub_eq_zero.1 (unit_mul_eq_zero h2 j n (by rw [mul_sub, ← e2, ← e3, sub_self]))
  exact hne (rot_iterate_all_eq j (by rw [hv']; exact ⟨h12, h23⟩))

end Residue

/-- Let `m` be odd and let `θ` be real such that `m` divides `g(2)` for every integer polynomial
`g` with `g(θ) = 0`. An integer direction whose coordinate sum is divisible by `m` and whose
coordinates are not all congruent modulo `m` never reaches a vertex or the centre under the face
reading with multiplier `θ`. -/
theorem faceStep_not_terminal_of_dvd_eval_two {θ : ℝ} {m : ℕ} (hm : Odd m)
    (hθ : ∀ g : ℤ[X], aeval θ g = 0 → (m : ℤ) ∣ g.eval 2)
    {x y z : ℤ} (hsum : (m : ℤ) ∣ x + y + z) (hne : ¬ ((m : ℤ) ∣ x - y ∧ (m : ℤ) ∣ y - z))
    (n : ℕ) :
    ¬ IsVertex ((faceStep θ)^[n] ((x : ℝ), (y : ℝ), (z : ℝ))) ∧
      ¬ IsCentre ((faceStep θ)^[n] ((x : ℝ), (y : ℝ), (z : ℝ))) := by
  let e : ℤ[X] →+* ℝ := (aeval θ : ℤ[X] →ₐ[ℤ] ℝ).toRingHom
  let f : ℤ[X] →+* e.range := e.rangeRestrict
  have hf : Function.Surjective f := e.rangeRestrict_surjective
  let g : ℤ[X] →+* ZMod m := eval₂RingHom (Int.castRingHom (ZMod m)) 2
  have hg : ∀ p : ℤ[X], g p = ((p.eval 2 : ℤ) : ZMod m) := by
    intro p
    simp [g]
  have hker : RingHom.ker f ≤ RingHom.ker g := by
    intro p hp
    rw [RingHom.mem_ker] at hp ⊢
    have h0 : aeval θ p = 0 := congrArg Subtype.val hp
    rw [hg]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (hθ p h0)
  let φ : e.range →+* ZMod m := RingHom.liftOfSurjective f hf ⟨g, hker⟩
  have hφ : ∀ p : ℤ[X], φ (f p) = g p := fun p =>
    RingHom.liftOfSurjective_comp_apply f hf ⟨g, hker⟩ p
  have h2 : ∀ a : ZMod m, 2 * a = 0 → a = 0 := by
    have hu : IsUnit ((2 : ℕ) : ZMod m) :=
      (ZMod.isUnit_iff_coprime 2 m).2 (Nat.coprime_two_left.2 hm)
    intro a ha
    exact (hu.mul_right_eq_zero).1 (by simpa using ha)
  have hval : ∀ c : ℤ, ((f (C c) : e.range) : ℝ) = (c : ℝ) := by
    intro c
    change aeval θ (C c) = (c : ℝ)
    simp
  have hX : ((f X : e.range) : ℝ) = θ := by
    change aeval θ (X : ℤ[X]) = θ
    simp
  have hφC : ∀ c : ℤ, φ (f (C c)) = (c : ZMod m) := by
    intro c; rw [hφ, hg]; simp
  have hφX : φ (f X) = 2 := by rw [hφ, hg]; simp
  have hs : φ (f (C x)) + φ (f (C y)) + φ (f (C z)) = 0 := by
    rw [hφC, hφC, hφC]
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (x + y + z) m).2 hsum
    simpa using this
  have hq : ¬ (φ (f (C x)) = φ (f (C y)) ∧ φ (f (C y)) = φ (f (C z))) := by
    rw [hφC, hφC, hφC]
    rintro ⟨h1, h2'⟩
    exact hne ⟨(ZMod.intCast_eq_intCast_iff_dvd_sub y x m).1 h1.symm,
      (ZMod.intCast_eq_intCast_iff_dvd_sub z y m).1 h2'.symm⟩
  have hz : ¬ (φ (f (C x)) = 0 ∧ φ (f (C y)) = 0 ∧ φ (f (C z)) = 0) := by
    rintro ⟨h1, h2', h3⟩
    exact hq ⟨by rw [h1, h2'], by rw [h2', h3]⟩
  have hv := faceStep_not_isVertex_of_residue φ h2 hφX hs hz n
  have hc := faceStep_not_isCentre_of_residue φ h2 hφX hs hq n
  rw [hval, hval, hval, hX] at hv hc
  exact ⟨hv, hc⟩

end D5.S3.Quantum.AURICOmega.Subdivision.FaceResidue
