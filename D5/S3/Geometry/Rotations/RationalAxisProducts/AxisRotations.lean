/- GID: D5/S3/Geometry/Rotations/RationalAxisProducts/AxisRotations
   generality: G
   mirror-B: D5/B/S3/Geometry/Rotations/RationalAxisProducts/AxisRotations
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Rational rotations that are products of rational rotations about the coordinate axes. -/

/-
admission_basis: escape-witness
axisRot: definition.  Consumers: SinglePrimeWords, MissedRotations.
mem_closure_axisRot_iff: content.  escape_witness: the prime factors of the least common
  denominator of `R_q` are the odd prime factors of the norm of a primitive `q`, and the primes
  `3` modulo `4` are the only obstruction.
closure_axisRot_bounded: content.  escape_witness: the factor that moves the kernel modulo `p` can
  be chosen with a norm all of whose prime factors are smaller than `p`, and quarter turns, which
  have denominator one, move every axis into every other.
Direct frozen dependencies: none.
-/

import D5.S3.Geometry.Rotations.RationalAxisProducts.SmallGaussianIntegers
import D5.S3.Geometry.Rotations.RationalAxisProducts.ProjectiveQuaternions
import D5.S3.Geometry.Rotations.RationalAxisProducts.AxisSubgroup
import D5.S3.Geometry.Rotations.RationalAxisProducts.AxisGeneration
import D5.S3.Geometry.Rotations.RationalAxisProducts.RotationIsomorphism
import D5.S3.Geometry.Rotations.RationalAxisProducts.Denominators
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic

/-!
# Products of rational rotations about the coordinate axes

A rational rotation is a product of rational rotations about the coordinate axes exactly when every
prime factor of the common denominator of its matrix is congruent to `1` modulo `4`.  Two axes are
enough, and the factors can be chosen with no denominator prime larger than those allowed.
-/

set_option autoImplicit false

namespace D5.S3.Geometry.Rotations.RationalAxisProducts.AxisRotations

open Quaternion Matrix
open ProjectiveQuaternions RotationIsomorphism Denominators
open private admissible from
  D5.S3.Geometry.Rotations.RationalAxisProducts.SmallGaussianIntegers
open private clsQ_surjective mem_torus_iff toQ_axisZ normSq_axisZ supportedOn
   cls_mem_supportedOn from
  D5.S3.Geometry.Rotations.RationalAxisProducts.ProjectiveQuaternions
open private onePlus axisGroup_eq_sup_of_two mem_closure_two_axes from
  D5.S3.Geometry.Rotations.RationalAxisProducts.AxisSubgroup
open private prime_dvd_two two_mem_admissible closure_axisGen_eq
   axisGroup_eq_supportedOn from
  D5.S3.Geometry.Rotations.RationalAxisProducts.AxisGeneration
open private rotPoly rotPoly00 rotPoly11 rotPoly22 rotMat rotOf_eq rot_clsQ rot_injective
   rot_surjective from
  D5.S3.Geometry.Rotations.RationalAxisProducts.RotationIsomorphism
open private mem_supportedOn_iff_lcd prime_dvd_lcd_odd from
  D5.S3.Geometry.Rotations.RationalAxisProducts.Denominators

/-! ### Rotations about the coordinate axes -/

/-- The rational rotations about the coordinate axis `e_b`: those fixing the basis vector `e_b`. -/
def axisRot (b : Fin 3) : Set SO3 :=
  {R | (R : Matrix (Fin 3) (Fin 3) ℚ) *ᵥ Pi.single b 1 = Pi.single b 1}

private lemma rotOf_axis_fix (b : Fin 3) (a c : ℚ) (hq : (a : ℍ[ℚ]) + c • axis b ≠ 0) :
    rotOf ((a : ℍ[ℚ]) + c • axis b) *ᵥ Pi.single b 1 = Pi.single b 1 := by
  have hN : a ^ 2 + c ^ 2 ≠ 0 := by
    have := normSq_ne_zero.mpr hq
    fin_cases b <;> simpa [normSq_def', axis] using this
  rw [Matrix.mulVec_single_one, rotOf_eq]
  ext i
  fin_cases b <;> fin_cases i <;>
    simp [Matrix.col_apply, rotMat, rotPoly, axis, normSq_def', hN]

private lemma rotMat_diag {q : ℍ[ℚ]} (hq : q ≠ 0) {b : Fin 3}
    (h : rotOf q *ᵥ Pi.single b 1 = Pi.single b 1) : rotMat q b b = normSq q := by
  have hN : normSq q ≠ 0 := normSq_ne_zero.mpr hq
  have h1 := congrFun h b
  rw [Matrix.mulVec_single_one, rotOf_eq] at h1
  simp only [Matrix.col_apply, Matrix.smul_apply, smul_eq_mul, Pi.single_eq_same] at h1
  calc rotMat q b b = normSq q * ((normSq q)⁻¹ * rotMat q b b) := by
        rw [← mul_assoc, mul_inv_cancel₀ hN, one_mul]
    _ = normSq q := by rw [h1, mul_one]

/-- The rotations about the axis `e_b` are exactly the images of `torus b`. -/
private theorem image_torus_eq_axisRot (b : Fin 3) : rot '' (torus b : Set ProjQuat) = axisRot b :=
    by
  ext R
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨a, c, hne, rfl⟩ := (mem_torus_iff b x).mp hx
    change ((rot (clsQ _) : SO3) : Matrix (Fin 3) (Fin 3) ℚ) *ᵥ Pi.single b 1 = Pi.single b 1
    rw [rot_clsQ hne]
    exact rotOf_axis_fix b a c hne
  · intro hR
    obtain ⟨x, rfl⟩ := rot_surjective R
    obtain ⟨q, hq, rfl⟩ := clsQ_surjective x
    have h : rotOf q *ᵥ Pi.single b 1 = Pi.single b 1 := by
      rw [← rot_clsQ hq]; exact hR
    have hd := rotMat_diag hq h
    refine ⟨clsQ q, (mem_torus_iff b _).mpr ?_, rfl⟩
    rcases (show b = 0 ∨ b = 1 ∨ b = 2 by fin_cases b <;> decide) with rfl | rfl | rfl
    · rw [rotMat, rotPoly00, normSq_def'] at hd
      have hJ : q.imJ = 0 := pow_eq_zero_iff two_ne_zero |>.mp
        (by nlinarith [sq_nonneg q.imJ, sq_nonneg q.imK])
      have hK : q.imK = 0 := pow_eq_zero_iff two_ne_zero |>.mp
        (by nlinarith [sq_nonneg q.imJ, sq_nonneg q.imK])
      have hqe : (q.re : ℍ[ℚ]) + q.imI • axis 0 = q := by ext <;> simp [axis, hJ, hK]
      exact ⟨q.re, q.imI, by rw [hqe]; exact hq, by rw [hqe]⟩
    · rw [rotMat, rotPoly11, normSq_def'] at hd
      have hI : q.imI = 0 := pow_eq_zero_iff two_ne_zero |>.mp
        (by nlinarith [sq_nonneg q.imI, sq_nonneg q.imK])
      have hK : q.imK = 0 := pow_eq_zero_iff two_ne_zero |>.mp
        (by nlinarith [sq_nonneg q.imI, sq_nonneg q.imK])
      have hqe : (q.re : ℍ[ℚ]) + q.imJ • axis 1 = q := by ext <;> simp [axis, hI, hK]
      exact ⟨q.re, q.imJ, by rw [hqe]; exact hq, by rw [hqe]⟩
    · rw [rotMat, rotPoly22, normSq_def'] at hd
      have hI : q.imI = 0 := pow_eq_zero_iff two_ne_zero |>.mp
        (by nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ])
      have hJ : q.imJ = 0 := pow_eq_zero_iff two_ne_zero |>.mp
        (by nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ])
      have hqe : (q.re : ℍ[ℚ]) + q.imK • axis 2 = q := by ext <;> simp [axis, hI, hJ]
      exact ⟨q.re, q.imK, by rw [hqe]; exact hq, by rw [hqe]⟩

private lemma rot_mem_axisRot_iff (x : ProjQuat) (b : Fin 3) : rot x ∈ axisRot b ↔ x ∈ torus b := by
  rw [← image_torus_eq_axisRot, rot_injective.mem_set_image, SetLike.mem_coe]

private lemma closure_iUnion_torus : Subgroup.closure (⋃ b,
    (torus b : Set ProjQuat)) = axisGroup := by
  apply le_antisymm
  · rw [Subgroup.closure_le]
    refine Set.iUnion_subset fun b => ?_
    fin_cases b
    · exact (le_sup_left.trans le_sup_left : torus 0 ≤ axisGroup)
    · exact (le_sup_right.trans le_sup_left : torus 1 ≤ axisGroup)
    · exact (le_sup_right : torus 2 ≤ axisGroup)
  · have h : ∀ b, torus b ≤ Subgroup.closure (⋃ b, (torus b : Set ProjQuat)) := fun b =>
      (Set.subset_iUnion (fun b => (torus b : Set ProjQuat)) b).trans Subgroup.subset_closure
    exact sup_le (sup_le (h 0) (h 1)) (h 2)

private lemma closure_axisRot_eq : Subgroup.closure (⋃ b, axisRot b) = axisGroup.map rot := by
  rw [← closure_iUnion_torus, MonoidHom.map_closure, Set.image_iUnion]
  simp_rw [image_torus_eq_axisRot]

/-- A rational rotation is a finite product of rational rotations about the coordinate axes iff
every prime factor of the least common denominator of its entries is `≡ 1 (mod 4)`. -/
private theorem mem_closure_iUnion_axisRot (R : SO3) :
    R ∈ Subgroup.closure (⋃ b, axisRot b) ↔ ∀ p : ℕ, p.Prime → p ∣ lcd R → p % 4 = 1 := by
  obtain ⟨x, rfl⟩ := rot_surjective R
  rw [closure_axisRot_eq, Subgroup.mem_map_iff_mem rot_injective, axisGroup_eq_supportedOn,
    mem_supportedOn_iff_lcd (show 2 % 4 ≠ 3 by decide)]
  constructor
  · intro h p hp hd
    have h1 : p % 4 ≠ 3 := h p hp hd
    have h2 := prime_dvd_lcd_odd hp hd
    omega
  · intro h p hp hd
    change p % 4 ≠ 3
    have := h p hp hd
    omega

/-- Rotations about any two of the coordinate axes generate the same group as rotations about all
three. -/
private theorem closure_axisRot_pair {b b' : Fin 3} (h : b ≠ b') :
    Subgroup.closure (axisRot b ∪ axisRot b') = Subgroup.closure (⋃ b, axisRot b) := by
  rw [closure_axisRot_eq, ← image_torus_eq_axisRot, ← image_torus_eq_axisRot, ← Set.image_union,
    ← MonoidHom.map_closure, Subgroup.closure_union, Subgroup.closure_eq, Subgroup.closure_eq]
  obtain ⟨h01, h12, h02⟩ := axisGroup_eq_sup_of_two
  congr 1
  fin_cases b <;> fin_cases b'
  all_goals first
    | exact absurd rfl h
    | exact h01.symm | exact h12.symm | exact h02.symm
    | exact (sup_comm _ _).trans h01.symm | exact (sup_comm _ _).trans h12.symm
    | exact (sup_comm _ _).trans h02.symm

/-- **Products of rational rotations about the coordinate axes.**  A rational rotation `R` is a
finite product of rational rotations about the three coordinate axes if and only if every prime
factor of the least common denominator of its entries is congruent to `1` modulo `4`.  The same
condition decides whether `R` is a product of rotations about any two of the axes. -/
theorem mem_closure_axisRot_iff (R : SO3) :
    (R ∈ Subgroup.closure (⋃ b, axisRot b) ↔ ∀ p : ℕ, p.Prime → p ∣ lcd R → p % 4 = 1) ∧
      ∀ a b : Fin 3, a ≠ b → (R ∈ Subgroup.closure (axisRot a ∪ axisRot b) ↔
        ∀ p : ℕ, p.Prime → p ∣ lcd R → p % 4 = 1) :=
  ⟨mem_closure_iUnion_axisRot R, fun a b hab => by
    rw [closure_axisRot_pair hab, mem_closure_iUnion_axisRot]⟩

/-- `[1 + e]` has norm `2`. -/
private lemma onePlus_mem_supportedOn (X : ℕ) (e : Fin 3) :
    clsQ (onePlus e) ∈ supportedOn (admissible X) := by
  have h : cls (axisZ e 1 1) = clsQ (onePlus e) := by
    rw [cls, toQ_axisZ, onePlus, Int.cast_one]
  have h0 : axisZ e 1 1 ≠ 0 := normSq_ne_zero.mp (by rw [normSq_axisZ]; norm_num)
  rw [← h]
  refine cls_mem_supportedOn h0 fun l hl hd => ?_
  rw [normSq_axisZ] at hd
  rw [prime_dvd_two hl (by simpa using hd)]
  exact two_mem_admissible X

/-- The rotations about two given axes with norm supported on `{2} ∪ S` generate all classes with
norm supported on `{2} ∪ S`. -/
private theorem closure_two_axes_eq (X : ℕ) {a b : Fin 3} (hab : a ≠ b) :
    Subgroup.closure {x : ProjQuat | (x ∈ torus a ∨ x ∈ torus b) ∧ x ∈ supportedOn (admissible X)} =
      supportedOn (admissible X) := by
  refine le_antisymm ((Subgroup.closure_le _).mpr fun _ hx => hx.2) ?_
  conv_lhs => rw [← closure_axisGen_eq]
  refine (Subgroup.closure_le _).mpr fun x hx => ?_
  exact hx.1.elim
    (fun h => mem_closure_two_axes (onePlus_mem_supportedOn X) hab 0 h hx.2)
    (fun h => mem_closure_two_axes (onePlus_mem_supportedOn X) hab 1 h hx.2)

/-- **No larger primes are needed.**  Let `S` be the set of primes `≡ 1 (mod 4)` that are at most
`X`, and choose two of the three coordinate axes.  The rational rotations about these two axes whose
denominators have all prime factors in `S` generate exactly the rotations whose least common
denominator has all prime factors in `S`. -/
theorem closure_axisRot_bounded (X : ℕ) {a b : Fin 3} (hab : a ≠ b) :
    (Subgroup.closure {R : SO3 | (R ∈ axisRot a ∨ R ∈ axisRot b) ∧
        ∀ p : ℕ, p.Prime → p ∣ lcd R → p % 4 = 1 ∧ p ≤ X} : Set SO3) =
      {R : SO3 | ∀ p : ℕ, p.Prime → p ∣ lcd R → p % 4 = 1 ∧ p ≤ X} := by
  have hcond : ∀ x : ProjQuat, x ∈ supportedOn (admissible X) ↔
      ∀ p : ℕ, p.Prime → p ∣ lcd (rot x : Matrix (Fin 3) (Fin 3) ℚ) → p % 4 = 1 ∧ p ≤ X := by
    intro x
    rw [mem_supportedOn_iff_lcd (two_mem_admissible X)]
    refine forall_congr' fun p => imp_congr_right fun hp => imp_congr_right fun hd => ?_
    have h2 := prime_dvd_lcd_odd hp hd
    constructor
    · rintro (h | h)
      · omega
      · exact h
    · exact fun h => Or.inr h
  have himage : rot '' {x : ProjQuat | (x ∈ torus a ∨ x ∈ torus b) ∧
      x ∈ supportedOn (admissible X)} = {R : SO3 | (R ∈ axisRot a ∨ R ∈ axisRot b) ∧
      ∀ p : ℕ, p.Prime → p ∣ lcd R → p % 4 = 1 ∧ p ≤ X} := by
    ext R
    obtain ⟨x, rfl⟩ := rot_surjective R
    rw [rot_injective.mem_set_image]
    change ((x ∈ torus a ∨ x ∈ torus b) ∧ x ∈ supportedOn (admissible X)) ↔
      ((rot x ∈ axisRot a ∨ rot x ∈ axisRot b) ∧
        ∀ p : ℕ, p.Prime → p ∣ lcd (rot x : Matrix (Fin 3) (Fin 3) ℚ) → p % 4 = 1 ∧ p ≤ X)
    rw [hcond, rot_mem_axisRot_iff, rot_mem_axisRot_iff]
  rw [← himage, ← MonoidHom.map_closure, closure_two_axes_eq X hab]
  ext R
  obtain ⟨x, rfl⟩ := rot_surjective R
  simp only [SetLike.mem_coe, Subgroup.mem_map_iff_mem rot_injective, hcond, Set.mem_ofPred_eq]

end D5.S3.Geometry.Rotations.RationalAxisProducts.AxisRotations
