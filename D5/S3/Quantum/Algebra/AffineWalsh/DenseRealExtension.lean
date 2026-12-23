/- GID: D5/S3/Quantum/Algebra/AffineWalsh/DenseRealExtension
   generality: I
   mirror-B: D5/B/S3/Quantum/Algebra/AffineWalsh/DenseRealExtension
   mirror-E: none(waiver:exact-coordinate-rotation-generation)
   anchors: []
   utility: none
   digest: Real coordinate-plane rotations from a rational rotation and the affine action. -/

import D5.S3.Quantum.Algebra.AffineWalsh.RationalExtension
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.NumberTheory.Niven
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Group.Subgroup

/-! Coordinate-plane rotations in the forward computational-basis representation. -/

namespace D5.S3.Quantum.Algebra.AffineWalsh

local instance {ι : Type*} [DecidableEq ι] [Fintype ι] :
    IsTopologicalGroup (Matrix.specialOrthogonalGroup ι ℝ) where
  continuous_mul := continuous_subtype_val.fst'.mul continuous_subtype_val.snd' |>.subtype_mk _
  continuous_inv := continuous_subtype_val.matrix_transpose.subtype_mk _

section CoordinatePlanes

open Matrix
open scoped Matrix Kronecker

variable {ι : Type*} [DecidableEq ι]

private def planeIndex (i j : ι) (h : i ≠ j) :
    Fin 2 ⊕ {x : ι // ¬ (x = i ∨ x = j)} ≃ ι :=
  let pair : Fin 2 ≃ {x : ι // x = i ∨ x = j} :=
    { toFun := fun k => ⟨![i, j] k, by fin_cases k <;> simp⟩
      invFun := fun x => if x.1 = i then 0 else 1
      left_inv := by
        intro k
        fin_cases k <;> simp [h.symm]
      right_inv := by
        rintro ⟨x, hx⟩
        rcases hx with rfl | rfl <;> simp [h.symm] }
  (Equiv.sumCongr pair (Equiv.refl _)).trans (Equiv.sumCompl (fun x : ι => x = i ∨ x = j))

private theorem planeIndex_left (i j : ι) (h : i ≠ j) :
    planeIndex i j h (Sum.inl 0) = i := rfl

private theorem planeIndex_right (i j : ι) (h : i ≠ j) :
    planeIndex i j h (Sum.inl 1) = j := rfl

private theorem planeIndex_other (i j : ι) (h : i ≠ j)
    (x : {x : ι // ¬ (x = i ∨ x = j)}) :
    planeIndex i j h (Sum.inr x) = x := rfl

variable [Fintype ι]

private def turnBlock {R : Type*} [Ring R] (c s : R) : Matrix (Fin 2) (Fin 2) R :=
  !![c, -s; s, c]

private def planeMatrix {R : Type*} [Ring R] (i j : ι) (h : i ≠ j) (c s : R) :
    Matrix ι ι R :=
  let e := planeIndex i j h
  Matrix.reindex e e (Matrix.fromBlocks (turnBlock c s) 0 0 1)

private theorem turnBlock_transpose_mul {R : Type*} [CommRing R] {c s : R}
    (hs : c ^ 2 + s ^ 2 = 1) : (turnBlock c s)ᵀ * turnBlock c s = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [turnBlock, Matrix.mul_apply, Fin.sum_univ_two, ← pow_two, hs, add_comm (s ^ 2) (c ^ 2)] <;> ring

private theorem turnBlock_det {R : Type*} [CommRing R] {c s : R}
    (hs : c ^ 2 + s ^ 2 = 1) : (turnBlock c s).det = 1 := by
  simp only [turnBlock, Matrix.det_fin_two_of]
  linear_combination hs

private theorem planeMatrix_orthogonal {R : Type*} [CommRing R] (i j : ι) (h : i ≠ j)
    {c s : R} (hs : c ^ 2 + s ^ 2 = 1) :
    (planeMatrix i j h c s)ᵀ * planeMatrix i j h c s = 1 := by
  simp only [planeMatrix, Matrix.transpose_reindex, Matrix.fromBlocks_transpose,
    transpose_zero, transpose_one]
  let e := Matrix.reindexAlgEquiv R R (planeIndex i j h)
  change e (fromBlocks (turnBlock c s)ᵀ 0 0 1) * e (fromBlocks (turnBlock c s) 0 0 1) = 1
  rw [← map_mul, Matrix.fromBlocks_multiply]
  simp [turnBlock_transpose_mul hs]

private theorem planeMatrix_det {R : Type*} [CommRing R] (i j : ι) (h : i ≠ j)
    {c s : R} (hs : c ^ 2 + s ^ 2 = 1) :
    (planeMatrix i j h c s).det = 1 := by
  simp [planeMatrix, turnBlock_det hs]

private theorem turnBlock_mul {R : Type*} [CommRing R] (c s c' s' : R) :
    turnBlock c s * turnBlock c' s' =
      turnBlock (c * c' - s * s') (s * c' + c * s') := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [turnBlock, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem planeMatrix_mul {R : Type*} [CommRing R] (i j : ι) (h : i ≠ j)
    (c s c' s' : R) :
    planeMatrix i j h c s * planeMatrix i j h c' s' =
      planeMatrix i j h (c * c' - s * s') (s * c' + c * s') := by
  let e := Matrix.reindexAlgEquiv R R (planeIndex i j h)
  change e (fromBlocks (turnBlock c s) 0 0 1) * e (fromBlocks (turnBlock c' s') 0 0 1) =
    e (fromBlocks (turnBlock (c * c' - s * s') (s * c' + c * s')) 0 0 1)
  rw [← map_mul, Matrix.fromBlocks_multiply]
  simp [turnBlock_mul]

omit [Fintype ι] in
private theorem planeMatrix_apply {R : Type*} [Ring R] (i j : ι) (h : i ≠ j)
    (c s : R) (k l : ι) :
    planeMatrix i j h c s k l =
      if k = i then (if l = i then c else if l = j then -s else 0)
      else if k = j then (if l = i then s else if l = j then c else 0)
      else if k = l then 1 else 0 := by
  obtain ⟨k, rfl⟩ := (planeIndex i j h).surjective k
  obtain ⟨l, rfl⟩ := (planeIndex i j h).surjective l
  change (fromBlocks (turnBlock c s) 0 0 1)
      ((planeIndex i j h).symm (planeIndex i j h k))
      ((planeIndex i j h).symm (planeIndex i j h l)) = _
  simp only [Equiv.symm_apply_apply]
  rcases k with k | k <;> rcases l with l | l
  · fin_cases k <;> fin_cases l <;>
      simp [fromBlocks, turnBlock, planeIndex_left, planeIndex_right, h.symm]
  · have hn := not_or.mp l.2
    fin_cases k <;>
      simp [fromBlocks, planeIndex_left, planeIndex_right, planeIndex_other, h.symm,
        hn.1, hn.2]
  · have hn := not_or.mp k.2
    fin_cases l <;>
      simp [fromBlocks, planeIndex_left, planeIndex_right, planeIndex_other, hn.1, hn.2]
  · have hn := not_or.mp k.2
    have hnL := not_or.mp l.2
    by_cases hkl : k.1 = l.1 <;>
      simp [fromBlocks, planeIndex_other, hn.1, hn.2, Matrix.one_apply, Subtype.ext_iff, hkl, hnL.1, hnL.2]

omit [Fintype ι] in
private theorem planeMatrix_one {R : Type*} [Ring R] (i j : ι) (h : i ≠ j) :
    planeMatrix i j h (1 : R) 0 = 1 := by
  have hBlock : turnBlock (1 : R) 0 = 1 := by
    ext x y
    fin_cases x <;> fin_cases y <;> simp [turnBlock]
  simp [planeMatrix, hBlock]

private theorem circle_sq (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  calc
    _ = Complex.normSq (z : ℂ) := by simp [Complex.normSq_apply, pow_two]
    _ = 1 := Circle.normSq_coe z

private def planeCircle (i j : ι) (h : i ≠ j) :
    Circle →* Matrix.specialOrthogonalGroup ι ℝ where
  toFun z := ⟨planeMatrix i j h (z : ℂ).re (z : ℂ).im,
    Matrix.mem_specialOrthogonalGroup_iff.mpr
      ⟨(Matrix.mem_orthogonalGroup_iff' ι ℝ).mpr (planeMatrix_orthogonal i j h (circle_sq z)),
        planeMatrix_det i j h (circle_sq z)⟩⟩
  map_one' := Subtype.ext (by simpa using planeMatrix_one (R := ℝ) i j h)
  map_mul' z w := Subtype.ext (by
    change planeMatrix i j h ((z : ℂ) * (w : ℂ)).re ((z : ℂ) * (w : ℂ)).im =
      planeMatrix i j h (z : ℂ).re (z : ℂ).im * planeMatrix i j h (w : ℂ).re (w : ℂ).im
    simp [Complex.mul_re, Complex.mul_im, planeMatrix_mul, add_comm])

private theorem planeCircle_continuous (i j : ι) (h : i ≠ j) :
    Continuous (planeCircle i j h) := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro a b
  change Continuous fun z : Circle => planeMatrix i j h (z : ℂ).re (z : ℂ).im a b
  simp only [planeMatrix_apply]
  split_ifs <;> fun_prop

omit [Fintype ι] in
private theorem planeMatrix_as_update {R : Type*} [Ring R] (i j : ι) (h : i ≠ j)
    (c s : R) :
    planeMatrix i j h c s =
      1 + Matrix.single i i (c - 1) + Matrix.single j j (c - 1) +
        Matrix.single j i s + Matrix.single i j (-s) := by
  ext a b
  rw [planeMatrix_apply]
  by_cases ha : a = i
  · subst a
    by_cases hb : b = i
    · subst b
      simp [Matrix.single, h.symm]
    · by_cases hb' : b = j
      · subst b
        simp [Matrix.single, h, h.symm]
      · simp [Matrix.single, hb, hb', h.symm, Ne.symm hb, Ne.symm hb']
  · by_cases haj : a = j
    · subst a
      by_cases hb : b = j
      · subst b
        simp [Matrix.single, h, h.symm]
      · by_cases hb' : b = i
        · subst b
          simp [Matrix.single, h, h.symm]
        · simp [Matrix.single, hb, hb', h.symm, Ne.symm hb, Ne.symm hb']
    · simp [Matrix.single, Matrix.one_apply, ha, haj, Ne.symm ha, Ne.symm haj]

open Real


private theorem angle_irrational {θ : ℝ} (hc : cos θ = 3 / 5) :
    Irrational (θ / (2 * π)) := by
  by_contra h
  obtain ⟨q, hq⟩ := exists_rat_of_not_irrational h
  have hθ : θ = ((2 * q : ℚ) : ℝ) * π := by
    push_cast
    have heq := (div_eq_iff (by positivity : 2 * π ≠ 0)).mp hq
    calc
      θ = (q : ℝ) * (2 * π) := heq
      _ = (2 * (q : ℝ)) * π := by ring
  have hcos := niven ⟨2 * q, hθ⟩ ⟨3 / 5, by norm_num [hc]⟩
  norm_num [hc] at hcos

private theorem circle_pow_dense {θ : ℝ} (hc : cos θ = 3 / 5) :
    DenseRange (fun n : ℤ => Circle.exp θ ^ n) := by
  let T := 2 * π
  have hT : T ≠ 0 := by dsimp [T]; positivity
  have hAdd : DenseRange (fun n : ℤ => n • (θ : AddCircle T)) :=
    AddCircle.denseRange_zsmul_coe_iff.mpr (angle_irrational hc)
  have hHome : (AddCircle.homeomorphCircle hT : AddCircle T → Circle) =
      @AddCircle.toCircle T := funext (AddCircle.homeomorphCircle_apply hT)
  have hMap : DenseRange (@AddCircle.toCircle T) :=
    hHome ▸ (AddCircle.homeomorphCircle hT).surjective.denseRange
  have hθ : @AddCircle.toCircle T θ = Circle.exp θ := by
    rw [AddCircle.toCircle_apply_mk, div_self hT, one_mul]
  have hFun : (fun n : ℤ => Circle.exp θ ^ n) =
      (@AddCircle.toCircle T ∘ fun n : ℤ => n • (θ : AddCircle T)) := by
    funext n
    rw [Function.comp_apply, AddCircle.toCircle_zsmul, hθ]
  rw [hFun]
  exact hMap.comp hAdd AddCircle.continuous_toCircle

private theorem planeMatrix_perm_conjugation {R : Type*} [Ring R] (σ : Equiv.Perm ι)
    (i j : ι) (h : i ≠ j) (c s : R) :
    ((σ⁻¹).permMatrix R) * planeMatrix i j h c s * σ.permMatrix R =
      planeMatrix (σ i) (σ j) (fun he => h (σ.injective he)) c s := by
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  ext k l
  simp [Matrix.submatrix_apply, planeMatrix_apply, Equiv.symm_apply_eq]

private theorem planeCircle_mem_closure_of_power (H : Subgroup (Matrix.specialOrthogonalGroup ι ℝ))
    (i j : ι) (h : i ≠ j) {θ : ℝ} (hc : cos θ = 3 / 5)
    (hSeed : planeCircle i j h (Circle.exp θ) ∈ H) (z : Circle) :
    planeCircle i j h z ∈ H.topologicalClosure := by
  have hd := (planeCircle_continuous i j h).range_subset_closure_image_dense
    (circle_pow_dense hc)
  apply closure_mono _ (hd ⟨z, rfl⟩)
  rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
  rw [map_zpow]
  exact H.zpow_mem hSeed n

private def flipDiag {R : Type*} [Ring R] (i : ι) : Matrix ι ι R :=
  Matrix.diagonal (fun a => if a = i then -1 else 1)

private theorem planeMatrix_quarter_eq {R : Type*} [Ring R] (i k : ι) (hik : i ≠ k) :
    planeMatrix i k hik (0 : R) (-1) =
      (Equiv.swap i k).permMatrix R * flipDiag i := by
  rw [PEquiv.toMatrix_toPEquiv_mul]
  ext a b
  simp only [Matrix.submatrix_apply, id_eq, planeMatrix_apply, flipDiag, Matrix.diagonal_apply]
  by_cases hai : a = i
  · subst a
    by_cases hbk : b = k
    · subst b
      simp [Equiv.swap_apply_left, hik.symm]
    · simp [Equiv.swap_apply_left, hbk, Ne.symm hbk]
  · by_cases hak : a = k
    · subst a
      by_cases hbi : b = i
      · subst b
        simp [Equiv.swap_apply_right, hik.symm]
      · simp [Equiv.swap_apply_right, hik.symm, hbi, Ne.symm hbi]
    · by_cases hab : a = b
      · subst b
        simp [Equiv.swap_apply_of_ne_of_ne hai hak, hai, hak]
      · simp [Equiv.swap_apply_of_ne_of_ne hai hak, hai, hak, hab]

private theorem flipDiag_planeMatrix {R : Type*} [Ring R] (i k j : ι) (hik : i ≠ k)
    (hij : i ≠ j) (hkj : k ≠ j) (c s : R) :
    flipDiag i * planeMatrix k j hkj c s * flipDiag i = planeMatrix k j hkj c s := by
  ext a b
  simp only [flipDiag, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases ha : a = i
  · subst a
    by_cases hb : b = i
    · subst b
      simp [planeMatrix_apply, hik, hij]
    · simp [planeMatrix_apply, hik, hij, hb, Ne.symm hb]
  · by_cases hb : b = i
    · subst b
      simp [planeMatrix_apply, hik, hij, ha]
    · simp [ha, hb]

private theorem planeMatrix_quarter_conjugation {R : Type*} [CommRing R] (i k j : ι)
    (hik : i ≠ k) (hij : i ≠ j) (hkj : k ≠ j) (c s : R) :
    planeMatrix i k hik 0 (-1) * planeMatrix k j hkj c s *
      (planeMatrix i k hik 0 (-1))ᵀ = planeMatrix i j hij c s := by
  rw [planeMatrix_quarter_eq, Matrix.transpose_mul, step]
where
  step :
      (Equiv.swap i k).permMatrix R * flipDiag i * planeMatrix k j hkj c s *
        ((flipDiag i)ᵀ * ((Equiv.swap i k).permMatrix R)ᵀ) =
        planeMatrix i j hij c s := by
    let σ := Equiv.swap i k
    have hD : (flipDiag i : Matrix ι ι R)ᵀ = flipDiag i := by simp [flipDiag]
    have hP : (σ.permMatrix R)ᵀ = σ.permMatrix R := by
      simp [σ, Equiv.swap_inv]
    change σ.permMatrix R * flipDiag i * planeMatrix k j hkj c s *
      ((flipDiag i)ᵀ * (σ.permMatrix R)ᵀ) = _
    rw [hD, hP]
    calc
      _ = σ.permMatrix R * (flipDiag i * planeMatrix k j hkj c s * flipDiag i) *
          σ.permMatrix R := by simp only [mul_assoc]
      _ = σ.permMatrix R * planeMatrix k j hkj c s * σ.permMatrix R := by
        rw [flipDiag_planeMatrix i k j hik hij hkj]
      _ = _ := by
        have hk : σ k = i := Equiv.swap_apply_right i k
        have hj : σ j = j := Equiv.swap_apply_of_ne_of_ne hij.symm hkj.symm
        have hPlane :
            planeMatrix (σ k) (σ j) (fun e => hkj (σ.injective e)) c s =
              planeMatrix i j hij c s := by
          ext u v
          simp [planeMatrix_apply, hk, hj]
        simpa [σ, Equiv.swap_inv] using
          (planeMatrix_perm_conjugation σ k j hkj c s).trans hPlane

private theorem planeCircle_two_step (H : Subgroup (Matrix.specialOrthogonalGroup ι ℝ))
    (i k j : ι) (hik : i ≠ k) (hij : i ≠ j) (hkj : k ≠ j)
    (hFirst : ∀ z, planeCircle i k hik z ∈ H)
    (hSecond : ∀ z, planeCircle k j hkj z ∈ H) (z : Circle) :
    planeCircle i j hij z ∈ H := by
  let q : Circle := ⟨-Complex.I, mem_sphere_zero_iff_norm.mpr (by simp)⟩
  have hConj :
      planeCircle i k hik q * planeCircle k j hkj z * (planeCircle i k hik q)⁻¹ =
        planeCircle i j hij z := by
    apply Subtype.ext
    change planeMatrix i k hik (-Complex.I).re (-Complex.I).im *
      planeMatrix k j hkj (z : ℂ).re (z : ℂ).im *
      (planeMatrix i k hik (-Complex.I).re (-Complex.I).im)ᵀ =
      planeMatrix i j hij (z : ℂ).re (z : ℂ).im
    simpa using planeMatrix_quarter_conjugation i k j hik hij hkj (z : ℂ).re (z : ℂ).im
  rw [← hConj]
  exact H.mul_mem (H.mul_mem (hFirst q) (hSecond z)) (H.inv_mem (hFirst q))

end CoordinatePlanes

open Matrix
open scoped Matrix Kronecker

open private fieldAdd fieldMul affineAxis forwardAffine_eq_tensor from
  D5.S3.Quantum.Algebra.AffineWalsh.RationalExtension

private abbrev FourField := QuadraticAlgebra (ZMod 2) 1 1

local instance : Fact (∀ r : ZMod 2, r ^ 2 ≠ 1 + 1 * r) := ⟨by
  intro r h
  have hr : r ^ 2 = r := ZMod.pow_card r
  rw [hr, one_mul] at h
  simp at h⟩

private def axisEncoding : Fin 4 ≃ FourField where
  toFun x := ⟨(x.val : ZMod 2), (x.val / 2 : ℕ)⟩
  invFun x := ⟨x.re.val + 2 * x.im.val, by
    have hr := x.re.val_lt
    have hi := x.im.val_lt
    omega⟩
  left_inv x := by
    apply Fin.ext
    change ((x.val : ZMod 2).val + 2 * (((x.val / 2 : ℕ) : ZMod 2).val)) = x.val
    rw [ZMod.val_natCast, ZMod.val_natCast_of_lt (by omega : x.val / 2 < 2)]
    omega
  right_inv x := by
    ext
    · change ((x.re.val + 2 * x.im.val : ℕ) : ZMod 2) = x.re
      push_cast
      simp [show (2 : ZMod 2) = 0 from ZMod.natCast_self 2]
    · change (((x.re.val + 2 * x.im.val) / 2 : ℕ) : ZMod 2) = x.im
      have he : (x.re.val + 2 * x.im.val) / 2 = x.im.val := by
        have hr := x.re.val_lt
        omega
      rw [he, ZMod.natCast_zmod_val]

private theorem axisEncoding_zero : axisEncoding 0 = 0 := rfl

private theorem axisEncoding_one : axisEncoding 1 = 1 := rfl

-- These identities check the encoding of the pinned tables against the field operations.
private theorem axisEncoding_add (x y : Fin 4) :
    axisEncoding (fieldAdd x y) = axisEncoding x + axisEncoding y := by
  fin_cases x <;> fin_cases y <;> rfl

private theorem axisEncoding_mul (x y : Fin 4) :
    axisEncoding (fieldMul x y) = axisEncoding x * axisEncoding y := by
  fin_cases x <;> fin_cases y <;> rfl

private noncomputable def axisPerm (a b : Fin 4) (ha : a ≠ 0) : Equiv.Perm (Fin 4) :=
  let ha' : axisEncoding a ≠ 0 := by
    rw [← axisEncoding_zero]
    exact fun h => ha (axisEncoding.injective h)
  axisEncoding.trans (((Equiv.mulLeft₀ (axisEncoding a) ha').trans
    (Equiv.addRight (axisEncoding b))).trans axisEncoding.symm)

private theorem axisPerm_apply (a b : Fin 4) (ha : a ≠ 0) (x : Fin 4) :
    axisPerm a b ha x = fieldAdd (fieldMul a x) b := by
  apply axisEncoding.injective
  simp [axisPerm, axisEncoding_add, axisEncoding_mul]

private theorem axis_pair (x y : Fin 4) (h : x ≠ y) :
    ∃ a b : Fin 4, ∃ ha : a ≠ 0, axisPerm a b ha 0 = x ∧ axisPerm a b ha 1 = y := by
  let a := axisEncoding.symm (axisEncoding y - axisEncoding x)
  have ha : a ≠ 0 := by
    intro he
    have he' := congrArg axisEncoding he
    exact h (axisEncoding.injective (sub_eq_zero.mp (by simpa [a, axisEncoding_zero] using he')).symm)
  refine ⟨a, x, ha, ?_, ?_⟩
  · apply axisEncoding.injective
    simp [axisPerm, axisEncoding_zero]
  · apply axisEncoding.injective
    simp [axisPerm, axisEncoding_one, a]

private theorem axisPerm_matrix (a b : Fin 4) (ha : a ≠ 0) :
    affineAxis a b = ((axisPerm a b ha)⁻¹).permMatrix ℚ := by
  ext x y
  simp [affineAxis, Equiv.symm_apply_eq, axisPerm_apply]

private theorem permMatrix_kron {α β : Type*} [DecidableEq α] [DecidableEq β]
    (σ : Equiv.Perm α) (τ : Equiv.Perm β) :
    σ.permMatrix ℚ ⊗ₖ τ.permMatrix ℚ = Equiv.Perm.permMatrix ℚ (Equiv.prodCongr σ τ) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.kronecker_apply, PEquiv.toMatrix_toPEquiv_eq, Matrix.submatrix_apply, id_eq,
    Matrix.one_apply, Equiv.prodCongr_apply]
  split_ifs <;> simp_all

private noncomputable def cellAffinePerm (a b : Cell) (ha : FullSupport a) : Equiv.Perm Cell :=
  Equiv.prodCongr (axisPerm a.1 b.1 ha.1)
    (Equiv.prodCongr (axisPerm a.2.1 b.2.1 ha.2.1) (axisPerm a.2.2 b.2.2 ha.2.2))

private theorem forward_affine_perm_eq (a b : Cell) (ha : FullSupport a) :
    forwardAffine a b = ((cellAffinePerm a b ha)⁻¹).permMatrix ℚ := by
  rw [forwardAffine_eq_tensor, axisPerm_matrix _ _ ha.1, axisPerm_matrix _ _ ha.2.1,
    axisPerm_matrix _ _ ha.2.2, permMatrix_kron, permMatrix_kron]
  rfl

private theorem forward_affine_permutation (a b : Cell) (ha : FullSupport a) :
    ∃ σ : Equiv.Perm Cell, forwardAffine a b = (σ⁻¹).permMatrix ℚ :=
  ⟨cellAffinePerm a b ha, forward_affine_perm_eq a b ha⟩

private theorem affine_ordered_pair (x y : Cell) (h : x.1 ≠ y.1 ∧ x.2.1 ≠ y.2.1 ∧ x.2.2 ≠ y.2.2) :
    ∃ a b : Cell, FullSupport a ∧
      forwardAffine a b x (0, 0, 0) = 1 ∧
      forwardAffine a b y (1, 1, 1) = 1 := by
  obtain ⟨a₁, b₁, ha₁, hx₁, hy₁⟩ := axis_pair _ _ h.1
  obtain ⟨a₂, b₂, ha₂, hx₂, hy₂⟩ := axis_pair _ _ h.2.1
  obtain ⟨a₃, b₃, ha₃, hx₃, hy₃⟩ := axis_pair _ _ h.2.2
  let a : Cell := (a₁, a₂, a₃)
  let b : Cell := (b₁, b₂, b₃)
  have ha : FullSupport a := ⟨ha₁, ha₂, ha₃⟩
  have hx : cellAffinePerm a b ha (0, 0, 0) = x := Prod.ext hx₁ (Prod.ext hx₂ hx₃)
  have hy : cellAffinePerm a b ha (1, 1, 1) = y := Prod.ext hy₁ (Prod.ext hy₂ hy₃)
  refine ⟨a, b, ha, ?_, ?_⟩
  · rw [forward_affine_perm_eq _ _ ha]
    simp [Equiv.symm_apply_eq, hx]
  · rw [forward_affine_perm_eq _ _ ha]
    simp [Equiv.symm_apply_eq, hy]

private theorem axis_det_sq (a b : Fin 4) (ha : a ≠ 0) : (affineAxis a b).det ^ 2 = 1 := by
  rw [axisPerm_matrix _ _ ha, Matrix.det_permutation]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (axisPerm a b ha)⁻¹) with h | h <;> simp [h]

private theorem forward_affine_orthogonal (a b : Cell) (ha : FullSupport a) :
    (forwardAffine a b)ᵀ * forwardAffine a b = 1 ∧ (forwardAffine a b).det = 1 := by
  constructor
  · rw [forward_affine_perm_eq _ _ ha, transpose_permMatrix, ← permMatrix_mul,
      inv_inv, inv_mul_cancel, permMatrix_one]
  · have h4 (a b : Fin 4) (ha : a ≠ 0) : (affineAxis a b).det ^ 4 = 1 := by
      calc
        _ = ((affineAxis a b).det ^ 2) ^ 2 := by ring
        _ = 1 := by rw [axis_det_sq _ _ ha, one_pow]
    have h16 (a b : Fin 4) (ha : a ≠ 0) : (affineAxis a b).det ^ 16 = 1 := by
      calc
        _ = ((affineAxis a b).det ^ 4) ^ 4 := by ring
        _ = 1 := by rw [h4 _ _ ha, one_pow]
    rw [forwardAffine_eq_tensor]
    norm_num [Matrix.det_kronecker, Fintype.card_prod, h16 _ _ ha.1,
      h4 _ _ ha.2.1, h4 _ _ ha.2.2]

private noncomputable def liftSO {ι : Type*} [DecidableEq ι] [Fintype ι]
    (A : Matrix.specialOrthogonalGroup ι ℚ) : Matrix.specialOrthogonalGroup ι ℝ :=
  ⟨(A : Matrix ι ι ℚ).map (Rat.castHom ℝ), by
    have h := Matrix.mem_specialOrthogonalGroup_iff.mp A.2
    refine Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨?_, ?_⟩
    · apply (Matrix.mem_orthogonalGroup_iff' ι ℝ).mpr
      rw [← Matrix.transpose_map, ← Matrix.map_mul,
        (Matrix.mem_orthogonalGroup_iff' ι ℚ).mp h.1]
      exact Matrix.map_one (Rat.castHom ℝ) (map_zero _) (map_one _)
    · change ((Rat.castHom ℝ).mapMatrix (A : Matrix ι ι ℚ)).det = 1
      rw [← (Rat.castHom ℝ).map_det, h.2, map_one]⟩

private noncomputable def affineSO (a b : Cell) (ha : FullSupport a) :
    Matrix.specialOrthogonalGroup Cell ℝ :=
  let h := forward_affine_orthogonal a b ha
  liftSO ⟨forwardAffine a b, Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨(Matrix.mem_orthogonalGroup_iff' Cell ℚ).mpr h.1, h.2⟩⟩

private theorem cast_permMatrix (σ : Equiv.Perm Cell) :
    (σ.permMatrix ℚ).map (Rat.castHom ℝ) = σ.permMatrix ℝ := by
  ext i j
  simp [PEquiv.toMatrix_toPEquiv_eq, Matrix.one_apply, apply_ite]

private theorem perm_moves_of_entry_one (σ : Equiv.Perm Cell) (x y : Cell)
    (h : (σ⁻¹).permMatrix ℚ y x = 1) : σ x = y := by
  have hy : σ.symm y = x := by
    by_contra hne
    simp [hne] at h
  exact ((Equiv.symm_apply_eq σ).mp hy).symm

private abbrev cellZero : Cell := (0, 0, 0)
private abbrev cellOne : Cell := (1, 1, 1)

private theorem cellZero_ne_cellOne : cellZero ≠ cellOne := by decide

private def rationalSeed : Matrix.specialOrthogonalGroup Cell ℚ :=
  ⟨planeMatrix cellZero cellOne cellZero_ne_cellOne (3 / 5) (4 / 5),
    Matrix.mem_specialOrthogonalGroup_iff.mpr
      ⟨(Matrix.mem_orthogonalGroup_iff' Cell ℚ).mpr
        (planeMatrix_orthogonal _ _ _ (by norm_num)), planeMatrix_det _ _ _ (by norm_num)⟩⟩

open Real

private noncomputable def seedAngle : ℝ := arccos (3 / 5)

private theorem seed_cos : cos seedAngle = 3 / 5 :=
  cos_arccos (by norm_num) (by norm_num)

private theorem seed_sin : sin seedAngle = 4 / 5 := by
  rw [seedAngle, sin_arccos]
  have h : (0 : ℝ) ≤ 1 - (3 / 5) ^ 2 := by norm_num
  nlinarith [sq_sqrt h, sqrt_nonneg (1 - (3 / 5 : ℝ) ^ 2)]

private theorem lift_seed_eq :
    liftSO rationalSeed = planeCircle cellZero cellOne cellZero_ne_cellOne (Circle.exp seedAngle) := by
  apply Subtype.ext
  ext i j
  change (Rat.castHom ℝ) (planeMatrix cellZero cellOne cellZero_ne_cellOne (3 / 5) (4 / 5) i j) =
    planeMatrix cellZero cellOne cellZero_ne_cellOne
      ((Circle.exp seedAngle : Circle) : ℂ).re ((Circle.exp seedAngle : Circle) : ℂ).im i j
  have hRe : ((Circle.exp seedAngle : Circle) : ℂ).re = 3 / 5 := by
    simp [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, seed_cos]
  have hIm : ((Circle.exp seedAngle : Circle) : ℂ).im = 4 / 5 := by
    simp [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_sin, seed_sin]
  rw [hRe, hIm]
  simp only [planeMatrix_apply]
  split_ifs <;> norm_num

private def CoordinateDifferent (x y : Cell) : Prop :=
  x.1 ≠ y.1 ∧ x.2.1 ≠ y.2.1 ∧ x.2.2 ≠ y.2.2

private theorem CoordinateDifferent.ne {x y : Cell} (h : CoordinateDifferent x y) : x ≠ y :=
  fun e => h.1 (congrArg Prod.fst e)

private theorem cell_has_middle (x y : Cell) :
    ∃ z : Cell, CoordinateDifferent x z ∧ CoordinateDifferent z y := by
  obtain ⟨z₁, hx₁, hy₁⟩ := Fin.exists_ne_and_ne_of_two_lt x.1 y.1 (by decide)
  obtain ⟨z₂, hx₂, hy₂⟩ := Fin.exists_ne_and_ne_of_two_lt x.2.1 y.2.1 (by decide)
  obtain ⟨z₃, hx₃, hy₃⟩ := Fin.exists_ne_and_ne_of_two_lt x.2.2 y.2.2 (by decide)
  exact ⟨(z₁, z₂, z₃), ⟨hx₁.symm, hx₂.symm, hx₃.symm⟩, ⟨hy₁, hy₂, hy₃⟩⟩

private theorem planeCircle_from_affine_orbit
    (H : Subgroup (Matrix.specialOrthogonalGroup Cell ℝ))
    (haff : ∀ a b ha, affineSO a b ha ∈ H)
    (hSeed : liftSO rationalSeed ∈ H)
    {x y : Cell} (hxy : CoordinateDifferent x y) (z : Circle) :
    planeCircle x y hxy.ne z ∈ H.topologicalClosure := by
  obtain ⟨a, b, ha, hx, hy⟩ := affine_ordered_pair x y hxy
  obtain ⟨σ, hp⟩ := forward_affine_permutation a b ha
  rw [hp] at hx hy
  have hsx := perm_moves_of_entry_one σ cellZero x hx
  have hsy := perm_moves_of_entry_one σ cellOne y hy
  let g := affineSO a b ha
  have hg : (g : Matrix Cell Cell ℝ) = (σ⁻¹).permMatrix ℝ := by
    change (forwardAffine a b).map (Rat.castHom ℝ) = _
    rw [hp, cast_permMatrix]
  have hConj :
      g * planeCircle cellZero cellOne cellZero_ne_cellOne z * g⁻¹ =
        planeCircle x y hxy.ne z := by
    apply Subtype.ext
    change (g : Matrix Cell Cell ℝ) *
      planeMatrix cellZero cellOne cellZero_ne_cellOne (z : ℂ).re (z : ℂ).im *
      (g : Matrix Cell Cell ℝ)ᵀ = planeMatrix x y hxy.ne (z : ℂ).re (z : ℂ).im
    rw [hg, Matrix.transpose_permMatrix, inv_inv]
    have heq :
        planeMatrix (σ cellZero) (σ cellOne) (fun e => cellZero_ne_cellOne (σ.injective e))
          (z : ℂ).re (z : ℂ).im = planeMatrix x y hxy.ne (z : ℂ).re (z : ℂ).im := by
      ext i j
      simp [planeMatrix_apply, hsx, hsy]
    exact (planeMatrix_perm_conjugation σ cellZero cellOne cellZero_ne_cellOne _ _).trans heq
  rw [← hConj]
  have hBase := planeCircle_mem_closure_of_power H cellZero cellOne cellZero_ne_cellOne
    seed_cos (lift_seed_eq ▸ hSeed) z
  have hgClosure : g ∈ H.topologicalClosure := H.le_topologicalClosure (haff a b ha)
  exact H.topologicalClosure.mul_mem (H.topologicalClosure.mul_mem hgClosure hBase)
    (H.topologicalClosure.inv_mem hgClosure)

private theorem all_plane_circles_in_closure
    (H : Subgroup (Matrix.specialOrthogonalGroup Cell ℝ))
    (haff : ∀ a b ha, affineSO a b ha ∈ H)
    (hSeed : liftSO rationalSeed ∈ H)
    (x y : Cell) (h : x ≠ y) (z : Circle) :
    planeCircle x y h z ∈ H.topologicalClosure := by
  obtain ⟨m, hxm, hmy⟩ := cell_has_middle x y
  exact planeCircle_two_step H.topologicalClosure x m y hxm.ne h hmy.ne
    (planeCircle_from_affine_orbit H haff hSeed hxm)
    (planeCircle_from_affine_orbit H haff hSeed hmy) z

section GivensElimination

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

private theorem plane_mulVec (i j : ι) (h : i ≠ j) (c s : ℝ) (v : ι → ℝ) (k : ι) :
    (planeMatrix i j h c s *ᵥ v) k =
      if k = i then c * v i - s * v j else if k = j then s * v i + c * v j else v k := by
  rw [planeMatrix_as_update]
  simp only [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.single_mulVec_eq,
    Pi.add_apply]
  by_cases hki : k = i
  · subst k
    simp [h]
    ring
  · by_cases hkj : k = j
    · subst k
      simp [h.symm]
      ring
    · simp [hki, hkj]

private theorem givens_pair (a b : ℝ) :
    ∃ z : Circle, (z : ℂ).re * a - (z : ℂ).im * b = √(a ^ 2 + b ^ 2) ∧
      (z : ℂ).im * a + (z : ℂ).re * b = 0 := by
  let r := √(a ^ 2 + b ^ 2)
  have hrSq : r ^ 2 = a ^ 2 + b ^ 2 := sq_sqrt (by positivity)
  by_cases h0 : r = 0
  · have ha : a = 0 := by nlinarith [sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a]
    exact ⟨1, by simp [ha, hb]⟩
  · let w : ℂ := ⟨a / r, -(b / r)⟩
    have hnorm : Complex.normSq w = 1 := by
      dsimp [w, Complex.normSq_apply]
      field_simp
      nlinarith
    have hw : ‖w‖ = 1 := by
      have hw' : ‖w‖ ^ 2 = 1 := (Complex.sq_norm w).trans hnorm
      nlinarith [norm_nonneg w]
    refine ⟨⟨w, mem_sphere_zero_iff_norm.mpr hw⟩, ?_, ?_⟩
    · change a / r * a - -(b / r) * b = r
      field_simp
      nlinarith
    · change -(b / r) * a + a / r * b = 0
      ring

private theorem exists_rotation_product_zeroing
    (H : Subgroup (Matrix.specialOrthogonalGroup ι ℝ))
    (hH : ∀ (i j : ι) (h : i ≠ j) (z : Circle), planeCircle i j h z ∈ H)
    (i : ι) (v : ι → ℝ) (s : Finset ι) (hi : i ∉ s) :
    ∃ g ∈ H, ∀ k ∈ s, ((g : Matrix ι ι ℝ) *ᵥ v) k = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, H.one_mem, by simp⟩
  | @insert j s hj ih =>
    have hij : i ≠ j := fun e => hi (e ▸ Finset.mem_insert_self j s)
    have hi' : i ∉ s := fun hm => hi (Finset.mem_insert_of_mem hm)
    obtain ⟨g, hg, hZero⟩ := ih hi'
    let w := (g : Matrix ι ι ℝ) *ᵥ v
    obtain ⟨z, _, hz⟩ := givens_pair (w i) (w j)
    let u := planeCircle i j hij z
    refine ⟨u * g, H.mul_mem (hH i j hij z) hg, ?_⟩
    intro k hk
    change (((u : Matrix ι ι ℝ) * (g : Matrix ι ι ℝ)) *ᵥ v) k = 0
    rw [← Matrix.mulVec_mulVec]
    change (planeMatrix i j hij (z : ℂ).re (z : ℂ).im *ᵥ w) k = 0
    rw [plane_mulVec]
    rcases Finset.mem_insert.mp hk with rfl | hk'
    · simpa [hij.symm] using hz
    · have hki : k ≠ i := fun e => hi' (e ▸ hk')
      have hkj : k ≠ j := fun e => hj (e ▸ hk')
      rw [ite_eq_right hki, ite_eq_right hkj]
      exact hZero k hk'

private theorem exists_rotation_product_to_axis
    (H : Subgroup (Matrix.specialOrthogonalGroup ι ℝ))
    (hH : ∀ (i j : ι) (h : i ≠ j) (z : Circle), planeCircle i j h z ∈ H)
    (i j : ι) (hij : i ≠ j) (v : ι → ℝ) (hv : v ⬝ᵥ v = 1) :
    ∃ g ∈ H, (g : Matrix ι ι ℝ) *ᵥ v = Pi.single i 1 := by
  classical
  obtain ⟨g, hg, hZero⟩ :=
    exists_rotation_product_zeroing H hH i v (Finset.univ.erase i) (Finset.notMem_erase i _)
  let G : Matrix ι ι ℝ := g
  let w := G *ᵥ v
  have hZero' (k : ι) (hk : k ≠ i) : w k = 0 :=
    hZero k (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩)
  have hOrth : Gᵀ * G = 1 := (Matrix.mem_orthogonalGroup_iff' ι ℝ).mp
    (Matrix.mem_specialOrthogonalGroup_iff.mp g.2).1
  have hw : w ⬝ᵥ w = 1 := by
    change (G *ᵥ v) ⬝ᵥ (G *ᵥ v) = 1
    nth_rw 1 [← Matrix.vecMul_transpose G v]
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hOrth, Matrix.vecMul_one, hv]
  have hwSq : w i ^ 2 = 1 := by
    rw [dotProduct, Finset.sum_eq_single i (fun k _ hk => by rw [hZero' k hk, zero_mul])
      (fun h => (h (Finset.mem_univ i)).elim), ← pow_two] at hw
    exact hw
  rcases (sq_eq_sq_iff_eq_or_eq_neg (b := (1 : ℝ))).mp (by simpa using hwSq) with hi | hi
  · refine ⟨g, hg, ?_⟩
    funext k
    change w k = (Pi.single i (1 : ℝ) : ι → ℝ) k
    by_cases hk : k = i
    · subst k
      simpa using hi
    · simp [hk, hZero' k hk]
  · let z : Circle := ⟨-1, mem_sphere_zero_iff_norm.mpr (by simp)⟩
    let u := planeCircle i j hij z
    refine ⟨u * g, H.mul_mem (hH i j hij z) hg, ?_⟩
    funext k
    change (((u : Matrix ι ι ℝ) * G) *ᵥ v) k = (Pi.single i (1 : ℝ) : ι → ℝ) k
    rw [← Matrix.mulVec_mulVec]
    change (planeMatrix i j hij (z : ℂ).re (z : ℂ).im *ᵥ w) k =
      (Pi.single i (1 : ℝ) : ι → ℝ) k
    have hc : (z : ℂ).re = -1 := by simp [z]
    have hs : (z : ℂ).im = 0 := by simp [z]
    rw [hc, hs, plane_mulVec]
    by_cases hki : k = i
    · subst k
      simp [hi]
    · by_cases hkj : k = j
      · subst k
        simp [hij.symm, hZero' j hij.symm]
      · simp [hki, hkj, hZero' k hki]

private theorem fixed_column_fixed_row (A : Matrix ι ι ℝ) (hA : Aᵀ * A = 1)
    (i : ι) (hc : ∀ k, A k i = (1 : Matrix ι ι ℝ) k i) :
    ∀ k, A i k = (1 : Matrix ι ι ℝ) i k := by
  intro k
  have hk := congrArg (fun M : Matrix ι ι ℝ => M i k) hA
  simpa [Matrix.mul_apply, hc, Matrix.one_apply, ite_mul, Finset.sum_ite_eq,
    eq_comm] using hk

private def pivotSplit (i : ι) :
    {a : ι // a = i} ⊕ {a : ι // a ≠ i} ≃ ι :=
  Equiv.sumCompl (fun a => a = i)

private theorem split_fixed_pivot (A : Matrix ι ι ℝ) (hA : Aᵀ * A = 1)
    (i : ι) (hc : ∀ k, A k i = (1 : Matrix ι ι ℝ) k i) :
    Matrix.reindex (pivotSplit i).symm (pivotSplit i).symm A =
      Matrix.fromBlocks 1 0 0
        (A.submatrix (Subtype.val : {a : ι // a ≠ i} → ι) Subtype.val) := by
  have hr := fixed_column_fixed_row A hA i hc
  ext (x | x) (y | y)
  · have hx := x.2
    have hy := y.2
    change A x.1 y.1 = _
    simp [hx, hy, hc, Matrix.one_apply, Subtype.ext_iff]
  · have hx := x.2
    change A x.1 y.1 = 0
    simp [hx, hr, y.2.symm]
  · have hy := y.2
    change A x.1 y.1 = 0
    simp [hy, hc, x.2]
  · rfl

private def pivotMatrix (i : ι) (B : Matrix {a : ι // a ≠ i} {a : ι // a ≠ i} ℝ) :
    Matrix ι ι ℝ :=
  Matrix.reindex (pivotSplit i) (pivotSplit i) (Matrix.fromBlocks 1 0 0 B)

private def pivotEmbed (i : ι) :
    Matrix.specialOrthogonalGroup {a : ι // a ≠ i} ℝ →*
      Matrix.specialOrthogonalGroup ι ℝ where
  toFun B := ⟨pivotMatrix i B.1, by
    have h := Matrix.mem_specialOrthogonalGroup_iff.mp B.2
    have hOrth := (Matrix.mem_orthogonalGroup_iff' _ ℝ).mp h.1
    refine Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨?_, ?_⟩
    · apply (Matrix.mem_orthogonalGroup_iff' ι ℝ).mpr
      simp only [pivotMatrix, Matrix.transpose_reindex, Matrix.fromBlocks_transpose,
        transpose_zero, transpose_one]
      let e := Matrix.reindexAlgEquiv ℝ ℝ (pivotSplit i)
      change e (fromBlocks 1 0 0 (B.1)ᵀ) * e (fromBlocks 1 0 0 B.1) = 1
      rw [← map_mul, Matrix.fromBlocks_multiply]
      simp [hOrth]
    · simp [pivotMatrix, h.2]⟩
  map_one' := Subtype.ext (by simp [pivotMatrix])
  map_mul' A B := Subtype.ext (by
    let e := Matrix.reindexAlgEquiv ℝ ℝ (pivotSplit i)
    change e (fromBlocks 1 0 0 (A.1 * B.1)) =
      e (fromBlocks 1 0 0 A.1) * e (fromBlocks 1 0 0 B.1)
    rw [← map_mul, Matrix.fromBlocks_multiply]
    simp)

private theorem pivotEmbed_plane (i : ι) (x y : {a : ι // a ≠ i}) (hxy : x ≠ y) (z : Circle) :
    pivotEmbed i (planeCircle x y hxy z) =
      planeCircle x.1 y.1 (fun e => hxy (Subtype.ext e)) z := by
  apply Subtype.ext
  ext a b
  obtain ⟨a, rfl⟩ := (pivotSplit i).surjective a
  obtain ⟨b, rfl⟩ := (pivotSplit i).surjective b
  change (fromBlocks 1 0 0 (planeMatrix x y hxy (z : ℂ).re (z : ℂ).im))
      ((pivotSplit i).symm (pivotSplit i a)) ((pivotSplit i).symm (pivotSplit i b)) =
    planeMatrix x.1 y.1 (fun e => hxy (Subtype.ext e)) (z : ℂ).re (z : ℂ).im
      (pivotSplit i a) (pivotSplit i b)
  simp only [Equiv.symm_apply_apply]
  rcases a with a | a <;> rcases b with b | b
  · change (1 : Matrix {a : ι // a = i} {a : ι // a = i} ℝ) a b =
      planeMatrix x.1 y.1 _ (z : ℂ).re (z : ℂ).im a.1 b.1
    simp [planeMatrix_apply, a.2, b.2, x.2.symm, y.2.symm, Matrix.one_apply, Subtype.ext_iff]
  · change 0 = planeMatrix x.1 y.1 _ (z : ℂ).re (z : ℂ).im a.1 b.1
    simp [planeMatrix_apply, a.2, x.2.symm, y.2.symm, b.2.symm]
  · change 0 = planeMatrix x.1 y.1 _ (z : ℂ).re (z : ℂ).im a.1 b.1
    by_cases hax : a.1 = x.1 <;> by_cases hay : a.1 = y.1 <;>
      simp [planeMatrix_apply, b.2, x.2.symm, y.2.symm, a.2, hax, hay]
  · change planeMatrix x y hxy (z : ℂ).re (z : ℂ).im a b =
      planeMatrix x.1 y.1 _ (z : ℂ).re (z : ℂ).im a.1 b.1
    simp only [planeMatrix_apply, Subtype.ext_iff]

private theorem exists_pivotEmbed_of_fixed_column (A : Matrix.specialOrthogonalGroup ι ℝ)
    (i : ι) (hc : ∀ k, (A : Matrix ι ι ℝ) k i = (1 : Matrix ι ι ℝ) k i) :
    ∃ B, pivotEmbed i B = A := by
  have h := Matrix.mem_specialOrthogonalGroup_iff.mp A.2
  have hOrth := (Matrix.mem_orthogonalGroup_iff' _ ℝ).mp h.1
  let B : Matrix {a : ι // a ≠ i} {a : ι // a ≠ i} ℝ :=
    (A : Matrix ι ι ℝ).submatrix Subtype.val Subtype.val
  have hEq : A.1 = pivotMatrix i B := by
    let e := Matrix.reindexAlgEquiv ℝ ℝ (pivotSplit i).symm
    apply e.injective
    change e A.1 = e (e.symm (fromBlocks 1 0 0 B))
    rw [AlgEquiv.apply_symm_apply]
    exact split_fixed_pivot A.1 hOrth i hc
  have hBOrth : Bᵀ * B = 1 := by
    rw [hEq] at hOrth
    simp only [pivotMatrix, Matrix.transpose_reindex, Matrix.fromBlocks_transpose,
      transpose_zero, transpose_one] at hOrth
    let e := Matrix.reindexAlgEquiv ℝ ℝ (pivotSplit i)
    change e (fromBlocks 1 0 0 Bᵀ) * e (fromBlocks 1 0 0 B) = 1 at hOrth
    rw [← map_mul, Matrix.fromBlocks_multiply, ← e.map_one] at hOrth
    have hSmall := congrArg Matrix.toBlocks₂₂ (e.injective hOrth)
    have hOne : Matrix.toBlocks₂₂ (1 : Matrix
        ({a : ι // a = i} ⊕ {a : ι // a ≠ i}) ({a : ι // a = i} ⊕ {a : ι // a ≠ i}) ℝ) = 1 := by
      ext x y
      simp [Matrix.toBlocks₂₂, Matrix.one_apply]
    simpa [hOne] using hSmall
  have hBDet : B.det = 1 := by simpa [hEq, pivotMatrix] using h.2
  refine ⟨⟨B, Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨(Matrix.mem_orthogonalGroup_iff' _ ℝ).mpr hBOrth, hBDet⟩⟩, ?_⟩
  exact Subtype.ext hEq.symm

universe u

private theorem coordinate_rotations_generate {ι : Type u} [DecidableEq ι] [Fintype ι]
    (H : Subgroup (Matrix.specialOrthogonalGroup ι ℝ))
    (hH : ∀ (i j : ι) (h : i ≠ j) (z : Circle), planeCircle i j h z ∈ H) : H = ⊤ := by
  classical
  suffices aux : ∀ n (κ : Type u) [DecidableEq κ] [Fintype κ], Fintype.card κ = n →
      ∀ K : Subgroup (Matrix.specialOrthogonalGroup κ ℝ),
        (∀ (i j : κ) (h : i ≠ j) (z : Circle), planeCircle i j h z ∈ K) → K = ⊤ by
    exact aux _ ι rfl H hH
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro κ _ _ hn K hK
    apply top_unique
    intro A _
    classical
    by_cases hNonempty : Nonempty κ
    · let i := Classical.choice hNonempty
      by_cases hOther : ∃ j, i ≠ j
      · obtain ⟨j, hij⟩ := hOther
        let v : κ → ℝ := fun k => (A : Matrix κ κ ℝ) k i
        have hOrth := (Matrix.mem_orthogonalGroup_iff' κ ℝ).mp
          (Matrix.mem_specialOrthogonalGroup_iff.mp A.2).1
        have hv : v ⬝ᵥ v = 1 := by
          have hv' := congrArg (fun M : Matrix κ κ ℝ => M i i) hOrth
          simpa [v, Matrix.mul_apply, dotProduct] using hv'
        obtain ⟨g, hg, hgEq⟩ := exists_rotation_product_to_axis K hK i j hij v hv
        have hFixed (k : κ) : ((g * A : Matrix.specialOrthogonalGroup κ ℝ) : Matrix κ κ ℝ) k i =
            (1 : Matrix κ κ ℝ) k i := by
          have hk := congrFun hgEq k
          change ((g : Matrix κ κ ℝ) * (A : Matrix κ κ ℝ)) k i = _
          simpa [v, Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.one_apply] using hk
        obtain ⟨B, hB⟩ := exists_pivotEmbed_of_fixed_column (g * A) i hFixed
        let K' := K.comap (pivotEmbed i)
        have hK' (a b : {a : κ // a ≠ i}) (hab : a ≠ b) (z : Circle) :
            planeCircle a b hab z ∈ K' := by
          change pivotEmbed i (planeCircle a b hab z) ∈ K
          rw [pivotEmbed_plane]
          exact hK _ _ _ _
        have hlt : Fintype.card {a : κ // a ≠ i} < n := by
          rw [← hn]
          exact Fintype.card_subtype_lt (x := i) (not_not.mpr rfl)
        have hMem : B ∈ K' := by
          rw [ih _ hlt _ rfl K' hK']
          exact Subgroup.mem_top B
        change pivotEmbed i B ∈ K at hMem
        rw [hB] at hMem
        simpa only [← mul_assoc, inv_mul_cancel, one_mul] using K.mul_mem (K.inv_mem hg) hMem
      · have hOnly (k : κ) : k = i := by
          by_contra hne
          exact hOther ⟨k, fun e => hne e.symm⟩
        let _ : Unique κ := ⟨⟨i⟩, hOnly⟩
        have hA := (Matrix.mem_specialOrthogonalGroup_iff.mp A.2).2
        have hOne : A = 1 := Subtype.ext (by
          ext a b
          rw [hOnly a, hOnly b]
          simpa [Matrix.det_unique, hOnly (default : κ)] using hA)
        simpa only [hOne] using K.one_mem
    · let _ : IsEmpty κ := not_nonempty_iff.mp hNonempty
      have hOne : A = 1 := Subtype.ext (by ext a b; exact isEmptyElim a)
      simpa only [hOne] using K.one_mem

end GivensElimination

private def affineExtensionGenerators (R : Matrix.specialOrthogonalGroup Cell ℚ) :
    Set (Matrix.specialOrthogonalGroup Cell ℝ) :=
  insert (liftSO R)
    (Set.range fun ab : {p : Cell × Cell // FullSupport p.1} => affineSO ab.1.1 ab.1.2 ab.2)

/-- The original invertible affine operators and one rational operator have dense
subgroup closure in the real special orthogonal group in the entrywise topology. -/
def DenseAffineExtension (R : Matrix.specialOrthogonalGroup Cell ℚ) : Prop :=
  Dense ((Subgroup.closure (affineExtensionGenerators R)) :
    Set (Matrix.specialOrthogonalGroup Cell ℝ))

private theorem rational_seed_dense : DenseAffineExtension rationalSeed := by
  let S := affineExtensionGenerators rationalSeed
  let H := Subgroup.closure S
  change Dense (H : Set (Matrix.specialOrthogonalGroup Cell ℝ))
  have haff (a b : Cell) (ha : FullSupport a) : affineSO a b ha ∈ H :=
    Subgroup.subset_closure (Set.mem_insert_of_mem _ ⟨⟨(a, b), ha⟩, rfl⟩)
  have hSeed : liftSO rationalSeed ∈ H := Subgroup.subset_closure (Set.mem_insert _ _)
  have hTop := coordinate_rotations_generate H.topologicalClosure
    (all_plane_circles_in_closure H haff hSeed)
  rw [dense_iff_closure_eq, ← Subgroup.topologicalClosure_coe, hTop]
  rfl

private def permutationSO : Subgroup (Matrix.specialOrthogonalGroup Cell ℝ) where
  carrier := {A | ∃ σ : Equiv.Perm Cell, (A : Matrix Cell Cell ℝ) = (σ⁻¹).permMatrix ℝ}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := by
    rintro A B ⟨σ, hσ⟩ ⟨τ, hτ⟩
    refine ⟨σ * τ, ?_⟩
    change (A : Matrix Cell Cell ℝ) * (B : Matrix Cell Cell ℝ) = ((σ * τ)⁻¹).permMatrix ℝ
    rw [hσ, hτ, _root_.mul_inv_rev, Matrix.permMatrix_mul]
  inv_mem' := by
    rintro A ⟨σ, hσ⟩
    refine ⟨σ⁻¹, ?_⟩
    change (A : Matrix Cell Cell ℝ)ᵀ = ((σ⁻¹)⁻¹).permMatrix ℝ
    rw [hσ, Matrix.transpose_permMatrix]

private theorem identity_extension_not_dense : ¬ DenseAffineExtension 1 := by
  have hClosed : IsClosed (permutationSO : Set (Matrix.specialOrthogonalGroup Cell ℝ)) := by
    have hSet : (permutationSO : Set (Matrix.specialOrthogonalGroup Cell ℝ)) =
        Subtype.val ⁻¹' Set.range (fun σ : Equiv.Perm Cell => (σ⁻¹).permMatrix ℝ) := by
      ext A
      exact exists_congr (fun _ => eq_comm)
    rw [hSet]
    exact (Set.finite_range _).isClosed.preimage continuous_subtype_val
  have hInclusion : affineExtensionGenerators 1 ⊆ permutationSO := by
    rintro A (rfl | ⟨⟨⟨a, b⟩, ha⟩, rfl⟩)
    · have hOne : liftSO (1 : Matrix.specialOrthogonalGroup Cell ℚ) = 1 :=
        Subtype.ext (Matrix.map_one (Rat.castHom ℝ) (map_zero _) (map_one _))
      rw [hOne]
      exact permutationSO.one_mem
    · obtain ⟨σ, hp⟩ := forward_affine_permutation a b ha
      refine ⟨σ, ?_⟩
      change (forwardAffine a b).map (Rat.castHom ℝ) = _
      rw [hp, cast_permMatrix]
  intro hd
  obtain ⟨σ, hσ⟩ := closure_minimal ((Subgroup.closure_le permutationSO).mpr hInclusion) hClosed
    (hd (liftSO rationalSeed))
  have he : (liftSO rationalSeed : Matrix Cell Cell ℝ) cellZero cellZero = 3 / 5 := by
    change (Rat.castHom ℝ)
      (planeMatrix cellZero cellOne cellZero_ne_cellOne (3 / 5) (4 / 5) cellZero cellZero) = _
    norm_num [planeMatrix_apply]
  have hEntry := congrArg (fun A : Matrix Cell Cell ℝ => A cellZero cellZero) hσ
  rw [he] at hEntry
  simp only [PEquiv.toMatrix_toPEquiv_eq, Matrix.submatrix_apply, id_eq, Matrix.one_apply] at hEntry
  split_ifs at hEntry <;> norm_num at hEntry

/-- One rational special orthogonal matrix suffices for dense subgroup generation
with the original invertible affine operators. The identity addition fails. -/
theorem rational_rotation_affine_generates_dense :
    (∃ R : Matrix.specialOrthogonalGroup Cell ℚ, DenseAffineExtension R) ∧
      ¬ DenseAffineExtension 1 :=
  ⟨⟨rationalSeed, rational_seed_dense⟩, identity_extension_not_dense⟩

end D5.S3.Quantum.Algebra.AffineWalsh
