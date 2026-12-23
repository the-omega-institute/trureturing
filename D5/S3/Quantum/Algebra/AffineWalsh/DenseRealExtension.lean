/- GID: D5/S3/Quantum/Algebra/AffineWalsh/DenseRealExtension
   generality: I
   mirror-B: D5/B/S3/Quantum/Algebra/AffineWalsh/DenseRealExtension
   mirror-E: none(waiver:exact-coordinate-rotation-generation)
   anchors: []
   utility: none
   digest: Real coordinate-plane rotations from a rational rotation and the affine action. -/

import D5.S3.Quantum.Algebra.AffineWalsh.RationalExtension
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

private abbrev axisState (x : Fin 4) : Cell := (x, 0, 0)

private theorem axis_pair (x y : Fin 4) (h : x ≠ y) :
    ∃ a b : Fin 4, a ≠ 0 ∧
      forwardAffine (a, 1, 1) (b, 0, 0) (axisState x) (axisState 0) = 1 ∧
      forwardAffine (a, 1, 1) (b, 0, 0) (axisState y) (axisState 1) = 1 := by
  revert x y
  decide +kernel

private theorem affine_ordered_pair (x y : Cell) (h : x.1 ≠ y.1 ∧ x.2.1 ≠ y.2.1 ∧ x.2.2 ≠ y.2.2) :
    ∃ a b : Cell, FullSupport a ∧
      forwardAffine a b x (0, 0, 0) = 1 ∧
      forwardAffine a b y (1, 1, 1) = 1 := by
  rcases x with ⟨x₁, x₂, x₃⟩
  rcases y with ⟨y₁, y₂, y₃⟩
  obtain ⟨a₁, b₁, ha₁, hx₁, hy₁⟩ := axis_pair _ _ h.1
  obtain ⟨a₂, b₂, ha₂, hx₂, hy₂⟩ := axis_pair _ _ h.2.1
  obtain ⟨a₃, b₃, ha₃, hx₃, hy₃⟩ := axis_pair _ _ h.2.2
  refine ⟨(a₁, a₂, a₃), (b₁, b₂, b₃), ⟨ha₁, ha₂, ha₃⟩, ?_, ?_⟩
  all_goals
    simp only [forwardAffine, Matrix.of_apply, axisState, ite_eq_iff,
      Prod.mk.injEq, eq_self, and_true, zero_ne_one, and_false, or_false] at hx₁ hy₁ hx₂ hy₂ hx₃ hy₃ ⊢
  · exact ⟨hx₁.1, hx₂.1, hx₃.1⟩
  · exact ⟨hy₁.1, hy₂.1, hy₃.1⟩

open scoped Kronecker Matrix

private def axisMatrix (a b : Fin 4) : Matrix (Fin 4) (Fin 4) ℚ :=
  (forwardAffine (a, 1, 1) (b, 0, 0)).submatrix axisState axisState

private theorem axis_orthogonal (a b : Fin 4) (ha : a ≠ 0) :
    (axisMatrix a b)ᵀ * axisMatrix a b = 1 := by
  revert a b
  decide +kernel

private theorem axis_det (a b : Fin 4) (ha : a ≠ 0) : (axisMatrix a b).det = 1 := by
  revert a b
  decide +kernel

private theorem forward_factor (a b : Cell) :
    forwardAffine a b =
      axisMatrix a.1 b.1 ⊗ₖ (axisMatrix a.2.1 b.2.1 ⊗ₖ axisMatrix a.2.2 b.2.2) := by
  ext ⟨i₁, i₂, i₃⟩ ⟨j₁, j₂, j₃⟩
  simp only [axisMatrix, Matrix.submatrix_apply, axisState, Matrix.kronecker_apply,
    forwardAffine, Matrix.of_apply, Prod.mk.injEq]
  have hIte (p q r : Prop) [Decidable p] [Decidable q] [Decidable r] :
      (if p ∧ q ∧ r then (1 : ℚ) else 0) =
        (if p ∧ (0 : Fin 4) = 0 ∧ (0 : Fin 4) = 0 then 1 else 0) *
          ((if q ∧ (0 : Fin 4) = 0 ∧ (0 : Fin 4) = 0 then 1 else 0) *
            (if r ∧ (0 : Fin 4) = 0 ∧ (0 : Fin 4) = 0 then 1 else 0)) := by
    by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;> simp [hp, hq, hr]
  exact hIte _ _ _

private theorem forward_affine_orthogonal (a b : Cell) (ha : FullSupport a) :
    (forwardAffine a b)ᵀ * forwardAffine a b = 1 ∧ (forwardAffine a b).det = 1 := by
  rw [forward_factor]
  constructor
  · simp [← Matrix.kroneckerMap_transpose, ← Matrix.mul_kronecker_mul,
      axis_orthogonal _ _ ha.1, axis_orthogonal _ _ ha.2.1, axis_orthogonal _ _ ha.2.2]
  · simp [Matrix.det_kronecker, axis_det _ _ ha.1, axis_det _ _ ha.2.1, axis_det _ _ ha.2.2]

private theorem axis_permutation (a b : Fin 4) (ha : a ≠ 0) :
    ∃ σ : Equiv.Perm (Fin 4), axisMatrix a b = σ.permMatrix ℚ := by
  revert a b
  decide +kernel

private theorem permMatrix_kron {α β : Type*} [DecidableEq α] [DecidableEq β]
    (σ : Equiv.Perm α) (τ : Equiv.Perm β) :
    σ.permMatrix ℚ ⊗ₖ τ.permMatrix ℚ = Equiv.Perm.permMatrix ℚ (Equiv.prodCongr σ τ) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.kronecker_apply, PEquiv.toMatrix_toPEquiv_eq, Matrix.submatrix_apply, id_eq,
    Matrix.one_apply, Equiv.prodCongr_apply]
  split_ifs <;> simp_all

private theorem forward_affine_permutation (a b : Cell) (ha : FullSupport a) :
    ∃ σ : Equiv.Perm Cell, forwardAffine a b = (σ⁻¹).permMatrix ℚ := by
  obtain ⟨σ, hσ⟩ := axis_permutation a.1 b.1 ha.1
  obtain ⟨τ, hτ⟩ := axis_permutation a.2.1 b.2.1 ha.2.1
  obtain ⟨υ, hυ⟩ := axis_permutation a.2.2 b.2.2 ha.2.2
  refine ⟨(Equiv.prodCongr σ (Equiv.prodCongr τ υ))⁻¹, ?_⟩
  simp [forward_factor, hσ, hτ, hυ, permMatrix_kron]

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

private theorem axis_has_middle (x y : Fin 4) : ∃ z : Fin 4, x ≠ z ∧ z ≠ y := by
  revert x y
  decide +kernel

private theorem cell_has_middle (x y : Cell) :
    ∃ z : Cell, CoordinateDifferent x z ∧ CoordinateDifferent z y := by
  obtain ⟨z₁, hx₁, hy₁⟩ := axis_has_middle x.1 y.1
  obtain ⟨z₂, hx₂, hy₂⟩ := axis_has_middle x.2.1 y.2.1
  obtain ⟨z₃, hx₃, hy₃⟩ := axis_has_middle x.2.2 y.2.2
  exact ⟨(z₁, z₂, z₃), ⟨hx₁, hx₂, hx₃⟩, ⟨hy₁, hy₂, hy₃⟩⟩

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

end D5.S3.Quantum.Algebra.AffineWalsh
