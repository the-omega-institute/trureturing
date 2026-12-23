/- GID: D5/S3/Quantum/Algebra/AffineWalsh/RationalExtension
   generality: I
   mirror-B: D5/B/S3/Quantum/Algebra/AffineWalsh/RationalExtension
   mirror-E: none(waiver:exact-rational-matrix-algebra)
   anchors: []
   utility: none
   digest: The rational Walsh image of coordinatewise affine maps and its quarter-turn extension. -/

import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Algebra.Field.Rat

/-! The affine action uses the digit order `0, 1, u, 1 + u` in the field
with `u² = u + 1`. Matrix entries place the target index first. -/

namespace D5.S3.Quantum.Algebra.AffineWalsh

open Matrix
open scoped BigOperators Kronecker Matrix

private abbrev Axis := Fin 4

private def fieldAdd : Matrix Axis Axis Axis :=
  !![0, 1, 2, 3;
     1, 0, 3, 2;
     2, 3, 0, 1;
     3, 2, 1, 0]

private def fieldMul : Matrix Axis Axis Axis :=
  !![0, 0, 0, 0;
     0, 1, 2, 3;
     0, 2, 3, 1;
     0, 3, 1, 2]

private def fieldInv : Axis → Axis := ![0, 1, 3, 2]

private def affineAxis (a b : Axis) : Matrix Axis Axis ℚ :=
  Matrix.of fun x y => if x = fieldAdd (fieldMul a y) b then 1 else 0

private def axisWalsh : Matrix Axis Axis ℚ :=
  (1 / 2 : ℚ) • !![1, 1, 1, 1;
                    1, 1, -1, -1;
                    1, -1, -1, 1;
                    1, -1, 1, -1]

private def axisInWalsh (a b : Axis) : Matrix Axis Axis ℚ :=
  axisWalshᵀ * affineAxis a b * axisWalsh

private theorem axisWalsh_orthogonal : axisWalshᵀ * axisWalsh = 1 := by
  decide +kernel

private theorem axis_projections (t : Axis) :
    ∑ b : Axis, (axisWalsh b t / 2) • axisInWalsh 1 b = Matrix.single t t 1 := by
  revert t
  decide +kernel

private theorem axis_multiplier (s t : Axis) (hs : s ≠ 0) (ht : t ≠ 0) :
    Matrix.single s s 1 * axisInWalsh (fieldMul t (fieldInv s)) 0 * Matrix.single t t 1 =
      Matrix.single s t 1 := by
  revert s t
  decide +kernel

private theorem axis_reset (s : Axis) :
    Matrix.single s s 1 * axisInWalsh 0 0 * Matrix.single 0 0 1 = Matrix.single s 0 1 := by
  revert s
  decide +kernel

private theorem axis_excludes_constant (a b t : Axis) (ht : t ≠ 0) :
    axisInWalsh a b 0 t = 0 := by
  revert a b t
  decide +kernel

private theorem axis_identity : axisInWalsh 1 0 = 1 := by
  decide +kernel

private def axisGenerators : Set (Matrix Axis Axis ℚ) :=
  Set.range fun ab : Axis × Axis => axisInWalsh ab.1 ab.2

private theorem axis_generator_mem (a b : Axis) :
    axisInWalsh a b ∈ Algebra.adjoin ℚ axisGenerators :=
  Algebra.subset_adjoin ⟨(a, b), rfl⟩

private theorem axis_single_mem (s t : Axis) (hsupport : s = 0 → t = 0) :
    Matrix.single s t 1 ∈ Algebra.adjoin ℚ axisGenerators := by
  let A := Algebra.adjoin ℚ axisGenerators
  have proj (i : Axis) : Matrix.single i i 1 ∈ A := by
    rw [← axis_projections i]
    exact A.sum_mem fun b _ => A.smul_mem (axis_generator_mem 1 b) _
  by_cases ht : t = 0
  · subst t
    rw [← axis_reset s]
    exact A.mul_mem (A.mul_mem (proj s) (axis_generator_mem 0 0)) (proj 0)
  · have hs : s ≠ 0 := fun hz => ht (hsupport hz)
    rw [← axis_multiplier s t hs ht]
    exact A.mul_mem (A.mul_mem (proj s) (axis_generator_mem _ _)) (proj t)

private theorem kronecker_mem_adjoin {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {S : Set (Matrix ι ι ℚ)} {T : Set (Matrix κ κ ℚ)}
    (hS : 1 ∈ S) (hT : 1 ∈ T) {X : Matrix ι ι ℚ} {Y : Matrix κ κ ℚ}
    (hX : X ∈ Algebra.adjoin ℚ S) (hY : Y ∈ Algebra.adjoin ℚ T) :
    X ⊗ₖ Y ∈ Algebra.adjoin ℚ (Set.image2 (· ⊗ₖ ·) S T) := by
  let B := Algebra.adjoin ℚ (Set.image2 (· ⊗ₖ ·) S T)
  have left : X ⊗ₖ (1 : Matrix κ κ ℚ) ∈ B := by
    let f : Matrix ι ι ℚ →ₗ[ℚ] Matrix (ι × κ) (ι × κ) ℚ :=
      (Matrix.kroneckerBilinear (R := ℚ) (α := ℚ)).flip (1 : Matrix κ κ ℚ)
    have hf (A C : Matrix ι ι ℚ) : f (A * C) = f A * f C := by
      change (A * C) ⊗ₖ (1 : Matrix κ κ ℚ) = (A ⊗ₖ (1 : Matrix κ κ ℚ)) * (C ⊗ₖ 1)
      rw [← Matrix.mul_kronecker_mul, mul_one]
    have incl : f '' (S ∪ {1}) ⊆ Set.image2 (· ⊗ₖ ·) S T := by
      rintro _ ⟨a, ha, rfl⟩
      rw [Set.union_eq_left.mpr (Set.singleton_subset_iff.mpr hS)] at ha
      exact Set.mem_image2_of_mem ha hT
    exact Algebra.adjoin_mono incl (Algebra.mem_adjoin_of_map_mul ℚ hf hX)
  have right : (1 : Matrix ι ι ℚ) ⊗ₖ Y ∈ B := by
    let f : Matrix κ κ ℚ →ₗ[ℚ] Matrix (ι × κ) (ι × κ) ℚ :=
      Matrix.kroneckerBilinear (R := ℚ) (α := ℚ) (1 : Matrix ι ι ℚ)
    have hf (A C : Matrix κ κ ℚ) : f (A * C) = f A * f C := by
      change (1 : Matrix ι ι ℚ) ⊗ₖ (A * C) = (1 ⊗ₖ A) * ((1 : Matrix ι ι ℚ) ⊗ₖ C)
      rw [← Matrix.mul_kronecker_mul, mul_one]
    have incl : f '' (T ∪ {1}) ⊆ Set.image2 (· ⊗ₖ ·) S T := by
      rintro _ ⟨a, ha, rfl⟩
      rw [Set.union_eq_left.mpr (Set.singleton_subset_iff.mpr hT)] at ha
      exact Set.mem_image2_of_mem hS ha
    have h := Algebra.mem_adjoin_of_map_mul ℚ hf hY
    exact Algebra.adjoin_mono incl h
  have h := B.mul_mem left right
  rwa [← Matrix.mul_kronecker_mul, mul_one, one_mul] at h

/-- The cell has three independently encoded four-element coordinates. -/
abbrev Cell := Fin 4 × Fin 4 × Fin 4

/-- Square rational matrices on the cell in either coordinate basis. -/
abbrev CellMatrix := Matrix Cell Cell ℚ

private def walshGenerators : Set CellMatrix :=
  Set.image2 (· ⊗ₖ ·) axisGenerators (Set.image2 (· ⊗ₖ ·) axisGenerators axisGenerators)

/-- In Walsh coordinates, every nonzero input coordinate must stay in the output support. -/
def SupportIncluded (s t : Cell) : Prop :=
  (s.1 = 0 → t.1 = 0) ∧ (s.2.1 = 0 → t.2.1 = 0) ∧ (s.2.2 = 0 → t.2.2 = 0)

private theorem walsh_single_mem {s t : Cell} (h : SupportIncluded s t) :
    Matrix.single s t 1 ∈ Algebra.adjoin ℚ walshGenerators := by
  have hOne : (1 : Matrix Axis Axis ℚ) ∈ axisGenerators :=
    ⟨(1, 0), axis_identity⟩
  have hOnePair : (1 : Matrix (Axis × Axis) (Axis × Axis) ℚ) ∈
      Set.image2 (· ⊗ₖ ·) axisGenerators axisGenerators := by
    rw [← Matrix.one_kronecker_one]
    exact Set.mem_image2_of_mem hOne hOne
  obtain ⟨s₁, s₂, s₃⟩ := s
  obtain ⟨t₁, t₂, t₃⟩ := t
  obtain ⟨h₁, h₂, h₃⟩ := h
  have hPair := kronecker_mem_adjoin hOne hOne (axis_single_mem s₂ t₂ h₂)
    (axis_single_mem s₃ t₃ h₃)
  have hCell := kronecker_mem_adjoin hOne hOnePair (axis_single_mem s₁ t₁ h₁) hPair
  rw [Matrix.kroneckerMap_single_single s₂ t₂ s₃ t₃ (· * ·) zero_mul mul_zero 1 1,
    Matrix.kroneckerMap_single_single s₁ t₁ (s₂, s₃) (t₂, t₃) (· * ·) zero_mul mul_zero 1
      (1 * 1)] at hCell
  simpa only [mul_one, walshGenerators] using hCell

private def supportSubalgebra : Subalgebra ℚ CellMatrix where
  carrier := {M | ∀ i j, ¬ SupportIncluded i j → M i j = 0}
  add_mem' hM hN i j hij := by simp [hM i j hij, hN i j hij]
  mul_mem' hM hN i j hij := by
    classical
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hik : SupportIncluded i k
    · have hkj : ¬ SupportIncluded k j := fun hkj => hij
        ⟨hkj.1 ∘ hik.1, hkj.2.1 ∘ hik.2.1, hkj.2.2 ∘ hik.2.2⟩
      simp [hN k j hkj]
    · simp [hM i k hik]
  algebraMap_mem' r i j hij := by
    have hne : i ≠ j := fun he => hij (he ▸ ⟨id, id, id⟩)
    rw [Algebra.algebraMap_eq_smul_one]
    simp [hne]

private theorem axis_of_support_violation (u v a b : Axis) (h : ¬ (u = 0 → v = 0)) :
    axisInWalsh a b u v = 0 := by
  have hu : u = 0 := by
    by_contra hne
    exact h fun he => (hne he).elim
  have hv : v ≠ 0 := fun he => h fun _ => he
  subst u
  exact axis_excludes_constant a b v hv

private theorem walsh_algebra_support : Algebra.adjoin ℚ walshGenerators ≤ supportSubalgebra := by
  classical
  apply Algebra.adjoin_le
  rintro _ ⟨A, ⟨⟨a₁, b₁⟩, rfl⟩, BC, ⟨B, ⟨⟨a₂, b₂⟩, rfl⟩, C, ⟨⟨a₃, b₃⟩, rfl⟩, rfl⟩, rfl⟩
  rintro ⟨s₁, s₂, s₃⟩ ⟨t₁, t₂, t₃⟩ h
  change axisInWalsh a₁ b₁ s₁ t₁ *
    (axisInWalsh a₂ b₂ s₂ t₂ * axisInWalsh a₃ b₃ s₃ t₃) = 0
  by_cases h₁ : s₁ = 0 → t₁ = 0
  · by_cases h₂ : s₂ = 0 → t₂ = 0
    · have h₃ : ¬ (s₃ = 0 → t₃ = 0) := fun h₃ => h ⟨h₁, h₂, h₃⟩
      simp [axis_of_support_violation _ _ _ _ h₃]
    · simp [axis_of_support_violation _ _ _ _ h₂]
  · simp [axis_of_support_violation _ _ _ _ h₁]

private def constantCell : Cell := (0, 0, 0)

/-- All three Walsh factors are nonconstant. -/
def FullSupport (h : Cell) : Prop := h.1 ≠ 0 ∧ h.2.1 ≠ 0 ∧ h.2.2 ≠ 0

private def quarterSign (h : Cell) (i : Cell) : ℚ := if i = h then -1 else 1

/-- The signed swap of the constant coordinate and `h`, fixing the other Walsh coordinates. -/
def quarterTurn (h : Cell) : CellMatrix :=
  Matrix.diagonal (quarterSign h) * (Equiv.swap constantCell h).permMatrix ℚ

private theorem quarterTurn_coeff {h : Cell} (hne : constantCell ≠ h) :
    quarterTurn h constantCell h = 1 := by
  simp [quarterTurn, quarterSign, Matrix.diagonal_mul, PEquiv.toMatrix_toPEquiv_eq, hne,
    Matrix.one_apply]

private theorem quarterTurn_orthogonal (h : Cell) : (quarterTurn h)ᵀ * quarterTurn h = 1 := by
  let D : CellMatrix := Matrix.diagonal (quarterSign h)
  let P : CellMatrix := (Equiv.swap constantCell h).permMatrix ℚ
  have hD : D * D = 1 := by
    rw [show D = Matrix.diagonal (quarterSign h) from rfl, diagonal_mul_diagonal,
      ← diagonal_one]
    congr 1
    funext i
    by_cases hi : i = h <;> simp [quarterSign, hi]
  have hP : Pᵀ * P = 1 := by
    change ((Equiv.swap constantCell h).permMatrix ℚ)ᵀ *
      (Equiv.swap constantCell h).permMatrix ℚ = 1
    rw [transpose_permMatrix, ← permMatrix_mul, mul_inv_cancel, permMatrix_one]
  change (D * P)ᵀ * (D * P) = 1
  have hDt : Dᵀ = D := by
    ext i j
    by_cases hij : i = j <;> simp [D, Matrix.transpose_apply, hij, eq_comm]
  rw [transpose_mul, hDt]
  calc
    Pᵀ * D * (D * P) = Pᵀ * (D * D) * P := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hD, mul_one, hP]

private theorem quarterTurn_det {h : Cell} (hne : constantCell ≠ h) : (quarterTurn h).det = 1 := by
  rw [quarterTurn, det_mul, det_diagonal, det_permutation, Equiv.Perm.sign_swap hne]
  have hprod : ∏ i, quarterSign h i = -1 := by
    simp [quarterSign]
  rw [hprod]
  simp

private theorem quarterTurn_adjoin_top {h : Cell} (hh : FullSupport h) :
    Algebra.adjoin ℚ (insert (quarterTurn h) walshGenerators) = ⊤ := by
  let B := Algebra.adjoin ℚ (insert (quarterTurn h) walshGenerators)
  have hne : constantCell ≠ h := fun he => hh.1 (congrArg Prod.fst he.symm)
  have hInto : Algebra.adjoin ℚ walshGenerators ≤ B :=
    Algebra.adjoin_mono (Set.subset_insert _ _)
  have hR : quarterTurn h ∈ B := Algebra.subset_adjoin (Set.mem_insert _ _)
  have hUnit {s t : Cell} (hST : SupportIncluded s t) : Matrix.single s t 1 ∈ B :=
    hInto (walsh_single_mem hST)
  have bridge : Matrix.single constantCell h 1 ∈ B := by
    have hP₀ := hUnit (s := constantCell) (t := constantCell) ⟨id, id, id⟩
    have hPh := hUnit (s := h) (t := h) ⟨id, id, id⟩
    have hsandwich := B.mul_mem (B.mul_mem hP₀ hR) hPh
    simpa only [Matrix.single_mul_mul_single, quarterTurn_coeff hne, mul_one] using hsandwich
  have allUnits (i j : Cell) : Matrix.single i j 1 ∈ B := by
    have left : Matrix.single i constantCell 1 ∈ B := hUnit
      ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    have right : Matrix.single h j 1 ∈ B := hUnit
      ⟨fun hz => (hh.1 hz).elim, fun hz => (hh.2.1 hz).elim, fun hz => (hh.2.2 hz).elim⟩
    simpa only [Matrix.single_mul_single_same, mul_one] using
      B.mul_mem (B.mul_mem left bridge) right
  apply top_unique
  intro A _
  rw [Matrix.matrix_eq_sum_single A]
  apply B.sum_mem
  intro i _
  apply B.sum_mem
  intro j _
  simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using B.smul_mem (allUnits i j) (A i j)

/-- The original forward action in the computational basis with columns indexed by inputs. -/
def forwardAffine (a b : Cell) : CellMatrix :=
  Matrix.of fun x y =>
    if x = (fieldAdd (fieldMul a.1 y.1) b.1,
            fieldAdd (fieldMul a.2.1 y.2.1) b.2.1,
            fieldAdd (fieldMul a.2.2 y.2.2) b.2.2) then 1 else 0

private theorem forwardAffine_eq_tensor (a b : Cell) :
    forwardAffine a b =
      affineAxis a.1 b.1 ⊗ₖ (affineAxis a.2.1 b.2.1 ⊗ₖ affineAxis a.2.2 b.2.2) := by
  ext ⟨x₁, x₂, x₃⟩ ⟨y₁, y₂, y₃⟩
  simp only [forwardAffine, affineAxis, Matrix.of_apply, Matrix.kronecker_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

/-- Columns are the normalized rational Walsh vectors in computational coordinates. -/
def walshBasisMatrix : CellMatrix := axisWalsh ⊗ₖ (axisWalsh ⊗ₖ axisWalsh)

private theorem axisWalsh_symmetric : axisWalshᵀ = axisWalsh := by
  decide +kernel

private theorem walshBasis_symmetric : walshBasisMatrixᵀ = walshBasisMatrix := by
  simp only [walshBasisMatrix, ← Matrix.kroneckerMap_transpose, axisWalsh_symmetric]

private theorem walshBasis_sq : walshBasisMatrix * walshBasisMatrix = 1 := by
  have hAxis : axisWalsh * axisWalsh = 1 := by
    simpa only [axisWalsh_symmetric] using axisWalsh_orthogonal
  simp only [walshBasisMatrix, ← Matrix.mul_kronecker_mul, hAxis, Matrix.one_kronecker_one]

private theorem walshBasis_involutive :
    Function.Involutive fun M : CellMatrix => walshBasisMatrix * M * walshBasisMatrix := by
  intro M
  let W := walshBasisMatrix
  change W * (W * M * W) * W = M
  calc
    W * (W * M * W) * W = W * W * M * (W * W) := by simp only [Matrix.mul_assoc]
    _ = M := by rw [walshBasis_sq, one_mul, mul_one]

private def walshCoordinates : CellMatrix ≃ₐ[ℚ] CellMatrix where
  toFun M := walshBasisMatrix * M * walshBasisMatrix
  invFun M := walshBasisMatrix * M * walshBasisMatrix
  left_inv := walshBasis_involutive
  right_inv := walshBasis_involutive
  map_mul' M N := by
    let W := walshBasisMatrix
    change W * (M * N) * W = (W * M * W) * (W * N * W)
    calc
      W * (M * N) * W = W * (M * (W * W) * N) * W := by rw [walshBasis_sq, mul_one]
      _ = (W * M * W) * (W * N * W) := by simp only [Matrix.mul_assoc]
  map_add' M N := by simp [Matrix.mul_add, Matrix.add_mul]
  commutes' r := by
    change walshBasisMatrix * algebraMap ℚ CellMatrix r * walshBasisMatrix = _
    simp [Algebra.algebraMap_eq_smul_one, walshBasis_sq]

/-- The generators consist of all coordinatewise affine forward operators. -/
def forwardGenerators : Set CellMatrix := Set.range fun ab : Cell × Cell =>
  forwardAffine ab.1 ab.2

private theorem forwardAffine_in_walsh (a b : Cell) :
    walshCoordinates (forwardAffine a b) =
      axisInWalsh a.1 b.1 ⊗ₖ (axisInWalsh a.2.1 b.2.1 ⊗ₖ axisInWalsh a.2.2 b.2.2) := by
  change walshBasisMatrix * forwardAffine a b * walshBasisMatrix = _
  simp only [walshBasisMatrix, forwardAffine_eq_tensor, ← Matrix.mul_kronecker_mul, axisInWalsh,
    axisWalsh_symmetric]

private theorem forwardGenerators_in_walsh :
    walshCoordinates '' forwardGenerators = walshGenerators := by
  ext M
  constructor
  · rintro ⟨_, ⟨⟨a, b⟩, rfl⟩, rfl⟩
    rw [forwardAffine_in_walsh]
    exact Set.mem_image2_of_mem ⟨(a.1, b.1), rfl⟩
      (Set.mem_image2_of_mem ⟨(a.2.1, b.2.1), rfl⟩ ⟨(a.2.2, b.2.2), rfl⟩)
  · rintro ⟨A, ⟨⟨a₁, b₁⟩, rfl⟩, BC, ⟨B, ⟨⟨a₂, b₂⟩, rfl⟩, C, ⟨⟨a₃, b₃⟩, rfl⟩, rfl⟩, rfl⟩
    exact ⟨forwardAffine (a₁, a₂, a₃) (b₁, b₂, b₃), ⟨((a₁, a₂, a₃), (b₁, b₂, b₃)), rfl⟩,
      forwardAffine_in_walsh _ _⟩

/-- The forward affine operators generate a proper rational algebra. Adjoining the quarter-turn
with any full-support Walsh coordinate generates all rational cell matrices. -/
theorem rational_quarter_turn_extension (h : Cell) (hh : FullSupport h) :
    Algebra.adjoin ℚ forwardGenerators ≠ ⊤ ∧
      ∃ R : CellMatrix, Rᵀ * R = 1 ∧ R.det = 1 ∧
        walshBasisMatrixᵀ * R * walshBasisMatrix = quarterTurn h ∧
        Algebra.adjoin ℚ (insert R forwardGenerators) = ⊤ := by
  have hNot : ¬ SupportIncluded constantCell h := fun hSupp => hh.1 (hSupp.1 rfl)
  constructor
  · intro hTop
    have hMap : (Algebra.adjoin ℚ forwardGenerators).map walshCoordinates.toAlgHom =
        Algebra.adjoin ℚ walshGenerators := by
      rw [AlgHom.map_adjoin, show walshCoordinates.toAlgHom '' forwardGenerators = _ from
        forwardGenerators_in_walsh]
    have hMem : Matrix.single constantCell h 1 ∈ Algebra.adjoin ℚ walshGenerators := by
      rw [← hMap, hTop]
      exact ⟨walshCoordinates.symm _, Algebra.mem_top, walshCoordinates.apply_symm_apply _⟩
    have hz := (walsh_algebra_support hMem) constantCell h hNot
    simp at hz
  · let W := walshBasisMatrix
    let R := walshCoordinates.symm (quarterTurn h)
    have hR : R = W * quarterTurn h * W := rfl
    have hSym : Wᵀ = W := walshBasis_symmetric
    have hSq : W * W = 1 := walshBasis_sq
    have hne : constantCell ≠ h := fun he => hh.1 (congrArg Prod.fst he.symm)
    refine ⟨R, ?_, ?_, ?_, ?_⟩
    · rw [hR, transpose_mul, transpose_mul, hSym]
      calc
        W * ((quarterTurn h)ᵀ * W) * (W * quarterTurn h * W) =
            W * ((quarterTurn h)ᵀ * (W * W) * quarterTurn h) * W := by
          simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hSq, mul_one, quarterTurn_orthogonal, mul_one, hSq]
    · have hd := congrArg Matrix.det hSq
      rw [Matrix.det_mul, Matrix.det_one] at hd
      rw [hR, Matrix.det_mul, Matrix.det_mul, quarterTurn_det hne, mul_one, hd]
    · rw [walshBasis_symmetric]
      exact walshCoordinates.apply_symm_apply _
    · have hMap : (Algebra.adjoin ℚ (insert R forwardGenerators)).map
          walshCoordinates.toAlgHom = Algebra.adjoin ℚ (insert (quarterTurn h) walshGenerators) := by
        rw [AlgHom.map_adjoin, Set.image_insert_eq]
        change Algebra.adjoin ℚ (insert (walshCoordinates R) (walshCoordinates '' forwardGenerators)) = _
        rw [forwardGenerators_in_walsh, walshCoordinates.apply_symm_apply]
      apply top_unique
      intro M _
      have hm : walshCoordinates M ∈ Algebra.adjoin ℚ (insert (quarterTurn h) walshGenerators) := by
        rw [quarterTurn_adjoin_top hh]
        exact Algebra.mem_top
      rw [← hMap] at hm
      obtain ⟨N, hN, he⟩ := hm
      exact walshCoordinates.injective he ▸ hN

end D5.S3.Quantum.Algebra.AffineWalsh
