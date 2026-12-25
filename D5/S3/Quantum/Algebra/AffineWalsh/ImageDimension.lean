/- GID: D5/S3/Quantum/Algebra/AffineWalsh/ImageDimension
   generality: I
   mirror-B: D5/B/S3/Quantum/Algebra/AffineWalsh/ImageDimension
   mirror-E: none(waiver:affine-coefficient-dimension)
   anchors: []
   utility: none
   digest: Exact image and kernel dimensions of the affine coefficient representation. -/

import D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module

namespace D5.S3.Quantum.Algebra.AffineWalsh
open Matrix
private abbrev WalshSlots := {p : Cell × Cell // SupportIncluded p.1 p.2}

local instance (i j : Cell) : Decidable (SupportIncluded i j) :=
  inferInstanceAs (Decidable ((i.1 = 0 → j.1 = 0) ∧
    (i.2.1 = 0 → j.2.1 = 0) ∧ (i.2.2 = 0 → j.2.2 = 0)))

private abbrev AxisSlot := {p : Fin 4 × Fin 4 // p.1 = 0 → p.2 = 0}

private def walshSlotAxes : WalshSlots ≃ AxisSlot × AxisSlot × AxisSlot where
  toFun
    | ⟨((sx, sy, sz), (tx, ty, tz)), hx, hy, hz⟩ =>
      (⟨(sx, tx), hx⟩, ⟨(sy, ty), hy⟩, ⟨(sz, tz), hz⟩)
  invFun
    | (⟨(sx, tx), hx⟩, ⟨(sy, ty), hy⟩, ⟨(sz, tz), hz⟩) =>
      ⟨((sx, sy, sz), (tx, ty, tz)), hx, hy, hz⟩
  left_inv := by
    rintro ⟨⟨⟨sx, sy, sz⟩, ⟨tx, ty, tz⟩⟩, hx, hy, hz⟩
    rfl
  right_inv := by
    rintro ⟨⟨⟨sx, tx⟩, hx⟩, ⟨⟨sy, ty⟩, hy⟩, ⟨⟨sz, tz⟩, hz⟩⟩
    rfl

/-- A zero output forces zero input. Each nonzero output allows all four inputs. -/
private def axisSlotChoices : AxisSlot ≃ Unit ⊕ (Fin 3 × Fin 4) where
  toFun p := if h : p.1.1 = 0 then Sum.inl () else Sum.inr (p.1.1.pred h, p.1.2)
  invFun
    | Sum.inl () => ⟨(0, 0), id⟩
    | Sum.inr (a, b) => ⟨(a.succ, b), fun h => (Fin.succ_ne_zero a h).elim⟩
  left_inv p := by
    by_cases h : p.1.1 = 0
    · apply Subtype.ext
      simpa only [dite_eq_left h] using Prod.ext h.symm (p.2 h).symm
    · apply Subtype.ext
      simp only [dite_eq_right h, Fin.succ_pred]
  right_inv p := by
    rcases p with ⟨⟩ | ⟨a, b⟩
    · simp
    · simp [Fin.succ_ne_zero, Fin.pred_succ]

private theorem card_walshSlots : Fintype.card WalshSlots = 2197 := by
  have hAxis : Fintype.card AxisSlot = 13 := by
    rw [Fintype.card_congr axisSlotChoices]
    simp
  rw [Fintype.card_congr walshSlotAxes]
  simp [Fintype.card_prod, hAxis]

private def supportedMatrices (K : Type*) [Field K] : Subalgebra K (Matrix Cell Cell K) where
  carrier := {M | ∀ i j, ¬ SupportIncluded i j → M i j = 0}
  add_mem' hM hN i j h := by simp [hM i j h, hN i j h]
  mul_mem' hM hN i j h := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hik : SupportIncluded i k
    · have hkj : ¬ SupportIncluded k j := fun hkj => h
        ⟨hkj.1 ∘ hik.1, hkj.2.1 ∘ hik.2.1, hkj.2.2 ∘ hik.2.2⟩
      simp [hN k j hkj]
    · simp [hM i k hik]
  algebraMap_mem' r i j h := by
    have hne : i ≠ j := fun he => h (he ▸ ⟨id, id, id⟩)
    rw [Algebra.algebraMap_eq_smul_one]
    simp [hne]

private theorem adjoin_walsh_generators_eq_supported (K : Type*) [Field K] [CharZero K] :
    Algebra.adjoin K ((Algebra.ofId ℚ K).mapMatrix '' walshGenerators) = supportedMatrices K := by
  let mcast : CellMatrix →ₐ[ℚ] Matrix Cell Cell K := (Algebra.ofId ℚ K).mapMatrix
  let B := Algebra.adjoin K (mcast '' walshGenerators)
  change B = supportedMatrices K
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro _ ⟨N, hN, rfl⟩ i j h
    change (algebraMap ℚ K) (N i j) = 0
    rw [walsh_algebra_support (Algebra.subset_adjoin hN) i j h, map_zero]
  · have hmap : (Algebra.adjoin ℚ walshGenerators).map mcast ≤ B.restrictScalars ℚ := by
      apply Subalgebra.map_le.mpr
      apply Algebra.adjoin_le
      intro N hN
      exact Algebra.subset_adjoin ⟨N, hN, rfl⟩
    have hunit (i j : Cell) (h : SupportIncluded i j) :
        Matrix.single i j 1 ∈ B := by
      have hm := hmap (Subalgebra.mem_map.mpr
        ⟨Matrix.single i j (1 : ℚ), walsh_single_mem h, rfl⟩)
      change mcast (Matrix.single i j (1 : ℚ)) ∈ B at hm
      have he : mcast (Matrix.single i j (1 : ℚ)) = Matrix.single i j 1 := by
        ext x y
        by_cases hx : x = i <;> by_cases hy : y = j <;>
          simp [mcast, Matrix.single_apply, hx, hy]
      rwa [he] at hm
    intro M hM
    rw [Matrix.matrix_eq_sum_single M]
    apply B.sum_mem
    intro i _
    apply B.sum_mem
    intro j _
    by_cases hi : SupportIncluded i j
    · simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using B.smul_mem (hunit i j hi) (M i j)
    · simp [show M i j = 0 from hM i j hi]



noncomputable def walshCoordinatesOver (K : Type*) [Field K] [CharZero K] :
    Matrix Cell Cell K ≃ₐ[K] Matrix Cell Cell K := by
  let W := (Algebra.ofId ℚ K).mapMatrix walshBasisMatrix
  have hw : W * W = 1 := by
    rw [← map_mul, walshBasis_sq, map_one]
  have hInv (M : Matrix Cell Cell K) : W * (W * M * W) * W = M := by
    calc
      W * (W * M * W) * W = W * W * M * (W * W) := by simp only [Matrix.mul_assoc]
      _ = M := by rw [hw, one_mul, mul_one]
  exact
    { toFun := fun M => W * M * W
      invFun := fun M => W * M * W
      left_inv := hInv
      right_inv := hInv
      map_mul' := fun M N => by
        change W * (M * N) * W = (W * M * W) * (W * N * W)
        calc
          W * (M * N) * W = W * (M * (W * W) * N) * W := by rw [hw, mul_one]
          _ = _ := by simp only [Matrix.mul_assoc]
      map_add' := fun M N => by simp [Matrix.mul_add, Matrix.add_mul]
      commutes' := fun r => by
        simp [Algebra.algebraMap_eq_smul_one, hw] }

private noncomputable def supportedEntryEquiv (K : Type*) [Field K] :
    supportedMatrices K ≃ₗ[K] (WalshSlots → K) where
  toFun M p := M.val p.val.1 p.val.2
  invFun c := ⟨fun i j => if h : SupportIncluded i j then c ⟨(i,j), h⟩ else 0,
    fun i j h => dite_eq_right h⟩
  left_inv M := by
    apply Subtype.ext
    ext i j
    change (if h : SupportIncluded i j then M.val i j else 0) = M.val i j
    by_cases h : SupportIncluded i j
    · simp [h]
    · simp [h, show M.val i j = 0 from M.property i j h]
  right_inv c := by
    funext p
    change (if h : SupportIncluded p.val.1 p.val.2 then
      c ⟨(p.val.1,p.val.2), h⟩ else 0) = c p
    rw [dite_eq_left p.property]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem map_forward_algebra_eq_supported (K : Type*) [Field K] [CharZero K] :
    (Algebra.adjoin K ((Algebra.ofId ℚ K).mapMatrix '' forwardGenerators)).map
      (walshCoordinatesOver K).toAlgHom = supportedMatrices K := by
  let mcast : CellMatrix →ₐ[ℚ] Matrix Cell Cell K := (Algebra.ofId ℚ K).mapMatrix
  let φ := walshCoordinatesOver K
  let B := Algebra.adjoin K (mcast '' forwardGenerators)
  have hcomp : (φ : _ → _) ∘ mcast = mcast ∘ walshCoordinates := by
    funext M
    change mcast walshBasisMatrix * mcast M * mcast walshBasisMatrix =
      mcast (walshBasisMatrix * M * walshBasisMatrix)
    rw [map_mul, map_mul]
  have himage : φ '' (mcast '' forwardGenerators) = mcast '' walshGenerators := by
    rw [Set.image_image]
    change (φ ∘ mcast) '' forwardGenerators = _
    rw [hcomp]
    rw [← forwardGenerators_in_walsh, Set.image_image]
    rfl
  change B.map φ.toAlgHom = supportedMatrices K
  rw [AlgHom.map_adjoin, show φ.toAlgHom '' (mcast '' forwardGenerators) = _ from himage,
    adjoin_walsh_generators_eq_supported]

theorem finrank_affine_algebra (K : Type*) [Field K] [CharZero K] :
    Module.finrank K (Algebra.adjoin K ((Algebra.ofId ℚ K).mapMatrix '' forwardGenerators)) =
      2197 := by
  let B := Algebra.adjoin K ((Algebra.ofId ℚ K).mapMatrix '' forwardGenerators)
  let φ := walshCoordinatesOver K
  let e := Subalgebra.equivMapOfInjective B φ.toAlgHom φ.injective
  change Module.finrank K B = _
  rw [e.toLinearEquiv.finrank_eq, map_forward_algebra_eq_supported K, (supportedEntryEquiv K).finrank_eq,
    Module.finrank_fintype_fun_eq_card, card_walshSlots]



noncomputable def affineCoefficients (K : Type*) [Field K] [CharZero K] :
    (Cell × Cell → K) →ₗ[K] Matrix Cell Cell K :=
  Fintype.linearCombination K fun p => ((Algebra.ofId ℚ K).mapMatrix (forwardAffine p.1 p.2))

private theorem range_affineCoefficients_of_closed (K : Type*) [Field K] [CharZero K]
    (hClosed : ∀ (M N : CellMatrix), M ∈ forwardGenerators → N ∈ forwardGenerators →
     M * N ∈ forwardGenerators) (hOne : (1 : CellMatrix) ∈ forwardGenerators) :
    LinearMap.range (affineCoefficients K) =
      (Algebra.adjoin K ((Algebra.ofId ℚ K).mapMatrix '' forwardGenerators)).toSubmodule := by
  let mcast : CellMatrix →ₐ[ℚ] Matrix Cell Cell K := (Algebra.ofId ℚ K).mapMatrix
  let S : Submonoid (Matrix Cell Cell K) :=
    { carrier := mcast '' forwardGenerators
      one_mem' := ⟨1, hOne, map_one _⟩
      mul_mem' := by
        rintro _ _ ⟨M, hM, rfl⟩ ⟨N, hN, rfl⟩
        exact ⟨M * N, hClosed M N hM hN, map_mul _ _ _⟩ }
  have hSet : Set.range (fun p : Cell × Cell => mcast (forwardAffine p.1 p.2)) =
      (S : Set (Matrix Cell Cell K)) := by
    change _ = mcast '' forwardGenerators
    change Set.range (mcast ∘ (fun p : Cell × Cell => forwardAffine p.1 p.2)) = _
    rw [forwardGenerators, Set.range_comp]
  change LinearMap.range (affineCoefficients K) =
    (Algebra.adjoin K (mcast '' forwardGenerators)).toSubmodule
  rw [Algebra.adjoin_eq_span]
  have hs : Submonoid.closure (mcast '' forwardGenerators) = S := Submonoid.closure_eq S
  rw [hs]
  unfold affineCoefficients
  rw [Fintype.range_linearCombination, hSet]

theorem finrank_affine_coefficients_of_closed (K : Type*) [Field K] [CharZero K]
    (hClosed : ∀ (M N : CellMatrix), M ∈ forwardGenerators → N ∈ forwardGenerators →
     M * N ∈ forwardGenerators) (hOne : (1 : CellMatrix) ∈ forwardGenerators) :
    Module.finrank K (LinearMap.range (affineCoefficients K)) = 2197 ∧
    Module.finrank K (LinearMap.ker (affineCoefficients K)) = 1899 := by
  have hd : Module.finrank K (LinearMap.range (affineCoefficients K)) = 2197 := by
    rw [range_affineCoefficients_of_closed K hClosed hOne]
    exact finrank_affine_algebra K
  refine ⟨hd, ?_⟩
  have h := (affineCoefficients K).finrank_range_add_finrank_ker
  have hc : Fintype.card (Cell × Cell) = 4096 := by
    simp [Cell, Fintype.card_prod]
  rw [hd, Module.finrank_fintype_fun_eq_card, hc] at h
  omega



private theorem forwardGenerators_mul_mem (M N : CellMatrix)
    (hM : M ∈ forwardGenerators) (hN : N ∈ forwardGenerators) :
    M * N ∈ forwardGenerators := by
  obtain ⟨⟨a, b⟩, rfl⟩ := hM
  obtain ⟨⟨c, d⟩, rfl⟩ := hN
  let comp := FiniteAffine.comp ⟨a, b⟩ ⟨c, d⟩
  exact ⟨(comp.scale, comp.shift),
    (FiniteAffine.forwardAffine_mul ⟨a, b⟩ ⟨c, d⟩).symm⟩

private theorem forwardGenerators_one_mem : (1 : CellMatrix) ∈ forwardGenerators :=
  ⟨(FiniteAffine.identity.scale, FiniteAffine.identity.shift), FiniteAffine.forwardAffine_identity⟩

/-- The affine coefficient representation over a characteristic zero field has image dimension
2197 and kernel dimension 1899. The coefficients are indexed by all pairs of affine parameters. -/
theorem affine_image_dimension_kernel (K : Type*) [Field K] [CharZero K] :
    Module.finrank K (LinearMap.range (affineCoefficients K)) = 2197 ∧
    Module.finrank K (LinearMap.ker (affineCoefficients K)) = 1899 :=
  finrank_affine_coefficients_of_closed K forwardGenerators_mul_mem forwardGenerators_one_mem

/-- An affine coefficient image is exactly a matrix supported by Walsh support inclusion
after the existing rational Walsh change of coordinates. -/
theorem mem_affineCoefficients_iff_walsh_support (K : Type*) [Field K] [CharZero K]
    (M : Matrix Cell Cell K) :
    M ∈ LinearMap.range (affineCoefficients K) ↔
      ∀ i j, ¬ SupportIncluded i j → walshCoordinatesOver K M i j = 0 := by
  rw [range_affineCoefficients_of_closed K forwardGenerators_mul_mem forwardGenerators_one_mem]
  let B := Algebra.adjoin K ((Algebra.ofId ℚ K).mapMatrix '' forwardGenerators)
  let φ := walshCoordinatesOver K
  change M ∈ B ↔ φ M ∈ supportedMatrices K
  rw [← map_forward_algebra_eq_supported K]
  constructor
  · intro h
    exact Subalgebra.mem_map.mpr ⟨M, h, rfl⟩
  · intro h
    obtain ⟨N, hN, hEq⟩ := Subalgebra.mem_map.mp h
    exact φ.injective hEq ▸ hN


open FiniteAffine

private noncomputable def affineMatrixHom (K : Type*) [Field K] [CharZero K] :
    Affine →* Matrix Cell Cell K where
  toFun f := (Algebra.ofId ℚ K).mapMatrix (forwardAffine f.scale f.shift)
  map_one' := by
    change (Algebra.ofId ℚ K).mapMatrix (forwardAffine identity.scale identity.shift) = _
    rw [forwardAffine_identity, map_one]
  map_mul' g f := by
    change (Algebra.ofId ℚ K).mapMatrix (forwardAffine (comp g f).scale (comp g f).shift) = _
    rw [← forwardAffine_mul, map_mul]

noncomputable def affineMonoidAlgebraHom (K : Type*) [Field K] [CharZero K] :
    MonoidAlgebra K Affine →ₐ[K] Matrix Cell Cell K :=
  MonoidAlgebra.lift K _ _ (affineMatrixHom K)

/-- Reindexing the monoid algebra coefficients gives exactly the existing finite coefficient map. -/
private theorem affineMonoidAlgebraHom_apply (K : Type*) [Field K] [CharZero K]
    (c : MonoidAlgebra K Affine) :
    affineMonoidAlgebraHom K c =
      affineCoefficients K (fun p => c.coeff ⟨p.1, p.2⟩) := by
  classical
  let e : Affine ≃ Cell × Cell :=
    { toFun := fun f => (f.scale, f.shift)
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  let : Fintype Affine := Fintype.ofEquiv (Cell × Cell) e.symm
  rw [affineMonoidAlgebraHom, MonoidAlgebra.lift_apply, affineCoefficients,
    Fintype.linearCombination_apply]
  have h : c.coeff.sum (fun a b => b • affineMatrixHom K a) =
      ∑ a : Affine, c.coeff a • affineMatrixHom K a := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro a _ ha
    simp [Finsupp.notMem_support_iff.mp ha]
  rw [h]
  exact e.symm.sum_comp (fun a => c.coeff a • affineMatrixHom K a) |>.symm

private theorem affineMonoidAlgebraHom_range (K : Type*) [Field K] [CharZero K] :
    LinearMap.range (affineMonoidAlgebraHom K).toLinearMap =
      LinearMap.range (affineCoefficients K) := by
  classical
  let : Fintype Affine := Fintype.ofEquiv (Fin 4096) affineCode.symm
  ext M
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨fun p => c.coeff ⟨p.1, p.2⟩, (affineMonoidAlgebraHom_apply K c).symm⟩
  · rintro ⟨v, rfl⟩
    let c := (Finsupp.equivFunOnFinite.symm (fun f : Affine => v (f.scale, f.shift)))
    refine ⟨MonoidAlgebra.ofCoeff c, ?_⟩
    rw [AlgHom.toLinearMap_apply, affineMonoidAlgebraHom_apply]
    congr 1

theorem affineMonoidAlgebraHom_dimensions (K : Type*) [Field K] [CharZero K] :
    Module.finrank K (LinearMap.range (affineMonoidAlgebraHom K).toLinearMap) = 2197 ∧
    Module.finrank K (LinearMap.ker (affineMonoidAlgebraHom K).toLinearMap) = 1899 := by
  have hr := (affine_image_dimension_kernel K).1
  rw [← affineMonoidAlgebraHom_range K] at hr
  refine ⟨hr, ?_⟩
  let : Fintype Affine := Fintype.ofEquiv (Fin 4096) affineCode.symm
  let e : MonoidAlgebra K Affine ≃ₗ[K] (Affine → K) :=
    (MonoidAlgebra.coeffLinearEquiv (R := K)).trans (Finsupp.linearEquivFunOnFinite K K Affine)
  have hc : Fintype.card Affine = 4096 := by
    simpa using Fintype.card_congr affineCode
  have h := (affineMonoidAlgebraHom K).toLinearMap.finrank_range_add_finrank_ker
  rw [hr, e.finrank_eq, Module.finrank_fintype_fun_eq_card, hc] at h
  omega

/-- The range of the monoid algebra representation is exactly the existing affine matrix algebra. -/
theorem affineMonoidAlgebraHom_algebraRange (K : Type*) [Field K] [CharZero K] :
    (affineMonoidAlgebraHom K).range =
      Algebra.adjoin K ((Algebra.ofId ℚ K).mapMatrix '' forwardGenerators) := by
  ext M
  change M ∈ LinearMap.range (affineMonoidAlgebraHom K).toLinearMap ↔
    M ∈ (Algebra.adjoin K ((Algebra.ofId ℚ K).mapMatrix '' forwardGenerators)).toSubmodule
  rw [affineMonoidAlgebraHom_range K,
    range_affineCoefficients_of_closed K forwardGenerators_mul_mem forwardGenerators_one_mem]

end D5.S3.Quantum.Algebra.AffineWalsh
