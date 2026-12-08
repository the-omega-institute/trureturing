/- GID: D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/MatchingIncidence
   generality: G
   mirror-B: D5/B/S3/Combinatorics/PerfectMatchings/PuncturedGrid/MatchingIncidence
   mirror-E: none(waiver:no-numeric-experiment-declared)
   anchors: []
   utility: none
   digest: Incidence kernels and the reduced determinant identify the matching fiber nullities. -/

import D5.S3.Combinatorics.PerfectMatchings.PuncturedGrid.FiberCongruence
import D5.S3.Combinatorics.PerfectMatchings.PuncturedGrid.GridExactness
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Module.Submodule.Equiv

namespace ByunMatchingIncidenceBridge

set_option autoImplicit false

open ByunAssignmentFibers ByunFiberCongruence ByunGridEncoding
open scoped BigOperators Matrix

noncomputable section

local notation "𝔽₂" => ZMod 2

variable {p q : ℕ}

/-- Rows are physical labels. Each live endpoint contributes one entry. -/
private def endpointMatrix {E X : Type*} [DecidableEq X]
    (ends : E → Option X × Option X) : Matrix E X 𝔽₂ :=
  Matrix.of fun e x =>
    (if (ends e).1 = some x then 1 else 0) + (if (ends e).2 = some x then 1 else 0)

private theorem reference_or_alternate {X : Type*} [DecidableEq X]
    (left right : Option X) (r x : X) (hr : left = some r ∨ right = some r) :
    (r = x ∨ (if left = some r then right else left) = some x) ↔
      left = some x ∨ right = some x := by
  by_cases hl : left = some r
  · simp [hl]
  · have hright := hr.resolve_left hl
    simp [hl, hright, or_comm]

private theorem incidence_eq_transpose {E X : Type*} [Fintype E] [DecidableEq X]
    (ref : E ≃ X) (other : E → Option X) (ends : E → Option X × Option X)
    (hsupport : ∀ e x, (ref e = x ∨ other e = some x) ↔
      (ends e).1 = some x ∨ (ends e).2 = some x)
    (hdistinct : ∀ e x, ¬ ((ends e).1 = some x ∧ (ends e).2 = some x)) :
    ByunMatchingKernel.incidence ref other = (endpointMatrix ends)ᵀ.mulVecLin := by
  apply LinearMap.ext
  intro w
  funext x
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec_apply_eq_sum, Matrix.transpose_apply,
    endpointMatrix, Matrix.of_apply]
  change (∑ e, if ref e = x ∨ other e = some x then w e else 0) = _
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [hsupport e x]
  by_cases hl : (ends e).1 = some x
  · have hr : (ends e).2 ≠ some x := fun h => hdistinct e x ⟨hl, h⟩
    simp [hl, hr]
  · by_cases hr : (ends e).2 = some x <;> simp [hl, hr]

private def primalRowEnds (T : Finset (Black p q)) (e : ↥T) :
    Option (Primal p q) × Option (Primal p q) :=
  (some (primalEnds e.val).1, some (primalEnds e.val).2)

private theorem primal_incidence_eq_transpose {S : Finset (Black p q)}
    (ref : PrimalSupported S) :
    ByunMatchingKernel.incidence ref.val (primalAlternate ref) =
      (endpointMatrix (primalRowEnds Sᶜ))ᵀ.mulVecLin := by
  apply incidence_eq_transpose
  · intro e x
    have hr : (primalRowEnds Sᶜ e).1 = some (ref.val e) ∨
        (primalRowEnds Sᶜ e).2 = some (ref.val e) := by
      simpa only [primalRowEnds, Option.some.injEq] using ref.property e
    exact reference_or_alternate _ _ (ref.val e) x hr
  · rintro e x ⟨hl, hr⟩
    exact primalEnds_ne e.val ((Option.some.inj hl).trans (Option.some.inj hr).symm)

private theorem primal_transpose_apply (T : Finset (Black p q)) (w : ↥T → 𝔽₂) :
    (endpointMatrix (primalRowEnds T))ᵀ.mulVecLin w =
      restrictedPrimalDivergence T ((Finsupp.linearEquivFunOnFinite 𝔽₂ 𝔽₂ ↥T).symm w) := by
  funext v
  let a := (Finsupp.linearEquivFunOnFinite 𝔽₂ 𝔽₂ ↥T).symm w
  change (endpointMatrix (primalRowEnds T))ᵀ.mulVecLin w v =
    primalDivergence (extendBlack T a) v
  rw [primalDivergence_apply]
  let term (e : Black p q) : 𝔽₂ :=
    (if (primalEnds e).1 = v then extendBlack T a e else 0) +
    (if (primalEnds e).2 = v then extendBlack T a e else 0)
  calc
    (endpointMatrix (primalRowEnds T))ᵀ.mulVecLin w v = ∑ e : ↥T, term e.val := by
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_apply_eq_sum, Matrix.transpose_apply,
        endpointMatrix, Matrix.of_apply, primalRowEnds, Option.some.injEq]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [term, extendBlack_apply_mem T a e.val e.property,
        a, Finsupp.linearEquivFunOnFinite_symm_apply, add_mul, ite_mul, one_mul, zero_mul]
    _ = ∑ e ∈ T, term e := Finset.sum_coe_sort T term
    _ = ∑ e, term e := by
      apply Finset.sum_subset (Finset.subset_univ T)
      intro e _ he
      simp only [term, extendBlack_apply_notMem T a e he, ite_self, add_zero]

/-- The primal switch kernel is the space of even assignments on complementary labels. -/
theorem hPrimal {z : FaceCell p q} (S : SquareLabels z) (ref : PrimalSupported S.val) :
    Nonempty (LinearMap.ker (ByunMatchingKernel.incidence ref.val (primalAlternate ref))
      ≃ EvenEdgesOn S.valᶜ) := by
  let e := (Finsupp.linearEquivFunOnFinite 𝔽₂ 𝔽₂ ↥(S.valᶜ : Finset (Black p q))).symm
  refine ⟨e.toEquiv.subtypeEquiv ?_⟩
  intro w
  change w ∈ LinearMap.ker (ByunMatchingKernel.incidence ref.val (primalAlternate ref)) ↔
    e w ∈ EvenEdgesOn S.valᶜ
  simp only [LinearMap.mem_ker, primal_incidence_eq_transpose ref]
  change (endpointMatrix (primalRowEnds S.valᶜ))ᵀ.mulVecLin w = 0 ↔
    restrictedPrimalDivergence S.valᶜ
      ((Finsupp.linearEquivFunOnFinite 𝔽₂ 𝔽₂ ↥(S.valᶜ : Finset (Black p q))).symm w) = 0
  rw [primal_transpose_apply]

/-- Keep only endpoints at surviving bounded faces. -/
private def liveFace (z : FaceCell p q) (d : Dual p q) :
    Option (BoundedFacesExceptHole z) :=
  d.bind fun f => if h : f ≠ z then some ⟨f, h⟩ else none

private theorem liveFace_eq_some {z : FaceCell p q} (d : Dual p q)
    (f : BoundedFacesExceptHole z) : liveFace z d = some f ↔ d = some f.val := by
  cases d with
  | none => simp [liveFace]
  | some g =>
      by_cases hg : g = z
      · subst g
        simp [liveFace, Ne.symm f.property]
      · simp [liveFace, hg, Subtype.ext_iff]

private def dualRowEnds (z : FaceCell p q) (S : Finset (Black p q)) (e : ↥S) :
    Option (BoundedFacesExceptHole z) × Option (BoundedFacesExceptHole z) :=
  (liveFace z (dualEnds e.val).1, liveFace z (dualEnds e.val).2)

private theorem dual_incidence_eq_transpose {z : FaceCell p q} {S : Finset (Black p q)}
    (ref : DualSupported z S) :
    ByunMatchingKernel.incidence ref.val (dualAlternate ref) =
      (endpointMatrix (dualRowEnds z S))ᵀ.mulVecLin := by
  apply incidence_eq_transpose
  · intro e x
    have hr : (dualRowEnds z S e).1 = some (ref.val e) ∨
        (dualRowEnds z S e).2 = some (ref.val e) := by
      simpa only [dualRowEnds, liveFace_eq_some] using ref.property e
    exact reference_or_alternate _ _ (ref.val e) x hr
  · rintro e x ⟨hl, hr⟩
    have hleft := (liveFace_eq_some (dualEnds e.val).1 x).mp hl
    have hright := (liveFace_eq_some (dualEnds e.val).2 x).mp hr
    exact dualEnds_ne z e.val (hleft.trans hright.symm)

private def extendHole (z : FaceCell p q) (x : BoundedFacesExceptHole z → 𝔽₂) :
    FaceCell p q → 𝔽₂ :=
  fun f => if hf : f ≠ z then x ⟨f, hf⟩ else 0

private theorem extendHole_restrict (z : FaceCell p q) (φ : FaceCell p q → 𝔽₂)
    (hzero : φ z = 0) : extendHole z (fun f => φ f.val) = φ := by
  funext f
  by_cases hf : f = z
  · subst f
    simp [extendHole, hzero]
  · simp [extendHole, hf]

private theorem faceValue_extendHole (z : FaceCell p q) (x : BoundedFacesExceptHole z → 𝔽₂)
    (d : Dual p q) : faceValue (extendHole z x) d = ((liveFace z d).map x).getD 0 := by
  cases d with
  | none => rfl
  | some f =>
      by_cases h : f = z <;> simp [faceValue, extendHole, liveFace, h]

private theorem sum_endpoint {X : Type*} [Fintype X] [DecidableEq X]
    (o : Option X) (x : X → 𝔽₂) :
    (∑ j, (if o = some j then 1 else 0) * x j) = (o.map x).getD 0 := by
  cases o with
  | none => simp
  | some a =>
      simpa only [Option.some.injEq, Option.map_some, Option.getD_some, ite_mul, one_mul,
        zero_mul] using
        (Finset.sum_ite_eq_of_mem Finset.univ a x (Finset.mem_univ a))

private theorem dual_row_apply (z : FaceCell p q) (S : Finset (Black p q))
    (x : BoundedFacesExceptHole z → 𝔽₂) (e : ↥S) :
    (endpointMatrix (dualRowEnds z S)).mulVecLin x e =
      faceBoundary (extendHole z x) e.val := by
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec_apply_eq_sum, endpointMatrix,
    Matrix.of_apply, add_mul, Finset.sum_add_distrib, dualRowEnds,
    faceBoundary_apply, faceValue_extendHole]
  exact congrArg₂ (· + ·) (sum_endpoint (liveFace z (dualEnds e.val).1) x)
    (sum_endpoint (liveFace z (dualEnds e.val).2) x)

/-- Restriction to surviving faces and extension by zero at the hole are inverse. -/
private def dualRightKernelEquiv (z : FaceCell p q) (S : Finset (Black p q)) :
    LinearMap.ker (endpointMatrix (dualRowEnds z S)).mulVecLin ≃ₗ[𝔽₂]
      HoleFacePotentialKernel S z := by
  let A := endpointMatrix (dualRowEnds z S)
  let toPotential (x : LinearMap.ker A.mulVecLin) : HoleFacePotentialKernel S z := by
    let φ : FacePotentialKernel S :=
      ⟨extendHole z x.val, (mem_facePotentialKernel_iff S _).mpr fun e he =>
        ((dual_row_apply z S x.val ⟨e, he⟩).symm).trans
          (congrFun (LinearMap.mem_ker.mp x.property) ⟨e, he⟩)⟩
    exact ⟨φ, (mem_holeFacePotentialKernel_iff S z φ).mpr (by
      change extendHole z x.val z = 0
      simp [extendHole])⟩
  let fromPotential (φ : HoleFacePotentialKernel S z) : LinearMap.ker A.mulVecLin := by
    let x : BoundedFacesExceptHole z → 𝔽₂ := fun f => φ.val.val f.val
    refine ⟨x, LinearMap.mem_ker.mpr ?_⟩
    have hzero := (mem_holeFacePotentialKernel_iff S z φ.val).mp φ.property
    have hExtend : extendHole z x = φ.val.val := extendHole_restrict z φ.val.val hzero
    funext e
    change (endpointMatrix (dualRowEnds z S)).mulVecLin x e = 0
    rw [dual_row_apply, hExtend]
    exact (mem_facePotentialKernel_iff S _).mp φ.val.property e.val e.property
  refine
    { toFun := toPotential
      invFun := fromPotential
      map_add' := ?_
      map_smul' := ?_
      left_inv := ?_
      right_inv := ?_ }
  · intro x y
    apply Subtype.ext
    apply Subtype.ext
    funext f
    change extendHole z (x.val + y.val) f = extendHole z x.val f + extendHole z y.val f
    by_cases hf : f ≠ z <;> simp [extendHole, hf, Pi.add_apply]
  · intro c x
    apply Subtype.ext
    apply Subtype.ext
    funext f
    change extendHole z (c • x.val) f = c • extendHole z x.val f
    by_cases hf : f ≠ z <;> simp [extendHole, hf, Pi.smul_apply]
  · intro x
    apply Subtype.ext
    funext f
    change extendHole z x.val f.val = x.val f
    simp [extendHole, f.property]
  · intro φ
    apply Subtype.ext
    apply Subtype.ext
    exact extendHole_restrict z φ.val.val
      ((mem_holeFacePotentialKernel_iff S z φ.val).mp φ.property)

private theorem finrank_transpose_ker_eq {E X : Type*} [Fintype E] [Fintype X]
    (A : Matrix E X 𝔽₂) (rowEquiv : E ≃ X) :
    Module.finrank 𝔽₂ (LinearMap.ker (Aᵀ).mulVecLin) =
      Module.finrank 𝔽₂ (LinearMap.ker A.mulVecLin) := by
  have hDomain : Module.finrank 𝔽₂ (E → 𝔽₂) = Module.finrank 𝔽₂ (X → 𝔽₂) := by
    simpa only [Module.finrank_pi] using Fintype.card_congr rowEquiv
  have hLeft := (Aᵀ).mulVecLin.finrank_range_add_finrank_ker
  have hRight := A.mulVecLin.finrank_range_add_finrank_ker
  change Aᵀ.rank + Module.finrank 𝔽₂ (LinearMap.ker (Aᵀ).mulVecLin) =
    Module.finrank 𝔽₂ (E → 𝔽₂) at hLeft
  change A.rank + Module.finrank 𝔽₂ (LinearMap.ker A.mulVecLin) =
    Module.finrank 𝔽₂ (X → 𝔽₂) at hRight
  rw [Matrix.rank_transpose, hDomain] at hLeft
  exact Nat.add_left_cancel (hLeft.trans hRight.symm)

/-- The dual reference makes the row matrix square. Its left kernel has the
same dimension as its right kernel of hole-constrained potentials. -/
theorem hDual {z : FaceCell p q} (S : SquareLabels z) (ref : DualSupported z S.val) :
    Nonempty (LinearMap.ker (ByunMatchingKernel.incidence ref.val (dualAlternate ref))
      ≃ HoleFacePotentialKernel S.val z) := by
  rw [dual_incidence_eq_transpose ref]
  have hdim := finrank_transpose_ker_eq (endpointMatrix (dualRowEnds z S.val)) ref.val
  exact ⟨((LinearEquiv.ofFinrankEq _ _ hdim).trans
    (dualRightKernelEquiv z S.val)).toEquiv⟩

end

end ByunMatchingIncidenceBridge

namespace ByunMinorConstantBridge

set_option autoImplicit false

open ByunAssignmentFibers ByunFiberCongruence ByunGridEncoding
open scoped BigOperators Matrix

noncomputable section

local notation "𝔽₂" => ZMod 2

variable {p q : ℕ} {z : FaceCell p q}

private abbrev FaceIndex (z : FaceCell p q) := Fin (Fintype.card (BoundedFacesExceptHole z))

private def extendHole (faces : FaceIndex z ≃ BoundedFacesExceptHole z)
    (x : FaceIndex z → 𝔽₂) (f : FaceCell p q) : 𝔽₂ :=
  if hf : f ≠ z then x (faces.symm ⟨f, hf⟩) else 0

private theorem extendHole_restrict (faces : FaceIndex z ≃ BoundedFacesExceptHole z)
    (φ : FaceCell p q → 𝔽₂) (hz : φ z = 0) :
    extendHole faces (fun j => φ (faces j).val) = φ := by
  funext f
  by_cases hf : f = z
  · subst f
    simp [extendHole, hz]
  · simp [extendHole, hf]

private theorem sum_faceIndicator (faces : FaceIndex z ≃ BoundedFacesExceptHole z)
    (x : FaceIndex z → 𝔽₂) (d : Dual p q) :
    (∑ j, (if d = some (faces j).val then 1 else 0) * x j) =
      faceValue (extendHole faces x) d := by
  cases d with
  | none => simp [faceValue]
  | some f =>
    by_cases hf : f = z
    · subst f
      have hz (j : FaceIndex z) : some z ≠ some (faces j).val :=
        fun h => (faces j).property (Option.some.inj h).symm
      simp [faceValue, extendHole, hz]
    · let k := faces.symm ⟨f, hf⟩
      have hk : faces k = ⟨f, hf⟩ := faces.apply_symm_apply _
      have htest (j : FaceIndex z) : some f = some (faces j).val ↔ k = j := by
        constructor
        · intro h
          apply faces.injective
          rw [hk]
          exact Subtype.ext (Option.some.inj h)
        · intro h
          subst j
          exact congrArg (fun a : BoundedFacesExceptHole z => some a.val) hk.symm
      simp only [htest, ite_mul, one_mul, zero_mul, faceValue, extendHole, dite_eq_left hf]
      exact Finset.sum_ite_eq_of_mem Finset.univ k x (Finset.mem_univ k)

private theorem binaryMinor_apply (S : ByunFiberCongruence.SquareLabels z) (rows : FaceIndex z ≃ ↥S.val)
    (faces : FaceIndex z ≃ BoundedFacesExceptHole z) (i j : FaceIndex z) :
    (Int.castRingHom 𝔽₂).mapMatrix (ByunFiberCongruence.groundedMinor S rows faces) i j =
      (if (dualEnds (rows i).val).1 = some (faces j).val then 1 else 0) +
      (if (dualEnds (rows i).val).2 = some (faces j).val then 1 else 0) := by
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, ByunFiberCongruence.groundedMinor,
    Matrix.submatrix_apply, ByunGroundedGram.groundedIncidence, Matrix.of_apply,
    map_sub, apply_ite, map_one, map_zero, CharTwo.sub_eq_add]
  by_cases hr : (dualEnds (rows i).val).2 = some (faces j).val <;> simp [hr]

private theorem binaryMinor_mulVec (S : ByunFiberCongruence.SquareLabels z) (rows : FaceIndex z ≃ ↥S.val)
    (faces : FaceIndex z ≃ BoundedFacesExceptHole z) (x : FaceIndex z → 𝔽₂)
    (i : FaceIndex z) :
    ((Int.castRingHom 𝔽₂).mapMatrix (ByunFiberCongruence.groundedMinor S rows faces) *ᵥ x) i =
      faceBoundary (extendHole faces x) (rows i).val := by
  simp only [Matrix.mulVec_apply_eq_sum, binaryMinor_apply, add_mul, Finset.sum_add_distrib,
    faceBoundary_apply]
  exact congrArg₂ (· + ·) (sum_faceIndicator faces x (dualEnds (rows i).val).1)
    (sum_faceIndicator faces x (dualEnds (rows i).val).2)

private theorem binaryMinor_kernel_iff (S : ByunFiberCongruence.SquareLabels z) (rows : FaceIndex z ≃ ↥S.val)
    (faces : FaceIndex z ≃ BoundedFacesExceptHole z) (x : FaceIndex z → 𝔽₂) :
    (Int.castRingHom 𝔽₂).mapMatrix (ByunFiberCongruence.groundedMinor S rows faces) *ᵥ x = 0 ↔
      extendHole faces x ∈ FacePotentialKernel S.val := by
  rw [mem_facePotentialKernel_iff]
  constructor
  · intro hx e he
    have h := congrFun hx (rows.symm ⟨e, he⟩)
    simpa only [binaryMinor_mulVec, Equiv.apply_symm_apply, Pi.zero_apply] using h
  · intro hx
    funext i
    rw [binaryMinor_mulVec]
    exact hx (rows i).val (rows i).property

/-- The binary grounded minor is nonsingular exactly when the dual nullity is zero. -/
theorem hDualDet (S : ByunFiberCongruence.SquareLabels z) (rows : FaceIndex z ≃ ↥S.val)
    (faces : FaceIndex z ≃ BoundedFacesExceptHole z) :
    dualNullity S = 0 ↔
      ((Int.castRingHom 𝔽₂).mapMatrix (ByunFiberCongruence.groundedMinor S rows faces)).det ≠ 0 := by
  change Module.finrank 𝔽₂ (HoleFacePotentialKernel S.val z) = 0 ↔ _
  rw [Submodule.finrank_eq_zero, Submodule.eq_bot_iff]
  constructor
  · intro hbot hdet
    obtain ⟨x, hx, hkernel⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    let φ : FacePotentialKernel S.val :=
      ⟨extendHole faces x, (binaryMinor_kernel_iff S rows faces x).1 hkernel⟩
    have hhole : φ ∈ HoleFacePotentialKernel S.val z :=
      (mem_holeFacePotentialKernel_iff S.val z φ).2 (by
        change extendHole faces x z = 0
        simp [extendHole])
    apply hx
    funext j
    have hj := congrArg (fun ψ : FacePotentialKernel S.val => ψ.val (faces j).val)
      (hbot φ hhole)
    change extendHole faces x (faces j).val = 0 at hj
    rw [extendHole, dite_eq_left (faces j).property] at hj
    change x (faces.symm (faces j)) = 0 at hj
    simpa only [Equiv.symm_apply_apply, Pi.zero_apply] using hj
  · intro hdet φ hφ
    let x : FaceIndex z → 𝔽₂ := fun j => φ.val (faces j).val
    have hExtend : extendHole faces x = φ.val :=
      extendHole_restrict faces φ.val ((mem_holeFacePotentialKernel_iff S.val z φ).1 hφ)
    have hx : x = 0 := by
      by_contra hx
      apply hdet
      refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨x, hx, ?_⟩
      apply (binaryMinor_kernel_iff S rows faces x).2
      rw [hExtend]
      exact φ.property
    apply Subtype.ext
    change φ.val = 0
    rw [← hExtend, hx]
    funext f
    simp [extendHole]

private theorem dualSupported_of_det (S : ByunFiberCongruence.SquareLabels z) (rows : FaceIndex z ≃ ↥S.val)
    (faces : FaceIndex z ≃ BoundedFacesExceptHole z)
    (hdet : (ByunFiberCongruence.groundedMinor S rows faces).det ≠ 0) :
    Nonempty (DualSupported z S.val) := by
  classical
  rw [Matrix.det_apply] at hdet
  obtain ⟨σ, _, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdet
  have hentry (i : FaceIndex z) : ByunFiberCongruence.groundedMinor S rows faces i (σ.symm i) ≠ 0 := by
    intro hi
    have hzero : (∏ j, ByunFiberCongruence.groundedMinor S rows faces (σ j) j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (σ.symm i)) (by
        simpa only [σ.apply_symm_apply] using hi)
    exact hσ (by rw [hzero, smul_zero])
  let f := rows.symm.trans (σ.symm.trans faces)
  refine ⟨⟨f, ?_⟩⟩
  intro e
  change (dualEnds e.val).1 = some (faces (σ.symm (rows.symm e))).val ∨
    (dualEnds e.val).2 = some (faces (σ.symm (rows.symm e))).val
  by_contra h
  obtain ⟨hl, hr⟩ := not_or.mp h
  apply hentry (rows.symm e)
  simp only [ByunFiberCongruence.groundedMinor, Matrix.submatrix_apply,
    ByunGroundedGram.groundedIncidence, Matrix.of_apply, Equiv.apply_symm_apply,
    hl, hr, ite_false, sub_zero]

private def edgeCoordinates {T : Finset (Black p q)} (rows : Primal p q ≃ ↥T) :
    (Primal p q → 𝔽₂) ≃ₗ[𝔽₂] (↥T →₀ 𝔽₂) :=
  (LinearEquiv.funCongrLeft 𝔽₂ 𝔽₂ rows.symm).trans
    (Finsupp.linearEquivFunOnFinite 𝔽₂ 𝔽₂ ↥T).symm

private theorem primalTranspose_apply (S : ByunFiberCongruence.SquareLabels z)
    (rows : Primal p q ≃ ↥(S.valᶜ : Finset (Black p q))) (w : Primal p q → 𝔽₂) :
    ((primalMatrix S rows)ᵀ).mulVecLin w =
      restrictedPrimalDivergence S.valᶜ (edgeCoordinates rows w) := by
  funext v
  let T : Finset (Black p q) := S.valᶜ
  let a := edgeCoordinates rows w
  change ((primalMatrix S rows)ᵀ).mulVecLin w v = primalDivergence (extendBlack T a) v
  rw [primalDivergence_apply]
  let term (e : Black p q) : 𝔽₂ :=
    (if (primalEnds e).1 = v then extendBlack T a e else 0) +
    (if (primalEnds e).2 = v then extendBlack T a e else 0)
  calc
    ((primalMatrix S rows)ᵀ).mulVecLin w v = ∑ i, term (rows i).val := by
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_apply_eq_sum, Matrix.transpose_apply,
        primalMatrix, Matrix.of_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : extendBlack T a (rows i).val = w i := by
        rw [extendBlack_apply_mem T a _ (rows i).property]
        change
          ((Finsupp.linearEquivFunOnFinite 𝔽₂ 𝔽₂ ↥T).symm (fun e => w (rows.symm e))) (rows i) =
            w i
        rw [Finsupp.linearEquivFunOnFinite_symm_apply, Equiv.symm_apply_apply]
      simp only [term, hi, add_mul, ite_mul, one_mul, zero_mul]
    _ = ∑ e : ↥T, term e.val := rows.sum_comp (fun e : ↥T => term e.val)
    _ = ∑ e ∈ T, term e := Finset.sum_coe_sort T term
    _ = ∑ e, term e := by
      apply Finset.sum_subset (Finset.subset_univ T)
      intro e _ he
      simp only [term, extendBlack_apply_notMem T a e he, ite_self, add_zero]

private theorem primalTranspose_finrank (S : ByunFiberCongruence.SquareLabels z)
    (rows : Primal p q ≃ ↥(S.valᶜ : Finset (Black p q))) :
    Module.finrank 𝔽₂ (LinearMap.ker ((primalMatrix S rows)ᵀ).mulVecLin) =
      primalNullity S := by
  let e := edgeCoordinates rows
  have hker : (EvenEdgesOn S.valᶜ).comap e.toLinearMap =
      LinearMap.ker ((primalMatrix S rows)ᵀ).mulVecLin := by
    apply Submodule.ext
    intro w
    change (restrictedPrimalDivergence S.valᶜ (edgeCoordinates rows w) = 0) ↔
      ((primalMatrix S rows)ᵀ).mulVecLin w = 0
    rw [primalTranspose_apply]
  have hdim := (e.ofSubmodule' (EvenEdgesOn S.valᶜ)).finrank_eq
  rwa [hker] at hdim

private theorem square_ker_finrank_eq_transpose {ι : Type*} [Fintype ι]
    (A : Matrix ι ι 𝔽₂) :
    Module.finrank 𝔽₂ (LinearMap.ker A.mulVecLin) =
      Module.finrank 𝔽₂ (LinearMap.ker (Aᵀ).mulVecLin) := by
  have hA := A.mulVecLin.finrank_range_add_finrank_ker
  have hAT := (Aᵀ).mulVecLin.finrank_range_add_finrank_ker
  change A.rank + Module.finrank 𝔽₂ (LinearMap.ker A.mulVecLin) = _ at hA
  change (Aᵀ).rank + Module.finrank 𝔽₂ (LinearMap.ker (Aᵀ).mulVecLin) = _ at hAT
  rw [Matrix.rank_transpose] at hAT
  exact Nat.add_left_cancel (hA.trans hAT.symm)

/-- In the zero-dual-nullity case, the primal right kernel consists of constants. -/
theorem hPrimalConstant (S : ByunFiberCongruence.SquareLabels z)
    (rows : FaceIndex z ≃ ↥S.val)
    (faces : FaceIndex z ≃ BoundedFacesExceptHole z)
    (primalRows : Primal p q ≃ ↥(S.valᶜ : Finset (Black p q)))
    (hd : dualNullity S = 0)
    (x : Primal p q → 𝔽₂) (hx : primalMatrix S primalRows *ᵥ x = 0) :
    ∀ i j, x i = x j := by
  have hIntDet : (ByunFiberCongruence.groundedMinor S rows faces).det ≠ 0 := by
    intro h
    apply (hDualDet S rows faces).1 hd
    rw [← (Int.castRingHom 𝔽₂).map_det (ByunFiberCongruence.groundedMinor S rows faces),
      h, map_zero]
  obtain ⟨dual⟩ := dualSupported_of_det S rows faces hIntDet
  have hRoot :=
    exists_facePotentialKernel_ne_zero_of_dual_tail_bijection S.val z dual.val dual.property
  have hPrimal : primalNullity S = 1 := by
    have hdim := finrank_holeFacePotentialKernel_add_one_of_exists_ne_zero S.val z hRoot
    change Module.finrank 𝔽₂ (HoleFacePotentialKernel S.val z) = 0 at hd
    rw [hd, zero_add, finrank_facePotentialKernel] at hdim
    exact hdim.symm
  let A := primalMatrix S primalRows
  have hdim : Module.finrank 𝔽₂ (LinearMap.ker A.mulVecLin) = 1 :=
    (square_ker_finrank_eq_transpose A).trans ((primalTranspose_finrank S primalRows).trans hPrimal)
  have hOne : (1 : Primal p q → 𝔽₂) ∈ LinearMap.ker A.mulVecLin := by
    apply LinearMap.mem_ker.mpr
    change primalMatrix S primalRows *ᵥ (1 : Primal p q → 𝔽₂) = 0
    have hsum (v : Primal p q) :
        (∑ j : Primal p q, if v = j then (1 : 𝔽₂) else 0) = 1 :=
      Finset.sum_ite_eq_of_mem Finset.univ v (fun _ => 1) (Finset.mem_univ v)
    funext i
    simpa only [Matrix.mulVec_apply_eq_sum, primalMatrix, Matrix.of_apply, Pi.one_apply,
      Pi.zero_apply, mul_one, Finset.sum_add_distrib, hsum] using
      CharTwo.add_self_eq_zero (1 : 𝔽₂)
  have hOneNe : (1 : Primal p q → 𝔽₂) ≠ 0 := by
    intro h
    exact one_ne_zero (congrFun h (0, 0) : (1 : 𝔽₂) = 0)
  have hspan := eq_span_singleton_of_mem_of_finrank_eq_one hdim hOne hOneNe
  have hxmem : x ∈ LinearMap.ker A.mulVecLin := LinearMap.mem_ker.mpr hx
  rw [hspan] at hxmem
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hxmem
  rw [← hc]
  intro i j
  rfl

end

end ByunMinorConstantBridge
