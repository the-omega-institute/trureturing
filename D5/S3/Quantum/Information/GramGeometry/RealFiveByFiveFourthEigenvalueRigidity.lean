/- GID: D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveFourthEigenvalueRigidity
   generality: I
   mirror-B: D5/B/S3/Quantum/Information/GramGeometry/RealFiveByFiveFourthEigenvalueRigidity
   mirror-E: none(waiver:kernel-checked-matrix-proof)
   anchors: []
   utility: none
   digest: The fifth eigenvalue is at most two when the fourth is at least four. -/

import D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveRigidityCancellation
import D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum
import D5.S3.Quantum.Information.GramGeometry.RealFlatRectangularOddPrefix
import Mathlib.LinearAlgebra.Center
import Mathlib.LinearAlgebra.Matrix.Bilinear

/-!
# Fourth-eigenvalue rigidity for a real five-by-five Gram

A common alignment of the top-five coefficient pencil and exact cancellation
on a transverse plane give a low-energy unit slice.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix
open scoped Matrix
open D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum.Internal

namespace D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveFourthEigenvalueRigidity

private abbrev V (n : ℕ) := Fin n → ℝ
private abbrev I5 := Fin 4 ⊕ Unit
private abbrev M5 := Matrix I5 I5 ℝ

open scoped RealInnerProductSpace
open D5.S3.Quantum.Information.GramGeometry.RealFlatRectangularOddPrefix.Internal
open D5.S3.Quantum.Foundation.FlatRealCompositionGram

private abbrev CoefficientSpace := EuclideanSpace ℝ (Fin 5)
private abbrev RawPencil := CoefficientSpace →ₗ[ℝ] Matrix (Fin 5) (Fin 5) ℝ

/-- The registered raw Gram factor supplies this cap on each unit coefficient. -/
private def UnitProductCap (A : RawPencil) : Prop :=
  ∀ z : CoefficientSpace, ‖z‖ = 1 → ∀ u v : Fin 5 → ℝ,
    (u ⬝ᵥ (A z *ᵥ v)) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v)

/-- Energy on the top four coefficient modes, with the fifth coordinate set to zero. -/
private def TopFourEnergy (A : RawPencil) : Prop :=
  ∀ z : CoefficientSpace, ‖z‖ = 1 → z (Fin.last 4) = 0 → 4 ≤ energy (A z)

/-- Data to construct after choosing a singular top-four unit reference. One left and
one right physical change act on the entire pencil. -/
private structure CommonAlignment (A : RawPencil) where
  e : I5 ≃ Fin 5
  coeff : V 5 ≃ₗ[ℝ] CoefficientSpace
  norm_sq : ∀ z, ‖coeff z‖ ^ 2 = z ⬝ᵥ z
  left : orthogonalGroup (Fin 5) ℝ
  right : orthogonalGroup (Fin 5) ℝ
  pencil : V 5 →ₗ[ℝ] M5
  aligned : ∀ z, reindex e e (pencil z) =
    (left : Matrix _ _ ℝ)ᵀ * A (coeff z) * (right : Matrix _ _ ℝ)
  energy_eq : ∀ z, energy (reindex e e (pencil z)) = energy (A (coeff z))
  cap : ∀ z x, (pencil z *ᵥ x) ⬝ᵥ (pencil z *ᵥ x) ≤ (z ⬝ᵥ z) * (x ⬝ᵥ x)
  cap_transpose : ∀ z x, ((pencil z)ᵀ *ᵥ x) ⬝ᵥ ((pencil z)ᵀ *ᵥ x) ≤
    (z ⬝ᵥ z) * (x ⬝ᵥ x)
  reference : V 5
  reference_unit : reference ⬝ᵥ reference = 1
  reference_top_four : coeff reference (Fin.last 4) = 0
  reference_block : pencil reference = fromBlocks (1 : Matrix (Fin 4) (Fin 4) ℝ) 0 0 0

/-- Construct a common alignment from the raw unit cap and top-four energy. -/
private def CommonAlignmentObligation : Prop :=
  ∀ A : RawPencil, UnitProductCap A → TopFourEnergy A → Nonempty (CommonAlignment A)

/-- Choose an isometric plane in the intersection of the top-four modes, the
reference orthogonal complement and the scalar corner kernel. -/
private def TransversePlaneObligation : Prop :=
  ∀ (A : RawPencil) (w : CommonAlignment A),
    ∃ p : V 2 →ₗ[ℝ] V 5,
      (∀ z u, p z ⬝ᵥ p u = z ⬝ᵥ u) ∧
      (∀ z, w.reference ⬝ᵥ p z = 0) ∧
      (∀ z, w.pencil (p z) (.inr ()) (.inr ()) = 0) ∧
      (∀ z, w.coeff (p z) (Fin.last 4) = 0)

/-- The three real coordinate constraints cut out a subspace of dimension at least
two in the common coefficient space. -/
private theorem transverse_plane_exists : TransversePlaneObligation := by
  intro A w
  let coeffPi := WithLp.linearEquiv 2 ℝ (V 5)
  let corner : M5 →ₗ[ℝ] ℝ :=
    { toFun := fun M => M (.inr ()) (.inr ()), map_add' := fun _ _ => rfl,
      map_smul' := fun _ _ => rfl }
  let refDot : V 5 →ₗ[ℝ] ℝ :=
    { toFun := fun z => w.reference ⬝ᵥ z, map_add' := fun _ _ => dotProduct_add _ _ _,
      map_smul' := fun _ _ => dotProduct_smul _ _ _ }
  let F : CoefficientSpace →ₗ[ℝ] V 3 := LinearMap.pi
    ![(LinearMap.proj (Fin.last 4)) ∘ₗ coeffPi.toLinearMap ∘ₗ
        w.coeff.toLinearMap ∘ₗ coeffPi.toLinearMap,
      refDot ∘ₗ coeffPi.toLinearMap,
      corner ∘ₗ w.pencil ∘ₗ coeffPi.toLinearMap]
  let S := F.ker
  have hdim : 2 ≤ Module.finrank ℝ S := by
    have h := F.finrank_range_add_finrank_ker
    have hb := F.range.finrank_le
    have hd : Module.finrank ℝ CoefficientSpace = 5 := by
      rw [coeffPi.finrank_eq]
      simp
    change Module.finrank ℝ F.range + Module.finrank ℝ S = _ at h
    rw [hd] at h
    have hb' : Module.finrank ℝ F.range ≤ 3 := by simpa using hb
    omega
  let b := stdOrthonormalBasis ℝ S
  let v : Fin 2 → S := b ∘ Fin.castLEEmb hdim
  have hv : Orthonormal ℝ v := b.orthonormal.comp _ (Fin.castLEEmb hdim).injective
  let P : V 2 →ₗ[ℝ] S := ∑ i, (LinearMap.proj i).smulRight (v i)
  let p := coeffPi.toLinearMap ∘ₗ S.subtype ∘ₗ P
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · intro z u
    have hP (x : V 2) : P x = ∑ i, x i • v i := by
      simp [P]
    have h := hv.inner_sum z u Finset.univ
    rw [← hP, ← hP, S.coe_inner, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct_comm] at h
    exact h
  · intro z
    have h := congrFun (LinearMap.mem_ker.mp (P z).property) (1 : Fin 3)
    exact h
  · intro z
    have h := congrFun (LinearMap.mem_ker.mp (P z).property) (2 : Fin 3)
    exact h
  · intro z
    have h := congrFun (LinearMap.mem_ker.mp (P z).property) (0 : Fin 3)
    exact h

private theorem common_frobenius_pairing (L R : orthogonalGroup (Fin 5) ℝ)
    (A B : Matrix (Fin 5) (Fin 5) ℝ) :
    (((L.valᵀ * A * R.val)ᵀ) * (L.valᵀ * B * R.val)).trace = (Aᵀ * B).trace := by
  have hL := (mem_orthogonalGroup_iff _ _).mp L.property
  have hR := (mem_orthogonalGroup_iff _ _).mp R.property
  simp only [transpose_mul, transpose_transpose]
  calc
    _ = (R.valᵀ * ((Aᵀ * (L.val * L.valᵀ) * B) * R.val)).trace := by
      simp only [mul_assoc]
    _ = (Aᵀ * B).trace := by
      rw [hL, mul_one, trace_mul_comm R.valᵀ, mul_assoc, hR, mul_one]

private theorem diagonal_of_singular_energy (M : Matrix (Fin 5) (Fin 5) ℝ)
    (hc : ((1 : Matrix (Fin 5) (Fin 5) ℝ) - Mᵀ * M).PosSemidef)
    (hd : M.det = 0) (he : 4 ≤ energy M) :
    ∃ L R : orthogonalGroup (Fin 5) ℝ, ∃ j : Fin 5,
      L.valᵀ * M * R.val = diagonal (fun i => if i = j then 0 else 1) := by
  obtain ⟨L, R, d, hd0, hLR⟩ := exists_real_orthogonal_diagonalization M
  let Q := L.valᵀ * M * R.val
  have hL := (mem_orthogonalGroup_iff _ _).mp L.property
  have hR := (mem_orthogonalGroup_iff' _ _).mp R.property
  have hQGram : Qᵀ * Q = R.valᵀ * (Mᵀ * M) * R.val := by
    simp only [Q, transpose_mul, transpose_transpose]
    calc
      _ = R.valᵀ * ((Mᵀ * (L.val * L.valᵀ) * M) * R.val) := by simp only [mul_assoc]
      _ = _ := by simp [hL, mul_assoc]
  have hQpsd : ((1 : Matrix (Fin 5) (Fin 5) ℝ) - Qᵀ * Q).PosSemidef := by
    rw [hQGram]
    simpa only [conjTranspose_eq_transpose_of_trivial, mul_sub, sub_mul, mul_one, hR]
      using hc.conjTranspose_mul_mul_same R.val
  change Q = diagonal d at hLR
  have hQsq : Qᵀ * Q = diagonal (fun i => d i ^ 2) := by
    rw [hLR, diagonal_transpose, diagonal_mul_diagonal]
    simp only [pow_two]
  have hd1 (i : Fin 5) : d i ^ 2 ≤ 1 := by
    rw [hQsq, ← diagonal_one, diagonal_sub, posSemidef_diagonal_iff] at hQpsd
    exact sub_nonneg.mp (hQpsd i)
  have hQdet : Q.det = 0 := by simp [Q, det_mul, hd]
  have hj : ∃ j, d j = 0 := by
    have ht := hQdet
    rw [hLR, det_diagonal] at ht
    obtain ⟨j, _, h⟩ := Finset.prod_eq_zero_iff.mp ht
    exact ⟨j,h⟩
  obtain ⟨j, hj⟩ := hj
  have htr : (Qᵀ * Q).trace = energy M := by
    rw [energy_eq_trace, hQGram, trace_mul_comm _ R.val, ← mul_assoc,
      (mem_orthogonalGroup_iff _ _).mp R.property, one_mul]
  have hsum : 4 ≤ ∑ i, d i ^ 2 := by
    rw [hQsq, trace_diagonal] at htr
    exact htr.symm ▸ he
  have hc4 : (Finset.univ.erase j).card = 4 := by simp
  have herase : (∑ i ∈ Finset.univ.erase j, d i ^ 2) = ∑ i, d i ^ 2 := by
    have h := Finset.sum_erase_add Finset.univ (fun i => d i ^ 2) (Finset.mem_univ j)
    simp [hj] at h ⊢
  have hz : (∑ i ∈ Finset.univ.erase j, (1 - d i ^ 2)) = 0 := by
    have hge := Finset.sum_nonneg (s := Finset.univ.erase j)
      (fun i _ => sub_nonneg.mpr (hd1 i))
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hc4, mul_one, herase] at hge ⊢
    push_cast at hge ⊢
    linarith
  have hones := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ.erase j)
    (fun i _ => sub_nonneg.mpr (hd1 i))).mp hz
  refine ⟨L, R, j, hLR.trans (congrArg diagonal ?_)⟩
  funext i
  by_cases hij : i = j
  · simp [hij, hj]
  · have hh := hones i (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
    have hi : d i = 1 := by
      apply (sq_eq_sq₀ (hd0 i) zero_le_one).mp
      linarith
    simp [hij, hi]

private theorem homogeneous_product_cap (A : RawPencil) (hA : UnitProductCap A)
    (z : CoefficientSpace) (x y : V 5) :
    (x ⬝ᵥ (A z *ᵥ y)) ^ 2 ≤ ‖z‖ ^ 2 * ((x ⬝ᵥ x) * (y ⬝ᵥ y)) := by
  by_cases hz : z = 0
  · simp [hz]
  let r := ‖z‖
  have hr : 0 < r := norm_pos_iff.mpr hz
  let w := r⁻¹ • z
  have hw : ‖w‖ = 1 := by
    rw [show w = r⁻¹ • z from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hr.le)]
    exact inv_mul_cancel₀ hr.ne'
  have hzw : z = r • w := by simp [w, smul_smul, hr.ne']
  calc
    _ = r ^ 2 * (x ⬝ᵥ (A w *ᵥ y)) ^ 2 := by
      rw [show A z = r • A w by rw [← map_smul, ← hzw], smul_mulVec, dotProduct_smul,
        smul_eq_mul, mul_pow]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hA w hw x y) (sq_nonneg r)

private theorem cap_of_pairing {ι : Type*} [Fintype ι] (B : Matrix ι ι ℝ) (q : ℝ) (hq : 0 ≤ q)
    (h : ∀ x y, (x ⬝ᵥ (B *ᵥ y)) ^ 2 ≤ q * ((x ⬝ᵥ x) * (y ⬝ᵥ y))) (y : ι → ℝ) :
    (B *ᵥ y) ⬝ᵥ (B *ᵥ y) ≤ q * (y ⬝ᵥ y) := by
  let d := (B *ᵥ y) ⬝ᵥ (B *ᵥ y)
  by_cases hd : d = 0
  · change d ≤ _
    rw [hd]
    exact mul_nonneg hq (dotProduct_star_self_nonneg y)
  have hp : 0 < d := lt_of_le_of_ne (dotProduct_star_self_nonneg (B *ᵥ y)) (Ne.symm hd)
  have hs : d*d ≤ d * (q * (y ⬝ᵥ y)) := by
    simpa only [d, pow_two, mul_left_comm q] using h (B *ᵥ y) y
  exact le_of_mul_le_mul_left hs hp

private theorem dot_relabel {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (x y : κ → ℝ) : (x ∘ e) ⬝ᵥ (y ∘ e) = x ⬝ᵥ y :=
  Equiv.sum_comp e fun i => x i * y i

private theorem reindexed_pairing (e : I5 ≃ Fin 5) (T : Matrix (Fin 5) (Fin 5) ℝ)
    (x y : I5 → ℝ) :
    x ⬝ᵥ (reindex e.symm e.symm T *ᵥ y) =
      (x ∘ e.symm) ⬝ᵥ (T *ᵥ (y ∘ e.symm)) := by
  have hmul : reindex e.symm e.symm T *ᵥ y = (T *ᵥ (y ∘ e.symm)) ∘ e := by
    ext i
    change ∑ j : I5, T (e i) (e j) * y j = ∑ j : Fin 5, T (e i) j * y (e.symm j)
    simpa only [Equiv.symm_apply_apply] using Equiv.sum_comp e (fun j => T (e i) j * y (e.symm j))
  rw [hmul, ← dot_relabel e (x ∘ e.symm)]
  have hx : (x ∘ e.symm) ∘ e = x := funext fun i => by simp
  rw [hx]

/-- A singular unit in the top-four modes fixes one common orthogonal input and output
alignment, preserving the product cap and the registered energy. -/
private theorem common_alignment_exists : CommonAlignmentObligation := by
  intro A hcap henergy
  let C := (WithLp.linearEquiv 2 ℝ (V 5)).symm
  let u : CoefficientSpace := C (Pi.single 0 1)
  let v : CoefficientSpace := C (Pi.single 1 1)
  have hC (z : V 5) : ‖C z‖ ^ 2 = z ⬝ᵥ z := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [dotProduct, pow_two]
    rfl
  have hu : ‖u‖ = 1 := by
    have h : ‖u‖ ^ 2 = 1 := (hC _).trans (by simp)
    nlinarith [norm_nonneg u]
  have hv : ‖v‖ = 1 := by
    have h : ‖v‖ ^ 2 = 1 := (hC _).trans (by simp)
    nlinarith [norm_nonneg v]
  have huv : ⟪u,v⟫ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    change Pi.single (1 : Fin 5) (1 : ℝ) ⬝ᵥ Pi.single 0 1 = 0
    simp
  obtain ⟨a, b, hz, hd⟩ :=
    RealFiveByFiveLeadingSpectrum.singular_unit_in_orthonormal_plane
      (by decide : Odd (Fintype.card (Fin 5))) A u v hu hv huv
  let z := a • u + b • v
  have hz4 : z (Fin.last 4) = 0 := by
    change a * (Pi.single 0 1 : V 5) (Fin.last 4) + b * (Pi.single 1 1 : V 5) (Fin.last 4) = 0
    simp
  obtain ⟨L, R, j, hLR⟩ := diagonal_of_singular_energy (A z)
    (contraction_of_squared_pairing _ (hcap z hz)) hd (henergy z hz hz4)
  let e₀ : I5 ≃ Fin 5 := (Equiv.sumCongr (Equiv.refl _) (Equiv.ofUnique Unit (Fin 1))).trans
    finSumFinEquiv
  let e := e₀.trans (Equiv.swap (e₀ (.inr ())) j)
  have hej : e (.inr ()) = j := by
    change Equiv.swap (e₀ (.inr ())) j (e₀ (.inr ())) = j
    exact Equiv.swap_apply_left _ _
  let T := mulRightLinearMap (Fin 5) ℝ R.val ∘ₗ
    mulLeftLinearMap (Fin 5) ℝ L.valᵀ ∘ₗ A ∘ₗ C.toLinearMap
  let P := (reindexLinearEquiv ℝ ℝ e.symm e.symm).toLinearMap ∘ₗ T
  have hP (x : V 5) : P x = reindex e.symm e.symm (L.valᵀ * A (C x) * R.val) := rfl
  have hrev (x : V 5) : reindex e e (P x) = L.valᵀ * A (C x) * R.val := by
    rw [hP]
    ext i k
    change (L.valᵀ * A (C x) * R.val) (e (e.symm i)) (e (e.symm k)) = _
    simp
  have henergy' (x : V 5) : energy (reindex e e (P x)) = energy (A (C x)) := by
    rw [hrev, energy_eq_trace, energy_eq_trace, common_frobenius_pairing L R]
  have hpair (x : V 5) (r s : I5 → ℝ) :
      (r ⬝ᵥ (P x *ᵥ s)) ^ 2 ≤ (x ⬝ᵥ x) * ((r ⬝ᵥ r) * (s ⬝ᵥ s)) := by
    let r' := r ∘ e.symm
    let s' := s ∘ e.symm
    rw [hP, reindexed_pairing]
    change (r' ⬝ᵥ (L.valᵀ * A (C x) * R.val) *ᵥ s') ^ 2 ≤ _
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_transpose_mulVec]
    have h := homogeneous_product_cap A hcap (C x) (L.val *ᵥ r') (R.val *ᵥ s')
    rw [hC, RealFiveByFiveLeadingSpectrum.dot_mulVec_mulVec,
      RealFiveByFiveLeadingSpectrum.dot_mulVec_mulVec,
      (mem_orthogonalGroup_iff' _ _).mp L.property,
      (mem_orthogonalGroup_iff' _ _).mp R.property, one_mulVec, one_mulVec,
      dot_relabel e.symm r r, dot_relabel e.symm s s] at h
    rwa [dotProduct_comm]
  refine ⟨{ e := e, coeff := C, norm_sq := hC, left := L, right := R, pencil := P,
            aligned := hrev, energy_eq := henergy'
            cap := (fun x => cap_of_pairing _ _ (dotProduct_star_self_nonneg x) (hpair x)),
            cap_transpose := ?_, reference := C.symm z, reference_unit := ?_,
            reference_top_four := ?_, reference_block := ?_ }⟩
  · intro x
    apply cap_of_pairing _ _ (dotProduct_star_self_nonneg x)
    intro r s
    rw [dotProduct_transpose_mulVec, mul_comm (r ⬝ᵥ r)]
    exact hpair x s r
  · rw [← hC, LinearEquiv.apply_symm_apply, hz, one_pow]
  · rw [LinearEquiv.apply_symm_apply]
    exact hz4
  · rw [hP, LinearEquiv.apply_symm_apply, hLR]
    ext i k
    have ha (r : I5) : e r = j ↔ r = .inr () := by
      nth_rw 1 [← hej]
      exact e.injective.eq_iff
    change (diagonal (fun r : Fin 5 => if r = j then (0 : ℝ) else 1)) (e i) (e k) =
      fromBlocks (1 : Matrix (Fin 4) (Fin 4) ℝ) 0 0 0 i k
    simp only [diagonal_apply, e.injective.eq_iff, ha]
    rcases i with i | i <;> rcases k with k | k
    · simp [one_apply]
    · simp
    · simp
    · cases i; cases k; simp

/-- The exact aligned theorem gives the raw-pencil energy conclusion once the common
alignment has been constructed. -/
private theorem raw_pencil_energy_le_two_of_alignment
    (halign : CommonAlignmentObligation)
    (A : RawPencil) (hcap : UnitProductCap A) (henergy : TopFourEnergy A) :
    ∃ z : CoefficientSpace, ‖z‖ = 1 ∧ energy (A z) ≤ 2 := by
  obtain ⟨w⟩ := halign A hcap henergy
  obtain ⟨p, hp, hperp, hcorner, htop⟩ := transverse_plane_exists A w
  have hnorm (z : V 5) (hz : z ⬝ᵥ z = 1) : ‖w.coeff z‖ = 1 := by
    have hs := (w.norm_sq z).trans hz
    nlinarith [norm_nonneg (w.coeff z)]
  obtain ⟨z, hz, _, he⟩ := RealFiveByFiveRigidityCancellation.aligned_pencil_rigidity
    w.e w.pencil w.cap w.cap_transpose w.reference w.reference_unit w.reference_block
    p hp hperp hcorner fun u hu => by
      rw [w.energy_eq]
      exact henergy _ (hnorm _ ((hp u u).trans hu)) (htop u)
  exact ⟨w.coeff z, hnorm z hz, (w.energy_eq z) ▸ he⟩

/-- The registered G factor and ordered Rayleigh readout transfer the conditional
pencil result to the original raw PSD Gram. -/
private theorem raw_product_bounded_fifth_le_two_of_alignment
    (B : Matrix (Fin 5 × Fin 5) (Fin 5 × Fin 5) ℝ) (hB : B.PosSemidef)
    (hbound : ∀ x y : Fin 5 → ℝ, productVector x y ⬝ᵥ (B *ᵥ productVector x y) ≤
      (x ⬝ᵥ x) * (y ⬝ᵥ y))
    (halign : CommonAlignmentObligation) :
    let l (i : Fin 5) := hB.isHermitian.eigenvalues₀
      (Fin.castLE (by decide : 5 ≤ Fintype.card (Fin 5 × Fin 5)) i)
    4 ≤ l 3 → l 4 ≤ 2 := by
  classical
  let l (i : Fin 5) := hB.isHermitian.eigenvalues₀
    (Fin.castLE (by decide : 5 ≤ Fintype.card (Fin 5 × Fin 5)) i)
  change 4 ≤ l 3 → l 4 ≤ 2
  intro hfour
  obtain ⟨_, G, _, _, hG, hnorm⟩ :=
    exists_rectangular_prefix_factors (by decide : 5 ≤ Fintype.card (Fin 5 × Fin 5)) B hB hbound
  change G * Gᵀ = diagonal l at hG
  have hl : Antitone l := fun _ _ h => hB.isHermitian.eigenvalues₀_antitone h
  have henergy (z : EuclideanSpace ℝ (Fin 5)) :
      energy (gramSlice G z) = ∑ i : Fin 5, l i * z i ^ 2 := by
    rw [energy_eq_trace]
    change ((rectangularGramSlice G z)ᵀ * rectangularGramSlice G z).trace = _
    rw [slice_trace, hG]
    unfold dotProduct
    exact Finset.sum_congr rfl fun i _ => by
      rw [mulVec_diagonal]
      ring
  have hn (z : EuclideanSpace ℝ (Fin 5)) (hz : ‖z‖ = 1) : ∑ i : Fin 5, z i ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, hz, one_pow]
  have hpair (z : EuclideanSpace ℝ (Fin 5)) (hz : ‖z‖ = 1) (x y : Fin 5 → ℝ) :
      (x ⬝ᵥ (gramSlice G z *ᵥ y)) ^ 2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
    rw [slice_pairing]
    have h := abs_real_inner_le_norm z
      (WithLp.toLp 2 (G *ᵥ productVector x y) : EuclideanSpace ℝ (Fin 5))
    rw [hz, one_mul] at h
    have hs := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).2 h
    rw [sq_abs, EuclideanSpace.real_norm_sq_eq] at hs
    exact hs.trans (by simpa only [pow_two, dotProduct] using hnorm x y)
  obtain ⟨z, hz, he⟩ := raw_pencil_energy_le_two_of_alignment halign (gramSlice G) hpair
    (fun x hx hx0 => by
    rw [henergy, ← mul_one (4 : ℝ), ← hn x hx, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : i = Fin.last 4
    · rw [hi, hx0]; norm_num
    · have hi3 : i ≤ (3 : Fin 5) := by
        have hb := i.isLt
        have hne : i.val ≠ 4 := fun h => hi (Fin.ext h)
        change i.val ≤ 3
        omega
      exact mul_le_mul_of_nonneg_right (hfour.trans (hl hi3)) (sq_nonneg _))
  apply le_trans _ he
  rw [henergy, ← mul_one (l 4), ← hn z hz, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (hl (Fin.le_last i)) (sq_nonneg _)

/-- A real raw PSD Gram with the unit product cap has fifth-largest eigenvalue at
most two whenever its fourth-largest eigenvalue is at least four. -/
theorem raw_product_bounded_five_by_five_fifth_eigenvalue_le_two_of_fourth_ge_four
    (B : Matrix (Fin 5 × Fin 5) (Fin 5 × Fin 5) ℝ) (hB : B.PosSemidef)
    (hbound : ∀ x y : Fin 5 → ℝ, productVector x y ⬝ᵥ (B *ᵥ productVector x y) ≤
      (x ⬝ᵥ x) * (y ⬝ᵥ y)) :
    let l (i : Fin 5) := hB.isHermitian.eigenvalues₀
      (Fin.castLE (by decide : 5 ≤ Fintype.card (Fin 5 × Fin 5)) i)
    4 ≤ l 3 → l 4 ≤ 2 :=
  raw_product_bounded_fifth_le_two_of_alignment B hB hbound common_alignment_exists

end D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveFourthEigenvalueRigidity
