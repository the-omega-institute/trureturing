/- GID: D5/S3/Quantum/FourierCircuit/BlochKernelPlane
   generality: G
   mirror-B: D5/B/S3/Quantum/FourierCircuit/BlochKernelPlane
   mirror-E: none(waiver:literal-cross-kernel-plane-and-projector-readout)
   anchors: []
   utility: none
   digest: Exact rank-two criterion, independently injective Bloch-plane factors, and frame-free Gram readout. -/

import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

open Matrix
open scoped Matrix

namespace D5.S3.Quantum.FourierCircuit.BlochKernelPlane

abbrev V4 := Fin 4 → ℝ
abbrev V3 := Fin 3 → ℝ

def annihilator (d : V4) : Submodule ℝ V4 :=
  ((dotProductBilin ℝ ℝ) d).ker

private theorem self_dot_eq_zero {n : Type*} [Fintype n] (x : n → ℝ)
    (h : x ⬝ᵥ x = 0) : x = 0 := by
  funext i
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
    (f := fun j => x j*x j) (fun j _ => mul_self_nonneg _)).mp h i (Finset.mem_univ i)
  exact (mul_eq_zero.mp hz).elim id id

private theorem annihilator_rank (d : V4) (hd : d ≠ 0) :
    Module.finrank ℝ (annihilator d) = 3 := by
  let A : V4 →ₗ[ℝ] ℝ := dotProductBilin ℝ ℝ d
  have hz : A d ≠ 0 := fun h => hd (self_dot_eq_zero d h)
  have hs : Function.Surjective A := by
    intro t
    refine ⟨(t / A d) • d, ?_⟩
    rw [map_smul]
    change t / A d * A d = t
    exact div_mul_cancel₀ _ hz
  have h := A.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h
  change Module.finrank ℝ ↥A.ker = 3
  omega

private theorem transpose_injective (D : Matrix (Fin 3) (Fin 4) ℝ)
    (hs : Function.Surjective D.mulVecLin) : Function.Injective Dᵀ.mulVecLin := by
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro x hx
  have hx' : Dᵀ *ᵥ x = 0 := hx
  obtain ⟨y,hy⟩ := hs x
  have hy' : D *ᵥ y = x := hy
  have h := Matrix.dotProduct_mulVec y Dᵀ x
  rw [hx', dotProduct_zero, Matrix.vecMul_transpose, hy'] at h
  exact self_dot_eq_zero x h.symm

/-- The actual transpose image is the Euclidean annihilator of the given
nonzero kernel generator of the literal Bloch matrix. -/
theorem transpose_image_eq_annihilator (D : Matrix (Fin 3) (Fin 4) ℝ)
    (hs : Function.Surjective D.mulVecLin) (d : V4) (hd : d ≠ 0) (hD : D*ᵥd=0) :
    Dᵀ.mulVecLin.range = annihilator d := by
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨y,rfl⟩
    change d ⬝ᵥ (Dᵀ *ᵥ y) = 0
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hD]
    simp [dotProduct]
  · rw [annihilator_rank d hd, LinearMap.finrank_range_of_inj (transpose_injective D hs),
      Module.finrank_fin_fun]

/-- Literal transpose transport: ker(B*Dᵀ) is equivalent to the intersection
of the actual B kernel and the D-kernel annihilator. -/
noncomputable def crossKernelEquiv (B D : Matrix (Fin 3) (Fin 4) ℝ)
    (hs : Function.Surjective D.mulVecLin) (d : V4) (hd : d ≠ 0) (hD : D*ᵥd=0) :
    (B*Dᵀ).mulVecLin.ker ≃ₗ[ℝ] (B.mulVecLin.ker ⊓ annihilator d : Submodule ℝ V4) := by
  let f : (B*Dᵀ).mulVecLin.ker →ₗ[ℝ] (B.mulVecLin.ker ⊓ annihilator d : Submodule ℝ V4) :=
    LinearMap.codRestrict _ (Dᵀ.mulVecLin.domRestrict _) (fun x => by
      refine ⟨?_, ?_⟩
      · have hx := x.property
        change (B * Dᵀ) *ᵥ x.val = 0 at hx
        change B *ᵥ (Dᵀ *ᵥ x.val) = 0
        rwa [Matrix.mulVec_mulVec]
      · rw [← transpose_image_eq_annihilator D hs d hd hD]
        exact LinearMap.mem_range_self _ _)
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    apply Subtype.ext
    exact transpose_injective D hs (congrArg Subtype.val h)
  · intro z
    let z0 := z.val
    have hz : z0 ∈ Dᵀ.mulVecLin.range := by
      rw [transpose_image_eq_annihilator D hs d hd hD]
      exact z.property.2
    obtain ⟨x, hx⟩ := hz
    have hker : x ∈ (B*Dᵀ).mulVecLin.ker := by
      rw [Matrix.mulVecLin_mul, LinearMap.ker_comp]
      show Dᵀ.mulVecLin x ∈ B.mulVecLin.ker
      rw [hx]
      exact z.property.1
    exact ⟨⟨x,hker⟩, Subtype.ext hx⟩

/-- At full marginal rank with actual one-dimensional kernels, cross rank
two is exactly orthogonality of the two kernel lines. -/
theorem cross_rank_two_iff (B D : Matrix (Fin 3) (Fin 4) ℝ)
    (hs : Function.Surjective D.mulVecLin) (b d : V4) (hb : b ≠ 0) (hd : d ≠ 0)
    (hB : B.mulVecLin.ker = ℝ ∙ b) (hD : D*ᵥd=0) :
    Module.finrank ℝ (B*Dᵀ).mulVecLin.range = 2 ↔ d ⬝ᵥ b = 0 := by
  have hdim := (crossKernelEquiv B D hs d hd hD).finrank_eq
  rw [hB] at hdim
  have htotal := (B*Dᵀ).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun, hdim] at htotal
  have hbspan : b ∈ (ℝ ∙ b : Submodule ℝ V4) := Submodule.subset_span (Set.mem_singleton _)
  have h1 : Module.finrank ℝ ↥(ℝ ∙ b : Submodule ℝ V4) = 1 := finrank_span_singleton hb
  constructor
  · intro hr
    have h2 : Module.finrank ℝ ↥((ℝ ∙ b : Submodule ℝ V4) ⊓ annihilator d) = 1 := by omega
    have he : (ℝ ∙ b : Submodule ℝ V4) ⊓ annihilator d = ℝ ∙ b :=
      Submodule.eq_of_le_of_finrank_le inf_le_left (by rw [h1,h2])
    have hz : b ∈ (ℝ ∙ b : Submodule ℝ V4) ⊓ annihilator d := he.symm ▸ hbspan
    exact hz.2
  · intro h
    have hs' : (ℝ ∙ b : Submodule ℝ V4) ≤ annihilator d :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h)
    rw [inf_eq_left.mpr hs',h1] at htotal
    omega

/-- Cross-multiplication cancels the two distinct killed kernel directions
on their correct sides. The readout is literal, not a fitted quadratic surrogate. -/
theorem literal_projection_cancellation
    (B D : Matrix (Fin 3) (Fin 4) ℝ) (b d : V4)
    (hB : B*ᵥb=0) (hD : D*ᵥd=0) :
    B * (1 - vecMulVec b b - vecMulVec d d) * Dᵀ = B*Dᵀ := by
  have hL : B * vecMulVec b b = 0 := by
    rw [Matrix.mul_vecMulVec,hB]
    ext i j; simp [vecMulVec]
  have hR : vecMulVec d d * Dᵀ = 0 := by
    rw [Matrix.vecMulVec_mul, Matrix.vecMul_transpose, hD]
    ext i j; simp [vecMulVec]
  rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, hL, sub_zero,
    Matrix.sub_mul, Matrix.mul_assoc, hR]
  simp

/-- Given the common input plane, the two actual images are independently
injective; there is no condition equating their two output frames. -/
theorem compressed_injective
    (B : Matrix (Fin 3) (Fin 4) ℝ) (b : V4)
    (E : Matrix (Fin 4) (Fin 2) ℝ)
    (hB : B.mulVecLin.ker = ℝ ∙ b)
    (hEtE : Eᵀ * E = 1) (hEb : Eᵀ *ᵥ b = 0) :
    Function.Injective (B*E).mulVecLin := by
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro x hx
  have hz : E *ᵥ x ∈ B.mulVecLin.ker := by
    change (B*E) *ᵥ x = 0 at hx
    change B *ᵥ (E *ᵥ x) = 0
    rwa [Matrix.mulVec_mulVec]
  rw [hB] at hz
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hz
  have he := congrArg (fun y => Eᵀ *ᵥ y) hc
  rw [Matrix.mulVec_smul, hEb, smul_zero, Matrix.mulVec_mulVec, hEtE, Matrix.one_mulVec] at he
  exact he.symm

/-- Literal compression preserves the original cross coefficient. -/
theorem compressed_cross
    (B D : Matrix (Fin 3) (Fin 4) ℝ) (b d : V4)
    (E : Matrix (Fin 4) (Fin 2) ℝ)
    (hB : B*ᵥb=0) (hD : D*ᵥd=0)
    (hP : E*Eᵀ = 1 - vecMulVec b b - vecMulVec d d) :
    (B*E)*(D*E)ᵀ = B*Dᵀ := by
  rw [Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc B E Eᵀ,
    hP, literal_projection_cancellation B D b d hB hD]

private theorem self_dot_pos (x : V4) (hx : x ≠ 0) : 0 < x ⬝ᵥ x := by
  apply lt_of_le_of_ne
  · exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  · exact fun he => hx (self_dot_eq_zero x he.symm)

private theorem unit_of_nonzero (x : V4) (hx : x ≠ 0) :
    let u := (√(x ⬝ᵥ x))⁻¹ • x
    u ⬝ᵥ u = 1 := by
  dsimp only
  rw [smul_dotProduct, dotProduct_smul]
  have hs := Real.sq_sqrt (self_dot_pos x hx).le
  have hsn : √(x ⬝ᵥ x) ≠ 0 := (Real.sqrt_pos.mpr (self_dot_pos x hx)).ne'
  let r := √(x ⬝ᵥ x)
  change r⁻¹ * (r⁻¹ * (x ⬝ᵥ x)) = 1
  have hrr : x ⬝ᵥ x = r*r := by simpa only [pow_two] using hs.symm
  rw [hrr, inv_mul_cancel_left₀ hsn, inv_mul_cancel₀ hsn]

private def commonPlane (b d : V4) : Submodule ℝ V4 :=
  annihilator b ⊓ annihilator d

private theorem commonPlaneRank (b d : V4) (hbb : b ⬝ᵥ b = 1)
    (hdd : d ⬝ᵥ d = 1) (hbd : b ⬝ᵥ d = 0) :
    Module.finrank ℝ (commonPlane b d) = 2 := by
  let L : V4 →ₗ[ℝ] ℝ × ℝ := (dotProductBilin ℝ ℝ b).prod (dotProductBilin ℝ ℝ d)
  have hdb : d ⬝ᵥ b = 0 := (dotProduct_comm d b).trans hbd
  have hS : Function.Surjective L := by
    intro q
    refine ⟨q.1 • b + q.2 • d, ?_⟩
    apply Prod.ext
    · change b ⬝ᵥ (q.1 • b + q.2 • d) = q.1
      rw [dotProduct_add, dotProduct_smul,dotProduct_smul,hbb,hbd]
      simp
    · change d ⬝ᵥ (q.1 • b + q.2 • d) = q.2
      rw [dotProduct_add,dotProduct_smul,dotProduct_smul,hdb,hdd]
      simp
  have H := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hS, finrank_top,Module.finrank_prod, Module.finrank_self,
    Module.finrank_fin_fun] at H
  have hK : L.ker = commonPlane b d := LinearMap.ker_prod _ _
  rw [hK] at H
  omega

private theorem projection_action (b d x : V4) :
    (1-vecMulVec b b-vecMulVec d d : Matrix (Fin 4) (Fin 4) ℝ)*ᵥx =
      x - (b ⬝ᵥ x) • b - (d ⬝ᵥ x) • d := by
  rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec,
    Matrix.vecMulVec_mulVec]
  ext i
  change x i - b i*(b ⬝ᵥ x) - d i*(d ⬝ᵥ x) =
    x i - (b ⬝ᵥ x)*b i - (d ⬝ᵥ x)*d i
  ring

private theorem projection_mem_plane (b d x : V4) (hbb : b ⬝ᵥ b = 1)
    (hdd : d ⬝ᵥ d = 1) (hbd : b ⬝ᵥ d = 0) :
    (1-vecMulVec b b-vecMulVec d d : Matrix (Fin 4) (Fin 4) ℝ)*ᵥx ∈ commonPlane b d := by
  have hdb : d ⬝ᵥ b = 0 := (dotProduct_comm d b).trans hbd
  rw [projection_action]
  constructor
  · change b ⬝ᵥ (x - (b ⬝ᵥ x) • b - (d ⬝ᵥ x) • d) = 0
    rw [dotProduct_sub,dotProduct_sub,dotProduct_smul,dotProduct_smul,hbb,hbd]
    simp
  · change d ⬝ᵥ (x - (b ⬝ᵥ x) • b - (d ⬝ᵥ x) • d) = 0
    rw [dotProduct_sub,dotProduct_sub,dotProduct_smul,dotProduct_smul,hdb,hdd]
    simp

set_option maxHeartbeats 800000 in
/-- The original common orthogonal plane has an actual orthonormal
two-column matrix whose outer frame product is the common projector. -/
theorem exists_common_frame (b d : V4) (hbb : b ⬝ᵥ b = 1)
    (hdd : d ⬝ᵥ d = 1) (hbd : b ⬝ᵥ d = 0) :
    ∃ E : Matrix (Fin 4) (Fin 2) ℝ,
      Eᵀ*E = 1 ∧ Eᵀ *ᵥ b = 0 ∧ Eᵀ *ᵥ d = 0 ∧
      E*Eᵀ = 1-vecMulVec b b-vecMulVec d d := by
  classical
  let W := commonPlane b d
  have hW : Module.finrank ℝ W = 2 := commonPlaneRank b d hbb hdd hbd
  let K := Module.finBasisOfFinrankEq ℝ W hW
  let x : V4 := (K 0).val
  let y : V4 := (K 1).val
  have hx0 : x ≠ 0 := by
    intro h
    exact K.ne_zero 0 (Subtype.ext h)
  let c := (√(x ⬝ᵥ x))⁻¹
  let u : V4 := c • x
  have huu : u ⬝ᵥ u = 1 := unit_of_nonzero x hx0
  let z : V4 := y - (u ⬝ᵥ y) • u
  have hz0 : z ≠ 0 := by
    intro h
    have hh : y = ((u ⬝ᵥ y)*c) • x := by
      simpa [z, u, smul_smul] using sub_eq_zero.mp h
    have hk : K 1 = ((u ⬝ᵥ y)*c) • K 0 := Subtype.ext hh
    have hw := congrArg (fun w : W => K.repr w (1 : Fin 2)) hk
    simp [Module.Basis.repr_self] at hw
  let v : V4 := (√(z ⬝ᵥ z))⁻¹ • z
  have hvv : v ⬝ᵥ v = 1 := unit_of_nonzero z hz0
  have huv : u ⬝ᵥ v = 0 := by
    have hn : u ⬝ᵥ z = 0 := by
      change u ⬝ᵥ (y-(u ⬝ᵥ y) • u) = 0
      rw [dotProduct_sub,dotProduct_smul,huu]
      simp
    dsimp only [v]
    rw [dotProduct_smul,hn,smul_zero]
  have hvu : v ⬝ᵥ u = 0 := (dotProduct_comm v u).trans huv
  have huW : u ∈ W := W.smul_mem _ (K 0).property
  have hvW : v ∈ W := W.smul_mem _ (W.sub_mem (K 1).property (W.smul_mem _ huW))
  let E : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of (fun i j => ![u i,v i] j)
  have hE : Eᵀ*E = 1 := by
    ext i j
    fin_cases i <;> fin_cases j
    · exact huu
    · exact huv
    · exact hvu
    · exact hvv
  have hEt (q : V4) : Eᵀ*ᵥq = ![u ⬝ᵥ q,v ⬝ᵥ q] := by
    funext i
    fin_cases i <;> rfl
  have hEb : Eᵀ*ᵥb = 0 := by
    have hbu : b ⬝ᵥ u = 0 := huW.1
    have hbv : b ⬝ᵥ v = 0 := hvW.1
    rw [hEt, dotProduct_comm u b, dotProduct_comm v b,hbu,hbv]
    funext i; fin_cases i <;> rfl
  have hEd : Eᵀ*ᵥd = 0 := by
    have hdu : d ⬝ᵥ u = 0 := huW.2
    have hdv : d ⬝ᵥ v = 0 := hvW.2
    rw [hEt, dotProduct_comm u d, dotProduct_comm v d,hdu,hdv]
    funext i; fin_cases i <;> rfl
  have hEr : E.mulVecLin.range = W := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨q,rfl⟩
      change E*ᵥq ∈ W
      have he : E*ᵥq = q 0 • u + q 1 • v := by
        funext i
        change (∑ j, ![u i,v i] j * q j) = _
        rw [Fin.sum_univ_two]
        change u i * q 0 + v i * q 1 = q 0*u i+q 1*v i
        ring
      rw [he]
      exact W.add_mem (W.smul_mem _ huW) (W.smul_mem _ hvW)
    · have hI : Function.Injective E.mulVecLin := by
        intro i j hij
        change E*ᵥi = E*ᵥj at hij
        have hz := congrArg (fun q => Eᵀ*ᵥq) hij
        simpa only [Matrix.mulVec_mulVec,hE,Matrix.one_mulVec] using hz
      rw [hW,LinearMap.finrank_range_of_inj hI,Module.finrank_fin_fun]
  refine ⟨E,hE,hEb,hEd,?_⟩
  let P : Matrix (Fin 4) (Fin 4) ℝ := 1-vecMulVec b b-vecMulVec d d
  apply Matrix.mulVec_injective
  funext q
  have hmem : P*ᵥq ∈ E.mulVecLin.range :=
    hEr.symm ▸ projection_mem_plane b d q hbb hdd hbd
  obtain ⟨w,hw⟩ := hmem
  have hsame : Eᵀ*ᵥ(P*ᵥq) = Eᵀ*ᵥq := by
    dsimp only [P]
    rw [projection_action,Matrix.mulVec_sub,Matrix.mulVec_sub,Matrix.mulVec_smul,
      Matrix.mulVec_smul,hEb,hEd,smul_zero,smul_zero,sub_zero,sub_zero]
  change E*ᵥw = P*ᵥq at hw
  change (E*Eᵀ)*ᵥq = P*ᵥq
  have hunit : Eᵀ *ᵥ (E *ᵥ w) = w := by
    rw [Matrix.mulVec_mulVec,hE,Matrix.one_mulVec]
  calc
    (E*Eᵀ)*ᵥq = E*ᵥ(Eᵀ*ᵥq) := by rw [Matrix.mulVec_mulVec]
    _ = E*ᵥ(Eᵀ*ᵥ(E*ᵥw)) := by rw [hw,hsame]
    _ = E*ᵥw := by rw [hunit]
    _ = P*ᵥq := hw

/-- At rank two the actual cross coefficient factors through one canonical
input projector, supplying independently injective two-column images on the
two output sides. No output frame or common eigenbasis is postulated. -/
theorem actual_kernel_plane_factor
    (B D : Matrix (Fin 3) (Fin 4) ℝ)
    (hs : Function.Surjective D.mulVecLin) (b d : V4)
    (hbb : b ⬝ᵥ b = 1) (hdd : d ⬝ᵥ d = 1)
    (hB : B.mulVecLin.ker = ℝ ∙ b) (hD : D.mulVecLin.ker = ℝ ∙ d)
    (hr : Module.finrank ℝ (B*Dᵀ).mulVecLin.range = 2) :
    ∃ E : Matrix (Fin 4) (Fin 2) ℝ,
      Eᵀ*E = 1 ∧ E*Eᵀ = 1-vecMulVec b b-vecMulVec d d ∧
      (B*E)*(D*E)ᵀ = B*Dᵀ ∧
      Function.Injective (B*E).mulVecLin ∧ Function.Injective (D*E).mulVecLin := by
  have hb : b ≠ 0 := by intro h; simp [h,dotProduct] at hbb
  have hd : d ≠ 0 := by intro h; simp [h,dotProduct] at hdd
  have hbKer : B*ᵥb=0 := by
    change b ∈ B.mulVecLin.ker
    rw [hB]
    exact Submodule.subset_span (Set.mem_singleton _)
  have hdKer : D*ᵥd=0 := by
    change d ∈ D.mulVecLin.ker
    rw [hD]
    exact Submodule.subset_span (Set.mem_singleton _)
  have hdb := (cross_rank_two_iff B D hs b d hb hd hB hdKer).mp hr
  have hbd := (dotProduct_comm b d).trans hdb
  obtain ⟨E,ha,hEb,hEd,hP⟩ := exists_common_frame b d hbb hdd hbd
  exact ⟨E,ha,hP,compressed_cross B D b d E hbKer hdKer hP,
    compressed_injective B b E hB ha hEb,compressed_injective D d E hD ha hEd⟩

/-- The effect of compressing a 4 by 4 Gram onto its common 2-plane, evaluated
without a frame choice on the right-hand side. -/
theorem projected_det (G : Matrix (Fin 4) (Fin 4) ℝ)
    (E : Matrix (Fin 4) (Fin 2) ℝ) (P : Matrix (Fin 4) (Fin 4) ℝ) (hP : E*Eᵀ=P) :
    (Eᵀ*G*E).det = ((trace (P*G))^2 - trace ((P*G)*(P*G)))/2 := by
  let Z := Eᵀ*G*E
  have h1 : trace Z = trace (P*G) := by
    dsimp only [Z]
    rw [trace_mul_comm (Eᵀ*G) E, ← Matrix.mul_assoc, hP]
  have h2 : trace (Z*Z) = trace ((P*G)*(P*G)) := by
    have h : Z*Z = (Eᵀ*G*P*G)*E := by
      dsimp only [Z]
      rw [← hP]
      simp only [Matrix.mul_assoc]
    rw [h,trace_mul_comm,show E*(Eᵀ*G*P*G) = (E*Eᵀ)*G*P*G by
      simp only [Matrix.mul_assoc],hP,Matrix.mul_assoc (P*G) P G]
  rw [← h1,← h2]
  change Z.det = _
  rw [Matrix.det_fin_two]
  simp [Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two]
  ring

/-- With the literal cross factorization the squared-singular-value
product is the product of the two compressed Gram determinants, each
itself an invariant of the common projector rather than the frame. -/
theorem cross_gram_projector_invariants
    (B D : Matrix (Fin 3) (Fin 4) ℝ)
    (E : Matrix (Fin 4) (Fin 2) ℝ) (P : Matrix (Fin 4) (Fin 4) ℝ)
    (hP : E*Eᵀ=P) (hC : (B*E)*(D*E)ᵀ = B*Dᵀ) :
    let C := B*Dᵀ
    let G := Bᵀ*B
    let H := Dᵀ*D
    let score := fun M : Matrix (Fin 4) (Fin 4) ℝ =>
      ((trace (P*M))^2 - trace ((P*M)*(P*M)))/2
    trace (C*Cᵀ) = trace (G*H) ∧
    ((trace (C*Cᵀ))^2-trace ((C*Cᵀ)*(C*Cᵀ)))/2 = score G*score H := by
  dsimp only
  constructor
  · have hh : (B*Dᵀ)*(B*Dᵀ)ᵀ = (B*(Dᵀ*D))*Bᵀ := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [hh,trace_mul_comm,← Matrix.mul_assoc]
  · let U := B*E
    let V := D*E
    let A := Uᵀ*U
    let J := Vᵀ*V
    let Z := U*J
    have hM : (B*Dᵀ)*(B*Dᵀ)ᵀ = Z*Uᵀ := by
      rw [← hC]
      simp only [Z,U,V,J,Matrix.transpose_mul,Matrix.transpose_transpose, Matrix.mul_assoc]
    have hfirst : trace (Z*Uᵀ) = trace (A*J) := by
      rw [trace_mul_comm]
      simp only [Z,A,Matrix.mul_assoc]
    have hsecond : trace ((Z*Uᵀ)*(Z*Uᵀ)) = trace ((A*J)*(A*J)) := calc
      _ = trace (((Z*Uᵀ)*Z)*Uᵀ) := by simp only [Matrix.mul_assoc]
      _ = trace (Uᵀ*(((Z*Uᵀ)*Z))) := trace_mul_comm _ _
      _ = _ := by simp only [Z,A,Matrix.mul_assoc]
    have ht (M : Matrix (Fin 2) (Fin 2) ℝ) :
        ((trace M)^2 - trace (M*M))/2 = M.det := by
      rw [Matrix.det_fin_two]
      simp [Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two]
      ring
    have hG : A = Eᵀ*(Bᵀ*B)*E := by
      simp only [A,U,Matrix.transpose_mul,Matrix.mul_assoc]
    have hH : J = Eᵀ*(Dᵀ*D)*E := by
      simp only [J,V,Matrix.transpose_mul,Matrix.mul_assoc]
    rw [hM,hfirst,hsecond,ht,Matrix.det_mul,hG,hH,projected_det _ E P hP,
      projected_det _ E P hP]

end D5.S3.Quantum.FourierCircuit.BlochKernelPlane
