/- GID: D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveAdaptedFrame
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:kernel-checked-matrix-proof)
   anchors: []
   utility: none
   digest: Orthogonal transport, covariance trace and symmetric defects in the adapted frame. -/

import D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveAlignedCovariance
import D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveProjectionCovariance
import D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveSkewCanonical
import D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveSkewPolar
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

namespace D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveAdaptedFrame

open D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveSkewCanonical
open D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveSkewPolar
open D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveProjectionCovariance

section

open Matrix
open scoped BigOperators

namespace ExactFifthBound

local notation "M₄" => Matrix (Fin 4) (Fin 4) ℝ
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℝ
local notation "Four" => Fin 2 ⊕ Fin 2

/-- The coordinate projection onto the first (isotropic) block. -/
def firstBlockProjection : Matrix Four Four ℝ :=
  fromBlocks (1 : M₂) 0 0 0

private theorem trace_reindex (e : Four ≃ Fin 4) (A : Matrix Four Four ℝ) :
    (reindex e e A).trace = A.trace :=
  e.symm.sum_comp (fun i => A i i)

private theorem trace_first_mul_gram (L R : M₂) :
    let B : Matrix Four Four ℝ := fromBlocks 0 (-Lᵀ) L R
    (firstBlockProjection * (Bᵀ * B)).trace = SkewBlock.frobSq L := by
  intro B
  rw [show B = fromBlocks 0 (-Lᵀ) L R by rfl, firstBlockProjection,
    fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
  simp only [transpose_zero, Matrix.zero_mul, Matrix.mul_zero, zero_add,
    Matrix.one_mul, add_zero]
  rw [← SkewBlock.trace_transpose_mul_self]
  simp [Matrix.trace, Fintype.sum_sum_type]

private theorem conjugation_mul (A B U : M₄) (hU : Uᵀ * U = 1) :
    (U * A * Uᵀ) * (U * B * Uᵀ) = U * (A * B) * Uᵀ := by
  calc
    _ = U * A * (Uᵀ * U) * B * Uᵀ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hU, mul_one, Matrix.mul_assoc U A B]

/-- The skew contribution to the trace on the isotropic plane is the
squared Frobenius norm of the off-diagonal block. -/
theorem trace_isotropic_skew_gram (e : Four ≃ Fin 4) (U : M₄) (hU : Uᵀ * U = 1)
    (K P : M₄) (L R : M₂)
    (hK : K = U * reindex e e (fromBlocks 0 (-Lᵀ) L R) * Uᵀ)
    (hP : 1 - P = U * reindex e e firstBlockProjection * Uᵀ) :
    ((1 - P) * (Kᵀ * K)).trace = SkewBlock.frobSq L := by
  let B : Matrix Four Four ℝ := fromBlocks 0 (-Lᵀ) L R
  change K = U * reindex e e B * Uᵀ at hK
  rw [hP, hK, SkewBlock.gram_conjugation _ _ hU, conjugation_mul _ _ _ hU,
    SkewBlock.trace_orthogonal_conjugation _ _ hU]
  let E := reindexAlgEquiv ℝ ℝ e
  change (E firstBlockProjection * (E Bᵀ * E B)).trace = _
  rw [← map_mul, ← map_mul]
  exact (trace_reindex e _).trans (trace_first_mul_gram L R)

private theorem trace_projection_symm_mul (P S : M₄) (hPt : Pᵀ = P) (hPP : P * P = P)
    (hS : Sᵀ = S) : 0 ≤ (P * (S * S)).trace := by
  have heq : (S * P)ᵀ * (S * P) = P * (S * S) * P := by
    simp only [transpose_mul, hPt, hS, Matrix.mul_assoc]
  have ht : ((S * P)ᵀ * (S * P)).trace = (P * (S * S)).trace := by
    calc
      _ = (P * (S * S) * P).trace := congrArg Matrix.trace heq
      _ = (P * (P * (S * S))).trace := trace_mul_comm _ _
      _ = _ := by rw [← Matrix.mul_assoc, hPP]
  rw [← ht, SkewBlock.trace_transpose_mul_self]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Supply the covariance split used by the deficit calculation. The two
border vectors are fixed by the projection onto the complementary plane. -/
private theorem adapted_covariance_split (K S P : M₄) (b c : Fin 4 → ℝ) (L : M₂)
    (hPt : Pᵀ = P) (hPP : P * P = P) (hS : Sᵀ = S)
    (hb : P *ᵥ b = b) (hc : P *ᵥ c = c)
    (hskew : ((1 - P) * (Kᵀ * K)).trace = SkewBlock.frobSq L) :
    let C := Kᵀ * K + S * S + vecMulVec b b + vecMulVec c c
    C.trace ≤ (P * C).trace + SkewBlock.frobSq L + SkewBlock.frobSq S := by
  intro C
  have htotal : C.trace = (P * C).trace + ((1 - P) * C).trace := by
    rw [← trace_add, ← Matrix.add_mul, add_sub_cancel, one_mul]
  have hSym : ((1 - P) * (S * S)).trace ≤ SkewBlock.frobSq S := by
    rw [Matrix.sub_mul, one_mul, trace_sub]
    have hs := SkewBlock.trace_transpose_mul_self S
    rw [hS] at hs
    linarith only [hs, trace_projection_symm_mul P S hPt hPP hS]
  have hb₀ : (1 - P) * vecMulVec b b = 0 := by
    rw [Matrix.mul_vecMulVec, sub_mulVec, one_mulVec, hb, sub_self, zero_vecMulVec]
  have hc₀ : (1 - P) * vecMulVec c c = 0 := by
    rw [Matrix.mul_vecMulVec, sub_mulVec, one_mulVec, hc, sub_self, zero_vecMulVec]
  rw [htotal]
  change _ + ((1 - P) * (Kᵀ * K + S * S + vecMulVec b b + vecMulVec c c)).trace ≤ _
  simp only [Matrix.mul_add, hb₀, hc₀, add_zero, trace_add, hskew]
  linarith only [hSym]

end ExactFifthBound

end

section

open Matrix
open scoped BigOperators InnerProductSpace RealInnerProductSpace

namespace IsotropicBudget
set_option maxHeartbeats 1000000

local notation "E₄" => EuclideanSpace ℝ (Fin 4)
local notation "M₄" => Matrix (Fin 4) (Fin 4) ℝ
local notation "Four" => Fin 2 ⊕ Fin 2
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℝ

private theorem conjugate_back (U T : M₄) (h : Uᵀ * U = 1) :
    U * (Uᵀ * T * U) * Uᵀ = T := by
  have h' := mul_eq_one_comm.mp h
  simp only [← Matrix.mul_assoc U Uᵀ, Matrix.one_mul, Matrix.mul_assoc,
    h', Matrix.mul_one]

theorem exists_adapted_basis (V : Submodule ℝ E₄)
    (hV : Module.finrank ℝ V = 2) (hW : Module.finrank ℝ Vᗮ = 2)
    (K : M₄) (hK : Kᵀ = -K)
    (hiso : ∀ x ∈ V, ∀ y ∈ V, ⟪x, K.toEuclideanLin y⟫_ℝ = 0) :
    ∃ (e : Four ≃ Fin 4) (U : M₄) (L R : M₂),
      Uᵀ * U = 1 ∧ Rᵀ = -R ∧
      K = U * reindex e e (fromBlocks 0 (-Lᵀ) L R) * Uᵀ ∧
      1 - Matrix.toEuclideanLin.symm Vᗮ.starProjection.toLinearMap =
        U * reindex e e ExactFifthBound.firstBlockProjection * Uᵀ := by
  classical
  let e : Four ≃ Fin 4 := finSumFinEquiv
  let v := (stdOrthonormalBasis ℝ V).reindex (finCongr hV)
  let w := (stdOrthonormalBasis ℝ Vᗮ).reindex (finCongr hW)
  let f : Four → E₄ := Sum.elim (fun i => (v i : E₄)) (fun i => (w i : E₄))
  have hortho : Orthonormal ℝ f := by
    rw [orthonormal_iff_ite]
    intro i j
    cases i with
    | inl i =>
      cases j with
      | inl j => simpa [f] using (orthonormal_iff_ite.mp v.orthonormal i j)
      | inr j => simpa [f] using ((V.mem_orthogonal _).mp (w j).property _ (v i).property)
    | inr i =>
      cases j with
      | inl j =>
        have h := (V.mem_orthogonal _).mp (w i).property _ (v j).property
        simpa [f, real_inner_comm] using h
      | inr j => simpa [f] using (orthonormal_iff_ite.mp w.orthonormal i j)
  let U : M₄ := fun i j => (f (e.symm j)) i
  have hU : Uᵀ * U = 1 := by
    ext i j
    have h := orthonormal_iff_ite.mp hortho (e.symm i) (e.symm j)
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, e.symm.injective.eq_iff] at h
    rw [Matrix.mul_apply, Matrix.one_apply, ← h]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hentry (T : M₄) (i j : Four) :
      (Uᵀ * T * U) (e i) (e j) = ⟪f i, T.toEuclideanLin (f j)⟫_ℝ := by
    rw [Matrix.mul_assoc]
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    change f (e.symm (e i)) k * (∑ l, T k l * f (e.symm (e j)) l) =
      (∑ l, T k l * f j l) * f i k
    rw [e.symm_apply_apply, e.symm_apply_apply, mul_comm]
  let D := reindex e.symm e.symm (Uᵀ * K * U)
  let L := D.submatrix Sum.inr Sum.inl
  let R := D.submatrix Sum.inr Sum.inr
  have hD : Dᵀ = -D := by
    change reindex e.symm e.symm (Uᵀ * K * U)ᵀ = _
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hK, Matrix.mul_neg,
      Matrix.neg_mul, Matrix.mul_assoc]
    simp only [D, Matrix.mul_assoc]
    rfl
  have hR : Rᵀ = -R := funext fun i => funext fun j =>
    congrFun (congrFun hD (.inr i)) (.inr j)
  have hblock : D = fromBlocks 0 (-Lᵀ) L R := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · change (Uᵀ * K * U) (e (.inl i)) (e (.inl j)) = 0
      rw [hentry]
      exact hiso _ (v i).property _ (v j).property
    · exact (congrFun (congrFun hD (.inr j)) (.inl i)).trans (by rfl)
    · rfl
    · rfl
  refine ⟨e, U, L, R, hU, hR, ?_, ?_⟩
  · rw [← hblock]
    exact (conjugate_back U K hU).symm
  · let P : M₄ := Matrix.toEuclideanLin.symm Vᗮ.starProjection.toLinearMap
    have hP : P.toEuclideanLin = Vᗮ.starProjection.toLinearMap :=
      LinearEquiv.apply_symm_apply _ _
    have hp : Uᵀ * (1 - P) * U = reindex e e ExactFifthBound.firstBlockProjection := by
      ext i j
      obtain ⟨i, rfl⟩ := e.surjective i
      obtain ⟨j, rfl⟩ := e.surjective j
      rw [hentry]
      have hr : (reindex e e ExactFifthBound.firstBlockProjection) (e i) (e j) =
          ExactFifthBound.firstBlockProjection i j := by simp
      rw [hr]
      change ⟪f i, (Matrix.toEuclideanLin (1 - P)) (f j)⟫_ℝ = _
      have hOne : (1 : M₄).toEuclideanLin = LinearMap.id := by
        ext x i
        change ((1 : M₄) *ᵥ x.ofLp) i = x i
        rw [one_mulVec]
      rw [map_sub, hOne, LinearMap.sub_apply, hP, LinearMap.id_apply]
      change ⟪f i, f j - Vᗮ.starProjection (f j)⟫_ℝ = _
      cases j with
      | inl j =>
        have hz : Vᗮ.starProjection (f (.inl j)) = 0 := by
          apply (Submodule.starProjection_apply_eq_zero_iff (K := Vᗮ)).mpr
          rw [Submodule.orthogonal_orthogonal]
          exact (v j).property
        rw [hz, sub_zero, orthonormal_iff_ite.mp hortho]
        cases i <;> simp [ExactFifthBound.firstBlockProjection, Matrix.one_apply]
      | inr j =>
        have hf : Vᗮ.starProjection (f (.inr j)) = f (.inr j) :=
          Submodule.starProjection_eq_self_iff.mpr (w j).property
        rw [hf, sub_self, inner_zero_right]
        cases i <;> rfl
    rw [← hp]
    exact (conjugate_back U (1 - P) hU).symm

end IsotropicBudget

end

section

open Matrix
open scoped BigOperators

namespace IsotropicBudget

local notation "M₄" => Matrix (Fin 4) (Fin 4) ℝ

/-- Exact trace on the isotropic side, with both borders on the complementary side. -/
theorem trace_split (K S P : M₄) (b c : Fin 4 → ℝ) (t : ℝ)
    (hPt : Pᵀ = P) (hPP : P * P = P) (hS : Sᵀ = S)
    (hb : P *ᵥ b = b) (hc : P *ᵥ c = c)
    (hK : ((1 - P) * (Kᵀ * K)).trace = 2 - t) :
    let C := Kᵀ * K + S * S + vecMulVec b b + vecMulVec c c
    C.trace = (P * C).trace + (2 - t) + SkewBlock.frobSq (S * (1 - P)) := by
  intro C
  let Q : M₄ := 1 - P
  have hQ : Qᵀ = Q := by simp [Q, transpose_sub, hPt]
  have hQQ : Q * Q = Q := by
    simp [Q, sub_mul, mul_sub, hPP]
  have htrace : C.trace = (P * C).trace + (Q * C).trace := by
    rw [← trace_add, ← Matrix.add_mul, show P + Q = 1 by simp [Q], one_mul]
  have hsym : (Q * (S * S)).trace = SkewBlock.frobSq (S * Q) := by
    rw [← SkewBlock.trace_transpose_mul_self, transpose_mul, hQ, hS]
    symm
    calc
      _ = ((Q * (S * S)) * Q).trace := by simp only [Matrix.mul_assoc]
      _ = (Q * (Q * (S * S))).trace := trace_mul_comm _ _
      _ = _ := by rw [← Matrix.mul_assoc, hQQ]
  have hb₀ : Q * vecMulVec b b = 0 := by
    dsimp only [Q]
    rw [Matrix.mul_vecMulVec, sub_mulVec, one_mulVec, hb, sub_self, zero_vecMulVec]
  have hc₀ : Q * vecMulVec c c = 0 := by
    dsimp only [Q]
    rw [Matrix.mul_vecMulVec, sub_mulVec, one_mulVec, hc, sub_self, zero_vecMulVec]
  have hparts : (Q * C).trace = 2 - t + SkewBlock.frobSq (S * Q) := by
    simp only [C, Matrix.mul_add, hb₀, hc₀, add_zero, trace_add, hsym]
    rw [show (Q * (Kᵀ * K)).trace = 2 - t from hK]
  rw [htrace, hparts, add_assoc]

theorem projected_frobSq_le (S P : M₄) (hPt : Pᵀ = P) (hPP : P * P = P)
    (hS : Sᵀ = S) : SkewBlock.frobSq (S * (1 - P)) ≤ SkewBlock.frobSq S := by
  have hzero : ((1 - P) * ((0 : M₄)ᵀ * 0)).trace = 2 - (2 : ℝ) := by simp
  have hsplit := trace_split 0 S P 0 0 2 hPt hPP hS
    (by simp) (by simp) hzero
  simp only [transpose_zero, Matrix.zero_mul, zero_add, zero_vecMulVec, add_zero, sub_self] at hsplit
  have hs : (S * S).trace = SkewBlock.frobSq S := by
    rw [← SkewBlock.trace_transpose_mul_self, hS]
  have hproj : (P * (S * S)).trace = SkewBlock.frobSq (S * P) := by
    rw [← SkewBlock.trace_transpose_mul_self, transpose_mul, hPt, hS]
    symm
    calc
      _ = ((P * (S * S)) * P).trace := by simp only [Matrix.mul_assoc]
      _ = (P * (P * (S * S))).trace := trace_mul_comm _ _
      _ = _ := by rw [← Matrix.mul_assoc, hPP]
  rw [hs, hproj] at hsplit
  have hn : 0 ≤ SkewBlock.frobSq (S * P) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith only [hsplit, hn]

end IsotropicBudget

end

section

open Matrix
open scoped BigOperators InnerProductSpace RealInnerProductSpace Matrix.Norms.Frobenius

namespace IsotropicBudget

open RealFiveByFiveAlignedCovariance

local notation "E₄" => EuclideanSpace ℝ (Fin 4)
local notation "E₅" => EuclideanSpace ℝ (Fin 5)
local notation "M₄" => Matrix (Fin 4) (Fin 4) ℝ
local notation "I" => Fin 4 ⊕ Unit
local notation "M" => Matrix I I ℝ

noncomputable def retained : M →ₗ[ℝ] M₄ :=
  { toFun := top
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

noncomputable def sym (X : M₄) : M₄ := (1 / 2 : ℝ) • (X + Xᵀ)
noncomputable def skew (X : M₄) : M₄ := (1 / 2 : ℝ) • (X - Xᵀ)

private theorem sym_transpose (X : M₄) : (sym X)ᵀ = sym X := by
  simp [sym, transpose_smul, transpose_add, add_comm]

theorem skew_transpose (X : M₄) : (skew X)ᵀ = -skew X := by
  rw [skew, transpose_smul, transpose_sub, transpose_transpose, ← smul_neg, neg_sub]

private theorem sym_add_skew (X : M₄) : sym X + skew X = X := by
  ext i j
  change (1 / 2 : ℝ) * (X i j + X j i) + (1 / 2 : ℝ) * (X i j - X j i) = X i j
  ring

private theorem trace_retained (X : M₄) :
    (Xᵀ * X).trace = SkewBlock.frobSq (sym X) + SkewBlock.frobSq (skew X) := by
  let S := sym X
  let K := skew X
  have hX : S + K = X := sym_add_skew X
  have hmix : (S * K).trace = 0 := by
    have h := trace_transpose (S * K)
    rw [transpose_mul, skew_transpose, sym_transpose, neg_mul, trace_neg, trace_mul_comm] at h
    linarith
  have hmix' : (K * S).trace = 0 := (trace_mul_comm _ _).trans hmix
  calc
    (Xᵀ * X).trace = ((S + K)ᵀ * (S + K)).trace := by rw [hX]
    _ = (Sᵀ * S).trace + (Kᵀ * K).trace := by
      have hS : Sᵀ = S := sym_transpose X
      have hK : Kᵀ = -K := skew_transpose X
      simp only [transpose_add, hS, hK, add_mul, mul_add, trace_add, neg_mul, trace_neg,
        hmix, hmix', add_zero, zero_add, neg_zero]
    _ = _ := by rw [SkewBlock.trace_transpose_mul_self, SkewBlock.trace_transpose_mul_self]

theorem trace_covariance (B : M) :
    let X := top B
    let b := border B
    let c := border Bᵀ
    let C := (skew X)ᵀ * skew X + sym X * sym X +
      vecMulVec b.ofLp b.ofLp + vecMulVec c.ofLp c.ofLp
    (Bᵀ * B).trace = C.trace + B (.inr ()) (.inr ()) ^ 2 := by
  intro X b c C
  have hborder : B = fromBlocks X (of fun i (_ : Unit) => b.ofLp i) (of fun (_ : Unit) j => c.ofLp j)
      (of fun (_ _ : Unit) => B (.inr ()) (.inr ())) := by
    ext i j
    rcases i with i | ⟨⟩ <;> rcases j with j | ⟨⟩ <;> rfl
  conv_lhs => rw [hborder]
  rw [fromBlocks_transpose, fromBlocks_multiply]
  conv_lhs =>
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type,
      fromBlocks_apply₁₁, fromBlocks_apply₂₂, Matrix.add_apply,
      Finset.sum_add_distrib, Fintype.sum_unique]
  change (Xᵀ * X).trace + _ + (_ + _) = _
  have hs := SkewBlock.trace_transpose_mul_self (sym X)
  rw [sym_transpose] at hs
  rw [trace_retained]
  simp only [C, trace_add, hs, SkewBlock.trace_transpose_mul_self, trace_vecMulVec]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fintype.sum_unique,
    dotProduct, pow_two]
  ring

/-- Lift the Euclidean change of basis on the retained physical space while
fixing the scalar coordinate. The same weighted coefficient energy is preserved. -/
private theorem adapted_pencil_energy
    {G : Matrix (Fin 5) (Fin 5 × Fin 5) ℝ} {l : Fin 5 → ℝ}
    (F : Frame G l) (w : E₅) (U : M₄) (hU : Uᵀ * U = 1) :
    let Ufull : M := fromBlocks U 0 0 1
    let Z := Ufullᵀ * F.pencil w * Ufull
    (Zᵀ * Z).trace = ∑ i, l i * w i ^ 2 := by
  intro Ufull Z
  have hfull : Ufullᵀ * Ufull = 1 := by
    change (fromBlocks U 0 0 (1 : Matrix Unit Unit ℝ))ᵀ * fromBlocks U 0 0 1 = 1
    rw [fromBlocks_transpose, fromBlocks_multiply]
    simp [hU, fromBlocks_one]
  have ht : Ufullᵀᵀ * Ufullᵀ = 1 := by
    rw [transpose_transpose]
    exact mul_eq_one_comm.mp hfull
  have hz : (Zᵀ * Z).trace = ((F.pencil w)ᵀ * F.pencil w).trace := by
    change ((Ufullᵀ * F.pencil w * Ufullᵀᵀ)ᵀ * (Ufullᵀ * F.pencil w * Ufullᵀᵀ)).trace = _
    rw [SkewBlock.gram_conjugation _ _ ht, SkewBlock.trace_orthogonal_conjugation _ _ ht]
  exact hz.trans (F.energy_eq w)

private theorem dot_self {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    x.ofLp ⬝ᵥ x.ofLp = ‖x‖ ^ 2 := by
  simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using real_inner_self_eq_norm_sq x

theorem retained_cap (B : M) (q : ℝ)
    (h : ∀ x, ‖B.toEuclideanLin x‖ ^ 2 ≤ q * ‖x‖ ^ 2) (x : E₄) :
    ‖(top B).toEuclideanLin x‖ ^ 2 ≤ q * ‖x‖ ^ 2 := by
  let y : EuclideanSpace ℝ I := WithLp.toLp 2 (Sum.elim x.ofLp (fun _ => 0))
  have hy : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
    simp [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, y]
  have hout (i : Fin 4) : (B.toEuclideanLin y) (.inl i) = ((top B).toEuclideanLin x) i := by
    change (∑ j : I, B (.inl i) j * Sum.elim x.ofLp (fun _ => 0) j) =
      ∑ j : Fin 4, B (.inl i) (.inl j) * x j
    simp [Fintype.sum_sum_type]
  have hh := h y
  rw [hy, EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type] at hh
  simp only [hout] at hh
  rw [EuclideanSpace.real_norm_sq_eq]
  exact (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans hh

theorem weighted_energy_comparison
    {G : Matrix (Fin 5) (Fin 5 × Fin 5) ℝ} {l : Fin 5 → ℝ}
    (F : Frame G l) (hl : Antitone l) (w : E₅) (hw : ‖w‖ = 1) :
    let B := F.pencil w
    l 4 ≤ 2 + SkewBlock.frobSq (sym (top B)) + ‖skew (top B)‖ ^ 2 := by
  intro B
  have hlower : l 4 ≤ (Bᵀ * B).trace := by
    rw [F.energy_eq]
    have hsum : ∑ j : Fin 5, w j ^ 2 = 1 := by
      rw [← EuclideanSpace.real_norm_sq_eq, hw, one_pow]
    calc
      _ = ∑ j : Fin 5, l 4 * w j ^ 2 := by rw [← Finset.mul_sum, hsum, mul_one]
      _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
        (hl (show i ≤ (4 : Fin 5) from Nat.le_of_lt_succ i.isLt)) (sq_nonneg _)
  have he := trace_covariance B
  dsimp only at he
  have hs := SkewBlock.trace_transpose_mul_self (sym (top B))
  rw [sym_transpose] at hs
  rw [trace_add, trace_add, trace_add,
    SkewBlock.trace_transpose_mul_self (skew (top B)), hs,
    trace_vecMulVec, trace_vecMulVec, dot_self, dot_self] at he
  have htail : ‖border B‖ ^ 2 + ‖border Bᵀ‖ ^ 2 + B (.inr ()) (.inr ()) ^ 2 ≤ 2 := by
    -- Each full last column includes the corner as well as its border.
    have hh (T : M) (h : ∀ x, ‖T.toEuclideanLin x‖ ^ 2 ≤ ‖x‖ ^ 2) :
        ‖border T‖ ^ 2 + T (.inr ()) (.inr ()) ^ 2 ≤ 1 := by
      let x : EuclideanSpace ℝ I := EuclideanSpace.single (.inr ()) 1
      have hx : ‖x‖ = 1 := by simp [x, PiLp.norm_single]
      have hTx (i : I) : (T.toEuclideanLin x) i = T i (.inr ()) := by
        change (T *ᵥ (Pi.single (.inr ()) (1 : ℝ))) i = _
        simp [Matrix.mulVec_single]
      have hh := h x
      rw [hx, one_pow, EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type] at hh
      simpa [hTx, EuclideanSpace.real_norm_sq_eq, border] using hh
    have hcol := hh B (fun x => by simpa only [B, hw, one_pow, one_mul] using F.cap w x)
    have hrow := hh Bᵀ (fun x => by simpa only [B, hw, one_pow, one_mul] using F.cap_transpose w x)
    rw [transpose_apply] at hrow
    linarith only [hcol, hrow, sq_nonneg (B (.inr ()) (.inr ()))]
  have hf : SkewBlock.frobSq (skew (top B)) = ‖skew (top B)‖ ^ 2 :=
    (SkewBlock.trace_transpose_mul_self _).symm.trans (PolarCommuting.frobenius_sq_eq_trace _).symm
  rw [hf] at he
  linarith only [hlower, he, htail]

end IsotropicBudget

end

section

open Matrix
open scoped BigOperators InnerProductSpace RealInnerProductSpace

namespace IsotropicBudget

open RealFiveByFiveAlignedCovariance

local notation "E₄" => EuclideanSpace ℝ (Fin 4)
local notation "E₅" => EuclideanSpace ℝ (Fin 5)
local notation "M₄" => Matrix (Fin 4) (Fin 4) ℝ

private theorem dot_norm (x : E₄) : x.ofLp ⬝ᵥ x.ofLp = ‖x‖ ^ 2 := by
  simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using real_inner_self_eq_norm_sq x

private theorem quadratic_minor (A : E₅ →ₗ[ℝ] M₄)
    (hcap : ∀ q x, ‖(A q).toEuclideanLin x‖ ^ 2 ≤ ‖q‖ ^ 2 * ‖x‖ ^ 2)
    (a w : E₅) (ha : ‖a‖ = 1) (hw : ‖w‖ = 1) (haw : ⟪a, w⟫_ℝ = 0)
    (x : E₄) (hx : ‖x‖ ^ 2 = 1) :
    ⟪(A a).toEuclideanLin x, (A w).toEuclideanLin x⟫_ℝ ^ 2 ≤
      (1 - ‖(A a).toEuclideanLin x‖ ^ 2) * (1 - ‖(A w).toEuclideanLin x‖ ^ 2) := by
  let p := (A a).toEuclideanLin x
  let y := (A w).toEuclideanLin x
  have h (t : ℝ) : 0 ≤ (1 - ‖y‖ ^ 2) * (t * t) +
      (-2 * ⟪p, y⟫_ℝ) * t + (1 - ‖p‖ ^ 2) := by
    have hq : ‖a + t • w‖ ^ 2 = 1 + t ^ 2 := by
      simp [norm_add_sq_real, real_inner_smul_right, haw, norm_smul, ha, hw,
        Real.norm_eq_abs, sq_abs]
    have hh := hcap (a + t • w) x
    rw [hq, hx, mul_one, map_add, map_smul, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply] at hh
    change ‖p + t • y‖ ^ 2 ≤ _ at hh
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at hh
    linarith only [hh]
  have hh := discrim_le_zero h
  unfold discrim at hh
  nlinarith only [hh]

theorem symmetric_from_frame
    {G : Matrix (Fin 5) (Fin 5 × Fin 5) ℝ} {l : Fin 5 → ℝ}
    (F : Frame G l) (w : E₅) (hw : ‖w‖ = 1) (haw : ⟪F.a, w⟫_ℝ = 0)
    (mSq : ℝ) :
    let X := top (F.pencil w)
    let u := ∑ j, (1 - F.d j ^ 2)
    (∀ x : Fin 4 → ℝ, x ⬝ᵥ x = 1 → mSq ≤ (skew X *ᵥ x) ⬝ᵥ (skew X *ᵥ x)) →
    SkewBlock.frobSq (sym X) ≤ (u / (1 - u)) * (1 - mSq) := by
  intro X u hm
  let A := retained.comp F.pencil
  let T := (transposeLinearEquiv (Fin 4) (Fin 4) ℝ ℝ).toLinearMap.comp A
  have ha : A F.a = diagonal F.d := by
    change top (F.pencil F.a) = _
    rw [F.a_block]
    ext i j
    simp [top, reference, diagonal_apply]
  have ht : T F.a = diagonal F.d := by
    change (A F.a)ᵀ = _
    rw [ha, diagonal_transpose]
  have hcap (q : E₅) (x : E₄) : ‖(A q).toEuclideanLin x‖ ^ 2 ≤ ‖q‖ ^ 2 * ‖x‖ ^ 2 :=
    retained_cap _ _ (F.cap q) x
  have hcapt (q : E₅) (x : E₄) : ‖(T q).toEuclideanLin x‖ ^ 2 ≤ ‖q‖ ^ 2 * ‖x‖ ^ 2 :=
    retained_cap ((F.pencil q)ᵀ) _ (F.cap_transpose q) x
  let D := diagonal F.d
  have hh : ((1 : M₄) - D * D).trace = u := by
    simp [D, u, diagonal_mul_diagonal, ← diagonal_one, pow_two]
  have hu : u < 1 := F.defect_le.trans_lt (by norm_num)
  have hminor (J : E₅ →ₗ[ℝ] M₄) (hJ : J F.a = D)
      (hJcap : ∀ q x, ‖(J q).toEuclideanLin x‖ ^ 2 ≤ ‖q‖ ^ 2 * ‖x‖ ^ 2)
      (x : Fin 4 → ℝ) (hx : x ⬝ᵥ x = 1) :
      ((D *ᵥ x) ⬝ᵥ (J w *ᵥ x)) ^ 2 ≤
        (x ⬝ᵥ ((1 - D * D) *ᵥ x)) * (1 - (J w *ᵥ x) ⬝ᵥ (J w *ᵥ x) - ((0 : Fin 4 → ℝ) ⬝ᵥ x) ^ 2) := by
    let y : E₄ := WithLp.toLp 2 x
    have hy : ‖y‖ ^ 2 = 1 := (dot_norm y).symm.trans hx
    have h := quadratic_minor J hJcap F.a w F.a_unit hw haw y hy
    rw [hJ, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm,
      ← dot_norm, ← dot_norm] at h
    change ((D *ᵥ x) ⬝ᵥ (J w *ᵥ x)) ^ 2 ≤
      (1 - (D *ᵥ x) ⬝ᵥ (D *ᵥ x)) * (1 - (J w *ᵥ x) ⬝ᵥ (J w *ᵥ x)) at h
    have hd : x ⬝ᵥ ((1 - D * D) *ᵥ x) = 1 - (D *ᵥ x) ⬝ᵥ (D *ᵥ x) := by
      rw [sub_mulVec, one_mulVec, dotProduct_sub, hx, ← mulVec_mulVec,
        ← show Dᵀ = D from diagonal_transpose _, dotProduct_transpose_mulVec, diagonal_transpose]
    simpa only [hd, zero_dotProduct, zero_pow (by decide : 2 ≠ 0), sub_zero] using h
  have h := SymmetricDefect.symmetric_frobenius_sq_le F.d X 0 0 mSq
    (fun j => (F.d_pos j).le) F.d_le_one
  exact (h (hh.symm ▸ hu) hm (hminor A ha hcap) (hminor T ht hcapt)).trans_eq (by rw [hh])

end IsotropicBudget


namespace IsotropicBudget

local notation "M₄" => Matrix (Fin 4) (Fin 4) ℝ
local notation "Four" => Fin 2 ⊕ Fin 2

private theorem gram_floor_conjugation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B U : Matrix ι ι ℝ) (r : ℝ) (hU : Uᵀ * U = 1)
    (hB : (Bᵀ * B - r • 1).PosSemidef) :
    ((U * B * Uᵀ)ᵀ * (U * B * Uᵀ) - r • 1).PosSemidef := by
  have h := hB.mul_mul_conjTranspose_same U
  rw [conjTranspose_eq_transpose_of_trivial, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
    mul_one, mul_eq_one_comm.mp hU, ← SkewBlock.gram_conjugation _ _ hU] at h
  exact h

theorem skew_floor_of_adapted (K : M₄) (e : Four ≃ Fin 4) (U : M₄)
    (hU : Uᵀ * U = 1) (B : Matrix Four Four ℝ) (hB : Bᵀ = -B)
    (hK : K = U * reindex e e B * Uᵀ)
    (m : ℝ) (hm : B.toEuclideanLin.singularValues 2 = m)
    (x : Fin 4 → ℝ) (hx : x ⬝ᵥ x = 1) :
    m ^ 2 ≤ (K *ᵥ x) ⬝ᵥ (K *ᵥ x) := by
  obtain ⟨M, n, Q, hn, hnM, hQ, hcanon⟩ := SkewPlane.exists_orthogonal_canonical_four B hB
  have hm_eq := (SkewBlock.paired_singularValues B Q M n hQ hcanon hn hnM).2.2.1
  have hmn : m = n := hm.symm.trans hm_eq
  subst m
  have hp : (((SkewBlock.skewCanonical M n)ᵀ * SkewBlock.skewCanonical M n) -
      n ^ 2 • 1).PosSemidef := by
    rw [SkewBlock.canonical_gram, ← diagonal_one, ← diagonal_smul, diagonal_sub,
      posSemidef_diagonal_iff]
    intro i
    rcases i with i | i <;> fin_cases i <;>
      simp [sub_nonneg, pow_le_pow_left₀ hn hnM 2]
  have hpb : (Bᵀ * B - n ^ 2 • 1).PosSemidef := by
    rw [hcanon]
    exact gram_floor_conjugation _ _ _ hQ hp
  have hpr : ((reindex e e B)ᵀ * reindex e e B - n ^ 2 • 1).PosSemidef := by
    let E := reindexAlgEquiv ℝ ℝ e
    have he : E (Bᵀ * B - n ^ 2 • 1) =
        (reindex e e B)ᵀ * reindex e e B - n ^ 2 • 1 := by
      change E (Bᵀ * B - n ^ 2 • 1) = E (Bᵀ) * E B - n ^ 2 • 1
      rw [map_sub, map_mul, map_smul, map_one]
    rw [← he]
    exact hpb.submatrix e.symm
  have hpk : (Kᵀ * K - n ^ 2 • 1).PosSemidef := hK ▸ gram_floor_conjugation _ _ _ hU hpr
  have h := hpk.dotProduct_mulVec_nonneg x
  rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul,
    smul_eq_mul, hx, mul_one, ← mulVec_mulVec, dotProduct_transpose_mulVec] at h
  rw [hm_eq]
  exact sub_nonneg.mp h

end IsotropicBudget

end

end D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveAdaptedFrame
