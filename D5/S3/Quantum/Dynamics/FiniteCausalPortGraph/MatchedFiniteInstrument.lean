/- GID: D5/S3/Quantum/Dynamics/FiniteCausalPortGraph/MatchedFiniteInstrument
   generality: G
   mirror-B: D5/B/S3/Quantum/Dynamics/FiniteCausalPortGraph/MatchedFiniteInstrument
   mirror-E: none(waiver:content-registration-pending)
   anchors: []
   utility: none
   digest: Choi and trace tests for common restrictions of aligned finite instruments. -/

import D5.S3.Quantum.Dynamics.FiniteCausalPortGraph
import D5.S3.Quantum.Foundation.FiniteKrausRepresentation

set_option autoImplicit false
set_option warningAsError true

noncomputable section
open scoped BigOperators Matrix ComplexOrder
open D5.S3.Quantum.Dynamics.FiniteCausalPortGraph (State Instrument branch)
open D5.S3.Quantum.Foundation.FiniteKrausChannel.PhyslibLeaf (MatrixMap)

namespace D5.S3.Quantum.Dynamics.FiniteCausalPortGraph.MatchedFiniteInstrument

local notation "krausMap(" K ")" => MatrixMap.of_kraus K K

private theorem branch_eq_of_kraus_apply
    {I O H : Type*} [Fintype I] [Fintype H]
    (K : H → Matrix O I ℂ) (X : State I) :
    branch K X = krausMap(K) X := by
  simp [branch, MatrixMap.of_kraus, LinearMap.sum_apply]

private theorem choi_trace_eq_gram_trace
    {A B H : Type*} [Fintype A] [Fintype B] [Fintype H] [DecidableEq A]
    (K : H → Matrix B A ℂ) :
    krausMap(K).choi_matrix.trace = ∑ h, ((K h)ᴴ * K h).trace := by
  classical
  rw [MatrixMap.choi_of_kraus]
  simp only [Matrix.trace_sum, Matrix.trace_vecMulVec,
    dotProduct, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro h _
  rw [Matrix.trace_mul_comm (K h)ᴴ (K h)]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]

variable {I O A B : Type*}
  [Fintype I] [Fintype O] [Fintype A] [Fintype B]
  [DecidableEq I] [DecidableEq A]
  (J : Instrument I O) (U : Matrix I A ℂ) (V : Fin J.outcomes → Matrix O B ℂ)

private def compressed (a : Fin J.outcomes) (m : Fin J.hidden) : Matrix B A ℂ :=
  (V a)ᴴ * J.kraus a m * U

private def residual [DecidableEq O] (a : Fin J.outcomes) (m : Fin J.hidden) : Matrix O A ℂ :=
  (1 - V a * (V a)ᴴ) * (J.kraus a m * U)

private def compressedGram : State A :=
  ∑ a, ∑ m, (compressed J U V a m)ᴴ * compressed J U V a m

private def residualGram [DecidableEq O] : State A :=
  ∑ a, ∑ m, (residual J U V a m)ᴴ * residual J U V a m

private theorem one_sub_output_projection_gram [DecidableEq O] [DecidableEq B] (W : Matrix O B ℂ)
    (hW : Wᴴ * W = 1) :
    (1 - W * Wᴴ)ᴴ * (1 - W * Wᴴ) = (1 - W * Wᴴ) := by
  have hq : (W * Wᴴ) * (W * Wᴴ) = W * Wᴴ := by
    rw [← Matrix.mul_assoc (W * Wᴴ) W Wᴴ, Matrix.mul_assoc W Wᴴ W,
      hW, Matrix.mul_one]
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,
    Matrix.mul_one, hq, sub_self, sub_zero]

omit [Fintype A] in
private theorem gram_split [DecidableEq O] [DecidableEq B]
    (hU : Uᴴ * U = 1) (hV : ∀ a, (V a)ᴴ * V a = 1) :
    compressedGram J U V + residualGram J U V = 1 := by
  have pair (a : Fin J.outcomes) (m : Fin J.hidden) :
      (compressed J U V a m)ᴴ * compressed J U V a m +
        (residual J U V a m)ᴴ * residual J U V a m =
          Uᴴ * ((J.kraus a m)ᴴ * J.kraus a m) * U := by
    let T := J.kraus a m * U
    change ((V a)ᴴ * J.kraus a m * U)ᴴ * ((V a)ᴴ * J.kraus a m * U) +
      ((1 - V a * (V a)ᴴ) * T)ᴴ * ((1 - V a * (V a)ᴴ) * T) = _
    rw [Matrix.mul_assoc (V a)ᴴ (J.kraus a m) U]
    change ((V a)ᴴ * T)ᴴ * ((V a)ᴴ * T) +
      ((1 - V a * (V a)ᴴ) * T)ᴴ * ((1 - V a * (V a)ᴴ) * T) = _
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc
      _ = Tᴴ * (V a * (V a)ᴴ + (1 - V a * (V a)ᴴ)ᴴ * (1 - V a * (V a)ᴴ)) * T := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = _ := by
        rw [one_sub_output_projection_gram (V a) (hV a), add_sub_cancel, Matrix.mul_one]
        simp only [T, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  simp only [compressedGram, residualGram, ← Finset.sum_add_distrib, pair,
    ← Matrix.sum_mul, ← Matrix.mul_sum, J.normalized, Matrix.mul_one, hU]

omit [DecidableEq A] in
private theorem actual_branch [DecidableEq O] (h : ∀ a m, residual J U V a m = 0)
    (a : Fin J.outcomes) (X : State A) :
    branch (J.kraus a) (U * X * Uᴴ) = V a * branch (compressed J U V a) X * (V a)ᴴ := by
  have factor (m : Fin J.hidden) : J.kraus a m * U = V a * compressed J U V a m := by
    have hm := h a m
    rw [residual, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hm
    simpa only [compressed, Matrix.mul_assoc] using hm
  calc
    _ = ∑ m, (J.kraus a m * U) * X * (J.kraus a m * U)ᴴ := by
      simp only [branch, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by
      simp only [factor, branch, Matrix.conjTranspose_mul, Matrix.mul_sum, Matrix.sum_mul,
        Matrix.mul_assoc]

private theorem compressed_normalized_and_actual [DecidableEq B]
    (hU : Uᴴ * U = 1) (hV : ∀ a, (V a)ᴴ * V a = 1)
    (hTrace : (∑ a, krausMap(compressed J U V a).choi_matrix.trace) = (Fintype.card A : ℂ)) :
    compressedGram J U V = 1 ∧
    ∀ a (X : State A),
      branch (J.kraus a) (U * X * Uᴴ) = V a * branch (compressed J U V a) X * (V a)ᴴ := by
  classical
  have hSplit := gram_split J U V hU hV
  have hTraceSplit := congrArg Matrix.trace hSplit
  have hCompressedTrace : (compressedGram J U V).trace = (Fintype.card A : ℂ) := by
    simpa only [compressedGram, Matrix.trace_sum, choi_trace_eq_gram_trace] using hTrace
  rw [Matrix.trace_add, Matrix.trace_one, hCompressedTrace, add_eq_left] at hTraceSplit
  let t (a : Fin J.outcomes) (m : Fin J.hidden) :=
    ((residual J U V a m)ᴴ * residual J U V a m).trace
  have ht a m : 0 ≤ t a m := (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg
  simp only [residualGram, Matrix.trace_sum] at hTraceSplit
  change (∑ a, ∑ m, t a m) = 0 at hTraceSplit
  have hz (a : Fin J.outcomes) (m : Fin J.hidden) : residual J U V a m = 0 := by
    have ha := (Finset.sum_eq_zero_iff_of_nonneg
      (fun a _ => Finset.sum_nonneg (fun m _ => ht a m))).mp hTraceSplit a
      (Finset.mem_univ a)
    exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun m _ => ht a m)).mp ha m (Finset.mem_univ m))
  exact ⟨by simpa [residualGram, hz] using hSplit, actual_branch J U V hz⟩

omit [DecidableEq A] in
private theorem compressed_map_eq_of_actual
    {H : Type*} [Fintype H] (a : Fin J.outcomes) (K : H → Matrix B A ℂ)
    [DecidableEq B] (hV : (V a)ᴴ * V a = 1)
    (h : ∀ X : State A, branch (J.kraus a) (U * X * Uᴴ) = V a * branch K X * (V a)ᴴ) :
    krausMap(compressed J U V a) = krausMap(K) := by
  apply LinearMap.ext
  intro X
  rw [← branch_eq_of_kraus_apply, ← branch_eq_of_kraus_apply]
  have projected : (V a)ᴴ * branch (J.kraus a) (U * X * Uᴴ) * V a =
      branch (compressed J U V a) X := by
    simp only [branch, compressed, Matrix.mul_sum, Matrix.sum_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← projected, h]
  simp only [Matrix.mul_assoc, hV, Matrix.mul_one]
  rw [← Matrix.mul_assoc, hV, Matrix.one_mul]

/-- Matching compressed Choi matrices and the total input-rank trace characterize a
common normalized logical instrument. Its aligned completely positive branch maps are unique. -/
theorem common_normalized_compression_iff
    {I' O' : Type*} [Fintype I'] [Fintype O'] [DecidableEq I'] [DecidableEq B]
    (J' : Instrument I' O') (U' : Matrix I' A ℂ) (V' : Fin J'.outcomes → Matrix O' B ℂ)
    (e : Fin J.outcomes ≃ Fin J'.outcomes)
    (hU : Uᴴ * U = 1) (hV : ∀ a, (V a)ᴴ * V a = 1)
    (hU' : U'ᴴ * U' = 1) (hV' : ∀ b, (V' b)ᴴ * V' b = 1) :
    let C := fun a m => (V a)ᴴ * J.kraus a m * U
    let C' := fun b m => (V' b)ᴴ * J'.kraus b m * U'
    let F := fun a => krausMap(C a)
    let F' := fun b => krausMap(C' b)
    ((∀ a, (F a).choi_matrix = (F' (e a)).choi_matrix) ∧
      (∑ a, (F a).choi_matrix.trace) = (Fintype.card A : ℂ)) ↔
    ∃ (L : Instrument A B) (f : Fin J.outcomes ≃ Fin L.outcomes),
      (∀ a (X : State A),
        branch (J.kraus a) (U * X * Uᴴ) =
          V a * branch (L.kraus (f a)) X * (V a)ᴴ ∧
        branch (J'.kraus (e a)) (U' * X * U'ᴴ) =
          V' (e a) * branch (L.kraus (f a)) X * (V' (e a))ᴴ) ∧
      (∀ (L' : Instrument A B) (f' : Fin J.outcomes ≃ Fin L'.outcomes),
        (∀ a (X : State A), branch (J.kraus a) (U * X * Uᴴ) =
          V a * branch (L'.kraus (f' a)) X * (V a)ᴴ) →
        ∀ a, krausMap(L'.kraus (f' a)) = krausMap(L.kraus (f a))) := by
  dsimp only
  constructor
  · rintro ⟨hChoi, hTrace⟩
    change ∀ a, krausMap(compressed J U V a).choi_matrix =
      krausMap(compressed J' U' V' (e a)).choi_matrix at hChoi
    have hTrace' : (∑ b, krausMap(compressed J' U' V' b).choi_matrix.trace) =
        (Fintype.card A : ℂ) := by
      rw [← e.sum_comp (fun b => krausMap(compressed J' U' V' b).choi_matrix.trace)]
      simp_rw [← hChoi]
      exact hTrace
    obtain ⟨hNorm, hLeft⟩ := compressed_normalized_and_actual J U V hU hV hTrace
    obtain ⟨_, hRight⟩ := compressed_normalized_and_actual J' U' V' hU' hV' hTrace'
    let L : Instrument A B := ⟨J.outcomes, J.hidden, compressed J U V, hNorm⟩
    refine ⟨L, Equiv.refl _, fun a X => ⟨hLeft a X, ?_⟩, ?_⟩
    · have hMaps := LinearMap.congr_fun (MatrixMap.choi_matrix_inj (hChoi a)) X
      simp only [← branch_eq_of_kraus_apply] at hMaps
      change branch (J'.kraus (e a)) (U' * X * U'ᴴ) =
        V' (e a) * branch (compressed J U V a) X * (V' (e a))ᴴ
      rw [hMaps]
      exact hRight (e a) X
    · intro L' f' hActual a
      exact (compressed_map_eq_of_actual J U V a (L'.kraus (f' a)) (hV a) (hActual a)).symm
  · rintro ⟨L, f, hActual, _⟩
    have hLeft a := compressed_map_eq_of_actual J U V a (L.kraus (f a))
      (hV a) (fun X => (hActual a X).1)
    have hRight a := compressed_map_eq_of_actual J' U' V' (e a) (L.kraus (f a))
      (hV' (e a)) (fun X => (hActual a X).2)
    refine ⟨fun a => congrArg MatrixMap.choi_matrix ((hLeft a).trans (hRight a).symm), ?_⟩
    change (∑ a, krausMap(compressed J U V a).choi_matrix.trace) = (Fintype.card A : ℂ)
    simp_rw [hLeft, choi_trace_eq_gram_trace]
    rw [f.sum_comp (fun b => ∑ m, ((L.kraus b m)ᴴ * L.kraus b m).trace)]
    simpa only [Matrix.trace_sum, Matrix.trace_one] using congrArg Matrix.trace L.normalized

end D5.S3.Quantum.Dynamics.FiniteCausalPortGraph.MatchedFiniteInstrument
