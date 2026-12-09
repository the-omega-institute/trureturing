/- GID: D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/QutritSharpPurity
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/QutritSharpPurity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp real three-level purity over the full product-statistics fiber. -/

import D5.S3.Quantum.Foundation.RealProductBlockPurity
import Mathlib.Tactic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.CrossProduct

open Matrix
open scoped BigOperators

namespace D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.QutritSharpPurity

open D5.S3.Quantum.Foundation.FlatRealCompositionGram (productVector)

abbrev Vec := Fin 3 → ℝ
abbrev Local := Matrix (Fin 3) (Fin 3) ℝ
abbrev State := Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ

def Flat (C : State) : Prop :=
  ∀ u v : Vec, productVector u v ⬝ᵥ (C *ᵥ productVector u v) = (u ⬝ᵥ u) * (v ⬝ᵥ v)

open D5.S3.Quantum.Foundation.RealProductBlockPurity (block block_defect_psd)

private theorem quadratic_by_blocks {ι : Type*} [Fintype ι]
    (C : Matrix (ι × Fin 3) (ι × Fin 3) ℝ) (x : ι × Fin 3 → ℝ) :
    x ⬝ᵥ (C *ᵥ x) =
      ∑ i, ∑ j, (fun a => x (i,a)) ⬝ᵥ (block C i j *ᵥ fun b => x (j,b)) := by
  simp only [Matrix.mulVec, dotProduct, block, Matrix.submatrix_apply,
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]

private def response (C : State) (v : Vec) : Local :=
  fun i j => v ⬝ᵥ (block C i j *ᵥ v)

private theorem product_response (C : State) (u v : Vec) :
    productVector u v ⬝ᵥ (C *ᵥ productVector u v) = u ⬝ᵥ (response C v *ᵥ u) := by
  rw [quadratic_by_blocks]
  simp only [productVector, response, Matrix.mulVec, dotProduct, block, Matrix.submatrix_apply]
  simp only [Fin.sum_univ_three]
  ring

private theorem quadratic_entry_of_value {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (i j : ι) :
    let e := Pi.single i (1 : ℝ)
    let f := Pi.single j (1 : ℝ)
    (e ⬝ᵥ (M *ᵥ e)) = M i i ∧
      ((e + f) ⬝ᵥ (M *ᵥ (e + f))) = M i i + M i j + M j i + M j j := by
  dsimp only
  simp [Matrix.mulVec_add, Matrix.mulVec_single, add_dotProduct, dotProduct_add,
    single_dotProduct, Matrix.col_apply]
  ring

private theorem symmetric_of_psd {ι : Type*} (M : Matrix ι ι ℝ) (hM : M.PosSemidef) :
    ∀ i j, M j i = M i j :=
  fun i j => by simpa using hM.isHermitian.apply i j

private theorem block_swap {ι : Type*} {C : Matrix (ι × Fin 3) (ι × Fin 3) ℝ}
    (hC : C.PosSemidef) (i j : ι) :
    (block C i j)ᵀ = block C j i := by
  ext a b
  exact symmetric_of_psd C hC (i,b) (j,a) |>.symm

private theorem response_symmetric {C : State} (hC : C.PosSemidef) (v : Vec) :
    ∀ i j, response C v j i = response C v i j := by
  intro i j
  change v ⬝ᵥ (block C j i *ᵥ v) = _
  rw [← block_swap hC i j]
  simp only [response, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

private theorem symm_eq_scaled_one {M : Local} {r : ℝ}
    (hs : ∀ i j, M j i = M i j)
    (hq : ∀ v : Vec, v ⬝ᵥ (M *ᵥ v) = (v ⬝ᵥ v) * r) :
    M = r • (1 : Local) := by
  have hd (i : Fin 3) : M i i = r := by
    rw [← (quadratic_entry_of_value M i i).1, hq]
    simp
  ext i j
  by_cases hij : i = j
  · subst j
    simp [hd]
  · have h := hq (Pi.single i 1 + Pi.single j 1)
    rw [(quadratic_entry_of_value M i j).2, hd, hd, hs i j] at h
    rw [add_dotProduct, dotProduct_add, dotProduct_add] at h
    simp [hij, Ne.symm hij] at h
    simp [hij]
    linarith

private theorem block_conditions (C : State) (hC : C.PosSemidef) (hflat : Flat C) :
    (∀ i, block C i i = 1) ∧ (∀ i j, i ≠ j → (block C i j)ᵀ = -block C i j) := by
  have hr (v : Vec) : response C v = (v ⬝ᵥ v) • (1 : Local) := by
    refine symm_eq_scaled_one (response_symmetric hC v) fun u => ?_
    rw [← product_response, hflat]
  constructor
  · intro i
    have hs (a b : Fin 3) : block C i i b a = block C i i a b :=
      symmetric_of_psd C hC (i,a) (i,b)
    have he := symm_eq_scaled_one hs (r := 1) (fun v => by
      rw [mul_one]
      have h := congrFun (congrFun (hr v) i) i
      simpa [response] using h)
    simpa using he
  · intro i j hij
    let M := block C i j
    have hq (v : Vec) : v ⬝ᵥ (M *ᵥ v) = 0 := by
      have h := congrFun (congrFun (hr v) i) j
      simpa [M, response, Matrix.one_apply, hij] using h
    have hd (a : Fin 3) : M a a = 0 := by
      rw [← (quadratic_entry_of_value M a a).1, hq]
    ext a b
    have h := (quadratic_entry_of_value M a b).2
    rw [hq, hd, hd] at h
    change M b a = -M a b
    linarith

private theorem cross_block_contraction {C : State} (hC : C.PosSemidef)
    (hdiag : ∀ i, block C i i = 1) {i j : Fin 3} (v : Vec) :
    let w := block C i j *ᵥ v
    w ⬝ᵥ w ≤ v ⬝ᵥ v := by
  dsimp only
  have h := (block_defect_psd hC i j (hdiag i) (hdiag j)).dotProduct_mulVec_nonneg v
  rw [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec] at h
  exact sub_nonneg.mp h

private theorem skew_energy_le_two (K : Local)
    (hskew : Kᵀ = -K) (hc : ∀ v : Vec, (K *ᵥ v) ⬝ᵥ (K *ᵥ v) ≤ v ⬝ᵥ v) :
    (∑ a, ∑ b, K a b ^ 2) ≤ 2 := by
  have hs (a b : Fin 3) : K b a = -K a b := congrFun (congrFun hskew a) b
  have hd (a : Fin 3) : K a a = 0 := by linarith [hs a a]
  let axis : Vec := ![-K 1 2, K 0 2, -K 0 1]
  have hcross (v : Vec) : K *ᵥ v = axis ⨯₃ v := by
    funext a
    fin_cases a <;> simp [axis, Matrix.mulVec, dotProduct, Fin.sum_univ_three, cross_apply,
      hd, hs 0 1, hs 0 2, hs 1 2] <;> ring
  have hnorm (v : Vec) :
      (K *ᵥ v) ⬝ᵥ (K *ᵥ v) = (axis ⬝ᵥ axis) * (v ⬝ᵥ v) - (axis ⬝ᵥ v)^2 := by
    rw [hcross, cross_dot_cross, dotProduct_comm v axis, pow_two]
  have haxis : axis ⬝ᵥ axis ≤ 1 := by
    by_cases hxy : axis 0 = 0 ∧ axis 1 = 0
    · let v : Vec := ![1,0,0]
      have hv : v ⬝ᵥ v = 1 := by norm_num [v, dotProduct, Fin.sum_univ_three]
      have ho : axis ⬝ᵥ v = 0 := by simp [v, dotProduct, Fin.sum_univ_three, hxy.1]
      have hv' := hc v
      rw [hnorm, hv, ho] at hv'
      simpa using hv'
    · let v : Vec := ![-axis 1, axis 0, 0]
      have ho : axis ⬝ᵥ v = 0 := by simp [v, dotProduct, Fin.sum_univ_three]; ring
      have hv : 0 < v ⬝ᵥ v := by
        by_cases ha : axis 0 = 0
        · have hx := sq_pos_of_ne_zero (fun hz => hxy ⟨ha, hz⟩)
          norm_num [v, dotProduct, Fin.sum_univ_three]
          nlinarith [sq_nonneg (axis 0)]
        · have hx := sq_pos_of_ne_zero ha
          norm_num [v, dotProduct, Fin.sum_univ_three]
          nlinarith [sq_nonneg (axis 1)]
      have h := hc v
      rw [hnorm, ho, zero_pow (by decide : 2 ≠ 0), sub_zero] at h
      exact le_of_mul_le_mul_right (h.trans_eq (one_mul _).symm) hv
  have henergy : (∑ a, ∑ b, K a b ^ 2) = 2 * (axis ⬝ᵥ axis) := by
    simp [axis, dotProduct, Fin.sum_univ_three, hd, hs 0 1, hs 0 2, hs 1 2]
    ring
  rw [henergy]
  linarith

/-- A flat real bipartite qutrit PSD operator in trace-nine normalization has
squared trace at most 21. -/
private theorem trace_square_le_twenty_one (C : State) (hC : C.PosSemidef) (hflat : Flat C) :
    (C * C).trace ≤ 21 := by
  obtain ⟨hdiag, hskew⟩ := block_conditions C hC hflat
  have hs := symmetric_of_psd C hC
  have hblock (i j : Fin 3) :
      (∑ a, ∑ b, block C i j a b ^ 2) ≤ if i = j then 3 else 2 := by
    by_cases hij : i = j
    · subst j
      norm_num [hdiag, Fin.sum_univ_three, Matrix.one_apply]
    · simpa [hij] using skew_energy_le_two (block C i j) (hskew i j hij)
        (fun v => cross_block_contraction hC hdiag v)
  calc
    (C * C).trace = ∑ i, ∑ j, ∑ a, ∑ b, block C i j a b ^ 2 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      simp only [block, Matrix.submatrix_apply, hs, pow_two]
    _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, if i = j then (3 : ℝ) else 2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hblock i j
    _ = 21 := by norm_num [Fin.sum_univ_three]

private def gramFactor : Matrix (Fin 4) (Fin 3 × Fin 3) ℝ := fun k p =>
  (![!![1,0,0; 0,1,0; 0,0,1], !![0,0,0; 0,0,1; 0,-1,0],
     !![0,0,-1; 0,0,0; 1,0,0], !![0,1,0; -1,0,0; 0,0,0]] :
      Fin 4 → Matrix (Fin 3) (Fin 3) ℝ) k p.1 p.2

private def endpoint : State := gramFactorᵀ * gramFactor

private theorem gramFactor_action (u v : Vec) :
    gramFactor *ᵥ productVector u v =
      ![u ⬝ᵥ v, (u ⨯₃ v) 0, (u ⨯₃ v) 1, (u ⨯₃ v) 2] := by
  funext k
  fin_cases k <;>
    norm_num [gramFactor, productVector, Matrix.mulVec, dotProduct, cross_apply,
      Fintype.sum_prod_type, Fin.sum_univ_three, Matrix.vecHead, Matrix.vecTail] <;> ring

private theorem gramFactor_row_gram :
    gramFactor * gramFactorᵀ = diagonal ![3,2,2,2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [gramFactor, Matrix.diagonal, Matrix.mul_apply, Matrix.transpose_apply,
      Fintype.sum_prod_type, Fin.sum_univ_three, Matrix.vecHead, Matrix.vecTail]

private theorem endpoint_flat : Flat endpoint := by
  intro u v
  let a := productVector u v
  change a ⬝ᵥ ((gramFactorᵀ * gramFactor) *ᵥ a) = (u ⬝ᵥ u) * (v ⬝ᵥ v)
  rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, Matrix.vecMul_transpose, gramFactor_action]
  have h := cross_dot_cross u v u v
  rw [dotProduct_comm v u] at h
  simp only [dotProduct, Fin.sum_univ_three] at h
  norm_num [dotProduct, Fin.sum_univ_four, Fin.sum_univ_three, Matrix.vecHead, Matrix.vecTail,
    Function.comp_apply]
  linarith

private theorem endpoint_purity : (endpoint * endpoint).trace = 21 := by
  dsimp only [endpoint]
  calc
    (gramFactorᵀ * gramFactor * (gramFactorᵀ * gramFactor)).trace =
        ((gramFactor * gramFactorᵀ) * (gramFactor * gramFactorᵀ)).trace := by
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [gramFactor_row_gram, Matrix.diagonal_mul_diagonal]
      norm_num [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_four]

/-- Over the real flat product-statistics fiber at trace nine, the largest trace
of the square is 21. A rank-four state attains it, with a row Gram certificate. -/
theorem sharp_flat_purity :
    (IsGreatest {q : ℝ | ∃ C : State, C.PosSemidef ∧ Flat C ∧ (C * C).trace = q} 21) ∧
      ∃ G : Matrix (Fin 4) (Fin 3 × Fin 3) ℝ,
        let C := Gᵀ * G
        C.PosSemidef ∧ Flat C ∧ (C * C).trace = 21 ∧ C.rank = 4 ∧
          G * Gᵀ = diagonal ![3,2,2,2] := by
  have hPSD : endpoint.PosSemidef := by
    simpa only [endpoint, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self gramFactor
  have hRank : endpoint.rank = 4 := by
    classical
    rw [endpoint, Matrix.rank_transpose_mul_self, ← Matrix.rank_self_mul_transpose,
      gramFactor_row_gram, Matrix.rank_diagonal]
    have hentries (i : Fin 4) : (![3,2,2,2] : Fin 4 → ℝ) i ≠ 0 := by
      fin_cases i <;> norm_num
    simp [hentries]
  refine ⟨⟨⟨endpoint, hPSD, endpoint_flat, endpoint_purity⟩, ?_⟩,
    ⟨gramFactor, hPSD, endpoint_flat, endpoint_purity, hRank, gramFactor_row_gram⟩⟩
  rintro q ⟨C, hC, hflat, rfl⟩
  exact trace_square_le_twenty_one C hC hflat

#print axioms sharp_flat_purity

end D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.QutritSharpPurity
