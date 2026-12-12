/- GID: D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSpectralStability/CentredEndpointWitnesses
   generality: I
   mirror-B: none(waiver:internal proof dependency of CentredOverlapEndpointRanks)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Real row families realizing the rank spectrum at both centred overlap endpoints. -/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic
import D5.S3.Geometry.UnitQuaternions.ConeAddressCommutants

open Matrix Set
open scoped Kronecker

namespace D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSpectralStability.CentredEndpointWitnesses

open D5.S3.Geometry.UnitQuaternions.ConeAddressCommutants (Corner)
private abbrev M := Matrix Corner Corner ℝ

private noncomputable def rotation (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.sqrt (1-t), -Real.sqrt t; Real.sqrt t, Real.sqrt (1-t)]

private noncomputable def twisting (t : ℝ) : M :=
  rotation t ⊗ₖ rotation t

private theorem rotation_orthogonal {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1) :
    (rotation t)ᵀ * rotation t = 1 := by
  have a := Real.sq_sqrt (sub_nonneg.mpr hi)
  have b := Real.sq_sqrt lo
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotation, Matrix.transpose_apply, Matrix.mul_apply, Fin.sum_univ_two] <;>
    nlinarith

private theorem twisting_orthogonal {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1) :
    (twisting t)ᵀ * twisting t = 1 := by
  have swap : (twisting t)ᵀ = (rotation t)ᵀ ⊗ₖ (rotation t)ᵀ := by
    ext i j
    rfl
  rw [swap, twisting, ← Matrix.mul_kronecker_mul, rotation_orthogonal lo hi,
    Matrix.one_kronecker_one]

private theorem twisting_zero : twisting 0 = 1 := by
  have id : rotation 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [rotation, Matrix.one_apply]
  rw [twisting, id, Matrix.one_kronecker_one]

private theorem rotation_half (i j : Fin 2) : (rotation (1/2) i j)^2 = 1/2 := by
  have square := Real.sq_sqrt (by norm_num : 0 ≤ (1/2 : ℝ))
  fin_cases i <;> fin_cases j <;> norm_num [rotation, square]

private theorem twisting_half (i j : Corner) : (twisting (1/2) i j)^2 = 1/4 := by
  change (rotation (1/2) i.1 j.1 * rotation (1/2) i.2 j.2)^2 = 1/4
  rw [mul_pow, rotation_half, rotation_half]
  norm_num

private noncomputable def mixture (pop : Corner → ℝ) (t : ℝ) (i : Corner) : ℝ :=
  ∑ j, (twisting t i j)^2 * pop j

private noncomputable def collision (pop : Corner → ℝ) : ℝ := ∑ i, (pop i)^2

private noncomputable def share (pop : Corner → ℝ) (t : ℝ) : ℝ :=
  (∑ i, (mixture pop t i)^2) / collision pop

private noncomputable def rows (pop : Corner → ℝ) (t : ℝ) : M :=
  twisting t * diagonal (fun i => Real.sqrt (pop i))

private theorem frame_operator (pop : Corner → ℝ) (nonnegative : ∀ i, 0 ≤ pop i)
    {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1) :
    (rows pop t)ᵀ * rows pop t = diagonal pop := by
  unfold rows
  rw [Matrix.transpose_mul, Matrix.diagonal_transpose, ← Matrix.mul_assoc,
    Matrix.mul_assoc (diagonal _), twisting_orthogonal lo hi, Matrix.mul_one,
    Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  rw [← pow_two, Real.sq_sqrt (nonnegative i)]

private theorem diagonal_energy (pop : Corner → ℝ) (nonnegative : ∀ i, 0 ≤ pop i)
    (t : ℝ) (i : Corner) :
    (rows pop t * (rows pop t)ᵀ) i i = mixture pop t i := by
  rw [Matrix.mul_apply, mixture]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Matrix.transpose_apply, rows, Matrix.mul_diagonal]
  rw [← pow_two, mul_pow, Real.sq_sqrt (nonnegative j)]

private theorem continuous_share (pop : Corner → ℝ) : Continuous (share pop) := by
  unfold share mixture
  have continuousEntry (i j : Corner) : Continuous (fun t => twisting t i j) := by
    change Continuous (fun t => rotation t i.1 j.1 * rotation t i.2 j.2)
    have rotationEntry (x y : Fin 2) : Continuous (fun t => rotation t x y) := by
      fin_cases x <;> fin_cases y <;> simp [rotation] <;> fun_prop
    exact (rotationEntry _ _).mul (rotationEntry _ _)
  have continuousMixture (i : Corner) : Continuous fun t =>
      ∑ j, (twisting t i j)^2 * pop j := by
    exact continuous_finsetSum _ fun j _ => ((continuousEntry i j).pow 2).mul continuous_const
  exact (continuous_finsetSum _ fun i _ => (continuousMixture i).pow 2).div_const _

private theorem share_zero (pop : Corner → ℝ) (nonzero : collision pop ≠ 0) :
    share pop 0 = 1 := by
  unfold share
  have h (i : Corner) : mixture pop 0 i = pop i := by
    unfold mixture
    rw [twisting_zero]
    simp [Matrix.one_apply]
  simp_rw [h]
  exact div_self nonzero

private theorem share_half (pop : Corner → ℝ) (mass : ∑ i, pop i = 1) :
    share pop (1/2) = 1/(4*collision pop) := by
  unfold share
  have h (i : Corner) : mixture pop (1/2) i = 1/4 := by
    unfold mixture
    simp_rw [twisting_half]
    rw [← Finset.mul_sum, mass, mul_one]
  simp_rw [h]
  norm_num [Fintype.card_prod]
  ring

/-- A real orthogonal change of basis from the diagonal frame to equal row
norms realizes every intermediate centred upper-endpoint share. -/
private theorem upper_endpoint_row_family
    (pop : Corner → ℝ) (nonnegative : ∀ i, 0 ≤ pop i) (mass : ∑ i, pop i = 1)
    (positive : 0 < ∑ i, (pop i)^2)
    (target : ℝ) (lo : 1/(4*∑ i, (pop i)^2) ≤ target) (hi : target ≤ 1) :
    ∃ U : M, Uᵀ * U = diagonal pop ∧
      (∑ i, ((U*Uᵀ) i i)^2) / (∑ i, (pop i)^2) = target := by
  have h : target ∈ Set.Icc (share pop (1/2)) (share pop 0) := by
    rw [share_half pop mass, share_zero pop positive.ne']
    exact ⟨lo,hi⟩
  obtain ⟨t, ht, value⟩ :=
    intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1/2) (continuous_share pop).continuousOn h
  refine ⟨rows pop t, frame_operator pop nonnegative ht.1 (ht.2.trans (by norm_num)), ?_⟩
  simp_rw [diagonal_energy pop nonnegative t]
  exact value

private noncomputable def population (d : ℕ) (ε : ℝ) (i : Fin 4) : ℝ :=
  if i = 0 then 1-((d : ℝ)-1)*ε else if i.val < d then ε else 0

private theorem population_mass (d : ℕ) (lo : 1 ≤ d) (hi : d ≤ 4) (ε : ℝ) :
    ∑ i, population d ε i = 1 := by
  interval_cases d <;> norm_num [population, Fin.sum_univ_four] <;> ring

private theorem population_support (d : ℕ) (lo : 1 ≤ d) (ε : ℝ) (positive : 0 < ε)
    (p0 : 0 < population d ε 0) (i : Fin 4) :
    population d ε i ≠ 0 ↔ i.val < d := by
  by_cases zero : i = 0
  · subst i
    exact iff_of_true p0.ne' lo
  by_cases within : i.val < d
  · simp [population, zero, within, positive.ne']
  · simp [population, zero, within]

/-- For any allowed common upper-endpoint share, the frame may have any of
the four possible positive ranks. -/
theorem upper_endpoint_family_of_rank
    (target : ℝ) (lo : 1/4 < target) (hi : target ≤ 1) (d : ℕ) (dlo : 1 ≤ d) (dhi : d ≤ 4) :
    ∃ U : Matrix Corner Corner ℝ, ∃ pop : Corner → ℝ,
      Uᵀ*U = diagonal pop ∧ (diagonal pop).rank = d ∧
      0 < (∑ i, (pop i)^2) ∧
      (∑ i, ((U*Uᵀ) i i)^2)/(∑ i, (pop i)^2) = target := by
  let k := 4*target
  have kLarge : 1 < k := by dsimp [k]; linarith
  have kPos : 0 < k := zero_lt_one.trans kLarge
  let ε := (k-1)/(8*k)
  have εPos : 0 < ε := div_pos (by linarith) (by positivity)
  have εLt : ε < 1/8 := (div_lt_iff₀ (by positivity)).2 (by ring_nf; linarith)
  have εEq : 8*k*ε = k-1 := by
    dsimp [ε]
    field_simp
  let pop4 := population d ε
  have p0Lower : 1-3*ε ≤ pop4 0 := by
    have h : (d : ℝ) ≤ 4 := by exact_mod_cast dhi
    simp [pop4, population]
    nlinarith [mul_nonneg (by linarith : 0 ≤ 4-(d : ℝ)) εPos.le]
  have p0 : 0 < pop4 0 := by linarith
  have nonneg (i : Fin 4) : 0 ≤ pop4 i := by
    by_cases h : i = 0
    · simpa [h] using p0.le
    · unfold pop4 population
      rw [ite_eq_right h]
      split_ifs <;> first | exact εPos.le | exact le_rfl
  have purityLower : 1-6*ε ≤ (pop4 0)^2 := by
    have first : (1-3*ε)^2 ≤ (pop4 0)^2 := (sq_le_sq₀ (by linarith) p0.le).2 p0Lower
    nlinarith [sq_nonneg ε]
  let e : Corner ≃ Fin 4 := finProdFinEquiv
  let pop (i : Corner) := pop4 (e i)
  have mass : ∑ i, pop i = 1 :=
    (e.sum_comp pop4).trans (population_mass d dlo dhi ε)
  let P := ∑ i, (pop i)^2
  have oneTerm : (pop4 0)^2 ≤ P := by
    have h := Finset.single_le_sum (s := (Finset.univ : Finset Corner))
      (fun i _ => sq_nonneg (pop i)) (Finset.mem_univ (e.symm 0))
    simpa [P, pop] using h
  have pPos : 0 < P := (sq_pos_of_pos p0).trans_le oneTerm
  have product : 1 ≤ k*P := by
    have bound : k*(1-6*ε) ≤ k*P :=
      mul_le_mul_of_nonneg_left (purityLower.trans oneTerm) kPos.le
    nlinarith
  have threshold : 1/(4*P) ≤ target := by
    apply (div_le_iff₀ (by positivity)).2
    dsimp [k] at product
    nlinarith
  obtain ⟨U, frame, col⟩ := upper_endpoint_row_family pop (fun i => nonneg (e i))
      mass pPos target threshold hi
  have popRank : (diagonal pop).rank = d := by
    rw [rank_diagonal]
    let equivalence : {i : Corner // pop i ≠ 0} ≃ Fin d :=
      { toFun := fun i => ⟨(e i.val).val, (population_support d dlo ε εPos p0 (e i)).1 i.prop⟩
        invFun := fun i =>
          ⟨e.symm ⟨i.val, i.isLt.trans_le dhi⟩,
            (population_support d dlo ε εPos p0 _).2 (by simp)⟩
        left_inv := by intro i; apply Subtype.ext; exact e.symm_apply_apply i.val
        right_inv := by intro i; apply Fin.ext; simp }
    rw [Fintype.card_congr equivalence, Fintype.card_fin]
  exact ⟨U, pop, frame, popRank, pPos, col⟩

/-- Exchanging the two pairs of corners realizes the lower centred endpoint
with scalar Gram families. -/
theorem lower_endpoint_rank_one_population (share : ℝ)
    (lo : 1/4 ≤ share) (hi : share ≤ 1/2) :
    ∃ p q : Fin 4 → ℝ, (∀ i, 0 ≤ p i ∧ 0 ≤ q i) ∧ (∑ i, p i) = 1 ∧
      (∑ i, q i) = 1 ∧ (∑ i, p i ^ 2) = share ∧ (∑ i, q i ^ 2) = share ∧
      (∑ i, p i * q i) = 1/2-share := by
  let u := Real.sqrt (share-1/4)/2
  have uNonneg : 0 ≤ u := div_nonneg (Real.sqrt_nonneg _) (by norm_num)
  have square : 4*u^2 = share-1/4 := by
    dsimp [u]
    rw [div_pow, Real.sq_sqrt (by linarith)]
    ring
  have uLe : u ≤ 1/4 := by
    by_contra! h
    nlinarith
  let p : Fin 4 → ℝ := ![1/4+u,1/4+u,1/4-u,1/4-u]
  let q : Fin 4 → ℝ := ![1/4-u,1/4-u,1/4+u,1/4+u]
  refine ⟨p, q, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [p,q] <;> constructor <;> linarith
  · simp [p, Fin.sum_univ_four]
    ring
  · simp [q, Fin.sum_univ_four]
    ring
  · simp [p, Fin.sum_univ_four]
    nlinarith
  · simp [q, Fin.sum_univ_four]
    nlinarith
  · simp [p,q, Fin.sum_univ_four]
    nlinarith

private abbrev TwoByTwo := Matrix (Fin 2) (Fin 2) ℝ

private def columnSign (i : Fin 4) : ℝ := if i.val % 2 = 0 then 1 else -1

private def row (a b : ℝ) : Matrix (Fin 4) (Fin 2) ℝ := fun i => ![a, columnSign i * b]

private def rowOpposite (a b : ℝ) : Matrix (Fin 4) (Fin 2) ℝ := fun i => ![a, -(columnSign i * b)]

private def outer (u : Fin 2 → ℝ) : TwoByTwo := vecMulVec u u

private theorem frame_equal (a b : ℝ) :
    (∑ i, outer (row a b i)) = diagonal ![4*a^2, 4*b^2] ∧
    (∑ i, outer (rowOpposite a b i)) = diagonal ![4*a^2, 4*b^2] := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [outer, row, rowOpposite, columnSign, Fin.sum_univ_four, Matrix.sum_apply,
      Matrix.vecMulVec_apply, Matrix.diagonal_apply] <;> ring

private theorem row_trace (u v : Fin 2 → ℝ) :
    (outer u * outer v).trace = (u 0 * v 0 + u 1 * v 1)^2 := by
  simp [outer, Matrix.trace_fin_two, Matrix.mul_apply, Matrix.vecMulVec_apply, Fin.sum_univ_two]
  ring

private theorem trace_at_endpoints (a b : ℝ) :
    (∑ i, (outer (row a b i) * outer (row a b i)).trace) = 4*(a^2+b^2)^2 ∧
    (∑ i, (outer (rowOpposite a b i) * outer (rowOpposite a b i)).trace) = 4*(a^2+b^2)^2 ∧
    (∑ i, (outer (row a b i) * outer (rowOpposite a b i)).trace) = 4*(a^2-b^2)^2 := by
  simp_rw [row_trace]
  refine ⟨?_, ?_, ?_⟩ <;> simp [row, rowOpposite, columnSign, Fin.sum_univ_four] <;> ring

/-- Every common lower endpoint with share strictly between a quarter and a
half, including a half, has a rank-two pair of four-corner Gram families. -/
theorem lower_endpoint_rank_two_witness
    (share : ℝ) (lo : 1/4 < share) (hi : share ≤ 1/2) :
    ∃ u v : Matrix (Fin 4) (Fin 2) ℝ, ∃ pop : Fin 2 → ℝ,
      uᵀ*u = diagonal pop ∧ vᵀ*v = diagonal pop ∧ (diagonal pop).rank = 2 ∧
      let mass := ∑ i, (pop i)^2
      0 < mass ∧ (∑ i, ((u*uᵀ) i i)^2) / mass = share ∧
        (∑ i, ((v*vᵀ) i i)^2) / mass = share ∧
        (∑ i, ((u*vᵀ) i i)^2) / mass = 1/2-share := by
  let purity : ℝ := 1/(4*share)
  have sharePos : 0 < share := by linarith
  have purityLow : 1/2 ≤ purity := by
    dsimp [purity]
    exact (le_div_iff₀ (by positivity)).2 (by linarith)
  have purityHigh : purity < 1 := by
    dsimp [purity]
    exact (div_lt_iff₀ (by positivity)).2 (by linarith)
  let gap := Real.sqrt (2*purity-1)
  have gapNonneg : 0 ≤ gap := Real.sqrt_nonneg _
  have gapSq : gap^2 = 2*purity-1 := Real.sq_sqrt (by linarith)
  have gapHigh : gap < 1 := by
    by_contra! h
    nlinarith
  let a := Real.sqrt ((1+gap)/8)
  let b := Real.sqrt ((1-gap)/8)
  have aSq : a^2 = (1+gap)/8 := Real.sq_sqrt (by positivity)
  have bSq : b^2 = (1-gap)/8 := Real.sq_sqrt (by linarith)
  let H : TwoByTwo := diagonal ![4*a^2, 4*b^2]
  obtain ⟨left,right⟩ := frame_equal a b
  have rowGram (w : Matrix (Fin 4) (Fin 2) ℝ) :
      wᵀ*w = ∑ i, outer (w i) := by
    ext j k
    simp [Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, outer]
  refine ⟨row a b,rowOpposite a b,![4*a^2, 4*b^2],
    (rowGram _).trans left,(rowGram _).trans right,?_,?_⟩
  · change H.rank = 2
    have det : H.det ≠ 0 := by
      dsimp [H]
      rw [Matrix.det_diagonal]
      simp [Fin.prod_univ_two, aSq, bSq]
      constructor <;> linarith
    simpa using Matrix.rank_of_det_ne_zero det
  · have hMass : (∑ i : Fin 2, (![4*a^2,4*b^2] i)^2) = purity := by
      simp [Fin.sum_univ_two, aSq, bSq]
      nlinarith
    have squares (u v : Matrix (Fin 4) (Fin 2) ℝ) (i : Fin 4) :
        ((u * vᵀ) i i)^2 = (outer (u i) * outer (v i)).trace := by
      rw [row_trace]
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    dsimp only
    simp_rw [squares]
    rw [hMass]
    obtain ⟨first,second,third⟩ := trace_at_endpoints a b
    rw [first, second, third, aSq, bSq]
    have hp : 0 < purity := by linarith
    have inverse : (1/4 : ℝ) / purity = share := by
      dsimp [purity]
      field_simp
    refine ⟨hp,?_,?_,?_⟩
    · convert inverse using 1
      ring
    · convert inverse using 1
      ring
    · calc
        _ = (2*purity-1)/4/purity := by
          congr 1
          nlinarith
        _ = 1/2-share := by
          rw [show (2*purity-1)/4/purity = 1/2-(1/4)/purity by field_simp; ring, inverse]

end D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSpectralStability.CentredEndpointWitnesses
