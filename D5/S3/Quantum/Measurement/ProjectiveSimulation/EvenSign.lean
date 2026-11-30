/- GID: D5/S3/Quantum/Measurement/ProjectiveSimulation/EvenSign
   generality: G
   mirror-B: D5/B/S3/Quantum/Measurement/ProjectiveSimulation/EvenSign
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact four-label singlet law, branch data, and both visibility closed forms. -/

import D5.S3.Quantum.Measurement.ProjectiveSimulation.Covariance
import D5.S3.Quantum.Schatten.DiagonalSingularValues
import Mathlib.Data.Fin.Tuple.Sort

/-! The four even-sign outcomes and the exact threshold arithmetic. -/

set_option autoImplicit false
noncomputable section

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder Kronecker
open D5.S3.Quantum.Schatten
open D5.S3.Quantum.Entanglement.Witness.CorrelationMinorNormExterior (sorted_singularValues_ofReal)
open D5.S3.Quantum.Measurement.FourQubitParentConstruction (B B_formula_core scalarB)
open D5.S3.Quantum.Foundation.FiniteStateChannel (DensityState)

namespace D5.S3.Quantum.Measurement.ProjectiveSimulation.EvenSign

/-- The four labels in the row order of Appendix A.3, equation (A30). -/
def signs : Fin 4 → Fin 3 → ℝ :=
  ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]

/-- The effects in (A30), with an optional visibility on the local Bloch vector. -/
def effects (a : Fin 3 → ℝ) (t : ℝ) (s : Fin 4) : Qubit :=
  (1 / 4 : ℂ) • scalarB 1 (WithLp.toLp 2 fun i => t * a i * signs s i)

/-- The joint target distribution when the source has visibility v. -/
def target (a : Fin 3 → ℝ) (v : ℝ) (s t : Fin 4) : ℝ :=
  (1 - v * ∑ i, a i ^ 2 * signs s i * signs t i) / 16

private def singletKet (i : QubitPair) : ℂ :=
  if i = (0, 1) then 1 else if i = (1, 0) then -1 else 0

private def pureSinglet : Matrix QubitPair QubitPair ℂ :=
  (1 / 2 : ℝ) • vecMulVec singletKet (star singletKet)

/-- The density matrix of the noisy singlet in the source. -/
def noisySinglet (v : ℝ) (hv : 0 ≤ v) (hv' : v ≤ 1) : DensityState QubitPair := by
  let M : Matrix QubitPair QubitPair ℂ :=
    v • pureSinglet + ((1-v)/4 : ℝ) • (1 : Matrix QubitPair QubitPair ℂ)
  have h : M.PosSemidef :=
    (((Matrix.posSemidef_vecMulVec_self_star singletKet).smul
      (by norm_num : (0 : ℝ) ≤ 1/2)).smul hv).add
      (Matrix.PosSemidef.one.smul (by linarith : 0 ≤ (1-v)/4))
  refine ⟨CStarMatrix.ofMatrix M, map_nonneg CStarMatrix.ofMatrixStarAlgEquiv h.nonneg, ?_⟩
  change M.trace = 1
  simp [M, pureSinglet, singletKet, Matrix.trace, Matrix.vecMulVec_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply, Complex.real_smul]
  ring

/-- The exact Born law for the even-sign effects and the noisy singlet. -/
theorem born_eq_target (a : Fin 3 → ℝ) (v x y : ℝ) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (s t : Fin 4) :
    joint (noisySinglet v hv hv') (effects a x s) (effects a y t) =
      target a (v*x*y) s t := by
  simp [joint, noisySinglet, effects, scalarB, pureSinglet, singletKet, target,
    Matrix.trace, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, B_formula_core,
    Matrix.vecMulVec_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three,
    Complex.real_smul, Complex.mul_re, Complex.mul_im]
  ring

/-- Triangle-branch edge weights from the source construction. -/
def triangleWeight (a : Fin 3 → ℝ) (j : Fin 3) : ℝ :=
  1 - 2 * a j / ∑ i, a i

/-- Dominant-branch weights after putting the dominant coordinate at index k. -/
def dominantWeight (a : Fin 3 → ℝ) (k j : Fin 3) : ℝ :=
  if j = k then 0 else ((∑ i, a i) - a k - a j) /
    (∑ i, a i - a k)

/-- The triangle visibility. -/
def triangleVisibility (a : Fin 3 → ℝ) : ℝ :=
  2 / (∑ i, a i) ^ 2

/-- The dominant visibility. -/
def dominantVisibility (a : Fin 3 → ℝ) (k : Fin 3) : ℝ :=
  1 / (a k ^ 2 + (∑ i, a i - a k) ^ 2)

/-- The two threshold expressions agree exactly at the branch boundary. -/
theorem branch_boundary (a : Fin 3 → ℝ) (k : Fin 3)
    (hk : 2 * a k = ∑ i, a i) :
    triangleVisibility a = dominantVisibility a k := by
  unfold triangleVisibility dominantVisibility
  rw [← hk]
  field_simp
  ring

/-- The triangle weights are normalized. -/
private theorem triangleWeight_sum (a : Fin 3 → ℝ) (hS : ∑ i, a i ≠ 0) :
    ∑ j, triangleWeight a j = 1 := by
  unfold triangleWeight
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]
  simp [hS]
  ring


/-- The effects in (A30) form a POVM and reproduce the source law for every visibility. -/
theorem source_measurement (q : Fin 3 → ℝ) (hq : ∀ i, 0 < q i)
    (hqsum : ∑ i, q i = 1) (v : ℝ) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    let A := effects (fun i => Real.sqrt (q i)) 1
    (∀ s, (A s).PosSemidef) ∧ (∑ s, A s = 1) ∧ ∀ s t,
      joint (noisySinglet v hv hv') (A s) (A t) =
        (1 - v * ∑ i, q i * signs s i * signs t i) / 16 := by
  dsimp only
  let m (s : Fin 4) : Bloch := WithLp.toLp 2 (fun i => Real.sqrt (q i) * signs s i)
  have hsq (s : Fin 4) (i : Fin 3) : signs s i ^ 2 = 1 := by
    fin_cases s <;> fin_cases i <;> norm_num [signs]
  have hm (s : Fin 4) : ‖m s‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.real_norm_sq_eq]
    change (∑ i, (Real.sqrt (q i) * signs s i) ^ 2) = 1 ^ 2
    simp only [mul_pow, hsq, mul_one, show ∀ i, Real.sqrt (q i) ^ 2 = q i from fun i => Real.sq_sqrt (hq i).le, hqsum, one_pow]
  have hform (s : Fin 4) :
      effects (fun i => Real.sqrt (q i)) 1 s = (1 / 2 : ℝ) • projector (m s) true := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), projector, smul_smul]
    simp [effects, m]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · intro s
    rw [hform]
    have hp := (projector_pair _ (hm s)).1 true
    have hp' : (projector (m s) true).PosSemidef := by
      simpa only [hp.1.eq, hp.2] using Matrix.posSemidef_conjTranspose_mul_self (projector (m s) true)
    exact hp'.smul (by norm_num : (0 : ℝ) ≤ 1/2)
  · have hz : ∑ s, m s = 0 := by
      ext i
      let ev := PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) i
      change ev (∑ s, m s) = 0
      rw [map_sum]
      fin_cases i <;> norm_num [ev, m, signs, Fin.sum_univ_succ]
    have hA (s : Fin 4) : effects (fun i => Real.sqrt (q i)) 1 s =
        (1/4 : ℝ) • ((1 : Qubit) + blochLinear (m s)) := by
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
      simp [effects, scalarB, m, blochLinear]
    simp only [hA, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul]
    rw [← Finset.smul_sum, ← map_sum, hz, map_zero, smul_zero, add_zero]
    norm_num
  · intro s t
    rw [born_eq_target]
    unfold target
    simp only [mul_one, show ∀ i, Real.sqrt (q i) ^ 2 = q i from fun i => Real.sq_sqrt (hq i).le]

private def edgeLabel (j : Fin 3) (e b : Bool) : Fin 4 :=
  (![![0, 1, 2, 3], ![0, 2, 1, 3], ![0, 3, 1, 2]] : Fin 3 → Fin 4 → Fin 4)
    j (if e then (if b then 2 else 3) else (if b then 0 else 1))

private theorem edgeLabel_sign (j i : Fin 3) (e : Bool) :
    signs (edgeLabel j e false) i =
      if i = j then signs (edgeLabel j e true) i else -signs (edgeLabel j e true) i := by
  fin_cases j <;> fin_cases i <;> cases e <;> norm_num [edgeLabel, signs]

private theorem edgeLabel_unique (j : Fin 3) (s : Fin 4) :
    ∃ e b, edgeLabel j e b = s ∧
      ∀ e' b', edgeLabel j e' b' = s → e' = e ∧ b' = b := by
  revert j s
  decide

private theorem sign_sq (s : Fin 4) (i : Fin 3) : signs s i ^ 2 = 1 := by
  fin_cases s <;> fin_cases i <;> norm_num [signs]

private theorem half_scalar (m : Bloch) :
    (1 / 2 : ℂ) • scalarB 1 m = (1 / 2 : ℝ) • ((1 : Qubit) + B m) := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  simp [scalarB]

private theorem edge_simulation (a : Fin 3 → ℝ) (t : ℝ)
    (w : Fin 3 → ℝ) (axis : Fin 3 → Fin 3 → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    (hz : ∀ j, axis j j = 0) (hn : ∀ j, ∑ i, axis j i ^ 2 = 1)
    (hm : ∀ i, ∑ j, w j * axis j i = t * a i) :
    Simulable (effects a t) := by
  classical
  let f := (Fintype.equivFin (Fin 3 × Bool)).symm
  let vec (s : Fin 4) (j : Fin 3) : Bloch :=
    WithLp.toLp 2 (fun i => signs s i * axis j i)
  let u (j : Fin 3) (e : Bool) := vec (edgeLabel j e true) j
  let p (j : Fin 3) (e b : Bool) (s : Fin 4) : ℝ :=
    if edgeLabel j e b = s then 1 else 0
  refine ⟨_, fun k => w (f k).1 / 2, fun k => u (f k).1 (f k).2,
    fun k => p (f k).1 (f k).2, fun k => div_nonneg (hw _) (by norm_num),
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [f.sum_comp (fun z => w z.1 / 2), Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, add_halves, hs]
  · intro k
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [u, vec, mul_pow, sign_sq, hn]
  · intro k b s
    dsimp [p]
    split <;> norm_num
  · intro k b
    simp [p, Finset.sum_ite_eq]
  · intro s
    rw [f.sum_comp (fun z => ∑ b, (w z.1 / 2 * p z.1 z.2 b s : ℝ) •
      projector (u z.1 z.2) b), Fintype.sum_prod_type]
    have hbranch (j : Fin 3) :
        (∑ e : Bool, ∑ b : Bool, (w j / 2 * p j e b s : ℝ) • projector (u j e) b) =
        (w j / 4 : ℝ) • ((1 : Qubit) + blochLinear (vec s j)) := by
      obtain ⟨e,b,he,hu⟩ := edgeLabel_unique j s
      have hp (e' b' : Bool) :
          p j e' b' s = if e' = e ∧ b' = b then 1 else 0 := by
        have heq : edgeLabel j e' b' = s ↔ e' = e ∧ b' = b :=
          ⟨hu _ _, fun ⟨rfl,rfl⟩ => he⟩
        simp [p, heq]
      simp_rw [hp]
      have hsel :
          (∑ e' : Bool, ∑ b' : Bool,
            (w j / 2 * (if e' = e ∧ b' = b then 1 else 0) : ℝ) • projector (u j e') b') =
            (w j / 2 : ℝ) • projector (u j e) b := by
        cases e <;> cases b <;> simp
      rw [hsel]
      have haxis : (if b then u j e else -u j e) = vec s j := by
        rw [← he]
        cases b
        · ext i
          change -(signs (edgeLabel j e true) i * axis j i) =
            signs (edgeLabel j e false) i * axis j i
          rw [edgeLabel_sign]
          split_ifs with h
          · subst i
            simp [hz]
          · ring
        · rfl
      rw [projector, haxis, half_scalar, smul_smul]
      change _ = (w j / 4 : ℝ) • ((1 : Qubit) + B (vec s j))
      congr 1
      ring
    have hvec :
        (∑ j, (w j / 4 : ℝ) • vec s j) =
          (1 / 4 : ℝ) • WithLp.toLp 2 (fun i => t * a i * signs s i) := by
      ext i
      let ev := PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) i
      change ev (∑ j, (w j / 4 : ℝ) • vec s j) = _
      simp only [map_sum, map_smul, ev, PiLp.projₗ_apply, vec, smul_eq_mul]
      calc
        _ = (signs s i / 4) * ∑ j, w j * axis j i := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
        _ = _ := by rw [hm]; change _ = (1/4 : ℝ) * (t * a i * signs s i); ring
    simp only [hbranch, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul,
      ← map_smul, ← map_sum, hvec, ← Finset.sum_div, hs]
    rw [effects]
    have hc : (1 / 4 : ℂ) • scalarB 1 (WithLp.toLp 2 fun i => t * a i * signs s i) =
        (1 / 4 : ℝ) • ((1 : Qubit) + B (WithLp.toLp 2 fun i => t * a i * signs s i)) := by
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
      simp [scalarB]
    rw [hc, smul_add, map_smul]
    rfl

private theorem triangle_simulation (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    (ht : ∀ j, 2 * a j ≤ ∑ i, a i) :
    Simulable (effects a (Real.sqrt 2 / ∑ i, a i)) := by
  let S := ∑ i, a i
  have hS : 0 < S := Finset.sum_pos (fun i _ => ha i) Finset.univ_nonempty
  have h₂ : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have h₂' : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  let w := triangleWeight a
  let axis (j i : Fin 3) := if i = j then 0 else (Real.sqrt 2)⁻¹
  change Simulable (effects a (Real.sqrt 2 / S))
  have hsw : ∑ j, w j = 1 := triangleWeight_sum a hS.ne'
  refine edge_simulation a _ w axis
    (fun j => sub_nonneg.mpr ((div_le_one hS).mpr (ht j))) hsw (by simp [axis]) ?_ ?_
  · intro j
    fin_cases j <;> norm_num [axis, Fin.sum_univ_three]
  · intro i
    calc
      _ = (∑ j, (if i = j then 0 else w j)) * (Real.sqrt 2)⁻¹ := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by by_cases h : i = j <;> simp [axis, h]
      _ = (1 - w i) * (Real.sqrt 2)⁻¹ := by
        congr 1
        calc
          _ = ∑ j, w j - ∑ j, (if i = j then w j else 0) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun j _ => by by_cases h : i = j <;> simp [h]
          _ = _ := by simp [hsw, Finset.sum_ite_eq]
      _ = _ := by
        change (1 - (1 - 2 * a i / S)) * (Real.sqrt 2)⁻¹ = _
        field_simp [hS.ne', h₂']
        rw [h₂]
        ring

private theorem dominant_simulation (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i) (k : Fin 3) :
    Simulable (effects a (Real.sqrt (a k ^ 2 + (∑ i, a i - a k) ^ 2))⁻¹) := by
  let b := ∑ i, a i - a k
  let L := Real.sqrt (a k ^ 2 + b ^ 2)
  let w := dominantWeight a k
  let axis (j i : Fin 3) : ℝ :=
    if j = k then (if i = j then 0 else (Real.sqrt 2)⁻¹)
    else if i = j then 0 else (if i = k then a k else b) / L
  have hb : 0 < b := by
    fin_cases k <;> dsimp [b] <;> simp only [Fin.sum_univ_three] <;>
      linarith [ha 0, ha 1, ha 2]
  have hLs : L ^ 2 = a k ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hL : 0 < L := Real.sqrt_pos.2 (by positivity)
  change Simulable (effects a L⁻¹)
  refine edge_simulation a _ w axis ?_ ?_ (by intro j; by_cases h : j = k <;> simp [axis,h]) ?_ ?_
  · intro j
    by_cases h : j = k
    · simp [w, h, dominantWeight]
    · simp only [w, dominantWeight, if_neg h]
      apply div_nonneg _ hb.le
      fin_cases k <;> fin_cases j
      all_goals (first | contradiction | norm_num [Fin.sum_univ_three] at h ⊢)
      all_goals linarith [ha 0, ha 1, ha 2]
  · fin_cases k <;> norm_num [w, dominantWeight, Fin.sum_univ_three] <;>
      rw [← add_div] <;>
      apply (div_eq_iff (by linarith [ha 0, ha 1, ha 2])).2 <;> ring
  · intro j
    fin_cases k <;> fin_cases j <;> norm_num [axis, Fin.sum_univ_three] <;>
      field_simp [hL.ne'] <;> norm_num at hLs ⊢ <;> nlinarith only [hLs]
  · intro i
    have hw (j : Fin 3) : w j = if j = k then 0 else (b - a j) / b := rfl
    fin_cases k <;> fin_cases i <;>
      simp only [Fin.sum_univ_three] at b ⊢ <;>
      norm_num [hw, axis] at ⊢ <;> field_simp [hb.ne', hL.ne'] <;>
      dsimp [b] <;> simp [Fin.sum_univ_three] <;> ring

/-- Both closed forms are attained on an ideal singlet by independently selected edge PVMs. -/
theorem threshold_attainment (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i) :
    ((∀ j, 2 * a j ≤ ∑ i, a i) → Realizable (target a (triangleVisibility a))) ∧
    (∀ k, Realizable (target a (dominantVisibility a k))) := by
  let ρ := noisySinglet 1 (by norm_num) le_rfl
  have realize (t v : ℝ) (ht : Simulable (effects a t)) (he : t ^ 2 = v) :
      Realizable (target a v) := by
    have hh := (simulable_iff_general _).mp ht
    refine ⟨ρ, _, _, hh, hh, fun s u => ?_⟩
    rw [born_eq_target a 1, one_mul, ← pow_two, he]
  constructor
  · intro ht
    apply realize _ _ (triangle_simulation a ha ht)
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    rfl
  · intro k
    apply realize _ _ (dominant_simulation a ha k)
    rw [inv_pow, Real.sq_sqrt (by positivity)]
    exact (one_div _).symm

private def encoding (y : Fin 3 → ℝ) (s : Fin 4) : Bloch :=
  WithLp.toLp 2 fun i => y i * signs s i

private theorem target_margin (a : Fin 3 → ℝ) (v : ℝ) (s : Fin 4) :
    (∑ t, target a v s t) = 1/4 := by
  norm_num [target, signs, Fin.sum_univ_succ]
  ring

set_option maxHeartbeats 1500000 in
-- Expand all sixteen terms after substituting the uniform marginals.
private theorem target_covariance (a y : Fin 3 → ℝ) (v : ℝ) :
    outcomeCovariance (encoding y) (target a v) =
      Matrix.diagonal (fun i => -(v * (a i * y i) ^ 2)) := by
  have hm (t : Fin 4) : ∑ s, target a v s t = 1/4 := by
    have h s : target a v s t = target a v t s := by
      unfold target
      congr 3
      apply Finset.sum_congr rfl
      intro i _
      ring
    simpa only [h] using target_margin a v t
  ext i j
  simp only [outcomeCovariance, target_margin, hm]
  fin_cases i <;> fin_cases j <;>
    norm_num [encoding, target, signs, Fin.sum_univ_succ, Matrix.diagonal_apply] <;> ring

private theorem diagonal_root_sum (d : Fin 3 → ℝ) (hd : ∀ i, 0 ≤ d i) :
    (∑ i : Fin 3, Real.sqrt
      ((Matrix.diagonal (fun j => -d j)).toEuclideanLin.singularValues i)) =
      ∑ i, Real.sqrt (d i) := by
  let M := Matrix.diagonal fun i => (-d i : ℂ)
  let N := Matrix.diagonal fun i => (d i : ℂ)
  let e := Tuple.sort (fun i => (-d i : ℝ))
  have he : Antitone (d ∘ e) := by
    intro i j hij
    have hh := Tuple.monotone_sort (fun i => (-d i : ℝ)) hij
    exact neg_le_neg_iff.mp hh
  have hgram : Mᴴ * M = Nᴴ * N := by
    simp only [M, N, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    simp
  have hsv (i : Fin (Fintype.card (Fin 3))) :
      singularValuesSorted M i = singularValuesSorted N i :=
    le_antisymm (gram_singularValuesSorted_mono _ _ (by rw [hgram, sub_self]; exact PosSemidef.zero) i)
      (gram_singularValuesSorted_mono _ _ (by rw [hgram, sub_self]; exact PosSemidef.zero) i)
  have hs (i : Fin 3) :
      (Matrix.diagonal (fun j => -d j)).toEuclideanLin.singularValues i = d (e i) := by
    let j : Fin (Fintype.card (Fin 3)) := (finCongr (Fintype.card_fin 3)).symm i
    have hm : (Matrix.diagonal (fun j => -d j)).map Complex.ofReal = M := by
      ext u v
      by_cases h : u = v <;> simp [M, Matrix.diagonal_apply, h]
    calc
      _ = singularValuesSorted M j := by rw [← hm, sorted_singularValues_ofReal]; rfl
      _ = singularValuesSorted N j := hsv j
      _ = _ := by
        rw [show N = Matrix.diagonal (fun i => (d i : ℂ)) from rfl,
          singularValuesSorted_diagonal_of_antitone_perm d hd e he]
        rfl
  simp_rw [hs]
  exact Equiv.sum_comp e (fun i => Real.sqrt (d i))

private theorem encoding_dist (y : Fin 3 → ℝ) (D : ℝ) (hD : 0 ≤ D)
    (hpair : ∀ i j : Fin 3, i ≠ j → y i ^ 2 + y j ^ 2 ≤ D ^ 2) (s t : Fin 4) :
    ‖encoding y s - encoding y t‖ ≤ 2 * D := by
  have h01 := hpair 0 1 (by decide)
  have h02 := hpair 0 2 (by decide)
  have h12 := hpair 1 2 (by decide)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  fin_cases s <;> fin_cases t <;>
    norm_num [encoding, signs, Fin.sum_univ_three] <;>
    nlinarith only [h01, h02, h12, sq_nonneg D]

private theorem target_test (a y : Fin 3 → ℝ) (v D : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hy : ∀ i, 0 ≤ y i) (hv : 0 ≤ v) (hD : 0 ≤ D)
    (hpair : ∀ i j : Fin 3, i ≠ j → y i ^ 2 + y j ^ 2 ≤ D ^ 2)
    (hP : Realizable (target a v)) :
    Real.sqrt v * (∑ i, a i * y i) ≤ D := by
  have h := projective_covariance_bound (encoding y) (2*D) (by positivity)
    (encoding_dist y D hD hpair) _ hP
  rw [target_covariance, diagonal_root_sum _ (fun i => by positivity)] at h
  have hs (i : Fin 3) :
      Real.sqrt (v * (a i * y i)^2) = Real.sqrt v * (a i * y i) := by
    rw [Real.sqrt_mul hv, Real.sqrt_sq (mul_nonneg (ha i) (hy i))]
  simp_rw [hs, ← Finset.mul_sum] at h
  linarith

private theorem triangle_converse (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i) (v : ℝ)
    (hv : 0 ≤ v) (hP : Realizable (target a v)) : v ≤ triangleVisibility a := by
  let S := ∑ i, a i
  have hS : 0 < S := Finset.sum_pos (fun i _ => ha i) Finset.univ_nonempty
  have h := target_test a (fun _ => 1) v (Real.sqrt 2) (fun i => (ha i).le)
    (by intro; norm_num) hv (Real.sqrt_nonneg _)
    (by intros; norm_num [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]) hP
  simp only [mul_one] at h
  have hs := (sq_le_sq₀ (show 0 ≤ Real.sqrt v * S by positivity) (Real.sqrt_nonneg _)).mpr h
  rw [mul_pow, Real.sq_sqrt hv, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at hs
  exact (le_div_iff₀ (sq_pos_of_pos hS)).mpr hs

private theorem dominant_converse (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i) (v : ℝ)
    (hv : 0 ≤ v) (k : Fin 3) (hk : ∑ i, a i ≤ 2 * a k)
    (hP : Realizable (target a v)) : v ≤ dominantVisibility a k := by
  let S := ∑ i, a i
  let b := S - a k
  let L := Real.sqrt (a k ^ 2 + b ^ 2)
  let y (i : Fin 3) := if i = k then a k else b
  have hb : 0 < b := by
    fin_cases k <;> simp [b, S, Fin.sum_univ_three] <;> linarith [ha 0, ha 1, ha 2]
  have ha' : b ≤ a k := by dsimp [b, S]; linarith
  have hL : 0 < L := Real.sqrt_pos.2 (by positivity)
  have hLsq : L ^ 2 = a k ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hpair (i j : Fin 3) (hij : i ≠ j) : y i ^ 2 + y j ^ 2 ≤ L ^ 2 := by
    rw [hLsq]
    by_cases hi : i = k <;> by_cases hj : j = k
    · exact (hij (hi.trans hj.symm)).elim
    · simp [y, hi, hj]
    · simp [y, hi, hj, add_comm]
    · have := (sq_le_sq₀ hb.le (ha k).le).mpr ha'
      simp only [y, if_neg hi, if_neg hj]
      linarith
  have hsum : ∑ i, a i * y i = L ^ 2 := by
    rw [hLsq]
    fin_cases k <;> simp [y, b, S, Fin.sum_univ_three] <;> ring
  have h := target_test a y v L (fun i => (ha i).le)
    (fun i => by dsimp [y]; split <;> first | exact (ha k).le | exact hb.le)
    hv hL.le hpair hP
  rw [hsum, pow_two, ← mul_assoc] at h
  have h' : Real.sqrt v * L ≤ 1 := by
    apply (le_div_iff₀ hL).2 at h
    simpa [hL.ne'] using h
  have hs := (sq_le_sq₀ (show 0 ≤ Real.sqrt v * L by positivity) zero_le_one).mpr h'
  rw [mul_pow, Real.sq_sqrt hv, one_pow, hLsq] at hs
  exact (le_div_iff₀ (by positivity : 0 < a k ^ 2 + b ^ 2)).mpr hs

private theorem realize_below (a : Fin 3 → ℝ) (t v : ℝ) (hv : 0 ≤ v)
    (ht : 0 < t ^ 2) (hvt : v ≤ t ^ 2) (h : Simulable (effects a t)) :
    Realizable (target a v) := by
  have hnonneg := div_nonneg hv ht.le
  have hle := (div_le_one ht).mpr hvt
  have hPVM := (simulable_iff_general _).mp h
  refine ⟨noisySinglet (v/t^2) hnonneg hle, _, _, hPVM, hPVM, fun s u => ?_⟩
  rw [born_eq_target]
  congr 1
  have ht' : t ≠ 0 := by rintro rfl; norm_num at ht
  field_simp [ht']

/-- Exact visibility thresholds in the triangle and dominant regimes, including saturation. -/
theorem exact_threshold (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    (v : ℝ) (hv : 0 ≤ v) :
    ((∀ j, 2 * a j ≤ ∑ i, a i) →
      (Realizable (target a v) ↔ v ≤ triangleVisibility a)) ∧
    (∀ k, (∑ i, a i ≤ 2 * a k) →
      (Realizable (target a v) ↔ v ≤ dominantVisibility a k)) := by
  constructor
  · intro ht
    refine ⟨triangle_converse a ha v hv, fun h => ?_⟩
    have hS : 0 < ∑ i, a i := Finset.sum_pos (fun i _ => ha i) Finset.univ_nonempty
    have he : (Real.sqrt 2 / ∑ i, a i) ^ 2 = triangleVisibility a := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      rfl
    apply realize_below a _ v hv _ _ (triangle_simulation a ha ht)
    · rw [he]
      unfold triangleVisibility
      positivity
    · rwa [he]
  · intro k hk
    refine ⟨dominant_converse a ha v hv k hk, fun h => ?_⟩
    have he : (Real.sqrt (a k ^ 2 + (∑ i, a i - a k) ^ 2))⁻¹ ^ 2 =
        dominantVisibility a k := by
      rw [inv_pow, Real.sq_sqrt (by positivity)]
      exact (one_div _).symm
    apply realize_below a _ v hv _ _ (dominant_simulation a ha k)
    · rw [he]
      unfold dominantVisibility
      have := ha k
      positivity
    · rwa [he]

/-- Zero visibility is realizable and unit visibility is excluded for positive normalized lengths. -/
theorem visibility_endpoints (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    (hnorm : ∑ i, a i ^ 2 = 1) :
    Realizable (target a 0) ∧ ¬ Realizable (target a 1) := by
  have he := exact_threshold a ha
  by_cases h : ∀ j, 2 * a j ≤ ∑ i, a i
  · have hS : 0 < ∑ i, a i := Finset.sum_pos (fun i _ => ha i) Finset.univ_nonempty
    have hk : ∃ k, 2 * a k < ∑ i, a i := by
      by_contra! hh
      have heq (i : Fin 3) : 2 * a i = ∑ j, a j := le_antisymm (h i) (hh i)
      simp only [Fin.sum_univ_three] at hS
      have e0 := heq 0
      have e1 := heq 1
      have e2 := heq 2
      simp only [Fin.sum_univ_three] at e0 e1 e2
      linarith
    obtain ⟨k, hk⟩ := hk
    have hgap : 0 < ∑ i, a i * ((∑ j, a j) - 2 * a i) :=
      Finset.sum_pos' (fun i _ => mul_nonneg (ha i).le (sub_nonneg.mpr (h i)))
        ⟨k, Finset.mem_univ _, mul_pos (ha k) (sub_pos.mpr hk)⟩
    have hsq : (2 : ℝ) < (∑ i, a i) ^ 2 := by
      have heq : (∑ i, a i * ((∑ j, a j) - 2 * a i)) = (∑ i, a i) ^ 2 - 2 := by
        simp_rw [mul_sub, show ∀ x : ℝ, x * (2*x) = 2 * x^2 by intro x; ring]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hnorm]
        ring
      rw [heq] at hgap
      linarith
    refine ⟨((he 0 le_rfl).1 h).2 (by unfold triangleVisibility; positivity), fun hp => ?_⟩
    have hh := ((he 1 zero_le_one).1 h).1 hp
    unfold triangleVisibility at hh
    exact (not_le_of_gt hsq) (by simpa using (le_div_iff₀ (sq_pos_of_pos hS)).1 hh)
  · push_neg at h
    obtain ⟨k,hk⟩ := h
    have hg : 1 < a k ^ 2 + (∑ i, a i - a k) ^ 2 := by
      fin_cases k <;> norm_num [Fin.sum_univ_three] at hnorm ⊢
      · nlinarith only [hnorm, mul_pos (ha 1) (ha 2)]
      · nlinarith only [hnorm, mul_pos (ha 0) (ha 2)]
      · nlinarith only [hnorm, mul_pos (ha 0) (ha 1)]
    refine ⟨((he 0 le_rfl).2 k hk.le).2 (by unfold dominantVisibility; positivity), fun hp => ?_⟩
    have hh := ((he 1 zero_le_one).2 k hk.le).1 hp
    unfold dominantVisibility at hh
    exact (not_le_of_gt hg) (by simpa using (le_div_iff₀ (by linarith : 0 < a k^2 + (∑ i, a i - a k)^2)).1 hh)

end D5.S3.Quantum.Measurement.ProjectiveSimulation.EvenSign
