/- GID: D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/RebitOutputDisk
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/RebitOutputDisk
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The attainable single-rebit output readings of a normalized-square beat form a sharp closed disk. -/

import D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.TwoLevelNormalizedSquareControl
import D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitProductStatistics
import Mathlib.Analysis.Real.Sqrt

set_option autoImplicit false

open Matrix
open scoped BigOperators Kronecker

namespace D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitOutputDisk

open D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitProductStatistics
open D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.Invariant (retainMatrix retainMatrix_apply nextMatrix)

open TwoLevelNormalizedSquareControl (sector zReadout next_z_bounded_by_sector_purity)

abbrev Frame (ι : Type*) := Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ

noncomputable def radius (m c : ℝ) : ℝ := c ^ 2 * (m - 2) / (4 + c ^ 2 * (m - 2))

private theorem purity_radius (m a c : ℝ) (hm : 0 < m) (ha : 0 < a) :
    c^2 * ((m*a)^2/2-m*a^2) / (2*(m*a^2)+c^2*((m*a)^2/2-m*a^2)) = radius m c := by
  let scale := m*a^2/2
  have hscale : 0 < scale := by dsimp [scale]; positivity
  have he : (m*a)^2/2-m*a^2 = scale * (m-2) := by dsimp [scale]; ring
  have hd : 2*(m*a^2) = scale * 4 := by dsimp [scale]; ring
  rw [he, hd, show c^2 * (scale * (m-2)) = scale * (c^2 * (m-2)) by ring, ← mul_add]
  exact mul_div_mul_left _ _ hscale.ne'

private theorem abs_zReadout_le {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    (c : ℝ) {A : Frame (Fin 2 × n)} (hA : A.PosSemidef)
    {a : ℝ} (ha : 0 < a) (hdiag : ∀ i, A i i = a)
    (hpair : ∀ (b : Fin 2) (j : n), A (b, (0, j)) (b, (1, j)) = 0) :
    |zReadout (nextMatrix c A)| ≤ radius (Fintype.card (Fin 2 × n) : ℝ) c := by
  let m : ℝ := Fintype.card (Fin 2 × n)
  have hm : 0 < m := by dsimp [m]; positivity
  have hu (b : Fin 2) : (sector A b * sector A b).trace ≤ (m*a)^2/2 := by
    have hB : (sector A b).PosSemidef := hA.submatrix _
    have htrace : (sector A b).trace = m*a := by
      simp [sector, Matrix.trace, Matrix.diag_apply, hdiag, m, nsmul_eq_mul]
    have hb := trace_mul_self_le_half_trace_sq (sector A b) hB
      (fun y => (hdiag (b, (0, y))).trans (hdiag (b, (1, y))).symm) (hpair b)
    rwa [htrace] at hb
  have h := (next_z_bounded_by_sector_purity c hA ha hdiag hu).1
  rw [purity_radius m a c hm ha] at h
  exact h

private theorem abs_zReadout_le_of_flat {n : ℕ} [DecidableEq (Word n)]
    {A : Matrix (Word (n + 2)) (Word (n + 2)) ℝ}
    (hA : Flat (n + 2) A) (hPSD : A.PosSemidef) (c : ℝ) :
    |zReadout (nextMatrix c A)| ≤ radius ((2 : ℝ) ^ (n + 1)) c := by
  let _ := word_nonempty n
  have hpair (b : Fin 2) (w : Word n) : A (b, (0, w)) (b, (1, w)) = 0 := by
    have hsum := hA.paired_sum_zero b w
    have hsym : A (b, (1, w)) (b, (0, w)) = A (b, (0, w)) (b, (1, w)) := by
      simpa using hPSD.isHermitian.apply (b, (0, w)) (b, (1, w))
    linarith
  have h := abs_zReadout_le (n := Word n) c hPSD
    (a := ((2 : ℝ) ^ (n + 2))⁻¹) (by positivity) hA.diag hpair
  have hcard : (Fintype.card (Fin 2 × Word n) : ℝ) = (2 : ℝ) ^ (n + 1) := by
    exact_mod_cast card_word (n + 1)
  rwa [hcard] at h

/-- The reduced matrix of the first rebit, obtained by tracing out the remaining sites. -/
noncomputable def contract (n : ℕ) (A : Frame (Word n)) : Matrix (Fin 2) (Fin 2) ℝ :=
  TwoLevelNormalizedSquareControl.contract A

private theorem localLift_shared (n : ℕ) [DecidableEq (Word n)] (O : Matrix (Fin 2) (Fin 2) ℝ) :
    localLift n O = TwoLevelNormalizedSquareControl.localLift (ι := Word n) O := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [localLift, TwoLevelNormalizedSquareControl.localLift, Matrix.kronecker_apply,
    Matrix.one_apply]
  by_cases h : k = l <;> simp [h]

private theorem contract_nextFrame_local_conj {n : ℕ} [DecidableEq (Word n)]
    (c : ℝ) {A : Frame (Word n)} (hA : Flat (n + 1) A)
    (O : Matrix (Fin 2) (Fin 2) ℝ) (hO : O * Oᵀ = 1) :
    contract n (nextMatrix c (localLift n O * A * (localLift n O)ᵀ)) =
      O * contract n (nextMatrix c A) * Oᵀ := by
  have hrot := hA.local_conj O hO
  rw [localLift_shared n O] at hrot ⊢
  exact TwoLevelNormalizedSquareControl.contract_nextFrame_local_conj c O hO hA.diag hrot.diag

noncomputable section
/-- The two blocks are a Wootters rank-two state and the uniform state. -/
private def endpoint (n : ℕ) : Frame (Word n) :=
  fun i j => if i.1 = j.1 then
    if i.1 = 0 then (1/2 : ℝ) * phaseDensity n i.2 j.2
    else ((2 : ℝ) ^ (n+1))⁻¹ * (1 : Matrix (Word n) (Word n) ℝ) i.2 j.2
  else 0

private theorem endpoint_diag (n : ℕ) (i : Fin 2 × Word n) :
    endpoint n i i = ((2 : ℝ) ^ (n+1))⁻¹ := by
  simp only [endpoint, phase_density_diag, Matrix.one_apply,
    ite_true, mul_one]
  split
  · rw [pow_succ]
    field_simp
  · rfl

private theorem endpoint_symm (n : ℕ) (i j : Fin 2 × Word n) :
    endpoint n j i = endpoint n i j := by
  have h (l r : Word n) : phaseDensity n r l = phaseDensity n l r := by
    simpa using (phase_density_posSemidef n).isHermitian.apply l r
  by_cases hij : i.1 = j.1
  · rw [endpoint, endpoint, ite_eq_left hij.symm, ite_eq_left hij, ← hij]
    split
    · exact congrArg ((1 / 2 : ℝ) * ·) (h i.2 j.2)
    · simp [Matrix.one_apply, eq_comm]
  · simp [endpoint, hij, Ne.symm hij]

private theorem endpoint_form (n : ℕ) (v : Fin 2 × Word n → ℝ) :
    v ⬝ᵥ (endpoint n *ᵥ v) =
      (1 / 2 : ℝ) * ((fun w => v (0,w)) ⬝ᵥ
        (phaseDensity n *ᵥ fun w => v (0,w))) +
      ((2 : ℝ) ^ (n+1))⁻¹ * ∑ w, v (1,w)^2 := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, endpoint]
  simp only [Fin.reduceEq, ite_true, ite_false, zero_mul,
    Finset.sum_const_zero, add_zero, zero_add]
  simp only [Matrix.one_apply, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_eq_single w]
    · simp
      ring
    · intro j _ h
      simp [Ne.symm h]
    · simp

private theorem endpoint_posSemidef (n : ℕ) : (endpoint n).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.IsHermitian.ext fun i j => ?_, fun v => ?_⟩
  · simpa [star_trivial] using endpoint_symm n i j
  · rw [star_trivial, endpoint_form]
    have hp := (phase_density_posSemidef n).dotProduct_mulVec_nonneg (fun w => v (0,w))
    rw [star_trivial] at hp
    positivity

private theorem product_vector_norm (n : ℕ) (u : Fin n → Fin 2 → ℝ) :
    (∑ w, productVector n u w ^ 2) = ∏ j, (u j 0 ^ 2 + u j 1 ^ 2) := by
  induction n with
  | zero => simp [productVector]
  | succ n ih =>
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.prod_univ_succ]
    simp only [productVector, mul_pow, ← Finset.mul_sum]
    rw [ih]
    ring

private theorem endpoint_flat (n : ℕ) : Flat (n+1) (endpoint n) := by
  intro u
  rw [endpoint_form]
  let v := fun j : Fin n => u j.succ
  have hv (b : Fin 2) :
      (fun w : Word n => productVector (n+1) u (b,w)) =
        u 0 b • productVector n v := rfl
  rw [hv 0, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul]
  have h1 (w : Word n) : productVector (n+1) u (1,w) =
        u 0 1 * productVector n v w := rfl
  simp_rw [h1]
  rw [phase_density_product, Fin.prod_univ_succ, pow_succ]
  simp only [smul_eq_mul, mul_pow, ← Finset.mul_sum, product_vector_norm]
  change 1/2 * (u 0 0 * (u 0 0 * (((2 : ℝ)^n)⁻¹ * _))) + _ = _
  rw [mul_inv]
  ring

private theorem endpoint_readout (n : ℕ) (c : ℝ) :
    zReadout (nextMatrix c (endpoint (n+1))) =
      radius ((2 : ℝ) ^ (n+1)) c := by
  let m : ℝ := (2 : ℝ) ^ (n+1)
  let a : ℝ := ((2 : ℝ) ^ ((n+1)+1))⁻¹
  let _ := word_nonempty (n+1)
  have hm : 0 < m := by dsimp [m]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hsize : (Fintype.card (Word (n+1)) : ℝ) = m := by
    dsimp only [m]
    exact_mod_cast card_word (n+1)
  have hab : a = (m*2)⁻¹ := by simp only [a, m, pow_succ (2 : ℝ) (n+1)]
  have hmass : m*a = 1/2 := by rw [hab, mul_inv]; field_simp
  have hfloor : 2 ≤ m := by
    dsimp only [m]
    rw [pow_succ']
    have : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    linarith
  have hb0 : sector (endpoint (n+1)) 0 = (1/2 : ℝ) • phaseDensity (n+1) := by
    ext i j
    simp [sector, endpoint, smul_eq_mul]
  have hb1 : sector (endpoint (n+1)) 1 = a • (1 : Matrix (Word (n+1)) (Word (n+1)) ℝ) := by
    ext i j
    simp [sector, endpoint, a, smul_eq_mul]
  have htrace0 : (sector (endpoint (n+1)) 0 * sector (endpoint (n+1)) 0).trace =
      (m*a)^2/2 := by
    rw [hb0, Matrix.smul_mul, Matrix.mul_smul, smul_smul, phase_density_sq,
      smul_smul, Matrix.trace_smul, phase_density_trace, hmass]
    norm_num
  have htrace1 : (sector (endpoint (n+1)) 1 * sector (endpoint (n+1)) 1).trace ≤
      (m*a)^2/2 := by
    rw [hb1, Matrix.smul_mul, Matrix.mul_smul, mul_one, smul_smul, Matrix.trace_smul,
      Matrix.trace_one, hsize, smul_eq_mul]
    nlinarith [mul_nonneg (sub_nonneg.mpr hfloor) (sq_nonneg a)]
  have hcap (b : Fin 2) : (sector (endpoint (n+1)) b * sector (endpoint (n+1)) b).trace ≤
      (m*a)^2/2 := by
    fin_cases b
    · exact htrace0.le
    · exact htrace1
  have hc (i j : Word (n+1)) : endpoint (n+1) (0,i) (1,j) = 0 := by simp [endpoint]
  have h := (next_z_bounded_by_sector_purity c (endpoint_posSemidef (n+1)) ha
    (endpoint_diag (n+1)) hcap).2 htrace0 hb1 hc
  rw [hsize, purity_radius m a c hm ha] at h
  exact h

private noncomputable def interpolatedEndpoint (n : ℕ) (t : ℝ) : Frame (Word n) :=
  TwoLevelNormalizedSquareControl.mix t (((2 : ℝ)^(n+1))⁻¹) (endpoint n)

private theorem interpolatedEndpoint_flat (n : ℕ) (t : ℝ) :
    Flat (n+1) (interpolatedEndpoint n t) := by
  intro u
  have he := endpoint_flat n u
  let v := productVector (n+1) u
  change v ⬝ᵥ (interpolatedEndpoint n t *ᵥ v) = _
  have hnorm : v ⬝ᵥ v = ∏ j, (u j 0 ^ 2 + u j 1 ^ 2) := by
    simpa only [v, dotProduct, ← pow_two] using product_vector_norm (n+1) u
  simp only [interpolatedEndpoint, TwoLevelNormalizedSquareControl.mix, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, Matrix.one_mulVec, smul_eq_mul, hnorm]
  change v ⬝ᵥ (endpoint n *ᵥ v) = _ at he
  rw [he]
  ring

private theorem interpolatedEndpoint_posSemidef (n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (interpolatedEndpoint n t).PosSemidef := by
  unfold interpolatedEndpoint TwoLevelNormalizedSquareControl.mix
  apply ((endpoint_posSemidef n).smul ht.1).add
  exact (Matrix.PosSemidef.one.smul (by positivity : 0 ≤ ((2 : ℝ)^(n+1))⁻¹)).smul
    (sub_nonneg.mpr ht.2)

private theorem interpolatedEndpoint_readout (n : ℕ) (c t : ℝ) :
    zReadout (nextMatrix c (interpolatedEndpoint (n+1) t)) =
      radius ((2 : ℝ) ^ (n+1)) (c*t) := by
  rw [interpolatedEndpoint, TwoLevelNormalizedSquareControl.next_mix c t _ (endpoint_diag (n+1)), endpoint_readout]

end

noncomputable section

def xComponent (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  TwoLevelNormalizedSquareControl.xComponent M

def zComponent (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  TwoLevelNormalizedSquareControl.zComponent M

private theorem endpoint_x_zero (n : ℕ) (c t : ℝ) :
    xComponent (contract n (nextMatrix c (interpolatedEndpoint n t))) = 0 := by
  rw [interpolatedEndpoint, TwoLevelNormalizedSquareControl.next_mix c t _ (endpoint_diag n)]
  apply TwoLevelNormalizedSquareControl.next_x_eq_zero
  intro i j hij
  simp [endpoint, hij]

private theorem radius_nonneg (m c : ℝ) (hm : 2 ≤ m) : 0 ≤ radius m c := by
  have hm' : 0 ≤ m-2 := sub_nonneg.mpr hm
  unfold radius
  positivity

private theorem two_le_word_size (n : ℕ) : 2 ≤ (2 : ℝ) ^ (n+1) := by
  rw [pow_succ']
  have : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  linarith

/-- The reachable one-rebit output readings on the uniform product fiber form a closed disk. -/
theorem reaches_iff_disk (n : ℕ) (c x z : ℝ) :
    let readout := fun A : Frame (Word (n+1)) =>
      let reduced := contract (n+1) (nextMatrix c A)
      (xComponent reduced, zComponent reduced)
    (∃ A : Frame (Word (n+1)), Flat (n+2) A ∧ A.PosSemidef ∧
      (readout A).1 = x ∧ (readout A).2 = z) ↔
    x^2+z^2 ≤ radius ((2 : ℝ)^(n+1)) c ^ 2 := by
  let domain : Set (Frame (Word (n+1))) := {A | Flat (n+2) A ∧ A.PosSemidef}
  let readX (A : Frame (Word (n+1))) := xComponent (contract (n+1) (nextMatrix c A))
  let readZ (A : Frame (Word (n+1))) := zComponent (contract (n+1) (nextMatrix c A))
  let turn (s t : ℝ) (A : Frame (Word (n+1))) :=
    let O := TwoLevelNormalizedSquareControl.rotation s t
    localLift (n+1) O * A * (localLift (n+1) O)ᵀ
  have hsize := two_le_word_size n
  have hr := radius_nonneg _ c hsize
  suffices (∃ A ∈ domain, readX A = x ∧ readZ A = z) ↔
      x^2+z^2 ≤ radius ((2 : ℝ)^(n+1)) c ^ 2 by
    simpa only [domain, readX, readZ, Set.mem_ofPred_eq, and_assoc] using this
  refine TwoLevelNormalizedSquareControl.reaches_iff_disk domain readX readZ turn hr ?_ ?_ ?_ x z
  · intro s t A hst hA
    let O := TwoLevelNormalizedSquareControl.rotation s t
    have hO := TwoLevelNormalizedSquareControl.rotation_orthogonal s t hst
    have hB := hA.1.local_conj_posSemidef hA.2 O hO
    refine ⟨hB, ?_, ?_⟩
    · dsimp only [readX, readZ, turn]
      rw [contract_nextFrame_local_conj c hA.1 _ hO]
      exact TwoLevelNormalizedSquareControl.rotate_x _ s t
    · dsimp only [readX, readZ, turn]
      rw [contract_nextFrame_local_conj c hA.1 _ hO]
      exact TwoLevelNormalizedSquareControl.rotate_z _ s t
  · intro A hA
    exact abs_zReadout_le_of_flat hA.1 hA.2 c
  · intro r hr'
    obtain ⟨t, ht, hval⟩ := TwoLevelNormalizedSquareControl.interpolated_ratio c 4
      ((2 : ℝ)^(n+1)-2) (by norm_num) (sub_nonneg.mpr hsize) r hr'
    exact ⟨interpolatedEndpoint (n+1) t,
      ⟨interpolatedEndpoint_flat _ t, interpolatedEndpoint_posSemidef _ ht⟩,
      endpoint_x_zero _ c t, (interpolatedEndpoint_readout n c t).trans hval⟩

end

end D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitOutputDisk
