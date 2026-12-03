/- GID: D5/S3/Quantum/SpinChains/FerydouniNachtergaele/OpenHamiltonian
   generality: I
   mirror-B: D5/B/S3/Quantum/SpinChains/FerydouniNachtergaele/OpenHamiltonian
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Local spin projectors and the increasing spectrum of the open chain. -/

import D5.S3.Quantum.SpinChains.FerydouniNachtergaele.InsertionEstimate
import Mathlib.Analysis.Asymptotics.Lemmas

section

open scoped BigOperators InnerProductSpace

namespace FN27269
noncomputable section

/-- The contraction, viewed as a linear operator between the Euclidean chain spaces. -/
def capLinear (i : Fin (n+1)) : Hilbert (n+2) →ₗ[ℂ] Hilbert n where
  toFun x := WithLp.toLp 2 (cap i (WithLp.ofLp x))
  map_add' x y := by
    apply ext_inner_left ℂ
    intro w
    change ⟪w, WithLp.toLp 2 (cap i (WithLp.ofLp x + WithLp.ofLp y))⟫_ℂ =
      ⟪w, WithLp.toLp 2 (cap i (WithLp.ofLp x)) +
          WithLp.toLp 2 (cap i (WithLp.ofLp y))⟫_ℂ
    rw [inner_add_right]
    obtain ⟨w, rfl⟩ := (WithLp.equiv 2 _).symm.surjective w
    simp only [WithLp.equiv_symm_apply, ← pairing_inner, ← pairing_insert, pair_add]
  map_smul' a x := by
    apply ext_inner_left ℂ
    intro w
    change ⟪w, WithLp.toLp 2 (cap i (a • WithLp.ofLp x))⟫_ℂ =
      ⟪w, a • WithLp.toLp 2 (cap i (WithLp.ofLp x))⟫_ℂ
    rw [inner_smul_right]
    obtain ⟨w, rfl⟩ := (WithLp.equiv 2 _).symm.surjective w
    simp only [WithLp.equiv_symm_apply, ← pairing_inner, ← pairing_insert, pair_scale]

def groundSpace : (n : ℕ) → Submodule ℂ (Hilbert n)
  | 0 => ⊤
  | 1 => ⊤
  | _n+2 => ⨅ i, (capLinear i).ker

theorem mem_groundSpace_iff (x : Hilbert n) :
    x ∈ groundSpace n ↔ Ground n (WithLp.ofLp x) := by
  cases n with
  | zero => simp [groundSpace, Ground]
  | succ n =>
    cases n with
    | zero => simp [groundSpace, Ground]
    | succ n =>
      simp only [groundSpace, Ground, Submodule.mem_iInf, LinearMap.mem_ker]
      apply forall_congr'
      intro i
      change WithLp.toLp 2 (cap i (WithLp.ofLp x)) = 0 ↔ _
      constructor
      · intro h
        exact congrArg WithLp.ofLp h
      · intro h
        rw [h]
        rfl

def tripletMap (n : ℕ) : Hilbert n →L[ℂ] Hilbert n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 (tripletSum n (WithLp.ofLp x))
      map_add' := fun x y => by
        change WithLp.toLp 2 (tripletSum n (WithLp.ofLp x+WithLp.ofLp y)) = _
        simp only [tripletSum_add, WithLp.toLp_add]
      map_smul' := fun a x => by
        change WithLp.toLp 2 (tripletSum n (a • WithLp.ofLp x)) = _
        simp only [tripletSum_scale, WithLp.toLp_smul, RingHom.id_apply] }

def groundTriplet (n : ℕ) : groundSpace n →L[ℂ] groundSpace n :=
  (groundSpace n).orthogonalProjectionOnto ∘L (tripletMap n ∘L (groundSpace n).subtypeL)

end
end FN27269

end

section

open scoped BigOperators InnerProductSpace
open Filter Topology

namespace FN27269
noncomputable section

private theorem hamiltonian_scale (c : ℂ) (v : State (n+2)) :
    hamiltonian (c • v) = c • hamiltonian v := by
  have hc (i : Fin (n+1)) : cap i (c • v) = c • cap i v := by
    exact congrArg (fun x : Hilbert n => WithLp.ofLp x)
      ((capLinear i).map_smul c (WithLp.toLp 2 v))
  simp only [hamiltonian, singlet, hc, insert_scale, Finset.smul_sum, smul_comm c]

theorem normalized_insertion_eigen (v : State n) (hv : Ground n v) :
    hamiltonian (normalizedInsertion n v) = (gap (n+2) : ℂ) • normalizedInsertion n v := by
  unfold normalizedInsertion wave
  rw [hamiltonian_scale, hamiltonian_insertion_eigen _ _ sineWeights_path_eigen v hv, smul_comm]

/-- Taking the real part supplies the lower Rayleigh comparison in the sine eigenspace. -/
theorem triplet_rayleigh_transfer (v : State n) (hv : Ground n v) :
    (pairing v (tripletSum n v)).re - 36 * l2 v ^ 2 ≤
      (pairing (normalizedInsertion n v) (tripletSum (n+2) (normalizedInsertion n v))).re := by
  have h := normalized_triplet_defect_le v v hv hv
  have hr := (Complex.abs_re_le_norm _).trans h
  rw [Complex.sub_re] at hr
  nlinarith only [(abs_le.mp hr).1]

/-- Any upper bound on the unit Rayleigh quotients in the sine eigenspace also
bounds the ground quotients of the shortened chain, up to an additive 36. -/
theorem triplet_rayleigh_upper_transport (v : State n) (hv : Ground n v) (hn : l2 v = 1)
    (c : ℝ) (hc : ∀ w : State (n+2), l2 w = 1 →
      hamiltonian w = (gap (n+2) : ℂ) • w → (pairing w (tripletSum (n+2) w)).re ≤ c) :
    (pairing v (tripletSum n v)).re ≤ c + 36 := by
  have hw : l2 (normalizedInsertion n v) = 1 := by
    have hs : l2 (normalizedInsertion n v)^2 = 1 := by
      rw [l2_sq, normalized_insertion_isometry v v hv, ← l2_sq, hn, one_pow]
    have hnonneg : 0 ≤ l2 (normalizedInsertion n v) := norm_nonneg _
    nlinarith only [hs, hnonneg]
  have h := triplet_rayleigh_transfer v hv
  rw [hn] at h
  linarith [hc _ hw (normalized_insertion_eigen v hv)]

/-- Once the ordered derivative identities are established, the compression densities
and the bounded excited minimum give the signs and the common limiting coefficient. -/
theorem signed_limit_of_ordered_slopes
    (a : ℝ) (groundMax excitedMin excitedMax muPlus muMinus : ℕ → ℝ)
    (hg : Tendsto (fun L => groundMax L / L) atTop (𝓝 a))
    (hc : Tendsto (fun L => excitedMax L / L) atTop (𝓝 a))
    (hb : ∀ᶠ L in atTop, 0 ≤ excitedMin L ∧ excitedMin L ≤ 4)
    (hp : ∀ᶠ L in atTop, muPlus L = -excitedMax L)
    (hm : ∀ᶠ L in atTop, muMinus L = groundMax L - excitedMin L) :
    Tendsto (fun L => muPlus L / L) atTop (𝓝 (-a)) ∧
      Tendsto (fun L => muMinus L / L) atTop (𝓝 a) := by
  have h₄ : Tendsto (fun L : ℕ => 4 / (L : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hb' : Tendsto (fun L => excitedMin L / L) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₄
    · filter_upwards [hb] with L hL
      exact div_nonneg hL.1 (Nat.cast_nonneg _)
    · filter_upwards [hb] with L hL
      exact div_le_div_of_nonneg_right hL.2 (Nat.cast_nonneg _)
  constructor
  · refine hc.neg.congr' ?_
    filter_upwards [hp] with L hL
    simp [hL, neg_div]
  · have h := hg.sub hb'
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [hm] with L hL
    simp [hL, sub_div]


end
end FN27269

end

section

open Filter Set Topology Asymptotics

namespace FN27269
noncomputable section

/-- Difference quotient of the tracked gap between its two ordered endpoints. -/
def gapSlopeQuotient (upper lower : ℝ → ℝ) (t : ℝ) : ℝ :=
  ((upper t - lower t) - (upper 0 - lower 0)) / t

private theorem quotient_of_affine_endpoints (upper lower : ℝ → ℝ) (p q : ℝ)
    (F : Filter ℝ) (hne : ∀ᶠ t in F, t ≠ 0)
    (hu : (fun t => upper t - upper 0 - p * t) =o[F] fun t => t)
    (hl : (fun t => lower t - lower 0 - q * t) =o[F] fun t => t) :
    Tendsto (gapSlopeQuotient upper lower) F (𝓝 (p - q)) := by
  have he := (hu.sub hl).tendsto_div_nhds_zero
  have ht := (tendsto_const_nhds (x := p - q)).add he
  rw [add_zero] at ht
  apply ht.congr'
  filter_upwards [hne] with t ht
  unfold gapSlopeQuotient
  field_simp
  ring

/-- Signed derivatives for the source's quotient, given first-order estimates
for the bottom excited and top ground ordered eigenvalues on both sides.
The four endpoint estimates are explicit premises. -/
theorem ordered_gap_slopes_of_endpoint_estimates (upper lower : ℝ → ℝ)
    (a b c : ℝ)
    (hupperPos : (fun t => upper t - upper 0 + c*t) =o[𝓝[>] (0:ℝ)] fun t => t)
    (hlowerPos : (fun t => lower t - lower 0) =o[𝓝[>] (0:ℝ)] fun t => t)
    (hupperNeg : (fun t => upper t - upper 0 + b*t) =o[𝓝[<] (0:ℝ)] fun t => t)
    (hlowerNeg : (fun t => lower t - lower 0 + a*t) =o[𝓝[<] (0:ℝ)] fun t => t) :
    Tendsto (gapSlopeQuotient upper lower) (𝓝[>] (0:ℝ)) (𝓝 (-c)) ∧
    Tendsto (gapSlopeQuotient upper lower) (𝓝[<] (0:ℝ)) (𝓝 (a-b)) := by
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, t ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with t ht
    exact (mem_Ioi.mp ht).ne'
  have hn : ∀ᶠ t : ℝ in 𝓝[<] 0, t ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Iio 0)] with t ht
    exact (mem_Iio.mp ht).ne
  constructor
  · simpa using quotient_of_affine_endpoints upper lower (-c) 0 _ hp
      (by simpa only [neg_mul, sub_neg_eq_add] using hupperPos)
      (by simpa only [zero_mul, sub_zero] using hlowerPos)
  · have h := quotient_of_affine_endpoints upper lower (-b) (-a) _ hn
      (by simpa only [neg_mul, sub_neg_eq_add] using hupperNeg)
      (by simpa only [neg_mul, sub_neg_eq_add] using hlowerNeg)
    convert h using 1 <;> ring


end
end FN27269

end

section

open scoped BigOperators

namespace FN27269
noncomputable section

abbrev PairSpin := Spin × Spin

/-- The magnetic weight of a basis vector, in the ordering used by the cup. -/
def magneticWeight (i : Spin) : ℂ := (i.val : ℂ) - 1

/-- On each site the raising and lowering matrices are √2 times a unit-step matrix.
Thus the cross terms of the total Casimir carry a factor of two. Each on-site
Casimir contributes 2I. -/
def pairCasimir : Matrix PairSpin PairSpin ℂ := fun a b =>
  (if a = b then 4 + 2 * magneticWeight a.1 * magneticWeight a.2 else 0) +
  (if a.1.val = b.1.val + 1 ∧ a.2.val + 1 = b.2.val then 2 else 0) +
  (if a.1.val + 1 = b.1.val ∧ a.2.val = b.2.val + 1 then 2 else 0)

def singletMatrix : Matrix PairSpin PairSpin ℂ := fun a b => cup a.1 a.2 * cup b.1 b.2 / 3

def tripletMatrix : Matrix PairSpin PairSpin ℂ := fun a b =>
  ((if a = b then 1 else 0) - (if a = b.swap then 1 else 0)) / 2

/-- Spectral decomposition of the local Casimir in the magnetic basis. Its
eigenvalues are 0, 2 and 6, with the eigenvalue 2 assigned to the swap-odd space. -/
theorem pairCasimir_entry (a b : PairSpin) :
    pairCasimir a b = (if a = b then 6 else 0) - 4 * tripletMatrix a b - 6 * singletMatrix a b := by
  obtain ⟨i, j⟩ := a
  obtain ⟨k, l⟩ := b
  have hi := i.isLt
  have hj := j.isLt
  have hk := k.isLt
  have hl := l.isLt
  -- A ladder cross term transfers one unit of magnetic weight between the sites.
  let step := i.val = k.val + 1 ∧ j.val + 1 = l.val ∨
    i.val + 1 = k.val ∧ j.val = l.val + 1
  have ladder :
      (if i.val = k.val + 1 ∧ j.val + 1 = l.val then (2 : ℂ) else 0) +
      (if i.val + 1 = k.val ∧ j.val = l.val + 1 then 2 else 0) =
        if step then 2 else 0 := by
    unfold step
    split <;> split <;> split <;> first | omega | simp_all
  simp only [pairCasimir, tripletMatrix, singletMatrix, Prod.mk.injEq, Prod.swap_prod_mk,
    Fin.ext_iff, add_assoc, ladder]
  by_cases hdiag : i.val = k.val ∧ j.val = l.val
  · -- A diagonal coefficient has no weight transfer.
    have hstep : ¬ step := by dsimp [step]; omega
    have hswap : (i.val = l.val ∧ j.val = k.val) ↔ i.val = j.val := by omega
    simp only [ite_eq_left hdiag, ite_eq_right hstep, add_zero]
    simp only [hswap]
    by_cases hzero : i.val + j.val = 2
    · have hzero' : k.val + l.val = 2 := by omega
      by_cases hmid : i.val = 1
      · have hjmid : j.val = 1 := by omega
        have hkmid : k.val = 1 := by omega
        have hlmid : l.val = 1 := by omega
        norm_num [cup, magneticWeight, hzero, hzero', hmid, hjmid, hkmid, hlmid]
      · have hkmid : k.val ≠ 1 := by omega
        have hdistinct : i.val ≠ j.val := by omega
        simp only [cup, hzero, hzero', hmid, hkmid, hdistinct, ite_true, ite_false]
        -- At an extreme of the zero-weight sector the magnetic weights are ±1.
        have hend : i.val = 0 ∧ j.val = 2 ∨ i.val = 2 ∧ j.val = 0 := by omega
        rcases hend with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
          norm_num [magneticWeight, h₁, h₂]
    · simp only [cup, hzero, ite_false, zero_mul, zero_div, mul_zero, sub_zero]
      by_cases hsame : i.val = j.val
      · simp only [hsame, ite_true]
        have hend : i.val = 0 ∧ j.val = 0 ∨ i.val = 2 ∧ j.val = 2 := by omega
        rcases hend with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
          norm_num [magneticWeight, h₁, h₂]
      · simp only [hsame, ite_false]
        have hmid : i.val = 1 ∨ j.val = 1 := by omega
        rcases hmid with hmid | hmid <;> norm_num [magneticWeight, hmid]
  · simp only [hdiag, ite_false, zero_add]
    by_cases hsector : i.val + j.val = k.val + l.val
    · by_cases hzero : i.val + j.val = 2
      · have hzero' : k.val + l.val = 2 := by omega
        simp only [cup, hzero, hzero', ite_true]
        -- The zero sector has the central vector and two opposite extremes.
        -- A ladder step connects the centre to an extreme, where the singlet
        -- coefficients have opposite signs. The swap exchanges the extremes.
        by_cases hstep : step
        · have hswap : ¬ (i.val = l.val ∧ j.val = k.val) := by dsimp [step] at hstep; omega
          have hmid : i.val = 1 ∧ k.val ≠ 1 ∨ i.val ≠ 1 ∧ k.val = 1 := by
            dsimp [step] at hstep
            omega
          simp only [hstep, hswap, ite_true, ite_false]
          rcases hmid with ⟨himid, hkmid⟩ | ⟨himid, hkmid⟩ <;> norm_num [himid, hkmid]
        · have hswap : i.val = l.val ∧ j.val = k.val := by dsimp [step] at hstep; omega
          have himid : i.val ≠ 1 := by dsimp [step] at hstep; omega
          have hkmid : k.val ≠ 1 := by omega
          rw [ite_eq_left hswap]
          norm_num [hstep, himid, hkmid]
      · -- Outside weight zero any distinct pair in the sector is a swap
        -- partner, connected by a single ladder step. The singlet vanishes.
        have hswap : i.val = l.val ∧ j.val = k.val := by omega
        have hstep : step := by dsimp [step]; omega
        rw [ite_eq_left hswap, ite_eq_left hstep]
        norm_num [cup, hzero]
    · -- Different sectors are uncoupled by all three operators.
      have hswap : ¬ (i.val = l.val ∧ j.val = k.val) := by omega
      have hstep : ¬ step := by dsimp [step]; omega
      have hcup : cup i j * cup k l = 0 := by
        by_cases hzero : i.val + j.val = 2
        · have hzero' : k.val + l.val ≠ 2 := by omega
          simp only [cup, hzero', ite_false, mul_zero]
        · simp only [cup, hzero, ite_false, zero_mul]
      norm_num only [hswap, hstep, hcup, ite_false, sub_zero, zero_div, mul_zero]

private theorem pair_swap_sum (v : PairSpin → ℂ) (a : PairSpin) :
    ∑ b, (if a = b.swap then 1 else 0 : ℂ) * v b = v a.swap := by
  rw [Finset.sum_eq_single a.swap]
  · simp
  · intro b _ h
    have hn : a ≠ b.swap := fun he => h (by rw [he, Prod.swap_swap])
    simp [hn]
  · simp

def pairSwapAction (v : PairSpin → ℂ) : PairSpin → ℂ := fun a => v a.swap

theorem tripletMatrix_mulVec (v : PairSpin → ℂ) (a : PairSpin) :
    (Matrix.mulVec tripletMatrix v) a = (v a - pairSwapAction v a) / 2 := by
  unfold Matrix.mulVec dotProduct
  have h (b : PairSpin) : tripletMatrix a b * v b =
      ((if a = b then 1 else 0 : ℂ) * v b -
       (if a = b.swap then 1 else 0 : ℂ) * v b) * (2 : ℂ)⁻¹ := by
    unfold tripletMatrix
    ring
  simp_rw [h]
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, pair_swap_sum]
  simp [pairSwapAction, ite_mul, div_eq_mul_inv]

private theorem singletMatrix_action (v : PairSpin → ℂ) (a : PairSpin) :
    (Matrix.mulVec singletMatrix v) a =
      cup a.1 a.2 * (∑ b : PairSpin, cup b.1 b.2 * v b) / 3 := by
  simp only [Matrix.mulVec, dotProduct, singletMatrix, div_eq_mul_inv, Finset.sum_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem cup_sum_swap (v : PairSpin → ℂ) :
    (∑ b : PairSpin, cup b.1 b.2 * v b.swap) = ∑ b : PairSpin, cup b.1 b.2 * v b := by
  have hs := Equiv.sum_comp (Equiv.prodComm Spin Spin) (fun b => cup b.1 b.2 * v b.swap)
  simpa only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, Prod.swap_swap,
    cup_symm] using hs.symm

private theorem cup_sq_sum :
    (∑ b : PairSpin, cup b.1 b.2 * cup b.1 b.2) = 3 := by
  rw [Fintype.sum_prod_type]
  norm_num [Fin.sum_univ_three, cup]

private theorem pairCasimir_action (v : PairSpin → ℂ) (a : PairSpin) :
    (Matrix.mulVec pairCasimir v) a =
      6 * v a - 4 * (Matrix.mulVec tripletMatrix v) a - 6 * (Matrix.mulVec singletMatrix v) a := by
  simp only [Matrix.mulVec, dotProduct, pairCasimir_entry, sub_mul, Finset.sum_sub_distrib,
    mul_assoc, ← Finset.mul_sum, ite_mul, zero_mul]
  simp

/-- The eigenvalue-2 subspace of the spin-1 pair Casimir is the range of
the antisymmetric projection used in the chain. -/
theorem pairCasimir_two_iff (v : PairSpin → ℂ) :
    Matrix.mulVec pairCasimir v = (2 : ℂ) • v ↔ Matrix.mulVec tripletMatrix v = v := by
  constructor
  · intro h
    let amplitude : ℂ := ∑ b : PairSpin, cup b.1 b.2 * v b
    have hev (a : PairSpin) : v a + v a.swap = cup a.1 a.2 * amplitude := by
      have he := congrFun h a
      have hc := pairCasimir_action v a
      rw [he, tripletMatrix_mulVec, singletMatrix_action] at hc
      simp only [Pi.smul_apply, smul_eq_mul, pairSwapAction] at hc
      change 2 * v a = 6 * v a - 4 * ((v a - v a.swap) / 2) -
        6 * (cup a.1 a.2 * amplitude / 3) at hc
      linear_combination (-1/2 : ℂ) * hc
    have ham := Finset.sum_congr (s₁ := Finset.univ) rfl
      (fun a _ => congrArg (cup a.1 a.2 * ·) (hev a))
    change (∑ a : PairSpin, cup a.1 a.2 * (v a + v a.swap)) =
      ∑ a : PairSpin, cup a.1 a.2 * (cup a.1 a.2 * amplitude) at ham
    simp only [mul_add, Finset.sum_add_distrib, cup_sum_swap, ← mul_assoc,
      ← Finset.sum_mul, cup_sq_sum] at ham
    change amplitude + amplitude = 3 * amplitude at ham
    have hz : amplitude = 0 := by linear_combination -ham
    funext a
    rw [tripletMatrix_mulVec, pairSwapAction]
    have ha := hev a
    rw [hz, mul_zero] at ha
    linear_combination (-1/2 : ℂ) * ha
  · intro h
    have hodd (a : PairSpin) : v a.swap = -v a := by
      have he := congrFun h a
      rw [tripletMatrix_mulVec, pairSwapAction] at he
      linear_combination -2 * he
    have hs := cup_sum_swap v
    simp only [hodd, mul_neg, Finset.sum_neg_distrib] at hs
    have hz : (∑ b : PairSpin, cup b.1 b.2 * v b) = 0 := by
      linear_combination (-1/2 : ℂ) * hs
    funext a
    rw [pairCasimir_action, h, singletMatrix_action, hz, Pi.smul_apply, smul_eq_mul]
    ring



/-- Two-site matrix action with all other word coordinates untouched. -/
def applyPair (M : Matrix PairSpin PairSpin ℂ) :
    {n : ℕ} → Fin (n+1) → State (n+2) → State (n+2)
  | 0, _, v => fun w =>
    (M.mulVec (fun b => v (prepend b.1 (prepend b.2 (Fin.tail (Fin.tail w))))))
      (w 0, Fin.tail w 0)
  | _n+1, i, v => Fin.cases
      (fun w => (M.mulVec (fun b => v (prepend b.1 (prepend b.2 (Fin.tail (Fin.tail w))))))
        (w 0, Fin.tail w 0))
      (fun j w => applyPair M j (sectionAt (w 0) v) (Fin.tail w)) i

private theorem front_pair_triplet (v : State (n+2)) (w : Word (n+2)) :
    (tripletMatrix.mulVec (fun b => v (prepend b.1 (prepend b.2 (Fin.tail (Fin.tail w))))))
        (w 0, Fin.tail w 0) = triplet 0 v w := by
  rw [tripletMatrix_mulVec, triplet, swap_zero]
  simp only [pairSwapAction, Prod.swap, frontSwap, frontSwapWord, Pi.smul_apply,
    Pi.sub_apply, smul_eq_mul]
  have hw : prepend (w 0) (prepend (Fin.tail w 0) (Fin.tail (Fin.tail w))) = w := by
    simp [prepend, Fin.cons_self_tail]
  rw [hw]
  ring

theorem applyPair_triplet (i : Fin (n+1)) (v : State (n+2)) :
    applyPair tripletMatrix i v = triplet i v := by
  induction n with
  | zero =>
    have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
    subst i
    exact funext (front_pair_triplet v)
  | succ n ih =>
    refine Fin.cases (funext (front_pair_triplet v)) (fun j => ?_) i
    funext w
    have he := congrFun (ih j (sectionAt (w 0) v)) (Fin.tail w)
    have hw : prepend (w 0) (Fin.tail w) = w := by simp [prepend, Fin.cons_self_tail]
    change applyPair tripletMatrix j (sectionAt (w 0) v) (Fin.tail w) = triplet j.succ v w
    simpa only [triplet, Pi.smul_apply, Pi.sub_apply, swap_succ,
      show sectionAt (w 0) v (Fin.tail w) = v w from congrArg v hw] using he

private theorem front_pair_singlet (v : State (n+2)) (w : Word (n+2)) :
    (singletMatrix.mulVec (fun b => v (prepend b.1 (prepend b.2 (Fin.tail (Fin.tail w))))))
        (w 0, Fin.tail w 0) = singlet 0 v w := by
  rw [singletMatrix_action, Fintype.sum_prod_type, singlet, insert_zero, cap_zero]
  simp only [frontInsert, frontCap, Pi.smul_apply, smul_eq_mul]
  ring

theorem applyPair_singlet (i : Fin (n+1)) (v : State (n+2)) :
    applyPair singletMatrix i v = singlet i v := by
  induction n with
  | zero =>
    have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
    subst i
    exact funext (front_pair_singlet v)
  | succ n ih =>
    refine Fin.cases (funext (front_pair_singlet v)) (fun j => ?_) i
    funext w
    exact congrFun (ih j (sectionAt (w 0) v)) (Fin.tail w)


end
end FN27269

end

section

open scoped BigOperators ComplexConjugate InnerProductSpace
open Filter Set Topology Asymptotics

namespace FN27269
noncomputable section

private theorem hamiltonian_add (v w : State (n+2)) :
    hamiltonian (v+w) = hamiltonian v + hamiltonian w := by
  have hc (i : Fin (n+1)) : cap i (v+w) = cap i v + cap i w := by
    exact congrArg WithLp.ofLp ((capLinear i).map_add (WithLp.toLp 2 v) (WithLp.toLp 2 w))
  have hi (i : Fin (n+1)) (a b : State n) : insert i (a+b) = insert i a + insert i b := by
    have h := insert_sum (Finset.univ : Finset (Fin 2)) i (fun k => if k = 0 then a else b)
    simpa [Fin.sum_univ_two] using h
  simp only [hamiltonian, singlet, hc, hi, smul_add, Finset.sum_add_distrib]

private theorem hamiltonian_smul (c : ℂ) (v : State (n+2)) :
    hamiltonian (c • v) = c • hamiltonian v := by
  have hc (i : Fin (n+1)) : cap i (c • v) = c • cap i v := by
    exact congrArg WithLp.ofLp ((capLinear i).map_smul c (WithLp.toLp 2 v))
  simp only [hamiltonian, singlet, hc, insert_scale, Finset.smul_sum, smul_comm c]

def singletHamiltonian (n : ℕ) : Hilbert (n+2) →ₗ[ℂ] Hilbert (n+2) where
  toFun v := WithLp.toLp 2 (hamiltonian (WithLp.ofLp v))
  map_add' u v := by
    change WithLp.toLp 2 (hamiltonian (WithLp.ofLp u + WithLp.ofLp v)) = _
    rw [hamiltonian_add, WithLp.toLp_add]
  map_smul' c v := by
    change WithLp.toLp 2 (hamiltonian (c • WithLp.ofLp v)) = c • _
    rw [hamiltonian_smul, WithLp.toLp_smul]

theorem singletHamiltonian_ker (n : ℕ) :
    (singletHamiltonian n).ker = groundSpace (n+2) := by
  ext v
  rw [mem_groundSpace_iff, ground_iff_hamiltonian_zero, LinearMap.mem_ker]
  change WithLp.toLp 2 (hamiltonian (WithLp.ofLp v)) = 0 ↔ _
  exact ⟨congrArg WithLp.ofLp, congrArg (WithLp.toLp 2)⟩

private theorem pairing_singlet_right (i : Fin (n+1)) (u v : State (n+2)) :
    pairing u (singlet i v) = (1/3 : ℂ) * pairing (cap i u) (cap i v) := by
  rw [singlet, pair_scale, pair_flip u (insert i (cap i v)), pairing_insert, ← pair_flip]

theorem singletHamiltonian_symmetric (n : ℕ) : (singletHamiltonian n).IsSymmetric := by
  intro x y
  have h (u v : State (n+2)) : pairing u (hamiltonian v) =
      (1/3 : ℂ) * ∑ i, pairing (cap i u) (cap i v) := by
    simp only [hamiltonian, pair_sum, pairing_singlet_right, Finset.mul_sum]
  change ⟪WithLp.toLp 2 (hamiltonian (WithLp.ofLp x)), y⟫_ℂ =
    ⟪x, WithLp.toLp 2 (hamiltonian (WithLp.ofLp y))⟫_ℂ
  rw [← WithLp.toLp_ofLp 2 y, ← WithLp.toLp_ofLp 2 x]
  rw [← pairing_inner, ← pairing_inner, WithLp.ofLp_toLp, WithLp.ofLp_toLp]
  rw [pair_flip (hamiltonian _) _, h, h, map_mul, map_sum]
  rw [show conj (1/3 : ℂ) = 1/3 by simp only [map_div₀, map_one, map_ofNat]]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => (pair_flip _ _).symm

private theorem triplet_pairing_symm (i : Fin (n+1)) (u v : State (n+2)) :
    pairing (triplet i u) v = pairing u (triplet i v) := by
  rw [pair_flip (triplet i u) v]
  simp only [triplet, pair_scale, pair_sub, map_mul, map_sub]
  rw [show conj (1/2 : ℂ) = 1/2 by simp only [map_div₀, map_one, map_ofNat],
    ← pair_flip u v, ← pairing_swap, ← pair_flip u (swap i v)]

theorem tripletMap_symmetric (n : ℕ) : (tripletMap n).toLinearMap.IsSymmetric := by
  intro x y
  obtain ⟨u, rfl⟩ := (WithLp.equiv 2 (State n)).symm.surjective x
  obtain ⟨v, rfl⟩ := (WithLp.equiv 2 (State n)).symm.surjective y
  change ⟪WithLp.toLp 2 (tripletSum n u), WithLp.toLp 2 v⟫_ℂ =
    ⟪WithLp.toLp 2 u, WithLp.toLp 2 (tripletSum n v)⟫_ℂ
  rw [← pairing_inner, ← pairing_inner]
  cases n with
  | zero => simp [tripletSum, pairing]
  | succ n =>
    cases n with
    | zero => simp [tripletSum, pairing]
    | succ n =>
      rw [pair_flip (tripletSum (n+2) u) v]
      simp only [tripletSum, pair_sum, map_sum, ← pair_flip, triplet_pairing_symm]

/-- The full open Hamiltonian of Eq. (6.9) in the magnetic word basis, with n+2 sites. -/
def openPerturbed (n : ℕ) (t : ℝ) : Hilbert (n+2) →ₗ[ℂ] Hilbert (n+2) :=
  singletHamiltonian n - (t : ℂ) • (tripletMap (n+2)).toLinearMap

theorem openPerturbed_apply (n : ℕ) (t : ℝ) (v : State (n+2)) :
    WithLp.ofLp (openPerturbed n t (WithLp.toLp 2 v)) =
      ∑ i : Fin (n+1), (applyPair singletMatrix i v - (t : ℂ) • applyPair tripletMatrix i v) := by
  simp only [applyPair_singlet, applyPair_triplet, Finset.sum_sub_distrib, ← Finset.smul_sum]
  rfl

theorem openPerturbed_symmetric (n : ℕ) (t : ℝ) : (openPerturbed n t).IsSymmetric := by
  intro x y
  change ⟪singletHamiltonian n x - (t : ℂ) • tripletMap (n+2) x, y⟫_ℂ =
    ⟪x, singletHamiltonian n y - (t : ℂ) • tripletMap (n+2) y⟫_ℂ
  have hTrip := tripletMap_symmetric (n+2) x y
  change ⟪tripletMap (n+2) x, y⟫_ℂ = ⟪x, tripletMap (n+2) y⟫_ℂ at hTrip
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, singletHamiltonian_symmetric n x y, hTrip]

/-- Product with every site at magnetic weight +1. -/
def polarized : (n : ℕ) → State n
  | 0, _ => 1
  | n+1, w => if w 0 = 2 then polarized n (Fin.tail w) else 0

private theorem polarized_eval (n : ℕ) : polarized n (fun _ => 2) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ht : Fin.tail (fun _ : Fin (n+1) => (2 : Spin)) = fun _ => 2 := by
      funext i
      rfl
    rw [polarized, ht]
    simpa using ih

private theorem polarized_ne (n : ℕ) : polarized n ≠ 0 := by
  intro h
  have hp := polarized_eval n
  rw [h] at hp
  exact zero_ne_one hp

private theorem polarized_cap (i : Fin (n+1)) : cap i (polarized (n+2)) = 0 := by
  have front (m : ℕ) : frontCap (polarized (m+2)) = 0 := by
    funext w
    simp [frontCap, cup, polarized, prepend]
  induction n with
  | zero =>
    have h : i = 0 := Fin.ext (by have := i.isLt; omega)
    subst i
    rw [cap_zero, front]
  | succ n ih =>
    refine Fin.cases (by rw [cap_zero, front]) (fun j => ?_) i
    funext w
    rw [cap_succ]
    have h : sectionAt (w 0) (polarized (n+3)) =
        if w 0 = 2 then polarized (n+2) else 0 := by
      funext z
      simp only [sectionAt, polarized, prepend, Fin.cons_zero, Fin.tail_cons, ite_apply, Pi.zero_apply]
    rw [h]
    split_ifs
    · exact congrFun (ih j) _
    · have hzero : cap j (0 : State (n+2)) = 0 :=
        congrArg WithLp.ofLp ((capLinear j).map_zero)
      exact congrFun hzero _

theorem polarized_ground (n : ℕ) : Ground n (polarized n) := by
  match n with
  | 0 | 1 => trivial
  | _n+2 => exact polarized_cap

def groundDimension (n : ℕ) : ℕ := Module.finrank ℂ (groundSpace (n+2))

private theorem hilbert_dim (n : ℕ) :
    Module.finrank ℂ (Hilbert (n+2)) = 3 ^ (n+2) := by simp [Hilbert]

theorem groundDimension_valid (n : ℕ) :
    0 < groundDimension n ∧ groundDimension n < 3 ^ (n+2) := by
  constructor
  · apply Module.finrank_pos_iff_exists_ne_zero.mpr
    refine ⟨⟨WithLp.toLp 2 (polarized (n+2)), (mem_groundSpace_iff _).mpr (polarized_ground _)⟩, ?_⟩
    intro h
    apply polarized_ne (n+2)
    exact congrArg (fun x : groundSpace (n+2) => WithLp.ofLp x.val) h
  · rw [← hilbert_dim]
    apply Submodule.finrank_lt
    intro h
    have he : wave n (polarized n) ≠ 0 ∧
        hamiltonian (wave n (polarized n)) =
          (gap (n+2) : ℂ) • wave n (polarized n) :=
      exact_insertion_eigen (polarized n) (polarized_ground _) (polarized_ne _)
    have hg : Ground (n+2) (wave n (polarized n)) :=
      (mem_groundSpace_iff (WithLp.toLp 2 (wave n (polarized n)))).mp
        (h ▸ Submodule.mem_top)
    have hz := (ground_iff_hamiltonian_zero _).mp hg
    have hn : (gap (n+2) : ℂ) ≠ 0 := by
      exact_mod_cast (show gap (n+2) ≠ 0 by have := gap_lower (n+2); linarith)
    exact he.1 ((smul_eq_zero.mp (he.2.symm.trans hz)).resolve_left hn)

/-- Increasing order with multiplicity. The argument is zero-based. -/
def eigenvalueIncreasing (n : ℕ) (t : ℝ) (i : Fin (3 ^ (n+2))) : ℝ :=
  (openPerturbed_symmetric n t).eigenvalues (hilbert_dim n) (Fin.rev i)

def eigenvalueAt (n : ℕ) (t : ℝ) (k : ℕ) : ℝ :=
  if hk : k < 3 ^ (n+2) then eigenvalueIncreasing n t ⟨k, hk⟩ else 0

def upperEndpoint (n : ℕ) (t : ℝ) : ℝ := eigenvalueAt n t (groundDimension n)
def lowerEndpoint (n : ℕ) (t : ℝ) : ℝ := eigenvalueAt n t (groundDimension n - 1)

def sourceSlopeQuotient (n : ℕ) : ℝ → ℝ :=
  gapSlopeQuotient (upperEndpoint n) (lowerEndpoint n)

theorem source_slopes_of_endpoint_estimates (n : ℕ) (a b c : ℝ)
    (hupperPos : (fun t => upperEndpoint n t - upperEndpoint n 0 + c*t) =o[𝓝[>] (0:ℝ)]
      fun t => t)
    (hlowerPos : (fun t => lowerEndpoint n t - lowerEndpoint n 0) =o[𝓝[>] (0:ℝ)] fun t => t)
    (hupperNeg : (fun t => upperEndpoint n t - upperEndpoint n 0 + b*t) =o[𝓝[<] (0:ℝ)]
      fun t => t)
    (hlowerNeg : (fun t => lowerEndpoint n t - lowerEndpoint n 0 + a*t) =o[𝓝[<] (0:ℝ)]
      fun t => t) :
    Tendsto (sourceSlopeQuotient n) (𝓝[>] (0:ℝ)) (𝓝 (-c)) ∧
    Tendsto (sourceSlopeQuotient n) (𝓝[<] (0:ℝ)) (𝓝 (a-b)) :=
  ordered_gap_slopes_of_endpoint_estimates _ _ a b c hupperPos hlowerPos hupperNeg hlowerNeg


end
end FN27269

end

section

open scoped BigOperators InnerProductSpace ComplexConjugate
open Finset

namespace FN27269
noncomputable section

private theorem applyPair_front (M : Matrix PairSpin PairSpin ℂ) (v : State (n+2)) (w : Word (n+2)) :
    applyPair M 0 v w = ∑ b : PairSpin, M (w 0, Fin.tail w 0) b *
      v (prepend b.1 (prepend b.2 (Fin.tail (Fin.tail w)))) := by
  cases n <;> rfl

private theorem applyPair_succ (M : Matrix PairSpin PairSpin ℂ) (i : Fin (n+1))
    (v : State (n+3)) (w : Word (n+3)) :
    applyPair M i.succ v w = applyPair M i (sectionAt (w 0) v) (Fin.tail w) := rfl

private theorem section_applyPair (M : Matrix PairSpin PairSpin ℂ) (i : Fin (n+1))
    (v : State (n+3)) (a : Spin) :
    sectionAt a (applyPair M i.succ v) = applyPair M i (sectionAt a v) := rfl

private theorem applyPair_weighted_sum (M : Matrix PairSpin PairSpin ℂ) (i : Fin (n+1))
    {α : Type*} (s : Finset α) (c : α → ℂ) (f : α → State (n+2)) :
    applyPair M i (∑ a ∈ s, c a • f a) = ∑ a ∈ s, c a • applyPair M i (f a) := by
  have front {m : ℕ} (f : α → State (m+2)) :
      applyPair M 0 (∑ a ∈ s, c a • f a) = ∑ a ∈ s, c a • applyPair M 0 (f a) := by
    funext w
    simp only [applyPair_front, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    ring
  induction n with
  | zero =>
    have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
    subst i
    exact front f
  | succ n ih =>
    refine Fin.cases (front f) (fun j => ?_) i
    funext w
    have h : sectionAt (w 0) (∑ a ∈ s, c a • f a) =
        ∑ a ∈ s, c a • sectionAt (w 0) (f a) := by
      funext z
      simp [sectionAt]
    simp only [applyPair_succ, Finset.sum_apply, Pi.smul_apply]
    rw [h, ih, Finset.sum_apply]
    rfl

private theorem applyPair_front_commute (M N : Matrix PairSpin PairSpin ℂ)
    (j : Fin (n+1)) (v : State (n+4)) :
    applyPair M 0 (applyPair N j.succ.succ v) = applyPair N j.succ.succ (applyPair M 0 v) := by
  funext w
  let f (b : PairSpin) : State (n+2) := sectionAt b.2 (sectionAt b.1 v)
  let x : PairSpin := (w 0, Fin.tail w 0)
  let y := Fin.tail (Fin.tail w)
  have h (b : PairSpin) :
      (applyPair N j.succ.succ v) (prepend b.1 (prepend b.2 y)) = applyPair N j (f b) y := rfl
  have hf : sectionAt x.2 (sectionAt x.1 (applyPair M 0 v)) =
      ∑ b : PairSpin, M x b • f b := by
    funext z
    simp [sectionAt, applyPair_front, prepend, f]
  rw [applyPair_front]
  change (∑ b, M x b * (applyPair N j.succ.succ v) (prepend b.1 (prepend b.2 y))) =
    applyPair N j (sectionAt x.2 (sectionAt x.1 (applyPair M 0 v))) y
  simp_rw [h]
  rw [hf, applyPair_weighted_sum]
  simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- Operators on disjoint pairs commute, for any pair matrices and any word. -/
theorem applyPair_commute (M N : Matrix PairSpin PairSpin ℂ)
    (i j : Fin (n+1)) (v : State (n+2)) (h : i.val+2 ≤ j.val) :
    applyPair M i (applyPair N j v) = applyPair N j (applyPair M i v) := by
  induction n with
  | zero => have := j.isLt; omega
  | succ n ih =>
    revert h
    refine Fin.cases ?_ (fun a => ?_) i
    · intro h
      change 0+2 ≤ j.val at h
      cases n with
      | zero => have := j.isLt; omega
      | succ n =>
        let b : Fin (n+1) := ⟨j.val-2, by have := j.isLt; omega⟩
        have he : b.succ.succ = j := Fin.ext (by change j.val-2+1+1=j.val; omega)
        rw [← he]
        exact applyPair_front_commute M N b v
    · refine Fin.cases ?_ (fun b => ?_) j
      · intro h
        change a.val+1+2 ≤ 0 at h
        omega
      · intro h
        funext w
        simp only [applyPair_succ, section_applyPair]
        have hab : a.val+2 ≤ b.val := by
          change a.val+1+2 ≤ b.val+1 at h
          omega
        exact congrFun (ih a b _ hab) _

theorem singlet_commute (i j : Fin (n+1)) (v : State (n+2))
    (h : i.val+2 ≤ j.val ∨ j.val+2 ≤ i.val) :
    singlet i (singlet j v) = singlet j (singlet i v) := by
  simp only [← applyPair_singlet]
  rcases h with h | h
  · exact applyPair_commute _ _ _ _ _ h
  · exact (applyPair_commute _ _ _ _ _ h).symm


end
end FN27269

end
