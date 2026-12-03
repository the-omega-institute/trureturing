/- GID: D5/S3/Quantum/SpinChains/FerydouniNachtergaeleLinearSlopes
   generality: I
   mirror-B: D5/B/S3/Quantum/SpinChains/FerydouniNachtergaeleLinearSlopes
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Both one-sided open spin-one gap slopes have a common extensive magnitude. -/

import D5.S3.Quantum.SpinChains.FerydouniNachtergaele.DensityBounds
import D5.S3.Quantum.SpinChains.QuantumGroupChainRealSpectrumRefutation

section

open scoped BigOperators ComplexConjugate InnerProductSpace
open Finset

namespace FN27269
noncomputable section

def wordDelta (w : Word n) : State n := fun z => if z = w then 1 else 0

theorem pairing_delta (w : Word n) (v : State n) :
    pairing (wordDelta w) v = v w := by
  simp [pairing, wordDelta, apply_ite, ite_mul]

theorem delta_norm_sq (w : Word n) : l2 (wordDelta w)^2 = 1 := by
  rw [l2_sq, pairing_delta]
  simp [wordDelta]

def alternatingWord : (n : ℕ) → Bool → Word n
  | 0, _ => Fin.elim0
  | n+1, b => prepend (if b then 2 else 1) (alternatingWord n (!b))

theorem section_delta (a b : Spin) (w : Word n) :
    sectionAt a (wordDelta (prepend b w)) = if a = b then wordDelta w else 0 := by
  funext z
  have he : prepend a z = prepend b w ↔ a=b ∧ z=w := by
    constructor
    · intro h
      exact ⟨congrFun h 0, congrArg Fin.tail h⟩
    · rintro ⟨rfl,rfl⟩
      rfl
  simp only [sectionAt, wordDelta, he]
  split_ifs <;> simp_all [wordDelta]

theorem cap_delta_zero_front (a b : Spin) (w : Word n) (h : cup a b=0) :
    cap (0 : Fin (n+1)) (wordDelta (prepend a (prepend b w))) = 0 := by
  funext z
  rw [cap_zero]
  unfold frontCap
  have he (c d : Spin) : prepend c (prepend d z) = prepend a (prepend b w) ↔ c=a ∧ d=b ∧ z=w := by
    constructor
    · intro eq
      have h₁ := congrArg Fin.tail eq
      exact ⟨congrFun eq 0, congrFun h₁ 0, congrArg Fin.tail h₁⟩
    · rintro ⟨rfl,rfl,rfl⟩
      rfl
  simp only [wordDelta, he]
  apply sum_eq_zero
  intro c _
  apply sum_eq_zero
  intro d _
  split_ifs with hz
  · obtain ⟨rfl,rfl,_⟩ := hz
    simp [h]
  · simp

theorem alternating_ground (n : ℕ) (b : Bool) : Ground n (wordDelta (alternatingWord n b)) := by
  match n with
  | 0 | 1 => trivial
  | n+2 =>
    intro i
    cases n with
    | zero =>
      have hi : i=0 := Fin.ext (by have := i.isLt; omega)
      subst i
      apply cap_delta_zero_front
      cases b <;> norm_num [cup]
    | succ n =>
      refine Fin.cases ?_ (fun j => ?_) i
      · apply cap_delta_zero_front
        cases b <;> norm_num [cup]
      · funext w
        rw [cap_succ]
        change cap j (sectionAt (w 0) (wordDelta
          (prepend (if b then 2 else 1) (alternatingWord (n+2) (!b))))) (Fin.tail w) = _
        rw [section_delta]
        by_cases h : w 0 = (if b then 2 else 1)
        · rw [if_pos h]
          exact congrFun (alternating_ground (n+2) (!b) j) _
        · rw [if_neg h]
          have hz : cap j (0 : State (n+2)) = 0 := by
            exact congrArg WithLp.ofLp ((capLinear j).map_zero)
          rw [hz]
          rfl
termination_by n

theorem swap_alternating_ne (i : Fin (n+1)) (b : Bool) :
    swapWord i (alternatingWord (n+2) b) ≠ alternatingWord (n+2) b := by
  induction n generalizing b with
  | zero =>
    have hi : i=0 := Fin.ext (by have := i.isLt; omega)
    subst i
    intro h
    have h0 := congrFun h 0
    cases b <;> norm_num [frontSwapWord, alternatingWord, prepend] at h0
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · intro h
      have h0 := congrFun h 0
      cases b <;> norm_num [frontSwapWord, alternatingWord, prepend] at h0
    · intro h
      apply ih j (!b)
      have he := congrArg Fin.tail h
      simpa only [swapWord_succ, alternatingWord, prepend, Fin.tail_cons] using he

theorem groundTripletMax_lower (n : ℕ) : (n+1 : ℝ)/2 ≤ groundTripletMax n := by
  let w := alternatingWord (n+2) true
  let v := wordDelta w
  have hg : Ground (n+2) v := alternating_ground _ _
  have hr := groundMax_form v hg
  have hn : l2 v ^ 2 = 1 := delta_norm_sq _
  rw [hn, mul_one] at hr
  have hlocal (i : Fin (n+1)) : (pairing v (triplet i v)).re = 1/2 := by
    rw [triplet, pair_scale, pair_sub]
    change ((1/2:ℂ) * (pairing (wordDelta w) v - pairing (wordDelta w) (swap i v))).re = _
    rw [pairing_delta, pairing_delta]
    change ((1/2:ℂ) * (wordDelta w w - wordDelta w (swapWord i w))).re = _
    simp [wordDelta, w, swap_alternating_ne]
  simp only [tripletSum, pair_sum, Complex.re_sum, hlocal, sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hr
  linarith


end
end FN27269

end

section

open Filter Topology Set

namespace FN27269
noncomputable section

theorem constant_div_length_tendsto_zero (c : ℝ) (d : ℕ) :
    Tendsto (fun n : ℕ => c / ((n : ℝ)+d)) atTop (𝓝 0) := by
  have h : Tendsto (fun L : ℕ => c / (L:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hs := (tendsto_add_atTop_iff_nat d).2 h
  simpa only [Nat.cast_add] using hs

theorem groundTriplet_density_limit :
    Tendsto (fun n : ℕ => groundTripletMax n / ((n:ℝ)+2)) atTop (𝓝 groundDensity) := by
  have h := (tendsto_add_atTop_iff_nat 2).2 groundDensity_limit
  simpa only [groundMaxLength, Nat.cast_add, Nat.cast_ofNat] using h

theorem groundDensity_bounds : (1/2:ℝ) ≤ groundDensity ∧ groundDensity ≤ 1 := by
  refine ⟨?_, groundDensity_bounds_weak.2⟩
  have hlim : Tendsto (fun n : ℕ => (1/2:ℝ) - (1/2:ℝ)/((n:ℝ)+2)) atTop (𝓝 (1/2:ℝ)) := by
    simpa using (tendsto_const_nhds (x := (1/2:ℝ))).sub (constant_div_length_tendsto_zero (1/2) 2)
  apply le_of_tendsto_of_tendsto' hlim groundTriplet_density_limit
  intro n
  have h := div_le_div_of_nonneg_right (groundTripletMax_lower n) (show 0 ≤ (n:ℝ)+2 by positivity)
  convert h using 1
  field_simp
  ring

private theorem ground_comparison_shift_limit :
    Tendsto (fun n : ℕ => (groundTripletMax n - 36)/((n:ℝ)+4)) atTop (𝓝 groundDensity) := by
  have hr : Tendsto (fun n : ℕ => (1:ℝ)-2/((n:ℝ)+4)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (constant_div_length_tendsto_zero 2 4)
  have hg := (groundTriplet_density_limit.mul hr).sub (constant_div_length_tendsto_zero 36 4)
  simp only [mul_one, sub_zero] at hg
  refine hg.congr fun n => ?_
  dsimp
  field_simp
  ring

theorem excitedTriplet_density_limit :
    Tendsto (fun n : ℕ => excitedTripletMax n / ((n:ℝ)+2)) atTop (𝓝 groundDensity) := by
  rw [tendsto_order]
  constructor
  · intro b hb
    have h := (ground_comparison_shift_limit.eventually (lt_mem_nhds hb))
    have hshift : ∀ᶠ n : ℕ in atTop, b < excitedTripletMax (n+2) / (((n+2:ℕ):ℝ)+2) := by
      filter_upwards [h] with n hn
      have hc := groundTripletMax_le_excitedTripletMax_add n
      have hle : groundTripletMax n - 36 ≤ excitedTripletMax (n+2) := by linarith
      push_cast
      rw [show (n:ℝ)+2+2=(n:ℝ)+4 by ring]
      exact hn.trans_le (div_le_div_of_nonneg_right hle (by positivity))
    have hh : ∀ᶠ n : ℕ in atTop, b < excitedTripletMax n / ((n:ℝ)+2) := by
      rw [Filter.eventually_atTop] at hshift ⊢
      obtain ⟨N, hN⟩ := hshift
      refine ⟨N+2, fun n hn => ?_⟩
      have hn' : N ≤ n-2 := by omega
      have hh := hN (n-2) hn'
      rwa [show n-2+2=n by omega] at hh
    exact hh
  · intro b hb
    have hlim : Tendsto (fun L : ℕ => (groundMaxLength L+2)/L) atTop (𝓝 groundDensity) := by
      have h := groundDensity_limit.add (constant_div_length_tendsto_zero 2 0)
      simp only [Nat.cast_zero, add_zero] at h
      exact h.congr fun L => (add_div _ _ _).symm
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds hb))
    let k := N+1
    have hk : N ≤ k+1 := by dsimp [k]; omega
    let c : ℝ := (groundMaxLength (k+1)+1+1)/(k+1:ℕ)
    have hc : c < b := by
      dsimp [c]
      convert hN _ hk using 1 <;> ring
    let C := (k:ℝ)+blockPenalty k 1
    have hu : Tendsto (fun n : ℕ => c+C/((n:ℝ)+2)) atTop (𝓝 c) := by
      simpa only [add_zero, Nat.cast_ofNat] using tendsto_const_nhds.add (constant_div_length_tendsto_zero C 2)
    filter_upwards [hu.eventually (gt_mem_nhds hc)] with n hn
    have h : excitedTripletMax n ≤ (((n+1)/(k+1) : ℕ):ℝ) *
        (groundMaxLength (k+1)+1+1) + C := by
      dsimp [C]
      simpa only [add_assoc] using excitedTripletMax_block_upper n k 1 (by norm_num)
    have hqnat := Nat.div_mul_le_self (n+1) (k+1)
    have hq : (((n+1)/(k+1) : ℕ):ℝ) * ((k:ℝ)+1) ≤ (n:ℝ)+2 := by
      have hq' : (((n+1)/(k+1) : ℕ):ℝ) * ((k:ℝ)+1) ≤ (n:ℝ)+1 := by exact_mod_cast hqnat
      linarith
    have hq' : (((n+1)/(k+1) : ℕ):ℝ) ≤ ((n:ℝ)+2)/((k:ℝ)+1) :=
      (le_div_iff₀ (by positivity)).mpr hq
    have ha : 0 ≤ groundMaxLength (k+1)+1+1 := by linarith [groundMaxLength_nonneg (k+1)]
    have hu' := mul_le_mul_of_nonneg_right hq' ha
    have h' : excitedTripletMax n / ((n:ℝ)+2) ≤ c+C/((n:ℝ)+2) := by
      apply (div_le_iff₀ (by positivity)).mpr
      have he : (c+C/((n:ℝ)+2))*((n:ℝ)+2) =
          (((n:ℝ)+2)/((k:ℝ)+1))*(groundMaxLength (k+1)+1+1)+C := by
        dsimp [c]
        push_cast
        field_simp
      rw [he]
      linarith
    exact h'.trans_lt hn

theorem excitedMin_density_limit :
    Tendsto (fun n : ℕ => excitedTripletMin n / ((n:ℝ)+2)) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (constant_div_length_tendsto_zero 4 2)
  · filter_upwards with n
    exact div_nonneg (excitedTripletMin_bounds n).1 (by positivity)
  · filter_upwards with n
    simpa using div_le_div_of_nonneg_right (excitedTripletMin_bounds n).2
      (show 0 ≤ (n:ℝ)+2 by positivity)

/-- The finite-length ordered slopes, normalized by the physical chain length. -/
theorem normalized_signed_gap_slopes :
    ∃ a ∈ Icc (1/2:ℝ) 1,
      Tendsto (fun n : ℕ => -excitedTripletMax n / ((n:ℝ)+2)) atTop (𝓝 (-a)) ∧
      Tendsto (fun n : ℕ => (groundTripletMax n-excitedTripletMin n)/((n:ℝ)+2)) atTop (𝓝 a) := by
  refine ⟨groundDensity, groundDensity_bounds, ?_, ?_⟩
  · simpa only [neg_div] using excitedTriplet_density_limit.neg
  · simpa only [sub_zero, sub_div] using groundTriplet_density_limit.sub excitedMin_density_limit


end
end FN27269

end

section

open Filter Topology Set
open scoped InnerProductSpace

namespace FN27269
noncomputable section

theorem excitedTripletMax_upper (n : ℕ) : excitedTripletMax n ≤ (n+1 : ℝ) := by
  obtain ⟨v, _, hn, hf⟩ := excitedMax_attained n
  have h := (tripletMap_expectation_bounds n (WithLp.toLp 2 v)).2
  change (⟪WithLp.toLp 2 v, WithLp.toLp 2 (tripletSum (n+2) v)⟫_ℂ).re ≤
    (n+1 : ℝ)*l2 v^2 at h
  rw [← pairing_inner, hf, hn, one_pow, mul_one] at h
  exact h

theorem finite_signed_slope_bounds (n : ℕ) (hn : 150 ≤ n+2) :
    ((n:ℝ)+2)/4 ≤ excitedTripletMax n ∧ excitedTripletMax n ≤ (n:ℝ)+1 ∧
    ((n:ℝ)+2)/4 ≤ groundTripletMax n-excitedTripletMin n ∧
      groundTripletMax n-excitedTripletMin n ≤ (n:ℝ)+1 := by
  have hN : (150:ℝ) ≤ (n:ℝ)+2 := by exact_mod_cast hn
  have hsub : n-2+2=n := by omega
  have hcmp := groundTripletMax_le_excitedTripletMax_add (n-2)
  rw [hsub] at hcmp
  have hg := groundTripletMax_lower (n-2)
  rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat] at hg
  have hgu := groundMaxLength_upper (n+2)
  have hgu' := hgu.resolve_right (by omega)
  change groundTripletMax n ≤ ((n+2:ℕ):ℝ)-1 at hgu'
  push_cast at hgu'
  refine ⟨?_, excitedTripletMax_upper n, ?_, ?_⟩
  · linarith
  · linarith [groundTripletMax_lower n, (excitedTripletMin_bounds n).2]
  · linarith [(excitedTripletMin_bounds n).1]

end
end FN27269

end

section

open Filter Topology Set

namespace FN27269
noncomputable section

/-- The source quotient indexed by the physical length L≥2. -/
def lengthSlopeQuotient (L : ℕ) : ℝ → ℝ := sourceSlopeQuotient (L-2)

def lengthMuPlus (L : ℕ) : ℝ := limUnder (𝓝[>] (0:ℝ)) (lengthSlopeQuotient L)
def lengthMuMinus (L : ℕ) : ℝ := limUnder (𝓝[<] (0:ℝ)) (lengthSlopeQuotient L)

theorem lengthMuPlus_eq (n : ℕ) : lengthMuPlus (n+2) = -excitedTripletMax n := by
  unfold lengthMuPlus lengthSlopeQuotient
  rw [Nat.add_sub_cancel]
  exact (source_signed_gap_slopes n).1.limUnder_eq

theorem lengthMuMinus_eq (n : ℕ) :
    lengthMuMinus (n+2) = groundTripletMax n - excitedTripletMin n := by
  unfold lengthMuMinus lengthSlopeQuotient
  rw [Nat.add_sub_cancel]
  exact (source_signed_gap_slopes n).2.limUnder_eq

theorem length_signed_slopes_result :
    (∀ L : ℕ, 2 ≤ L →
      0 < groundDimension (L-2) ∧ groundDimension (L-2) < 3^L ∧
      Tendsto (lengthSlopeQuotient L) (𝓝[>] (0:ℝ)) (𝓝 (lengthMuPlus L)) ∧
      Tendsto (lengthSlopeQuotient L) (𝓝[<] (0:ℝ)) (𝓝 (lengthMuMinus L))) ∧
    (∀ L : ℕ, 150 ≤ L →
      (L:ℝ)/4 ≤ -lengthMuPlus L ∧ -lengthMuPlus L ≤ (L:ℝ)-1 ∧
      (L:ℝ)/4 ≤ lengthMuMinus L ∧ lengthMuMinus L ≤ (L:ℝ)-1) ∧
    ∃ a ∈ Icc (1/2:ℝ) 1,
      Tendsto (fun L : ℕ => lengthMuPlus L/L) atTop (𝓝 (-a)) ∧
      Tendsto (fun L : ℕ => lengthMuMinus L/L) atTop (𝓝 a) := by
  constructor
  · intro L hL
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hL
    rw [Nat.add_comm 2 n, Nat.add_sub_cancel, lengthMuPlus_eq, lengthMuMinus_eq]
    exact ⟨(groundDimension_valid n).1, (groundDimension_valid n).2,
      by simpa [lengthSlopeQuotient] using (source_signed_gap_slopes n).1,
      by simpa [lengthSlopeQuotient] using (source_signed_gap_slopes n).2⟩
  constructor
  · intro L hL
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ L by omega)
    rw [Nat.add_comm 2 n, lengthMuPlus_eq, lengthMuMinus_eq, neg_neg]
    have hn : 150 ≤ n+2 := by omega
    push_cast
    have h := finite_signed_slope_bounds n hn
    exact ⟨h.1, by linarith [h.2.1], h.2.2.1, by linarith [h.2.2.2]⟩
  · obtain ⟨a, ha, hp, hm⟩ := normalized_signed_gap_slopes
    refine ⟨a, ha, ?_, ?_⟩
    · apply (tendsto_add_atTop_iff_nat 2).1
      simpa only [lengthMuPlus_eq, Nat.cast_add, Nat.cast_ofNat] using hp
    · apply (tendsto_add_atTop_iff_nat 2).1
      simpa only [lengthMuMinus_eq, Nat.cast_add, Nat.cast_ofNat] using hm


end
end FN27269

end

section

open scoped BigOperators
open Matrix

namespace FN27269
noncomputable section

namespace SourceRepresentation

open D5.S3.Quantum.SpinChains.QuantumGroupChainRealSpectrumRefutation (digit siteOperator)

/-- The most significant digit is at the first site, as in the D5 chain. -/
def wordIndex (L : ℕ) : Word L ≃ Fin (3 ^ L) :=
  (Equiv.piCongrLeft' (fun _ : Fin L => Spin) Fin.revPerm).trans finFunctionFinEquiv

@[simp] theorem wordIndex_symm_apply (x : Fin (3 ^ L)) (k : Fin L) :
    (wordIndex L).symm x k = digit (n := 2) x k := by
  apply Fin.ext
  simp [wordIndex, digit, Fin.revPerm, show L - (k.val + 1) = L - 1 - k.val by omega]

@[simp] theorem digit_wordIndex (w : Word L) (k : Fin L) :
    digit (n := 2) (wordIndex L w) k = w k := by
  rw [← wordIndex_symm_apply, Equiv.symm_apply_apply]

private def leftSite (i : Fin (n+1)) : Fin (n+2) := i.castSucc
private def rightSite (i : Fin (n+1)) : Fin (n+2) := i.succ

private def agreesOutside (i : Fin (n+1)) (w z : Word (n+2)) : Prop :=
  ∀ k, k ≠ leftSite i → k ≠ rightSite i → w k = z k

local instance (i : Fin (n+1)) (w z : Word (n+2)) : Decidable (agreesOutside i w z) :=
  inferInstanceAs (Decidable (∀ k, k ≠ leftSite i → k ≠ rightSite i → w k = z k))

private theorem agreesOutside_zero (w z : Word (n+2)) :
    agreesOutside 0 w z ↔ Fin.tail (Fin.tail w) = Fin.tail (Fin.tail z) := by
  constructor
  · intro h
    funext j
    exact h j.succ.succ (by simp [leftSite, Fin.ext_iff]) (by simp [rightSite, Fin.ext_iff])
  · intro h k
    refine Fin.cases (fun h₀ _ => (h₀ rfl).elim) (fun j => ?_) k
    refine Fin.cases (fun _ h₁ => (h₁ rfl).elim) (fun l _ _ => ?_) j
    exact congrFun h l

private theorem agreesOutside_succ (j : Fin (n+1)) (w z : Word (n+3)) :
    agreesOutside j.succ w z ↔
      w 0 = z 0 ∧ agreesOutside j (Fin.tail w) (Fin.tail z) := by
  constructor
  · intro h
    refine ⟨h 0 (by intro he; have := congrArg Fin.val he; change 0 = j.val + 1 at this; omega)
      (by intro he; have := congrArg Fin.val he; change 0 = j.val + 1 + 1 at this; omega), ?_⟩
    intro k hl hr
    exact h k.succ (by simpa [leftSite, Fin.ext_iff] using hl)
      (by simpa [rightSite, Fin.ext_iff] using hr)
  · rintro ⟨h₀, h⟩ k
    refine Fin.cases (fun _ _ => h₀) (fun l hl hr => ?_) k
    exact h l (by simpa [leftSite, Fin.ext_iff] using hl)
      (by simpa [rightSite, Fin.ext_iff] using hr)

private theorem prepend_eq_iff (a : Spin) (v : Word L) (z : Word (L+1)) :
    prepend a v = z ↔ a = z 0 ∧ v = Fin.tail z := by
  rw [← Fin.cons_self_tail z]
  exact Fin.cons_inj

private theorem applyPair_single_front (M : Matrix PairSpin PairSpin ℂ) (w z : Word (n+2)) :
    applyPair M 0 (Pi.single z 1) w =
      if agreesOutside 0 w z then M (w 0, Fin.tail w 0) (z 0, Fin.tail z 0) else 0 := by
  have h (b : PairSpin) :
      prepend b.1 (prepend b.2 (Fin.tail (Fin.tail w))) = z ↔
        b = (z 0, Fin.tail z 0) ∧ agreesOutside 0 w z := by
    rw [prepend_eq_iff, prepend_eq_iff, agreesOutside_zero, Prod.ext_iff, and_assoc]
  have ha : applyPair M 0 (Pi.single z 1) w =
      M.mulVec (fun b : PairSpin => (Pi.single z 1 : State (n+2))
        (prepend b.1 (prepend b.2 (Fin.tail (Fin.tail w))))) (w 0, Fin.tail w 0) := by
    cases n <;> rfl
  rw [ha]
  by_cases hout : agreesOutside 0 w z
  · have hv : (fun b : PairSpin => (Pi.single z 1 : State (n+2))
        (prepend b.1 (prepend b.2 (Fin.tail (Fin.tail w))))) =
          Pi.single (z 0, Fin.tail z 0) 1 := by
      funext b
      simp [Pi.single_apply, h, hout]
    simp [hv, hout]
  · have hv : (fun b : PairSpin => (Pi.single z 1 : State (n+2))
        (prepend b.1 (prepend b.2 (Fin.tail (Fin.tail w))))) = 0 := by
      funext b
      simp [h, hout]
    simp [hv, hout]

private theorem applyPair_single (M : Matrix PairSpin PairSpin ℂ) (i : Fin (n+1))
    (w z : Word (n+2)) :
    applyPair M i (Pi.single z 1) w =
      if agreesOutside i w z then
        M (w (leftSite i), w (rightSite i)) (z (leftSite i), z (rightSite i)) else 0 := by
  induction n with
  | zero =>
    have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
    subst i
    exact applyPair_single_front M w z
  | succ n ih =>
    refine Fin.cases (applyPair_single_front M w z) (fun j => ?_) i
    change applyPair M j (sectionAt (w 0) (Pi.single z 1)) (Fin.tail w) = _
    simp only [agreesOutside_succ]
    by_cases h₀ : w 0 = z 0
    · have hv : sectionAt (w 0) (Pi.single z (1 : ℂ)) = Pi.single (Fin.tail z) 1 := by
        funext b
        simp [sectionAt, Pi.single_apply, prepend_eq_iff, h₀]
      rw [hv, ih]
      simp only [h₀, true_and]
      rfl
    · have hv : sectionAt (w 0) (Pi.single z (1 : ℂ)) = 0 := by
        funext b
        simp [sectionAt, prepend_eq_iff, h₀]
      have hz {m : ℕ} (k : Fin (m+1)) (u : Word (m+2)) :
          applyPair M k 0 u = 0 := by
        induction m with
        | zero => simp [applyPair, Matrix.mulVec, dotProduct]
        | succ m hz => refine Fin.cases (by simp [applyPair, Matrix.mulVec, dotProduct]) (fun k => hz k (Fin.tail u)) k
      simp [hv, h₀, hz]

/-- Every column of the D5 bond matrix is the word operator on the corresponding basis vector. -/
theorem siteOperator_apply_eq (M : Matrix PairSpin PairSpin ℂ) (i : Fin (n+1))
    (w z : Word (n+2)) :
    siteOperator (n := 2) (N := n+2) i M (wordIndex _ w) (wordIndex _ z) =
      applyPair M i (Pi.single z 1) w := by
  rw [applyPair_single]
  simp only [siteOperator, digit_wordIndex]
  rfl


end SourceRepresentation
end
end FN27269

end

section

namespace Trureturing.Quantum
namespace FerydouniNachtergaeleLinearSlopes

noncomputable section
open scoped BigOperators InnerProductSpace
open Filter Matrix

abbrev PairIndex := Fin 3 × Fin 3
abbrev ChainIndex (L : ℕ) := Fin (3 ^ L)
abbrev ChainSpace (L : ℕ) := EuclideanSpace ℂ (ChainIndex L)

/-- The unnormalized spin-1 singlet in the basis (-1,0,1). -/
def singlet (p : PairIndex) : ℂ :=
  if p.1.val + p.2.val = 2 then (-1 : ℂ) ^ p.1.val else 0

def pairP0 : Matrix PairIndex PairIndex ℂ :=
  (1 / 3 : ℂ) • vecMulVec singlet (star singlet)

def pairSwap : Matrix PairIndex PairIndex ℂ :=
  fun p q => if p = (q.2, q.1) then 1 else 0

/-- The orthogonal projector onto total spin 1, the eigenvalue-2 space of the pair Casimir. -/
def pairP1 : Matrix PairIndex PairIndex ℂ :=
  let E := Module.End.eigenspace (Matrix.toEuclideanLin FN27269.pairCasimir) (2 : ℂ)
  Matrix.toEuclideanLin.symm E.starProjection.toLinearMap

private theorem pairP0_hermitian : pairP0.IsHermitian := by
  unfold pairP0
  apply Matrix.IsHermitian.smul
  · simp [Matrix.IsHermitian]
  · simp [IsSelfAdjoint]

private theorem pairP1_hermitian : pairP1.IsHermitian := by
  apply Matrix.isSymmetric_toEuclideanLin_iff.mp
  unfold pairP1
  rw [LinearEquiv.apply_symm_apply]
  exact Submodule.starProjection_isSymmetric _

abbrev bondOperator (L : ℕ) (i : Fin (L - 1))
    (P : Matrix PairIndex PairIndex ℂ) : Matrix (ChainIndex L) (ChainIndex L) ℂ :=
  D5.S3.Quantum.SpinChains.QuantumGroupChainRealSpectrumRefutation.siteOperator i P

private theorem bond_hermitian (L : ℕ) (i : Fin (L - 1))
    (P : Matrix PairIndex PairIndex ℂ) (hP : P.IsHermitian) :
    (bondOperator L i P).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro x y
  unfold bondOperator
    D5.S3.Quantum.SpinChains.QuantumGroupChainRealSpectrumRefutation.siteOperator
  have hc : (∀ k : Fin L, k ≠ ⟨i.val, by omega⟩ → k ≠ ⟨i.val + 1, by omega⟩ →
      D5.S3.Quantum.SpinChains.QuantumGroupChainRealSpectrumRefutation.digit y k =
        D5.S3.Quantum.SpinChains.QuantumGroupChainRealSpectrumRefutation.digit x k) ↔
    (∀ k : Fin L, k ≠ ⟨i.val, by omega⟩ → k ≠ ⟨i.val + 1, by omega⟩ →
      D5.S3.Quantum.SpinChains.QuantumGroupChainRealSpectrumRefutation.digit x k =
        D5.S3.Quantum.SpinChains.QuantumGroupChainRealSpectrumRefutation.digit y k) := by
    constructor <;> intro h k h₁ h₂ <;> exact (h k h₁ h₂).symm
  simp only [hc]
  split_ifs
  · exact hP.apply _ _
  · simp

/-- Open boundary: the bonds are exactly i=0,...,L-2. -/
def hamiltonian (L : ℕ) (ε : ℝ) : Matrix (ChainIndex L) (ChainIndex L) ℂ :=
  ∑ i : Fin (L - 1), (bondOperator L i pairP0 - (ε : ℂ) • bondOperator L i pairP1)

private theorem hamiltonian_hermitian (L : ℕ) (ε : ℝ) :
    (hamiltonian L ε).IsHermitian := by
  unfold hamiltonian
  apply isSelfAdjoint_sum
  intro i hi
  exact (bond_hermitian L i pairP0 pairP0_hermitian).sub
    ((bond_hermitian L i pairP1 pairP1_hermitian).smul (by simp [IsSelfAdjoint]))

/-- Increasing eigenvalue order, with multiplicity and zero-based indices. -/
def eigenvaluesIncreasing (L : ℕ) (ε : ℝ) (k : Fin (3 ^ L)) : ℝ :=
  (hamiltonian_hermitian L ε).eigenvalues₀
    (Fin.cast (by simp [ChainIndex]) (Fin.rev k))

/-- The fallback is excluded at the two indices used in the claim. -/
def orderedEigenvalue (L : ℕ) (ε : ℝ) (k : ℕ) : ℝ :=
  if hk : k < 3 ^ L then eigenvaluesIncreasing L ε ⟨k, hk⟩ else 0

def groundDimension (L : ℕ) : ℕ :=
  Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (hamiltonian L 0)))

def zeta (ε : ℝ) (L : ℕ) : ℝ :=
  orderedEigenvalue L ε (groundDimension L) -
    orderedEigenvalue L ε (groundDimension L - 1)

def slopeQuotient (L : ℕ) (ε : ℝ) : ℝ := (zeta ε L - zeta 0 L) / ε

def muPlus (L : ℕ) : ℝ := limUnder (nhdsWithin 0 (Set.Ioi 0)) (slopeQuotient L)
def muMinus (L : ℕ) : ℝ := limUnder (nhdsWithin 0 (Set.Iio 0)) (slopeQuotient L)

def hasSourceSlopes (L : ℕ) : Prop :=
  Tendsto (slopeQuotient L) (nhdsWithin 0 (Set.Ioi 0)) (nhds (muPlus L)) ∧
  Tendsto (slopeQuotient L) (nhdsWithin 0 (Set.Iio 0)) (nhds (muMinus L))

/-- Strong settlement of the source's open-boundary linear-growth assertion. -/
def claim : Prop :=
  (∀ L : ℕ, 2 ≤ L →
    0 < groundDimension L ∧ groundDimension L < 3 ^ L ∧ hasSourceSlopes L) ∧
  ∃ a : ℝ, 1 / 2 ≤ a ∧ a ≤ 1 ∧
    Tendsto (fun L : ℕ => muPlus L / (L : ℝ)) atTop (nhds (-a)) ∧
    Tendsto (fun L : ℕ => muMinus L / (L : ℝ)) atTop (nhds a)


open FN27269.SourceRepresentation (wordIndex siteOperator_apply_eq)

private theorem pairP0_eq : pairP0 = FN27269.singletMatrix := by
  ext a b
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨b₁, b₂⟩ := b
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
    norm_num [pairP0, FN27269.singletMatrix, singlet, FN27269.cup,
      Matrix.vecMulVec, div_eq_mul_inv, mul_comm]

private theorem pairP1_eq : pairP1 = FN27269.tripletMatrix := by
  let swapProjection : Matrix PairIndex PairIndex ℂ := (1 / 2 : ℂ) • (1 - pairSwap)
  have hmatrix : swapProjection = FN27269.tripletMatrix := by
    ext a b
    simp only [swapProjection, FN27269.tripletMatrix, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.one_apply, smul_eq_mul, pairSwap, Prod.swap]
    ring
  rw [← hmatrix]
  have hproj : swapProjection.IsHermitian := by
    have hs : pairSwap.IsHermitian := by
      apply Matrix.IsHermitian.ext
      intro p q
      have hh : (q = (p.2, p.1)) ↔ (p = (q.2, q.1)) := by
        constructor <;> intro h <;> rcases p with ⟨p₁,p₂⟩ <;> rcases q with ⟨q₁,q₂⟩ <;>
          simp_all only [Prod.mk.injEq]
      simp [pairSwap, hh]
    exact (Matrix.isHermitian_one.sub hs).smul (by simp [IsSelfAdjoint])
  let E := Module.End.eigenspace (Matrix.toEuclideanLin FN27269.pairCasimir) (2 : ℂ)
  let T := Matrix.toEuclideanLin swapProjection
  have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hproj
  have hfix (v : EuclideanSpace ℂ PairIndex) : v ∈ E ↔ T v = v := by
    rw [Module.End.mem_eigenspace_iff]
    change (WithLp.toLp 2 (FN27269.pairCasimir.mulVec (WithLp.ofLp v)) =
        WithLp.toLp 2 ((2 : ℂ) • WithLp.ofLp v)) ↔
      (WithLp.toLp 2 (swapProjection.mulVec (WithLp.ofLp v)) = WithLp.toLp 2 (WithLp.ofLp v))
    simpa only [(WithLp.toLp_injective 2).eq_iff, hmatrix] using
      FN27269.pairCasimir_two_iff (WithLp.ofLp v)
  have hodd (v : EuclideanSpace ℂ PairIndex) (a : PairIndex) :
      WithLp.ofLp (T v) a = (WithLp.ofLp v a - WithLp.ofLp v a.swap) / 2 := by
    change (swapProjection.mulVec (WithLp.ofLp v)) a = _
    rw [hmatrix, FN27269.tripletMatrix_mulVec, FN27269.pairSwapAction]
  apply Matrix.toEuclideanLin.injective
  change Matrix.toEuclideanLin (Matrix.toEuclideanLin.symm E.starProjection.toLinearMap) = T
  rw [LinearEquiv.apply_symm_apply]
  ext v : 1
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ((hfix (T v)).2 ?_) ?_
  · apply (WithLp.equiv 2 (PairIndex → ℂ)).injective
    funext a
    change WithLp.ofLp (T (T v)) a = WithLp.ofLp (T v) a
    rw [hodd (T v) a, hodd v a, hodd v a.swap, Prod.swap_swap]
    ring
  · intro w hw
    change inner ℂ (v - T v) w = 0
    rw [inner_sub_left, hsym v w, (hfix w).1 hw, sub_self]

/-- The magnetic-word coefficients in the issue's base-three order. -/
private def stateIndex (L : ℕ) : FN27269.Hilbert L ≃ₗ[ℂ] (ChainIndex L → ℂ) :=
  (WithLp.linearEquiv 2 ℂ (FN27269.State L)).trans
    (LinearEquiv.funCongrLeft ℂ ℂ (wordIndex L).symm)

private theorem stateIndex_symm_single (z : ChainIndex L) :
    (stateIndex L).symm (Pi.single z 1) =
      WithLp.toLp 2 (Pi.single ((wordIndex L).symm z) 1 : FN27269.State L) := by
  apply (WithLp.equiv 2 (FN27269.State L)).injective
  funext w
  change (Pi.single z 1 : ChainIndex L → ℂ) (wordIndex L w) = _
  simp [Pi.single_apply, ← Equiv.eq_symm_apply]

private theorem hamiltonian_toLin (n : ℕ) (ε : ℝ) :
    Matrix.toLin' (hamiltonian (n+2) ε) = (stateIndex (n+2)).conj (FN27269.openPerturbed n ε) := by
  apply LinearMap.toMatrix'.injective
  rw [LinearMap.toMatrix'_toLin']
  ext x y
  rw [LinearMap.toMatrix'_apply, LinearEquiv.conj_apply_apply, stateIndex_symm_single]
  change hamiltonian (n+2) ε x y =
    WithLp.ofLp (FN27269.openPerturbed n ε
      (WithLp.toLp 2 (Pi.single ((wordIndex (n+2)).symm y) 1 : FN27269.State (n+2))))
      ((wordIndex (n+2)).symm x)
  rw [FN27269.openPerturbed_apply]
  simp only [hamiltonian, pairP0_eq, pairP1_eq, Matrix.sum_apply, Matrix.sub_apply,
    Matrix.smul_apply, Finset.sum_apply, Pi.sub_apply, Pi.smul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h (M : Matrix PairIndex PairIndex ℂ) :
      bondOperator (n+2) i M x y =
        FN27269.applyPair M i (Pi.single ((wordIndex (n+2)).symm y) 1)
          ((wordIndex (n+2)).symm x) := by
    simpa only [Equiv.apply_symm_apply] using
      siteOperator_apply_eq M i ((wordIndex (n+2)).symm x) ((wordIndex (n+2)).symm y)
  rw [h, h]

private theorem groundDimension_eq (n : ℕ) :
    groundDimension (n+2) = FN27269.groundDimension n := by
  rw [groundDimension, hamiltonian_toLin, FN27269.groundDimension,
    ← FN27269.singletHamiltonian_ker]
  have hzero : FN27269.openPerturbed n 0 = FN27269.singletHamiltonian n := by
    simp [FN27269.openPerturbed]
  rw [hzero]
  let e := stateIndex (n+2)
  have hker : (e.conj (FN27269.singletHamiltonian n)).ker =
      (FN27269.singletHamiltonian n).ker.map e.toLinearMap := by
    ext v
    simp [LinearMap.mem_ker, LinearEquiv.conj_apply_apply, Submodule.mem_map_equiv]
  rw [hker, LinearEquiv.finrank_map_eq]

private theorem eigenvaluesIncreasing_eq (n : ℕ) (ε : ℝ) (k : ChainIndex (n+2)) :
    eigenvaluesIncreasing (n+2) ε k = FN27269.eigenvalueIncreasing n ε k := by
  let A := hamiltonian (n+2) ε
  have hA : A.IsHermitian := hamiltonian_hermitian (n+2) ε
  let hSym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hpoly : (Matrix.toEuclideanLin A).charpoly = (FN27269.openPerturbed n ε).charpoly := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.charpoly_toLin,
      ← Matrix.charpoly_toLin' A]
    change (Matrix.toLin' (hamiltonian (n+2) ε)).charpoly = _
    rw [hamiltonian_toLin, LinearEquiv.charpoly_conj]
  have hd : Module.finrank ℂ (ChainSpace (n+2)) = 3 ^ (n+2) := by simp [ChainSpace, ChainIndex]
  have hw : Module.finrank ℂ (FN27269.Hilbert (n+2)) = 3 ^ (n+2) := by simp [FN27269.Hilbert]
  have heq := (hSym.eigenvalues_eq_eigenvalues_iff hd (FN27269.openPerturbed_symmetric n ε) hw).2 hpoly
  have he (m : ℕ) (hf : Module.finrank ℂ (ChainSpace (n+2)) = m)
      (hm : m = 3 ^ (n+2)) :
      hSym.eigenvalues hf (Fin.cast hm.symm (Fin.rev k)) =
        (FN27269.openPerturbed_symmetric n ε).eigenvalues hw (Fin.rev k) := by
    subst hm
    simpa only [Fin.cast_eq_self] using congrFun heq (Fin.rev k)
  exact he _ _ (Fintype.card_fin _)

private theorem orderedEigenvalue_eq (n : ℕ) (ε : ℝ) (k : ℕ) :
    orderedEigenvalue (n+2) ε k = FN27269.eigenvalueAt n ε k := by
  simp [orderedEigenvalue, FN27269.eigenvalueAt, eigenvaluesIncreasing_eq]

private theorem slopeQuotient_eq (L : ℕ) (hL : 2 ≤ L) :
    slopeQuotient L = FN27269.lengthSlopeQuotient L := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hL
  rw [Nat.add_comm 2 n]
  funext ε
  simp only [slopeQuotient, zeta, FN27269.lengthSlopeQuotient, Nat.add_sub_cancel,
    FN27269.sourceSlopeQuotient, FN27269.gapSlopeQuotient, FN27269.upperEndpoint,
    FN27269.lowerEndpoint, orderedEigenvalue_eq, groundDimension_eq]

private theorem muPlus_eq (L : ℕ) (hL : 2 ≤ L) : muPlus L = FN27269.lengthMuPlus L := by
  simp only [muPlus, FN27269.lengthMuPlus, slopeQuotient_eq L hL]

private theorem muMinus_eq (L : ℕ) (hL : 2 ≤ L) : muMinus L = FN27269.lengthMuMinus L := by
  simp only [muMinus, FN27269.lengthMuMinus, slopeQuotient_eq L hL]

theorem result : claim := by
  obtain ⟨hslopes, _, a, ha, hp, hm⟩ := FN27269.length_signed_slopes_result
  constructor
  · intro L hL
    have hd : groundDimension L = FN27269.groundDimension (L-2) := by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hL
      simpa only [Nat.add_comm 2 n, Nat.add_sub_cancel] using groundDimension_eq n
    simpa only [hd, hasSourceSlopes, slopeQuotient_eq L hL, muPlus_eq L hL, muMinus_eq L hL]
      using hslopes L hL
  · refine ⟨a, ha.1, ha.2, hp.congr' ?_, hm.congr' ?_⟩
    · filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with L hL
      rw [muPlus_eq L hL]
    · filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with L hL
      rw [muMinus_eq L hL]

end
end FerydouniNachtergaeleLinearSlopes
end Trureturing.Quantum

end
