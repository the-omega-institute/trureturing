/- GID: D5/S3/Quantum/Recovery/Repetition/SyndromeParityReconstruction
   generality: G
   mirror-B: D5/B/S3/Quantum/Recovery/Repetition/SyndromeParityReconstruction
   mirror-E: none(waiver:finite-algebraic-proof)
   anchors: []
   utility: none
   digest: Exact stochastic reconstruction of the repetition syndrome from its measured parity. -/

import D5.S3.Quantum.Recovery.Repetition.SyndromeContrast
import D5.S3.Estimation.DecisionRisk.DescentDefectBounds
import D5.S3.Estimation.DecisionRisk.FiniteBinaryRecovery

/-!
# Exact reconstruction from one measured parity

For nonzero logical contrast, the two logical X eigenstates force the
decoder to be uniform on each parity class. The independent sign law
then determines exactly which rotation tuples allow reconstruction.
-/

noncomputable section
open Finset
open scoped BigOperators Matrix symmDiff ComplexOrder

namespace D5.S3.Quantum.Recovery.Repetition.SyndromeParityReconstruction

open Round SyndromeContrast
open D5.S3.Estimation.DecisionRisk.DescentDefectBounds (IsRowStochastic)
open D5.S3.Divergence.ClassicalDPI (channelOutput)

set_option autoImplicit false

private def parity {m : ℕ} (s : Syndrome m) : Bool := decide (chi s = -1)

private def bin {A : Type*} [Fintype A] (tag : A → Bool) (b : Bool) : Finset A :=
  univ.filter fun s => tag s = b

private theorem sum_bins {A : Type*} [Fintype A] (tag : A → Bool) (μ : A → ℝ) :
    (∑ s ∈ bin tag false, μ s) + (∑ s ∈ bin tag true, μ s) = ∑ s, μ s := by
  classical
  rw [← sum_union]
  · congr 1
    ext s
    cases h : tag s <;> simp [bin, h]
  · rw [disjoint_left]
    simp [bin]

private theorem card_pos_bin {A : Type*} [Fintype A] (tag : A → Bool)
    (ht : Function.Surjective tag) (b : Bool) : (0 : ℝ) < (bin tag b).card := by
  obtain ⟨s, hs⟩ := ht b
  exact_mod_cast card_pos.mpr ⟨s, by simp [bin, hs]⟩

private theorem forced_support {A : Type*} [Fintype A] (tag : A → Bool)
    (ht : Function.Surjective tag) (K : Bool → A → ℝ) (hK : IsRowStochastic K)
    (hcontrast : ∀ s, ((bin tag false).card : ℝ) * K false s -
      ((bin tag true).card : ℝ) * K true s = if tag s then -1 else 1) :
    ∀ b s, K b s = if tag s = b then (1 : ℝ) / (bin tag b).card else 0 := by
  classical
  intro b
  let B := bin tag b
  let d : ℝ := B.card
  have hd : 0 < d := card_pos_bin tag ht b
  have lower (s : A) (hs : s ∈ B) : 0 ≤ d * K b s - 1 := by
    have hs' : tag s = b := (mem_filter.mp hs).2
    have hh := hcontrast s
    cases b
    · simp only [hs', Bool.false_eq_true, ↓reduceIte] at hh
      exact sub_nonneg.mpr (by
        linarith [mul_nonneg (card_pos_bin tag ht true).le (hK.1 true s)] :
        1 ≤ (bin tag false).card * K false s)
    · simp only [hs', ↓reduceIte] at hh
      exact sub_nonneg.mpr (by
        linarith [mul_nonneg (card_pos_bin tag ht false).le (hK.1 false s)] :
        1 ≤ (bin tag true).card * K true s)
  have hmass : ∑ s ∈ B, K b s ≤ 1 := by
    rw [← hK.2 b]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ B) (fun s _ _ => hK.1 b s)
  have hsum : ∑ s ∈ B, (d * K b s - 1) = 0 := by
    apply le_antisymm _ (sum_nonneg lower)
    rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
    change d * (∑ s ∈ B, K b s) - d ≤ 0
    nlinarith [mul_le_mul_of_nonneg_left hmass hd.le]
  have inside (s : A) (hs : s ∈ B) : K b s = 1 / d := by
    have hz := (sum_eq_zero_iff_of_nonneg lower).mp hsum s hs
    exact (eq_div_iff hd.ne').mpr (by linarith [hz, mul_comm d (K b s)])
  have hBin : ∑ s ∈ B, K b s = 1 := by
    rw [sum_congr rfl inside, sum_const, nsmul_eq_mul]
    change d * (1 / d) = 1
    field_simp
  have hOther : ∑ s ∈ bin tag (!b), K b s = 0 := by
    have h := sum_bins tag (K b)
    have hfull := hK.2 b
    change (∑ s ∈ bin tag b, K b s) = 1 at hBin
    cases b <;> simp only [Bool.not_false, Bool.not_true] <;>
      linarith
  intro s
  by_cases hs : tag s = b
  · simp only [hs, ↓reduceIte]
    exact inside s (by simp [B, bin, hs])
  · simp only [hs, ↓reduceIte]
    have hother : tag s = !b := by cases b <;> cases h : tag s <;> simp_all
    exact (sum_eq_zero_iff_of_nonneg (fun t _ => hK.1 b t)).mp hOther s
      (by simp [bin, hother])

private def flatKernel {A : Type*} [Fintype A] (tag : A → Bool) (b : Bool) (s : A) : ℝ :=
  if tag s = b then (1 : ℝ) / (bin tag b).card else 0

private theorem flatKernel_stochastic {A : Type*} [Fintype A] (tag : A → Bool)
    (ht : Function.Surjective tag) : IsRowStochastic (flatKernel tag) := by
  constructor
  · intro b s
    unfold flatKernel
    split <;> positivity
  · intro b
    unfold flatKernel
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    change ((bin tag b).card : ℝ) * (1 / (bin tag b).card) = 1
    have h := (card_pos_bin tag ht b).ne'
    field_simp

private theorem flatKernel_recovers {A : Type*} [Fintype A] (tag : A → Bool)
    (ht : Function.Surjective tag) (μ : A → ℝ)
    (hflat : ∀ s t, tag s = tag t → μ s = μ t) (s : A) :
    channelOutput (flatKernel tag) (fun b => ∑ t ∈ bin tag b, μ t) s = μ s := by
  classical
  have havg : ∑ t ∈ bin tag (tag s), μ t = (bin tag (tag s)).card * μ s := by
    calc
      _ = ∑ _t ∈ bin tag (tag s), μ s :=
        sum_congr rfl fun t ht => hflat t s ((mem_filter.mp ht).2)
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  unfold channelOutput flatKernel
  rw [show (∑ b : Bool, (∑ t ∈ bin tag b, μ t) *
      (if tag s = b then (1 : ℝ) / (bin tag b).card else 0)) =
      (∑ t ∈ bin tag (tag s), μ t) * (1 / (bin tag (tag s)).card) by
    have univBool : (univ : Finset Bool) = {false, true} := by decide
    cases tag s <;> simp [univBool]]
  rw [havg]
  have h := (card_pos_bin tag ht (tag s)).ne'
  field_simp

/-- One stochastic map from the observed parity reconstructs the full Born
mass at every physical logical input. -/
def CanReconstruct {m : ℕ} (θ : Fin (m + 1) → ℝ) : Prop :=
  ∃ K : Bool → Syndrome m → ℝ, IsRowStochastic K ∧
    ∀ ρ : Matrix (Fin 2) (Fin 2) ℂ, ρ.PosSemidef → ρ.trace = 1 → ∀ s,
      channelOutput K (chiLaw (bornLaw θ ρ)) s = bornLaw θ ρ s

private theorem chi_sign {m : ℕ} (h : Even (m + 1)) (s : Syndrome m) :
    chi s = if parity s then -1 else 1 := by
  obtain ⟨E, rfl⟩ := Round.checks_surjective m s
  rw [chi_at_word h E]
  rcases Nat.even_or_odd E.card with hE | hE
  · simp [parity, chi_at_word h E, hE.neg_one_pow]
  · simp [parity, chi_at_word h E, hE.neg_one_pow]

private theorem parity_surjective {m : ℕ} (h : Even (m + 1)) :
    Function.Surjective (parity (m := m)) := by
  intro b
  cases b
  · refine ⟨checks ∅, ?_⟩
    norm_num [parity, chi_at_word h]
  · refine ⟨checks {0}, ?_⟩
    norm_num [parity, chi_at_word h]

private def contrastScale {m : ℕ} (θ : Fin (m + 1) → ℝ) : ℝ :=
  ((-1 : ℝ) ^ ((m + 1) / 2) / 2 ^ m) * ∏ j, Real.sin (θ j)

private theorem bornLaw_affine {m : ℕ} (h : Even (m + 1)) (θ : Fin (m + 1) → ℝ)
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) (hρ : ρ.trace = 1) (s : Syndrome m) :
    bornLaw θ ρ s = baseline θ s + (if parity s then -1 else 1) *
      contrastScale θ * logicalX ρ := by
  rw [born_law_even h θ ρ hρ, chi_sign h s]
  unfold contrastScale
  ring

private def testState (b : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  let v : Fin 2 → ℂ := ![1, if b then -1 else 1]
  (1 / 2 : ℝ) • Matrix.vecMulVec v (star v)

private theorem testState_psd (b : Bool) : (testState b).PosSemidef := by
  exact (Matrix.posSemidef_vecMulVec_self_star _).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)

private theorem testState_trace (b : Bool) : (testState b).trace = 1 := by
  cases b <;> norm_num [testState, Matrix.trace, Fin.sum_univ_two, Matrix.vecMulVec]

private theorem testState_logicalX (b : Bool) :
    logicalX (testState b) = if b then -1 else 1 := by
  cases b <;> norm_num [testState, logicalX, Matrix.vecMulVec]

private theorem chiLaw_affine {m : ℕ} (h : Even (m + 1)) (θ : Fin (m + 1) → ℝ)
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) (hρ : ρ.trace = 1) (b : Bool) :
    chiLaw (bornLaw θ ρ) b = chiLaw (baseline θ) b +
      (bin (parity (m := m)) b).card * (if b then -1 else 1) *
        contrastScale θ * logicalX ρ := by
  change ∑ s ∈ bin parity b, bornLaw θ ρ s = _
  simp_rw [bornLaw_affine h θ ρ hρ]
  rw [sum_add_distrib]
  congr 1
  rw [sum_congr rfl (fun s hs => by rw [(mem_filter.mp hs).2]),
    sum_const, nsmul_eq_mul]
  ring

private theorem baseline_flat_of_reconstruction {m : ℕ} (h : Even (m + 1))
    (θ : Fin (m + 1) → ℝ) (hc : contrastScale θ ≠ 0) (hR : CanReconstruct θ) :
    ∀ s t, parity s = parity t → baseline θ s = baseline θ t := by
  obtain ⟨K, hK, hrec⟩ := hR
  have hEq (b : Bool) (s : Syndrome m) :=
    hrec (testState b) (testState_psd b) (testState_trace b) s
  have hcontrast (s : Syndrome m) :
      ((bin (parity (m := m)) false).card : ℝ) * K false s -
      ((bin (parity (m := m)) true).card : ℝ) * K true s = if parity s then -1 else 1 := by
    have hf := hEq false s
    have ht := hEq true s
    have univBool : (univ : Finset Bool) = {false, true} := by decide
    simp only [channelOutput, univBool, sum_insert (by decide : false ∉ ({true} : Finset Bool)),
      sum_singleton, chiLaw_affine h θ _ (testState_trace _),
      bornLaw_affine h θ _ (testState_trace _), testState_logicalX,
      Bool.false_eq_true, ↓reduceIte, mul_one, mul_neg_one] at hf ht
    have hz : (((bin (parity (m := m)) false).card : ℝ) * K false s -
        ((bin (parity (m := m)) true).card : ℝ) * K true s - (if parity s then -1 else 1)) *
        contrastScale θ = 0 := by linear_combination (hf - ht) / 2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hc)
  have hk := forced_support parity (parity_surjective h) K hK hcontrast
  have hb (s : Syndrome m) : baseline θ s = channelOutput (flatKernel parity)
      (chiLaw (baseline θ)) s := by
    have hf := hEq false s
    have ht := hEq true s
    have univBool : (univ : Finset Bool) = {false, true} := by decide
    simp only [channelOutput, univBool, sum_insert (by decide : false ∉ ({true} : Finset Bool)),
      sum_singleton, chiLaw_affine h θ _ (testState_trace _),
      bornLaw_affine h θ _ (testState_trace _), testState_logicalX,
      Bool.false_eq_true, ↓reduceIte, mul_one, mul_neg_one] at hf ht
    simp only [channelOutput, univBool, sum_insert (by decide : false ∉ ({true} : Finset Bool)),
      sum_singleton, flatKernel, ← hk]
    linear_combination -(hf + ht) / 2
  intro s t hst
  rw [hb s, hb t]
  exact sum_congr rfl (fun b _ => by simp [flatKernel, hst])

private theorem reconstruct_of_baseline_flat {m : ℕ} (h : Even (m + 1))
    (θ : Fin (m + 1) → ℝ)
    (hflat : ∀ s t, parity s = parity t → baseline θ s = baseline θ t) :
    CanReconstruct θ := by
  refine ⟨flatKernel parity, flatKernel_stochastic parity (parity_surjective h), ?_⟩
  intro ρ _ hρ s
  apply flatKernel_recovers parity (parity_surjective h)
  intro u v huv
  rw [bornLaw_affine h θ ρ hρ u, bornLaw_affine h θ ρ hρ v, hflat u v huv, huv]

private theorem baseline_total {m : ℕ} (θ : Fin (m + 1) → ℝ) :
    ∑ s, baseline θ s = 1 := by
  unfold baseline
  rw [sum_fiberwise_of_maps_to (fun _ _ => mem_univ _)]
  simpa [Round.endpointCharacter] using
    Round.weighted_character (fun j => Real.cos (θ j)) ∅

private theorem baseline_nonneg {m : ℕ} (θ : Fin (m + 1) → ℝ) (s : Syndrome m) :
    0 ≤ baseline θ s := by
  apply sum_nonneg
  intro E _
  apply prod_nonneg
  intro j _
  have hp := Real.cos_le_one (θ j)
  have hn := Real.neg_one_le_cos (θ j)
  by_cases hj : j ∈ E <;> simp only [hj, ↓reduceIte] <;> linarith

private theorem reconstruct_of_zero {m : ℕ} (h : Even (m + 1)) (θ : Fin (m + 1) → ℝ)
    (hc : contrastScale θ = 0) : CanReconstruct θ := by
  refine ⟨fun _ => baseline θ, ⟨fun _ s => baseline_nonneg θ s, fun _ => baseline_total θ⟩, ?_⟩
  intro ρ _ hρ s
  have hEq : bornLaw θ ρ = baseline θ := by
    funext t
    simp [bornLaw_affine h θ ρ hρ, hc]
  rw [hEq]
  unfold channelOutput
  rw [← sum_mul]
  have hsum : (∑ b : Bool, chiLaw (baseline θ) b) = 1 := by
    unfold chiLaw
    rw [sum_fiberwise_of_maps_to (fun _ _ => mem_univ _), baseline_total]
  rw [hsum, one_mul]

private theorem baseline_flat_of_one_cosine {m : ℕ} (θ : Fin (m + 1) → ℝ)
    (hcos : ∀ i j, i ≠ j → Real.cos (θ i) * Real.cos (θ j) = 0) :
    ∀ s t, baseline θ s = baseline θ t := by
  classical
  let a (j : Fin (m + 1)) := Real.cos (θ j)
  have hpick : ∃ i : Fin (m + 1), ∀ j, j ≠ i → a j = 0 := by
    by_cases hn : ∃ i, a i ≠ 0
    · obtain ⟨i, hi⟩ := hn
      exact ⟨i, fun j hj => (mul_eq_zero.mp (hcos i j hj.symm)).resolve_left hi⟩
    · push Not at hn
      exact ⟨0, fun j _ => hn j⟩
  obtain ⟨i, hi⟩ := hpick
  have factor (E : Finset (Fin (m + 1))) : weight a E =
      (1 / 2 : ℝ) ^ (m + 1) * (1 + if i ∈ E then -a i else a i) := by
    unfold weight
    simp_rw [div_eq_mul_inv]
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, mul_comm]
    rw [prod_eq_single i (fun j _ hj => by simp [hi j hj]) (by simp)]
    norm_num
  have hall (s : Syndrome m) : baseline θ s = 2 * (1 / 2 : ℝ) ^ (m + 1) := by
    obtain ⟨E, rfl⟩ := Round.checks_surjective m s
    rw [baseline_at_word]
    change weight a E + weight a Eᶜ = _
    rw [factor, factor]
    by_cases he : i ∈ E <;> simp [he] <;> ring
  intro s t
  rw [hall, hall]

/-- At length two the only measured check is the parity readout. -/
theorem reconstruct_length_two (θ : Fin 2 → ℝ) : CanReconstruct θ := by
  have he : Even (1 + 1) := by decide
  apply reconstruct_of_baseline_flat he
  intro s t hst
  have hχ : chi s = chi t := by rw [chi_sign he s, chi_sign he t, hst]
  have hs (u : Syndrome 1) : chi u = if u 0 then -1 else 1 := by
    unfold chi
    rw [Fin.prod_univ_one]
    rfl
  rw [hs, hs] at hχ
  have hbit : s 0 = t 0 := by
    let sign (b : Bool) : ℝ := if b then -1 else 1
    have hinj : Function.Injective sign := by
      intro a b hab
      cases a <;> cases b <;> first | rfl | norm_num [sign] at hab
    exact hinj hχ
  rw [show s = t by funext j; fin_cases j; exact hbit]

private theorem parity_flip_two {m : ℕ} (h : Even (m + 1))
    (E : Finset (Fin (m + 1))) {i k : Fin (m + 1)} (hik : i ≠ k) :
    parity (checks ({i, k} ∆ E)) = parity (checks E) := by
  have hcard : ({i, k} : Finset (Fin (m + 1))).card = 2 := by simp [hik]
  have hs : ({i, k} ∆ E : Finset (Fin (m + 1))).card + 2 * ({i, k} ∩ E).card =
      2 + E.card := by
    rw [symmDiff_def, sup_eq_union, card_union_of_disjoint disjoint_sdiff_sdiff]
    have hleft := card_sdiff_add_card_inter ({i, k} : Finset (Fin (m + 1))) E
    have hright := card_sdiff_add_card_inter E ({i, k} : Finset (Fin (m + 1)))
    rw [inter_comm E] at hright
    omega
  have hp : ∀ n : ℕ, (-1 : ℝ) ^ n = if n % 2 = 0 then 1 else -1 := by
    intro n
    rcases Nat.even_or_odd n with hn | hn
    · rw [hn.neg_one_pow]
      have ⟨t, ht⟩ := hn
      have hm : n % 2 = 0 := by omega
      simp [hm]
    · rw [hn.neg_one_pow]
      have ⟨t, ht⟩ := hn
      have hm : n % 2 ≠ 0 := by omega
      simp [hm]
  unfold parity
  rw [chi_at_word h, chi_at_word h, hp, hp]
  rw [show ({i, k} ∆ E : Finset (Fin (m + 1))).card % 2 = E.card % 2 by omega]

private theorem pair_sign_compl {m : ℕ} (E : Finset (Fin (m + 1))) (i j : Fin (m + 1)) :
    Round.siteSign Eᶜ i * Round.siteSign Eᶜ j = Round.siteSign E i * Round.siteSign E j := by
  by_cases hi : i ∈ E <;> by_cases hj : j ∈ E <;> norm_num [Round.siteSign, hi, hj]

private theorem pair_sign_flip {m : ℕ} (E : Finset (Fin (m + 1)))
    {i j k : Fin (m + 1)} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Round.siteSign ({i, k} ∆ E) i * Round.siteSign ({i, k} ∆ E) j =
      -(Round.siteSign E i * Round.siteSign E j) := by
  by_cases hi : i ∈ E <;> by_cases hj : j ∈ E <;>
    norm_num [Round.siteSign, mem_symmDiff, hi, hj, hij.symm, hik, hjk]

private theorem cosine_pairs_zero {m : ℕ} (h : Even (m + 1)) (hn : 4 ≤ m + 1)
    (θ : Fin (m + 1) → ℝ)
    (hflat : ∀ s t, parity s = parity t → baseline θ s = baseline θ t) :
    ∀ i j, i ≠ j → Real.cos (θ i) * Real.cos (θ j) = 0 := by
  classical
  intro i j hij
  have hnot : ∃ k : Fin (m + 1), k ∉ ({i, j} : Finset (Fin (m + 1))) := by
    by_contra! hc
    have hall : ({i, j} : Finset (Fin (m + 1))) = univ := eq_univ_of_forall hc
    have hs := congrArg card hall
    simp [hij] at hs
    omega
  obtain ⟨k, hk⟩ := hnot
  have hik : i ≠ k := by rintro rfl; exact hk (by simp)
  have hjk : j ≠ k := by rintro rfl; exact hk (by simp)
  let W := Finset (Fin (m + 1))
  let a (l : Fin (m + 1)) := Real.cos (θ l)
  let f (E : W) := Round.siteSign E i * Round.siteSign E j
  let g (E : W) := baseline θ (checks E) * f E
  let e : Equiv.Perm W := (symmDiff_right_involutive ({i, k} : W)).toPerm _
  have he (E : W) : g (e E) = -g E := by
    change baseline θ (checks ({i, k} ∆ E)) *
        (Round.siteSign ({i, k} ∆ E) i * Round.siteSign ({i, k} ∆ E) j) = _
    rw [hflat _ _ (parity_flip_two h E hik), pair_sign_flip E hij hik hjk]
    simp [g, f]
  have hsum : ∑ E : W, g E = 0 := by
    have heq := Fintype.sum_equiv e (fun E => g (e E)) g (fun _ => rfl)
    simp_rw [he, sum_neg_distrib] at heq
    linarith
  have hMoment : ∑ E : W, weight a E * f E = a i * a j := by
    simpa [Round.endpointCharacter, f, hij, prod_insert] using
      (Round.weighted_character a {i, j})
  have hDouble : ∑ E : W, g E = 2 * (∑ E : W, weight a E * f E) := by
    have hgc (E : W) : g E = weight a E * f E + weight a Eᶜ * f E := by
      change baseline θ (checks E) * f E = _
      rw [baseline_at_word]
      exact add_mul _ _ _
    simp_rw [hgc, sum_add_distrib]
    have hcomp (E : W) : weight a Eᶜ * f Eᶜ = weight a Eᶜ * f E := by
      rw [show f Eᶜ = f E from pair_sign_compl E i j]
    let flip : Equiv.Perm W := (compl_involutive : Function.Involutive (compl : W → W)).toPerm _
    have heq := Fintype.sum_equiv flip
      (fun E => weight a Eᶜ * f E) (fun E => weight a E * f E) (fun E => (hcomp E).symm)
    rw [heq]
    ring
  rw [hMoment] at hDouble
  change a i * a j = 0
  linarith

/-- For even length at least four, reconstruction is possible precisely when
interference vanishes or every product of two distinct site cosines vanishes. -/
theorem reconstruct_iff {m : ℕ} (h : Even (m + 1)) (hn : 4 ≤ m + 1)
    (θ : Fin (m + 1) → ℝ) :
    CanReconstruct θ ↔ (∏ j, Real.sin (θ j)) = 0 ∨
      ∀ i j, i ≠ j → Real.cos (θ i) * Real.cos (θ j) = 0 := by
  constructor
  · intro hR
    by_cases hz : (∏ j, Real.sin (θ j)) = 0
    · exact Or.inl hz
    · have hc : contrastScale θ ≠ 0 := by
        unfold contrastScale
        exact mul_ne_zero (div_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity)) hz
      exact Or.inr (cosine_pairs_zero h hn θ (baseline_flat_of_reconstruction h θ hc hR))
  · rintro (hz | hcos)
    · exact reconstruct_of_zero h θ (by simp [contrastScale, hz])
    · exact reconstruct_of_baseline_flat h θ (fun s t _ => baseline_flat_of_one_cosine θ hcos s t)

#print axioms reconstruct_iff
#print axioms reconstruct_length_two


open D5.S3.TotalVariation.Pinsker (totalVariation)

private theorem logicalX_abs_le_one (ρ : Matrix (Fin 2) (Fin 2) ℂ)
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    |logicalX ρ| ≤ 1 := by
  have ht : (ρ 0 0).re + (ρ 1 1).re = 1 := by
    simpa [Matrix.trace, Fin.sum_univ_two] using congrArg Complex.re htr
  let vp : Fin 2 → ℂ := ![1, 1]
  let vm : Fin 2 → ℂ := ![1, -1]
  have hp := (Complex.nonneg_iff.mp (hρ.dotProduct_mulVec_nonneg vp)).1
  have hm := (Complex.nonneg_iff.mp (hρ.dotProduct_mulVec_nonneg vm)).1
  simp [vp, dotProduct, Matrix.mulVec, Fin.sum_univ_two] at hp
  simp [vm, dotProduct, Matrix.mulVec, Fin.sum_univ_two] at hm
  rw [logicalX, abs_le, Complex.add_re]
  constructor <;> linarith

private theorem weighted_tv_le {A : Type*} [Fintype A]
    (p q u v : A → ℝ) (a e : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hp : totalVariation p u ≤ e) (hq : totalVariation q v ≤ e) :
    totalVariation (fun i => a * p i + (1-a) * q i)
      (fun i => a * u i + (1-a) * v i) ≤ e := by
  have hb : 0 ≤ 1-a := sub_nonneg.mpr ha'
  unfold totalVariation at hp hq ⊢
  calc
    _ ≤ (1/2 : ℝ) * ∑ i, (a * |p i-u i| + (1-a) * |q i-v i|) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply sum_le_sum
      intro i _
      rw [show a * p i + (1-a) * q i - (a * u i + (1-a) * v i) =
        a * (p i-u i) + (1-a) * (q i-v i) by ring]
      simpa only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
        (abs_add_le (a * (p i-u i)) ((1-a) * (q i-v i)))
    _ = a * ((1/2 : ℝ) * ∑ i, |p i-u i|) +
        (1-a) * ((1/2 : ℝ) * ∑ i, |q i-v i|) := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      ring
    _ ≤ a * e + (1-a) * e :=
      add_le_add (mul_le_mul_of_nonneg_left hp ha) (mul_le_mul_of_nonneg_left hq hb)
    _ = e := by ring

/-- For a fixed parity decoder the worst even-round reconstruction error over all
physical logical inputs is attained by one of the two logical-X eigenstates. -/
private theorem bornBudget_iff_endpoints {m : ℕ} (h : Even (m+1)) (θ : Fin (m+1) → ℝ)
    (K : Bool → Syndrome m → ℝ) (e : ℝ) :
    let loss := fun ρ => totalVariation (bornLaw θ ρ)
      (channelOutput K (chiLaw (bornLaw θ ρ)))
    (∀ ρ : Matrix (Fin 2) (Fin 2) ℂ, ρ.PosSemidef → ρ.trace = 1 → loss ρ ≤ e) ↔
      (∀ b : Bool, loss (testState b) ≤ e) := by
  dsimp
  constructor
  · intro hb b
    exact hb _ (testState_psd b) (testState_trace b)
  · intro hb ρ hρ htr
    let a : ℝ := (1 + logicalX ρ) / 2
    obtain ⟨hmin, hmax⟩ := abs_le.mp (logicalX_abs_le_one ρ hρ htr)
    have ha : 0 ≤ a := by dsimp [a]; linarith
    have ha' : a ≤ 1 := by dsimp [a]; linarith
    have hborn : bornLaw θ ρ = fun s =>
        a * bornLaw θ (testState false) s + (1-a) * bornLaw θ (testState true) s := by
      funext s
      simp only [bornLaw_affine h θ ρ htr, bornLaw_affine h θ _ (testState_trace _),
        testState_logicalX, Bool.false_eq_true, ↓reduceIte, mul_one, mul_neg_one, a]
      ring
    have hchi (b : Bool) : chiLaw (bornLaw θ ρ) b =
        a * chiLaw (bornLaw θ (testState false)) b +
          (1-a) * chiLaw (bornLaw θ (testState true)) b := by
      simp only [chiLaw_affine h θ ρ htr, chiLaw_affine h θ _ (testState_trace _),
        testState_logicalX, Bool.false_eq_true, ↓reduceIte, mul_one, mul_neg_one, a]
      ring
    have hout : channelOutput K (chiLaw (bornLaw θ ρ)) = fun s =>
        a * channelOutput K (chiLaw (bornLaw θ (testState false))) s +
          (1-a) * channelOutput K (chiLaw (bornLaw θ (testState true))) s := by
      funext s
      unfold channelOutput
      simp_rw [hchi, add_mul, mul_assoc, sum_add_distrib, mul_sum]
    calc
      _ = totalVariation _ _ := congrArg₂ totalVariation hborn hout
      _ ≤ e := weighted_tv_le _ _ _ _ a e ha ha' (hb false) (hb true)

#print axioms bornBudget_iff_endpoints

private theorem bornLaw_nonneg_of_psd {m : ℕ} (θ : Fin (m+1) → ℝ)
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) (hρ : ρ.PosSemidef) (s : Syndrome m) :
    0 ≤ bornLaw θ ρ s := by
  classical
  let V := rotation θ * encoding (m+1)
  have hσ : (V * ρ * Vᴴ).PosSemidef := hρ.mul_mul_conjTranspose_same V
  have hsum : bornLaw θ ρ s = ∑ F with checks F = s, ((V * ρ * Vᴴ) F F).re := by
    simp only [bornLaw, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul,
      Complex.re_sum, ite_mul, one_mul, zero_mul, apply_ite Complex.re, Complex.zero_re,
      sum_filter, V]
  rw [hsum]
  exact sum_nonneg fun _ _ => (Complex.nonneg_iff.mp hσ.diag_nonneg).1

#print axioms bornLaw_nonneg_of_psd


private theorem parity_card_balance {m : ℕ} (h : Even (m+1)) :
    (bin (parity (m := m)) false).card = (bin (parity (m := m)) true).card := by
  classical
  have hm : 0 < m := by obtain ⟨k,hk⟩ := h; omega
  let z : Fin m := ⟨0,hm⟩
  have hk : 0 < (m + 1) / 2 := by omega
  let j₀ : Fin ((m+1)/2) := ⟨0,hk⟩
  let flip (s : Syndrome m) := Function.update s z (!(s z))
  have flipflip (s : Syndrome m) : flip (flip s) = s := by
    funext i
    by_cases hi : i = z
    · subst i
      simp [flip]
    · simp [flip, Function.update_of_ne hi]
  have hc (s : Syndrome m) : chi (flip s) = -chi s := by
    unfold chi
    rw [← mul_prod_erase _ _ (mem_univ j₀), ← mul_prod_erase _ _ (mem_univ j₀)]
    have hp : (∏ j ∈ (univ : Finset (Fin ((m+1)/2))).erase j₀,
        (if flip s ⟨2*j.val, by have := j.isLt; omega⟩ then (-1 : ℝ) else 1)) =
        ∏ j ∈ (univ : Finset (Fin ((m+1)/2))).erase j₀,
          (if s ⟨2*j.val, by have := j.isLt; omega⟩ then (-1 : ℝ) else 1) := by
      apply prod_congr rfl
      intro j hj
      have hjv : j.val ≠ 0 := by
        intro h0
        exact (mem_erase.mp hj).1 (Fin.ext h0)
      have hne : (⟨2*j.val, by have := j.isLt; omega⟩ : Fin m) ≠ z := by
        intro he
        have hv := congrArg Fin.val he
        change 2*j.val = 0 at hv
        omega
      rw [show flip s ⟨2*j.val, by have := j.isLt; omega⟩ = s ⟨2*j.val, by have := j.isLt; omega⟩ by
        simp [flip, Function.update_of_ne hne]]
    change (if flip s z then (-1 : ℝ) else 1) *
        (∏ j ∈ (univ : Finset (Fin ((m+1)/2))).erase j₀,
          (if flip s ⟨2*j.val, by have := j.isLt; omega⟩ then (-1 : ℝ) else 1)) =
      -((if s z then (-1 : ℝ) else 1) *
        (∏ j ∈ (univ : Finset (Fin ((m+1)/2))).erase j₀,
          (if s ⟨2*j.val, by have := j.isLt; omega⟩ then (-1 : ℝ) else 1)))
    rw [hp]
    have hh : flip s z = !(s z) := by simp [flip]
    rw [hh]
    cases s z <;> simp
  have hb (s : Syndrome m) : parity (flip s) = !(parity s) := by
    have hh := hc s
    rw [chi_sign h, chi_sign h] at hh
    cases h1 : parity (flip s) <;> cases h2 : parity s <;> simp_all <;> norm_num at hh
  refine card_bij (fun s _ => flip s) ?_ ?_ ?_
  · intro s hs
    have hs' : parity s = false := (mem_filter.mp hs).2
    simp [bin, hb s, hs']
  · intro s _ t _ he
    simpa only [flipflip] using congrArg flip he
  · intro s hs
    have hs' : parity s = true := (mem_filter.mp hs).2
    exact ⟨flip s, by simp [bin, hb s, hs'], flipflip s⟩

private theorem bornLaw_total {m : ℕ} (h : Even (m+1)) (θ : Fin (m+1) → ℝ)
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) (htr : ρ.trace = 1) :
    ∑ s, bornLaw θ ρ s = 1 := by
  rw [← sum_bins parity (bornLaw θ ρ)]
  change chiLaw (bornLaw θ ρ) false + chiLaw (bornLaw θ ρ) true = 1
  simp only [chiLaw_affine h θ ρ htr, Bool.false_eq_true, ↓reduceIte, mul_one,
    parity_card_balance h]
  have hb := sum_bins parity (baseline θ)
  change chiLaw (baseline θ) false + chiLaw (baseline θ) true = _ at hb
  rw [baseline_total] at hb
  linarith

#print axioms parity_card_balance
#print axioms bornLaw_total


private def plusTag {m : ℕ} (s : Syndrome m) : Bool := !(parity s)

private def countPlus (m : ℕ) : ℝ := (bin (parity (m := m)) false).card

private def parityUniform {m : ℕ} (_ : Syndrome m) : ℝ := 1 / countPlus m

private def positiveShift {m : ℕ} (θ : Fin (m+1) → ℝ) : ℝ :=
  countPlus m * |contrastScale θ|

private def highEndpoint {m : ℕ} (θ : Fin (m+1) → ℝ) : Bool :=
  decide (contrastScale θ < 0)

private theorem endpoint_contrast {m : ℕ} (θ : Fin (m+1) → ℝ) :
    contrastScale θ * logicalX (testState (highEndpoint θ)) = |contrastScale θ| ∧
    contrastScale θ * logicalX (testState (!(highEndpoint θ))) = -|contrastScale θ| := by
  by_cases h : contrastScale θ < 0
  · simp [highEndpoint, h, testState_logicalX, abs_of_neg h]
  · simp [highEndpoint, h, testState_logicalX, abs_of_nonneg (le_of_not_gt h)]

private theorem endpoint_mass_pair {m : ℕ} (h : Even (m+1)) (θ : Fin (m+1) → ℝ) :
    chiLaw (bornLaw θ (testState (highEndpoint θ))) false =
      chiLaw (baseline θ) false + positiveShift θ ∧
    chiLaw (bornLaw θ (testState (!(highEndpoint θ)))) false =
      chiLaw (baseline θ) false - positiveShift θ := by
  obtain ⟨h₁,h₂⟩ := endpoint_contrast θ
  rw [chiLaw_affine h θ _ (testState_trace _), chiLaw_affine h θ _ (testState_trace _)]
  simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
  change _ + countPlus m * contrastScale θ * _ = _ ∧
    _ + countPlus m * contrastScale θ * _ = _
  simp only [mul_assoc, h₁, h₂]
  unfold positiveShift
  constructor <;> ring

private theorem endpoint_pointwise {m : ℕ} (h : Even (m+1)) (θ : Fin (m+1) → ℝ)
    (s : Syndrome m) :
    bornLaw θ (testState (highEndpoint θ)) s =
      baseline θ s + (if parity s then -1 else 1) * positiveShift θ * parityUniform s ∧
    bornLaw θ (testState (!(highEndpoint θ))) s =
      baseline θ s - (if parity s then -1 else 1) * positiveShift θ * parityUniform s := by
  have hd : countPlus m ≠ 0 := (card_pos_bin parity (parity_surjective h) false).ne'
  obtain ⟨h₁,h₂⟩ := endpoint_contrast θ
  rw [bornLaw_affine h θ _ (testState_trace _) s, bornLaw_affine h θ _ (testState_trace _) s]
  simp only [mul_assoc, h₁, h₂]
  unfold positiveShift parityUniform
  constructor
  all_goals field_simp
  all_goals ring

#print axioms endpoint_mass_pair
#print axioms endpoint_pointwise


open D5.S3.Estimation.DecisionRisk.FiniteBinaryRecovery.FinsetAdapter (mass_toList mass_filter_toList tv_toList)
open D5.S3.Estimation.DecisionRisk.FiniteBinaryRecovery (mass halfL1 affine outHi outLo)

private theorem bool_endpoints_iff (P : Bool → Prop) (b : Bool) :
    (∀ a, P a) ↔ P b ∧ P (!b) := by
  cases b
  · exact ⟨fun h => ⟨h false, h true⟩, fun h a => Bool.casesOn a h.1 h.2⟩
  · exact ⟨fun h => ⟨h true, h false⟩, fun h a => Bool.casesOn a h.2 h.1⟩

set_option maxHeartbeats 500000 in
private theorem decoder_mixture_endpoints {m : ℕ} (h : Even (m+1))
    (θ : Fin (m+1) → ℝ) (α β : Syndrome m → ℝ) (err : ℝ) :
    let xs := (univ : Finset (Syndrome m)).toList
    let p := bornLaw θ (testState (highEndpoint θ))
    let q := bornLaw θ (testState (!(highEndpoint θ)))
    let r := chiLaw (baseline θ) false
    let k := positiveShift θ
    let K := fun b => if b then β else α
    (∀ ρ : Matrix (Fin 2) (Fin 2) ℂ, ρ.PosSemidef → ρ.trace = 1 →
      totalVariation (bornLaw θ ρ) (channelOutput K (chiLaw (bornLaw θ ρ))) ≤ err) ↔
    (∀ a : ℝ, 0 ≤ a → a ≤ 1 →
      halfL1 xs (affine a p q)
        (fun s => outHi (a*(r+k)+(1-a)*(r-k)) (α s) (β s)) ≤ err) := by
  dsimp only
  let K : Bool → Syndrome m → ℝ := fun b => if b then β else α
  let r := chiLaw (baseline θ) false
  let k := positiveShift θ
  let p := bornLaw θ (testState (highEndpoint θ))
  let q := bornLaw θ (testState (!(highEndpoint θ)))
  let xs := (univ : Finset (Syndrome m)).toList
  change (∀ ρ : Matrix (Fin 2) (Fin 2) ℂ, ρ.PosSemidef → ρ.trace = 1 →
      totalVariation (bornLaw θ ρ) (channelOutput K (chiLaw (bornLaw θ ρ))) ≤ err) ↔
    (∀ a : ℝ, 0 ≤ a → a ≤ 1 → halfL1 xs (affine a p q)
        (fun s => outHi (a*(r+k)+(1-a)*(r-k)) (α s) (β s)) ≤ err)
  have htv (f g : Syndrome m → ℝ) : halfL1 xs f g = totalVariation f g :=
    tv_toList univ f g
  have hm (μ : Syndrome m → ℝ) (hn : ∑ s, μ s = 1) (s : Syndrome m) :
      channelOutput K (chiLaw μ) s = outHi (chiLaw μ false) (α s) (β s) := by
    have hs := sum_bins parity μ
    change chiLaw μ false + chiLaw μ true = ∑ s, μ s at hs
    rw [hn] at hs
    have e : chiLaw μ true = 1 - chiLaw μ false := by linarith
    have u : (univ : Finset Bool) = {false, true} := by decide
    simp [channelOutput, K, outHi, u, e]
  have hp : ∑ s, p s = 1 := bornLaw_total h θ _ (testState_trace _)
  have hq : ∑ s, q s = 1 := bornLaw_total h θ _ (testState_trace _)
  obtain ⟨hpf,hqf⟩ := endpoint_mass_pair h θ
  have ep : channelOutput K (chiLaw p) = fun s => outHi (r+k) (α s) (β s) := by
    funext s
    rw [hm p hp s]
    change chiLaw p false = r+k at hpf
    rw [hpf]
  have eq : channelOutput K (chiLaw q) = fun s => outHi (r-k) (α s) (β s) := by
    funext s
    rw [hm q hq s]
    change chiLaw q false = r-k at hqf
    rw [hqf]
  have ea (a : ℝ) : (fun s => outHi (a*(r+k)+(1-a)*(r-k)) (α s) (β s)) =
      affine a (channelOutput K (chiLaw p)) (channelOutput K (chiLaw q)) := by
    rw [ep, eq]
    funext s
    unfold affine outHi
    ring
  simp_rw [ea]
  have spec := bornBudget_iff_endpoints h θ K err
  dsimp only at spec
  rw [D5.S3.Estimation.DecisionRisk.FiniteBinaryRecovery.affine_budget_iff, htv, htv, spec]
  let L (b : Bool) := totalVariation (bornLaw θ (testState b))
      (channelOutput K (chiLaw (bornLaw θ (testState b)))) ≤ err
  change (∀ b : Bool, L b) ↔ L (highEndpoint θ) ∧ L (!(highEndpoint θ))
  exact bool_endpoints_iff L (highEndpoint θ)

/-- Exact worst-state recovery budget after a single parity reading. The two
terms are the positive baseline deficits inside the two parity classes. -/
noncomputable def parityRecoveryDeficiency {m : ℕ} (θ : Fin (m+1) → ℝ) : ℝ :=
  let r := chiLaw (baseline θ) false
  let k := positiveShift θ
  if k = 0 then 0 else
    max (k * ∑ s ∈ bin parity false,
      D5.S3.Estimation.DecisionRisk.FiniteBinaryRecovery.posPart (parityUniform s - baseline θ s / r))
      (k * ∑ s ∈ bin parity true,
      D5.S3.Estimation.DecisionRisk.FiniteBinaryRecovery.posPart (parityUniform s - baseline θ s / (1-r)))

/-- A single stochastic parity decoder meets a uniform budget precisely when
the budget is at least the exact finite deficiency. The witness is attained. -/
theorem parityRecoveryBudget_iff {m : ℕ} (h : Even (m+1))
    (θ : Fin (m+1) → ℝ) (err : ℝ) :
    (∃ K : Bool → Syndrome m → ℝ, IsRowStochastic K ∧
      ∀ ρ : Matrix (Fin 2) (Fin 2) ℂ, ρ.PosSemidef → ρ.trace = 1 →
        totalVariation (bornLaw θ ρ) (channelOutput K (chiLaw (bornLaw θ ρ))) ≤ err) ↔
    parityRecoveryDeficiency θ ≤ err := by
  classical
  let xs := (univ : Finset (Syndrome m)).toList
  let p := bornLaw θ (testState (highEndpoint θ))
  let q := bornLaw θ (testState (!(highEndpoint θ)))
  let r := chiLaw (baseline θ) false
  let k := positiveShift θ
  have hp : ∑ s, p s = 1 := bornLaw_total h θ _ (testState_trace _)
  have hp₀ s : 0 ≤ p s := bornLaw_nonneg_of_psd θ _ (testState_psd _) s
  have hq₀ s : 0 ≤ q s := bornLaw_nonneg_of_psd θ _ (testState_psd _) s
  have hd : 0 < countPlus m := card_pos_bin parity (parity_surjective h) false
  have hk : 0 ≤ k := mul_nonneg hd.le (abs_nonneg _)
  obtain ⟨hpf,hqf⟩ := endpoint_mass_pair h θ
  change chiLaw p false = r + k at hpf
  change chiLaw q false = r - k at hqf
  have hl : 0 ≤ r-k := by
    rw [← hqf]
    exact sum_nonneg fun s _ => hq₀ s
  have hu : r+k ≤ 1 := by
    rw [← hpf, ← hp]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun s _ _ => hp₀ s)
  have hf (f : Syndrome m → ℝ) : mass (xs.filter plusTag) f = ∑ s ∈ bin parity false, f s := by
    rw [mass_filter_toList]
    congr 1
  have ht (f : Syndrome m → ℝ) :
      mass (xs.filter (fun s => !(plusTag s))) f = ∑ s ∈ bin parity true, f s := by
    rw [mass_filter_toList]
    congr 1
    ext s
    cases hs : parity s <;> simp [bin, plusTag, hs]
  have hx (f : Syndrome m → ℝ) : mass xs f = ∑ s, f s := mass_toList univ f
  have hm0 : mass (xs.filter plusTag) (baseline θ) = r := by rw [hf]; rfl
  have hu0 : mass (xs.filter plusTag) parityUniform = 1 := by
    rw [hf]
    unfold parityUniform
    rw [sum_const, nsmul_eq_mul]
    change countPlus m * (1 / countPlus m) = 1
    field_simp
  have hu1 : mass (xs.filter (fun s => !(plusTag s))) parityUniform = 1 := by
    rw [ht]
    unfold parityUniform
    rw [sum_const, nsmul_eq_mul, ← parity_card_balance h]
    change countPlus m * (1 / countPlus m) = 1
    field_simp
  have hpos (s : Syndrome m) (hs : plusTag s = true) :
      p s = baseline θ s + k * parityUniform s ∧
      q s = baseline θ s - k * parityUniform s := by
    have hb : parity s = false := by cases hh : parity s <;> simp_all [plusTag]
    simpa [p,q,k,hb] using endpoint_pointwise h θ s
  have hneg (s : Syndrome m) (hs : plusTag s = false) :
      q s = baseline θ s + k * parityUniform s ∧
      p s = baseline θ s - k * parityUniform s := by
    have hb : parity s = true := by cases hh : parity s <;> simp_all [plusTag]
    obtain ⟨hp', hq'⟩ := endpoint_pointwise h θ s
    simp only [hb, ↓reduceIte] at hp' hq'
    change bornLaw θ (testState (!(highEndpoint θ))) s = _ ∧
      bornLaw θ (testState (highEndpoint θ)) s = _
    constructor
    · rw [hq']; dsimp [k]; ring
    · rw [hp']; dsimp [k]; ring
  have H := D5.S3.Estimation.DecisionRisk.FiniteBinaryRecovery.finite_all_contrasts_budget_iff xs plusTag
    (baseline θ) parityUniform p q r k err hk hl hu (baseline_nonneg θ)
    (fun _ => div_nonneg zero_le_one hd.le) (by rw [hx, baseline_total])
    hpos hneg hm0 hu0 hu1
  rw [hf, ht] at H
  change _ ↔ parityRecoveryDeficiency θ ≤ err at H
  rw [← H]
  constructor
  · rintro ⟨K,hK,hρ⟩
    refine ⟨K false,K true,by rw [hx];exact hK.2 false,
      by rw [hx];exact hK.2 true,fun s => ⟨hK.1 false s,hK.1 true s⟩,?_⟩
    apply (decoder_mixture_endpoints h θ (K false) (K true) err).mp
    have e : (fun b => if b then K true else K false) = K := by
      funext b
      cases b <;> rfl
    simpa only [e] using hρ
  · rintro ⟨α,β,hα,hβ,hab,hρ⟩
    refine ⟨fun b => if b then β else α, ⟨?_,?_⟩,
      (decoder_mixture_endpoints h θ α β err).mpr hρ⟩
    · intro b s
      cases b
      · exact (hab s).1
      · exact (hab s).2
    · intro b
      rw [hx] at hα hβ
      cases b
      · exact hα
      · exact hβ

#print axioms parityRecoveryBudget_iff

end D5.S3.Quantum.Recovery.Repetition.SyndromeParityReconstruction
