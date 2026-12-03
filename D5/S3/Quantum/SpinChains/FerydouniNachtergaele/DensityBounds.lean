/- GID: D5/S3/Quantum/SpinChains/FerydouniNachtergaele/DensityBounds
   generality: I
   mirror-B: D5/B/S3/Quantum/SpinChains/FerydouniNachtergaele/DensityBounds
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Block comparison bounds for the triplet compression density. -/

import D5.S3.Quantum.SpinChains.FerydouniNachtergaele.SlopeExpansions
import Mathlib.Analysis.Subadditive

section

open scoped BigOperators ComplexConjugate InnerProductSpace
open Finset

namespace FN27269
noncomputable section

def lastSection (a : Spin) (v : State (n+1)) : State n := fun w => v (Fin.snoc w a)

theorem pairing_sections (u v : State (n+1)) :
    pairing u v = ∑ a : Spin, pairing (sectionAt a u) (sectionAt a v) := by
  let e : Spin × Word n ≃ Word (n+1) := Fin.consEquiv (fun _ => Spin)
  rw [pairing, ← Equiv.sum_comp e]
  exact Fintype.sum_prod_type _

theorem pairing_lastSections (u v : State (n+1)) :
    pairing u v = ∑ a : Spin, pairing (lastSection a u) (lastSection a v) := by
  let e : Spin × Word n ≃ Word (n+1) := Fin.snocEquiv (fun _ => Spin)
  rw [pairing, ← Equiv.sum_comp e]
  exact Fintype.sum_prod_type _

theorem l2_sections (v : State (n+1)) :
    l2 v ^ 2 = ∑ a : Spin, l2 (sectionAt a v)^2 := by
  simp only [l2_sq]
  rw [pairing_sections, Complex.re_sum]

theorem l2_lastSections (v : State (n+1)) :
    l2 v ^ 2 = ∑ a : Spin, l2 (lastSection a v)^2 := by
  simp only [l2_sq]
  rw [pairing_lastSections, Complex.re_sum]

theorem lastSection_sectionAt (a b : Spin) (v : State (n+2)) :
    sectionAt b (lastSection a v) = lastSection a (sectionAt b v) := by
  funext w
  simp only [sectionAt, lastSection, prepend, Fin.cons_snoc_eq_snoc_cons]

theorem tail_snoc_word (w : Word (n+1)) (a : Spin) :
    Fin.tail (Fin.snoc (α := fun _ => Spin) w a) = Fin.snoc (α := fun _ => Spin) (Fin.tail w) a := by
  rw [← Fin.cons_self_tail w, ← Fin.cons_snoc_eq_snoc_cons]
  simp

theorem snoc_word_zero (w : Word (n+1)) (a : Spin) : Fin.snoc (α := fun _ => Spin) w a 0 = w 0 := by
  rw [← Fin.cons_self_tail w, ← Fin.cons_snoc_eq_snoc_cons]
  simp

theorem swapWord_snoc (i : Fin (n+1)) (w : Word (n+2)) (a : Spin) :
    swapWord i.castSucc (Fin.snoc w a) = Fin.snoc (swapWord i w) a := by
  induction n with
  | zero =>
    have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
    subst i
    simp only [Fin.castSucc_zero, swapWord_zero, frontSwapWord, prepend]
    rw [← Fin.cons_snoc_eq_snoc_cons, ← Fin.cons_snoc_eq_snoc_cons]
    simp [tail_snoc_word, snoc_word_zero]
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.castSucc_zero, swapWord_zero, frontSwapWord, prepend]
      rw [← Fin.cons_snoc_eq_snoc_cons, ← Fin.cons_snoc_eq_snoc_cons]
      simp [tail_snoc_word, snoc_word_zero]
    · rw [show j.succ.castSucc = j.castSucc.succ from Fin.ext rfl]
      simp only [swapWord_succ, prepend, tail_snoc_word, snoc_word_zero, ih,
        Fin.cons_snoc_eq_snoc_cons]

theorem lastSection_triplet (i : Fin (n+1)) (v : State (n+3)) (a : Spin) :
    lastSection a (triplet i.castSucc v) = triplet i (lastSection a v) := by
  funext w
  simp [lastSection, triplet, swap, swapWord_snoc]

theorem section_triplet (i : Fin (n+1)) (v : State (n+3)) (a : Spin) :
    sectionAt a (triplet i.succ v) = triplet i (sectionAt a v) := by
  funext w
  simp [triplet, sectionAt, prepend, swap_succ]

theorem lastSection_cap (i : Fin (n+1)) (v : State (n+3)) (a : Spin) :
    lastSection a (cap i.castSucc v) = cap i (lastSection a v) := by
  induction n with
  | zero =>
    have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
    subst i
    funext w
    simp only [Fin.castSucc_zero, cap_zero, frontCap, lastSection, prepend,
      Fin.cons_snoc_eq_snoc_cons]
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · funext w
      simp only [Fin.castSucc_zero, cap_zero, frontCap, lastSection, prepend,
        Fin.cons_snoc_eq_snoc_cons]
    · rw [show j.succ.castSucc = j.castSucc.succ from Fin.ext rfl]
      funext w
      simp only [lastSection, cap_succ, snoc_word_zero, tail_snoc_word]
      rw [lastSection_sectionAt]
      exact congrFun (ih j (sectionAt (w 0) v)) (Fin.tail w)

theorem ground_lastSection (v : State (n+1)) (hv : Ground (n+1) v) (a : Spin) :
    Ground n (lastSection a v) := by
  match n with
  | 0 | 1 => trivial
  | k+2 =>
    intro i
    rw [← lastSection_cap, hv i.castSucc]
    rfl


end
end FN27269

end

section

open scoped BigOperators ComplexConjugate InnerProductSpace
open Finset Filter Topology

namespace FN27269
noncomputable section

def groundMaxLength : ℕ → ℝ
  | 0 | 1 => 0
  | n+2 => groundTripletMax n

theorem groundMax_form (v : State (n+2)) (hv : Ground (n+2) v) :
    (pairing v (tripletSum (n+2) v)).re ≤ groundTripletMax n * l2 v^2 := by
  let u : groundSpace (n+2) :=
    ⟨WithLp.toLp 2 v, (mem_groundSpace_iff _).mpr hv⟩
  rw [pairing_inner]
  exact (groundTripletMax_spec n).1 u

theorem groundMax_attained (n : ℕ) :
    ∃ v : State (n+2), Ground (n+2) v ∧ l2 v = 1 ∧
      (pairing v (tripletSum (n+2) v)).re = groundTripletMax n := by
  obtain ⟨_, q, hqnorm, hq⟩ := groundTripletMax_spec n
  let v : State (n+2) := WithLp.ofLp q.val
  refine ⟨v, (mem_groundSpace_iff q.val).mp q.property, hqnorm, ?_⟩
  rw [pairing_inner]
  change (⟪q.val, tripletMap (n+2) q.val⟫_ℂ).re = _
  have hp := (groundSpace (n+2)).inner_orthogonalProjectionOnto_eq_of_mem_left q
    (tripletMap (n+2) q.val)
  change ⟪q, groundTriplet (n+2) q⟫_ℂ = _ at hp
  rw [← hp, hq]
  have hs := inner_smul_right (𝕜 := ℂ) q q (groundTripletMax n : ℂ)
  have hn := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) q
  have hnorm : ‖q‖ = 1 := hqnorm
  rw [hs, hn, hnorm]
  simp

theorem groundMaxLength_nonneg (L : ℕ) : 0 ≤ groundMaxLength L := by
  match L with
  | 0 | 1 => simp [groundMaxLength]
  | n+2 =>
    obtain ⟨v, _, _, h⟩ := groundMax_attained n
    rw [groundMaxLength, ← h, pairing_inner]
    exact (tripletMap_expectation_bounds n (WithLp.toLp 2 v)).1

theorem groundMaxLength_upper (L : ℕ) : groundMaxLength L ≤ (L : ℝ) - 1 ∨ L = 0 := by
  match L with
  | 0 => exact Or.inr rfl
  | 1 => norm_num [groundMaxLength]
  | n+2 =>
    left
    obtain ⟨v, _, hv, h⟩ := groundMax_attained n
    rw [groundMaxLength, ← h, pairing_inner]
    have hb := (tripletMap_expectation_bounds n (WithLp.toLp 2 v)).2
    change (⟪WithLp.toLp 2 v, WithLp.toLp 2 (tripletSum (n+2) v)⟫_ℂ).re ≤ (n+1 : ℝ) * l2 v^2 at hb
    rw [hv] at hb
    push_cast
    linarith

def blockForm (v : State (n+2)) (d k : ℕ) (h : d+k ≤ n+1) : ℝ :=
  ∑ i : Fin k, (pairing v (triplet ⟨d+i.val, by omega⟩ v)).re

theorem blockForm_zero (v : State (n+2)) (d : ℕ) (h : d+0 ≤ n+1) :
    blockForm v d 0 h = 0 := by simp [blockForm]

theorem blockForm_full (v : State (n+2)) :
    blockForm v 0 (n+1) (by omega) = (pairing v (tripletSum (n+2) v)).re := by
  simp [blockForm, tripletSum, pair_sum, Complex.re_sum]

theorem blockForm_last (v : State (n+3)) (d k : ℕ) (h : d+k ≤ n+1) :
    blockForm v d k (by omega) = ∑ a : Spin, blockForm (lastSection a v) d k h := by
  unfold blockForm
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [pairing_lastSections, Complex.re_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [show (⟨d+i.val, by omega⟩ : Fin (n+2)) =
    (⟨d+i.val, by omega⟩ : Fin (n+1)).castSucc from Fin.ext rfl, lastSection_triplet]

theorem blockForm_first (v : State (n+3)) (d k : ℕ) (h : d+k ≤ n+1) :
    blockForm v (d+1) k (by omega) = ∑ a : Spin, blockForm (sectionAt a v) d k h := by
  unfold blockForm
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [pairing_sections, Complex.re_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [show (⟨d+1+i.val, by omega⟩ : Fin (n+2)) =
    (⟨d+i.val, by omega⟩ : Fin (n+1)).succ from Fin.ext (by simp; omega), section_triplet]

theorem ground_blockForm (v : State (n+2)) (hv : Ground (n+2) v)
    (d k : ℕ) (h : d+k ≤ n+1) :
    blockForm v d k h ≤ groundMaxLength (k+1) * l2 v^2 := by
  induction n generalizing d k with
  | zero =>
    by_cases hk : k=0
    · subst k
      simp [blockForm, groundMaxLength]
    · have hd : d=0 := by omega
      have hk' : k=1 := by omega
      subst d
      subst k
      rw [blockForm_full]
      exact groundMax_form v hv
  | succ n ih =>
    by_cases hk : k=0
    · subst k
      simp [blockForm, groundMaxLength]
    · cases d with
      | zero =>
        by_cases he : k=n+2
        · subst k
          rw [blockForm_full]
          exact groundMax_form v hv
        · have hh : 0+k ≤ n+1 := by omega
          rw [blockForm_last v 0 k hh, l2_lastSections, mul_sum]
          exact sum_le_sum fun a _ => ih (lastSection a v) (ground_lastSection v hv a) 0 k hh
      | succ d =>
        have hh : d+k ≤ n+1 := by omega
        rw [blockForm_first v d k hh, l2_sections, mul_sum]
        exact sum_le_sum fun a _ => ih (sectionAt a v) (ground_section v hv a) d k hh

theorem blockForm_split (v : State (n+2)) (d k l : ℕ) (h : d+(k+l) ≤ n+1) :
    blockForm v d (k+l) h =
      blockForm v d k (by omega) + blockForm v (d+k) l (by omega) := by
  unfold blockForm
  rw [Fin.sum_univ_add]
  congr 1
  apply sum_congr rfl
  intro i _
  congr 3
  apply Fin.ext
  simp
  omega

theorem blockForm_single_le (v : State (n+2)) (d : ℕ) (h : d+1 ≤ n+1) :
    blockForm v d 1 h ≤ l2 v^2 := by
  unfold blockForm
  simp only [Fin.sum_univ_one, Fin.val_zero, Nat.add_zero]
  let i : Fin (n+1) := ⟨d, by omega⟩
  have hs : swap i (swap i v) = v := by
    funext w
    simp [swap, swapWord_involutive]
  have hn : l2 (swap i v)^2 = l2 v^2 := by
    rw [l2_sq, l2_sq, pairing_swap, hs]
  have hnorm : l2 (swap i v) = l2 v :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hn
  have hp : ‖pairing v (swap i v)‖ ≤ l2 v^2 := by
    rw [pairing_inner, pow_two]
    exact (norm_inner_le_norm _ _).trans_eq (by change l2 v * l2 (swap i v) = _; rw [hnorm])
  have hre := (abs_le.mp ((Complex.abs_re_le_norm _).trans hp)).1
  change (pairing v (triplet i v)).re ≤ _
  rw [triplet, pair_scale, pair_sub, show (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) by norm_num,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.sub_re, ← l2_sq]
  linarith

theorem groundMaxLength_join (m l : ℕ) (hm : 1 ≤ m) (hl : 1 ≤ l) :
    groundMaxLength (m+l) ≤ groundMaxLength m + groundMaxLength l + 1 := by
  let n := m+l-2
  have he : m+l = n+2 := by dsimp [n]; omega
  obtain ⟨v, hv, hn, hform⟩ := groundMax_attained n
  have hsplit : blockForm v 0 (n+1) (by omega) =
      blockForm v 0 (m-1) (by omega) + blockForm v (m-1) 1 (by omega) +
        blockForm v m (l-1) (by omega) := by
    have hk : n+1 = (m-1+1)+(l-1) := by omega
    calc
      _ = blockForm v 0 ((m-1+1)+(l-1)) (by omega) := by congr 1
      _ = _ := by
        rw [blockForm_split, blockForm_split v 0 (m-1) 1]
        simp only [Nat.zero_add]
        congr 1
        congr 1
        omega
  rw [he, groundMaxLength, ← hform, ← blockForm_full, hsplit]
  have hleft := ground_blockForm v hv 0 (m-1) (by omega)
  have hright := ground_blockForm v hv m (l-1) (by omega)
  have hmid := blockForm_single_le v (m-1) (by omega)
  rw [hn, one_pow, mul_one, show m-1+1=m by omega] at hleft
  rw [hn, one_pow, mul_one, show l-1+1=l by omega] at hright
  rw [hn, one_pow] at hmid
  linarith


end
end FN27269

end

section

open Filter Topology Set

namespace FN27269
noncomputable section

theorem groundTripletMax_join (m n : ℕ) :
    groundTripletMax (m+n+2) ≤ groundTripletMax m + groundTripletMax n + 1 := by
  have h := groundMaxLength_join (m+2) (n+2) (by omega) (by omega)
  rw [show m+2+(n+2)=m+n+2+2 by omega] at h
  exact h

theorem groundMaxLength_subadditive : Subadditive (fun L => groundMaxLength L + 1) := by
  intro m n
  change groundMaxLength (m+n)+1 ≤ groundMaxLength m+1 + (groundMaxLength n+1)
  by_cases hm : m=0
  · subst m
    simp [groundMaxLength]
  by_cases hn : n=0
  · subst n
    simp [groundMaxLength]
  linarith [groundMaxLength_join m n (by omega) (by omega)]

theorem groundDensity_bddBelow : BddBelow (range fun L : ℕ => (groundMaxLength L+1)/L) := by
  use 0
  rintro _ ⟨L, rfl⟩
  exact div_nonneg (by linarith [groundMaxLength_nonneg L]) (Nat.cast_nonneg _)

def groundDensity : ℝ := groundMaxLength_subadditive.lim

theorem groundDensity_limit :
    Tendsto (fun L : ℕ => groundMaxLength L / L) atTop (𝓝 groundDensity) := by
  have h := groundMaxLength_subadditive.tendsto_lim groundDensity_bddBelow
  have hone : Tendsto (fun L : ℕ => (1:ℝ)/L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hs := h.sub hone
  rw [sub_zero] at hs
  refine hs.congr (fun L => ?_)
  simp [add_div, groundDensity]

theorem groundDensity_le_ratio (L : ℕ) (hL : L ≠ 0) :
    groundDensity ≤ (groundMaxLength L + 1)/L :=
  groundMaxLength_subadditive.lim_le_div groundDensity_bddBelow hL

theorem groundDensity_bounds_weak : 0 ≤ groundDensity ∧ groundDensity ≤ 1 := by
  constructor
  · exact le_of_tendsto_of_tendsto' tendsto_const_nhds groundDensity_limit
      (fun L => div_nonneg (groundMaxLength_nonneg L) (Nat.cast_nonneg _))
  · simpa [groundMaxLength] using groundDensity_le_ratio 1 (by decide)


end
end FN27269

end

section

open scoped BigOperators ComplexConjugate InnerProductSpace
open Finset

namespace FN27269
noncomputable section

def deficit (a : Spin) : ℕ := 2 - a.val

def wordDeficit : {n : ℕ} → Word n → ℕ
  | 0, _ => 0
  | _+1, w => deficit (w 0) + wordDeficit (Fin.tail w)

def bondDeficit : {n : ℕ} → Fin (n+1) → Word (n+2) → ℕ
  | 0, _, w => deficit (w 0) + deficit (Fin.tail w 0)
  | _+1, i, w => Fin.cases (deficit (w 0) + deficit (Fin.tail w 0))
      (fun j => bondDeficit j (Fin.tail w)) i

@[simp] theorem bondDeficit_zero (w : Word (n+2)) :
    bondDeficit (0 : Fin (n+1)) w = deficit (w 0) + deficit (Fin.tail w 0) := by
  cases n <;> rfl

@[simp] theorem bondDeficit_succ (i : Fin (n+1)) (w : Word (n+3)) :
    bondDeficit i.succ w = bondDeficit i (Fin.tail w) := rfl

theorem bondDeficit_swap (i : Fin (n+1)) (w : Word (n+2)) :
    bondDeficit i (swapWord i w) = bondDeficit i w := by
  induction n with
  | zero =>
    have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
    subst i
    simp [frontSwapWord, prepend, add_comm]
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [frontSwapWord, prepend, add_comm]
    · simp [prepend, ih]

private theorem frontSwap_eq_of_deficit_zero (w : Word (n+2))
    (h : deficit (w 0) + deficit (Fin.tail w 0) = 0) :
    frontSwapWord w = w := by
  have he : w 0 = Fin.tail w 0 := by
    apply Fin.ext
    have ha := (w 0).isLt
    have hb := (Fin.tail w 0).isLt
    unfold deficit at h
    omega
  unfold frontSwapWord prepend
  rw [← he]
  conv_rhs => rw [← Fin.cons_self_tail w, ← Fin.cons_self_tail (Fin.tail w)]
  rw [← he]

theorem swapWord_eq_of_deficit_zero (i : Fin (n+1)) (w : Word (n+2))
    (h : bondDeficit i w = 0) : swapWord i w = w := by
  induction n with
  | zero =>
    have hi : i=0 := Fin.ext (by have := i.isLt; omega)
    subst i
    rw [swapWord_zero]
    exact frontSwap_eq_of_deficit_zero w (by simpa using h)
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i h
    · intro h
      rw [swapWord_zero]
      exact frontSwap_eq_of_deficit_zero w (by simpa using h)
    · intro h
      rw [swapWord_succ, ih _ _ h]
      exact Fin.cons_self_tail w

private theorem polarized_deficit (m : ℕ) (z : Word m) (hz : polarized m z ≠ 0) :
    wordDeficit z = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [polarized] at hz
    split_ifs at hz with he
    · simp [wordDeficit, deficit, he, ih _ hz]
    · contradiction

private theorem frontInsert_polarized_support (w : Word (n+2))
    (hw : frontInsert (polarized n) w ≠ 0) : wordDeficit w = 2 := by
  unfold frontInsert at hw
  have hc := left_ne_zero_of_mul hw
  have hp := polarized_deficit _ _ (right_ne_zero_of_mul hw)
  have hs : (w 0).val + (Fin.tail w 0).val = 2 := by
    unfold cup at hc
    split_ifs at hc with he
    · exact he
    · exact he
    · contradiction
  rw [wordDeficit, wordDeficit, hp]
  unfold deficit
  omega

theorem insert_polarized_support (i : Fin (n+1)) (w : Word (n+2))
    (h : insert i (polarized n) w ≠ 0) : wordDeficit w = 2 := by
  induction n with
  | zero =>
    have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
    subst i
    rw [insert_zero] at h
    exact frontInsert_polarized_support w h
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i h
    · intro h
      rw [insert_zero] at h
      exact frontInsert_polarized_support w h
    · intro h
      rw [insert_succ] at h
      have hsec : sectionAt (w 0) (polarized (n+1)) =
          if w 0 = 2 then polarized n else 0 := by
        funext z
        simp [sectionAt, prepend, polarized]
        split_ifs <;> rfl
      rw [hsec] at h
      split_ifs at h with he
      · rw [wordDeficit, ih j (Fin.tail w) h]
        simp [deficit, he]
      · have hz : insert j (0 : State n) = 0 := by
          have he := insert_scale j 0 (polarized n)
          simpa using he
        rw [hz] at h
        exact (h rfl).elim

theorem wave_polarized_support (w : Word (n+2)) :
    wave n (polarized n) w ≠ 0 → wordDeficit w = 2 := by
  contrapose!
  intro h
  simp only [wave, Finset.sum_apply, Pi.smul_apply]
  apply sum_eq_zero
  intro i _
  rw [show insert i (polarized n) w = 0 from not_ne_iff.mp (mt (insert_polarized_support i w) h)]
  simp

theorem bondDeficit_total (w : Word (n+2)) :
    ∑ i : Fin (n+1), bondDeficit i w ≤ 2 * wordDeficit w := by
  -- stronger bound omitting the first site's deficit
  suffices hs : (∑ i : Fin (n+1), bondDeficit i w) + deficit (w 0) ≤ 2 * wordDeficit w by omega
  induction n with
  | zero =>
    change (∑ i : Fin 1, bondDeficit i w) + deficit (w 0) ≤ 2 * wordDeficit w
    rw [Fin.sum_univ_one, bondDeficit_zero]
    simp only [wordDeficit]
    omega
  | succ n ih =>
    rw [Fin.sum_univ_succ, bondDeficit_zero]
    simp only [bondDeficit_succ]
    rw [wordDeficit]
    have h := ih (Fin.tail w)
    omega


end
end FN27269

end

section

open scoped BigOperators ComplexConjugate InnerProductSpace
open Finset

namespace FN27269
noncomputable section

private theorem local_deficit_bound (i : Fin (n+1)) (v : State (n+2)) :
    (pairing v (triplet i v)).re ≤ ∑ w, (bondDeficit i w : ℝ) * ‖v w‖^2 := by
  rw [triplet, pair_scale, pair_sub, show (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) by norm_num,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.sub_re]
  simp only [pairing, Complex.re_sum, swap]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  let cost (w : Word (n+2)) : ℝ := bondDeficit i w
  let e : Word (n+2) ≃ Word (n+2) :=
    ⟨swapWord i, swapWord i, swapWord_involutive i, swapWord_involutive i⟩
  have heq : (∑ w, cost w * ‖v (swapWord i w)‖^2) = ∑ w, cost w * ‖v w‖^2 := by
    have he := Equiv.sum_comp e (fun w => cost w * ‖v w‖^2)
    change (∑ w, cost (swapWord i w) * ‖v (swapWord i w)‖^2) = _ at he
    simpa only [cost, bondDeficit_swap] using he
  calc
    _ ≤ ∑ w, (3 * cost w * ‖v w‖^2 + cost w * ‖v (swapWord i w)‖^2) / 4 := by
      refine sum_le_sum fun w _ => ?_
      by_cases hz : bondDeficit i w = 0
      · simp [cost, hz, swapWord_eq_of_deficit_zero i w hz]
      · have hc : 1 ≤ cost w := by
          dsimp [cost]
          exact_mod_cast (show 1 ≤ bondDeficit i w by omega)
        have hself : (conj (v w) * v w).re = ‖v w‖^2 := by
          rw [← Complex.normSq_eq_norm_sq]
          simp [Complex.normSq_apply, Complex.mul_re]
        have hcros : -‖v w‖ * ‖v (swapWord i w)‖ ≤
            (conj (v w) * v (swapWord i w)).re := by
          have h := (abs_le.mp (Complex.abs_re_le_norm (conj (v w) * v (swapWord i w)))).1
          simpa [norm_mul, neg_mul] using h
        have h₁ := mul_le_mul_of_nonneg_right hc (sq_nonneg ‖v w‖)
        have h₂ := mul_le_mul_of_nonneg_right hc (sq_nonneg ‖v (swapWord i w)‖)
        rw [hself]
        nlinarith only [hcros, h₁, h₂, sq_nonneg (‖v w‖ - ‖v (swapWord i w)‖)]
    _ = _ := by
      simp only [add_div, sum_add_distrib, ← sum_div, mul_assoc, ← mul_sum, heq]
      ring

theorem triplet_deficit_bound (v : State (n+2))
    (hv : ∀ w, v w ≠ 0 → wordDeficit w = 2) :
    (pairing v (tripletSum (n+2) v)).re ≤ 4 * l2 v^2 := by
  simp only [tripletSum, pair_sum, Complex.re_sum]
  calc
    _ ≤ ∑ i : Fin (n+1), ∑ w, (bondDeficit i w : ℝ) * ‖v w‖^2 :=
      sum_le_sum fun i _ => local_deficit_bound i v
    _ = ∑ w, (∑ i : Fin (n+1), (bondDeficit i w : ℝ)) * ‖v w‖^2 := by
      rw [sum_comm]
      simp_rw [sum_mul]
    _ ≤ ∑ w, 4 * ‖v w‖^2 := by
      refine sum_le_sum fun w _ => ?_
      by_cases hz : v w = 0
      · simp [hz]
      · have h := bondDeficit_total w
        rw [hv w hz] at h
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        exact_mod_cast h
    _ = _ := by
      rw [← mul_sum, l2_sq, pairing, Complex.re_sum]
      congr 1
      refine sum_congr rfl fun w _ => ?_
      rw [← Complex.normSq_eq_norm_sq]
      simp [Complex.normSq_apply, Complex.mul_re]

theorem excitedTripletMin_bounds (n : ℕ) :
    0 ≤ excitedTripletMin n ∧ excitedTripletMin n ≤ 4 := by
  constructor
  · obtain ⟨q, hqnorm, hq⟩ := (excitedTriplet_extrema_attained n).1
    have h := (tripletMap_expectation_bounds n q.val).1
    rw [← excitedTriplet_inner, hq] at h
    have hs := inner_smul_right (𝕜 := ℂ) q q (excitedTripletMin n : ℂ)
    have hn := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) q
    have hnorm : ‖q‖ = 1 := hqnorm
    rw [hs, hn, hnorm] at h
    simpa using h
  · let w := wave n (polarized n)
    have hp : polarized n ≠ 0 := by
      have he : polarized n (fun _ => 2) = 1 := by
        induction n with
        | zero => rfl
        | succ n ih =>
          have ht : Fin.tail (fun _ : Fin (n+1) => (2 : Spin)) = fun _ => 2 := rfl
          rw [polarized, ht]
          simpa using ih
      intro hz
      rw [hz] at he
      exact zero_ne_one he
    obtain ⟨hw, he⟩ := exact_insertion_eigen (polarized n) (polarized_ground n) hp
    have hwne : w ≠ 0 := hw
    let u : Hilbert (n+2) := WithLp.toLp 2 w
    have hu : u ∈ excitedSpace n := by
      apply (mem_excitedSpace n u).mpr
      change WithLp.toLp 2 (hamiltonian w) = _
      rw [show hamiltonian w = (gap (n+2) : ℂ) • w from he, WithLp.toLp_smul]
    have hb := (excitedTriplet_form_bounds n ⟨u, hu⟩).1
    have hform := triplet_deficit_bound w wave_polarized_support
    rw [pairing_inner] at hform
    change excitedTripletMin n * l2 w^2 ≤
      (⟪u, tripletMap (n+2) u⟫_ℂ).re at hb
    have hpos : 0 < l2 w := by
      apply norm_pos_iff.mpr
      intro hn
      exact hwne (congrArg WithLp.ofLp hn)
    exact le_of_mul_le_mul_right (hb.trans hform) (sq_pos_of_pos hpos)


end
end FN27269

end

section

open scoped BigOperators ComplexConjugate InnerProductSpace
open Finset

namespace FN27269
noncomputable section

def singletBlockForm (v : State (n+2)) (d k : ℕ) (h : d+k ≤ n+1) : ℝ :=
  ∑ i : Fin k, (1/3 : ℝ) * l2 (cap ⟨d+i.val, by omega⟩ v)^2

theorem singletBlockForm_nonneg (v : State (n+2)) (d k : ℕ) (h : d+k ≤ n+1) :
    0 ≤ singletBlockForm v d k h := by
  unfold singletBlockForm
  positivity

theorem singletBlockForm_zero (v : State (n+2)) (d : ℕ) (h : d+0 ≤ n+1) :
    singletBlockForm v d 0 h = 0 := by simp [singletBlockForm]

theorem singletBlockForm_full (v : State (n+2)) :
    singletBlockForm v 0 (n+1) (by omega) = (pairing v (hamiltonian v)).re := by
  simp only [singletBlockForm, hamiltonian, pair_sum, Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  have hi : (⟨0+i.val, by omega⟩ : Fin (n+1)) = i := Fin.ext (by simp)
  rw [hi, singlet, pair_scale, pair_flip v (insert i (cap i v)), pairing_insert, ← pair_flip,
    show (1/3 : ℂ) = ((1/3 : ℝ) : ℂ) by norm_num, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ← l2_sq]

theorem singletBlockForm_last (v : State (n+3)) (d k : ℕ) (h : d+k ≤ n+1) :
    singletBlockForm v d k (by omega) = ∑ a : Spin, singletBlockForm (lastSection a v) d k h := by
  unfold singletBlockForm
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [l2_lastSections, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [show (⟨d+i.val, by omega⟩ : Fin (n+2)) =
    (⟨d+i.val, by omega⟩ : Fin (n+1)).castSucc from Fin.ext rfl, lastSection_cap]

theorem singletBlockForm_first (v : State (n+3)) (d k : ℕ) (h : d+k ≤ n+1) :
    singletBlockForm v (d+1) k (by omega) = ∑ a : Spin, singletBlockForm (sectionAt a v) d k h := by
  unfold singletBlockForm
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [l2_sections, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [show (⟨d+1+i.val, by omega⟩ : Fin (n+2)) =
    (⟨d+i.val, by omega⟩ : Fin (n+1)).succ from Fin.ext (by simp; omega), sectionAt_cap_succ]

theorem singletBlockForm_split (v : State (n+2)) (d k l : ℕ) (h : d+(k+l) ≤ n+1) :
    singletBlockForm v d (k+l) h =
      singletBlockForm v d k (by omega) + singletBlockForm v (d+k) l (by omega) := by
  unfold singletBlockForm
  rw [Fin.sum_univ_add]
  congr 1
  apply sum_congr rfl
  intro i _
  congr 4
  apply Fin.ext
  simp
  omega

def blockPenalty (k : ℕ) (η : ℝ) : ℝ :=
  3 * ((k : ℝ) + ‖tripletMap (k+1)‖^2 / η)

theorem blockPenalty_nonneg (k : ℕ) (η : ℝ) (hη : 0 < η) :
    0 ≤ blockPenalty k η := by unfold blockPenalty; positivity

private theorem full_penalty_bound (n : ℕ) (v : Hilbert (n+2)) (η : ℝ) (hη : 0 < η) :
    (⟪v, tripletMap (n+2) v⟫_ℂ).re ≤
      (groundTripletMax n + η)*‖v‖^2 +
        blockPenalty (n+1) η * (⟪v, singletHamiltonian n v⟫_ℂ).re := by
  let G := groundSpace (n+2)
  let B := tripletMap (n+2)
  have hv : v ∈ G ⊔ Gᗮ := by
    rw [G.isCompl_orthogonal.sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hv
  have horth := (Submodule.mem_orthogonal G w).mp hw u hu
  have hn : ‖u + w‖^2 = ‖u‖^2 + ‖w‖^2 :=
    by simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  have hh : (⟪u+w, singletHamiltonian n (u+w)⟫_ℂ).re =
      (⟪w, singletHamiltonian n w⟫_ℂ).re := by
    have hHu : singletHamiltonian n u = 0 :=
      LinearMap.mem_ker.mp ((singletHamiltonian_ker n).symm ▸ hu)
    have hsym := singletHamiltonian_symmetric n u w
    rw [hHu, inner_zero_left] at hsym
    simp only [map_add, hHu, zero_add, inner_add_left, ← hsym, zero_add]
  have hgap := singlet_gap_on_ground_orthogonal n w hw
  have hwenergy : ‖w‖^2 ≤ 3 * (⟪w, singletHamiltonian n w⟫_ℂ).re := by
    have h := mul_le_mul_of_nonneg_right (gap_lower (n+2)) (sq_nonneg ‖w‖)
    linarith
  have huB := (groundTripletMax_spec n).1 ⟨u, hu⟩
  change (⟪u, B u⟫_ℂ).re ≤ groundTripletMax n*‖u‖^2 at huB
  have hwB := (tripletMap_expectation_bounds n w).2
  change (⟪w, B w⟫_ℂ).re ≤ (n+1 : ℝ)*‖w‖^2 at hwB
  have hcross : (⟪u, B w⟫_ℂ).re ≤ ‖B‖ * ‖u‖ * ‖w‖ := by
    calc
      _ ≤ ‖⟪u, B w⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖u‖ * ‖B w‖ := norm_inner_le_norm _ _
      _ ≤ ‖u‖ * (‖B‖ * ‖w‖) := mul_le_mul_of_nonneg_left (B.le_opNorm w) (norm_nonneg _)
      _ = _ := by ring
  have hsym : (⟪w, B u⟫_ℂ).re = (⟪u, B w⟫_ℂ).re := by
    have h := tripletMap_symmetric (n+2) u w
    change ⟪B u,w⟫_ℂ = ⟪u,B w⟫_ℂ at h
    rw [← inner_conj_symm (𝕜 := ℂ) w (B u), h]
    rfl
  have habs : 2 * ‖B‖ * ‖u‖ * ‖w‖ ≤ η*‖u‖^2 + (‖B‖^2/η)*‖w‖^2 := by
    apply le_of_mul_le_mul_right _ hη
    have he : (η*‖u‖^2 + (‖B‖^2/η)*‖w‖^2)*η =
        η^2*‖u‖^2 + ‖B‖^2*‖w‖^2 := by field_simp
    rw [he]
    nlinarith only [sq_nonneg (η*‖u‖ - ‖B‖*‖w‖)]
  have hcoef : 0 ≤ (n+1 : ℝ) + ‖B‖^2/η := by positivity
  have hpen := mul_le_mul_of_nonneg_left hwenergy hcoef
  have ha : 0 ≤ groundTripletMax n + η := by
    have h := groundMaxLength_nonneg (n+2)
    change 0 ≤ groundTripletMax n at h
    linarith
  have hrest := mul_nonneg ha (sq_nonneg ‖w‖)
  rw [hn, hh]
  change (⟪u+w, B (u+w)⟫_ℂ).re ≤ _
  simp only [map_add, inner_add_right, inner_add_left, Complex.add_re, hsym]
  simp only [blockPenalty, Nat.cast_add, Nat.cast_one]
  change _ ≤ _ + (3*((n+1:ℝ)+‖B‖^2/η))*_
  nlinarith only [huB, hwB, hcross, habs, hpen, hrest]

theorem block_penalty_bound (v : State (n+2)) (d k : ℕ) (h : d+k ≤ n+1)
    (η : ℝ) (hη : 0 < η) :
    blockForm v d k h ≤ (groundMaxLength (k+1)+η)*l2 v^2 +
      blockPenalty k η * singletBlockForm v d k h := by
  induction n generalizing d k with
  | zero =>
    by_cases hk : k=0
    · subst k
      simp [blockForm, groundMaxLength, singletBlockForm]
      positivity
    · have hd : d=0 := by omega
      have hk' : k=1 := by omega
      subst d
      subst k
      rw [blockForm_full, singletBlockForm_full, pairing_inner, pairing_inner]
      exact full_penalty_bound 0 (WithLp.toLp 2 v) η hη
  | succ n ih =>
    by_cases hk : k=0
    · subst k
      simp [blockForm, groundMaxLength, singletBlockForm]
      positivity
    · cases d with
      | zero =>
        by_cases he : k=n+2
        · subst k
          rw [blockForm_full, singletBlockForm_full, pairing_inner, pairing_inner]
          exact full_penalty_bound (n+1) (WithLp.toLp 2 v) η hη
        · have hh : 0+k ≤ n+1 := by omega
          rw [blockForm_last v 0 k hh, singletBlockForm_last v 0 k hh, l2_lastSections,
            mul_sum, mul_sum, ← sum_add_distrib]
          exact sum_le_sum fun a _ => ih (lastSection a v) 0 k hh
      | succ d =>
        have hh : d+k ≤ n+1 := by omega
        rw [blockForm_first v d k hh, singletBlockForm_first v d k hh, l2_sections,
          mul_sum, mul_sum, ← sum_add_distrib]
        exact sum_le_sum fun a _ => ih (sectionAt a v) d k hh


end
end FN27269

end

section

open scoped BigOperators ComplexConjugate InnerProductSpace
open Finset Filter Set Topology

namespace FN27269
noncomputable section

theorem blockForm_le_length (v : State (n+2)) (d k : ℕ) (h : d+k ≤ n+1) :
    blockForm v d k h ≤ (k : ℝ)*l2 v^2 := by
  induction k with
  | zero => simp [blockForm]
  | succ k ih =>
    rw [blockForm_split v d k 1]
    have ha := ih (by omega)
    have hb := blockForm_single_le v (d+k) (by omega)
    push_cast
    linarith

/-- Disjoint blocks, with a singlet-energy penalty uniform in the number of blocks. -/
theorem disjoint_blocks_bound (v : State (n+2)) (d k q r : ℕ)
    (h : d+(q*(k+1)+r) ≤ n+1) (η : ℝ) (hη : 0 < η) :
    blockForm v d (q*(k+1)+r) h ≤
      ((q : ℝ)*(groundMaxLength (k+1)+η+1)+r)*l2 v^2 +
      blockPenalty k η * singletBlockForm v d (q*(k+1)+r) h := by
  induction q generalizing d with
  | zero =>
    simp only [zero_mul, zero_add, Nat.cast_zero] at *
    have h₁ := blockForm_le_length v d r (by omega)
    have h₂ := mul_nonneg (blockPenalty_nonneg k η hη) (singletBlockForm_nonneg v d r (by omega))
    linarith
  | succ q ih =>
    have he : (q+1)*(k+1)+r = (k+1)+(q*(k+1)+r) := by ring
    have ht : blockForm v d ((q+1)*(k+1)+r) h =
        blockForm v d k (by omega) + blockForm v (d+k) 1 (by omega) +
          blockForm v (d+(k+1)) (q*(k+1)+r) (by omega) := by
      calc
        _ = blockForm v d ((k+1)+(q*(k+1)+r)) (by omega) := by congr 1
        _ = _ := by rw [blockForm_split v d (k+1), blockForm_split v d k 1]
    have hs : singletBlockForm v d ((q+1)*(k+1)+r) h =
        singletBlockForm v d k (by omega) + singletBlockForm v (d+k) 1 (by omega) +
          singletBlockForm v (d+(k+1)) (q*(k+1)+r) (by omega) := by
      calc
        _ = singletBlockForm v d ((k+1)+(q*(k+1)+r)) (by omega) := by congr 1
        _ = _ := by rw [singletBlockForm_split v d (k+1), singletBlockForm_split v d k 1]
    rw [ht, hs]
    have h₁ := block_penalty_bound v d k (by omega) η hη
    have h₂ := blockForm_single_le v (d+k) (by omega)
    have h₃ := ih (d+(k+1)) (by omega)
    have h₄ := mul_nonneg (blockPenalty_nonneg k η hη)
      (singletBlockForm_nonneg v (d+k) 1 (by omega))
    push_cast
    linarith

theorem excitedMax_attained (n : ℕ) :
    ∃ v : State (n+2), hamiltonian v = (gap (n+2) : ℂ) • v ∧ l2 v = 1 ∧
      (pairing v (tripletSum (n+2) v)).re = excitedTripletMax n := by
  obtain ⟨q, hqnorm, hq⟩ := (excitedTriplet_extrema_attained n).2
  let v : State (n+2) := WithLp.ofLp q.val
  have hv := (mem_excitedSpace n q.val).mp q.property
  refine ⟨v, congrArg WithLp.ofLp hv, hqnorm, ?_⟩
  rw [pairing_inner]
  change (⟪q.val, tripletMap (n+2) q.val⟫_ℂ).re = _
  rw [← excitedTriplet_inner, hq]
  have hs := inner_smul_right (𝕜 := ℂ) q q (excitedTripletMax n : ℂ)
  have hn := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) q
  have hnorm : ‖q‖ = 1 := hqnorm
  rw [hs, hn, hnorm]
  simp

theorem gap_le_one (n : ℕ) : gap (n+2) ≤ 1 := by
  have hp : (0:ℝ) < n+2 := by positivity
  have ha : 0 ≤ Real.pi / (n+2) := by positivity
  have hb : Real.pi / (n+2) ≤ Real.pi/2 := by
    apply div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num)
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hc := Real.cos_nonneg_of_mem_Icc (show Real.pi/(n+2) ∈ Icc (-(Real.pi/2)) (Real.pi/2)
    from ⟨by linarith [Real.pi_pos], hb⟩)
  unfold gap
  push_cast
  linarith

theorem excitedTripletMax_block_upper (n k : ℕ) (η : ℝ) (hη : 0 < η) :
    excitedTripletMax n ≤
      ((n+1)/(k+1) : ℕ) * (groundMaxLength (k+1)+η+1) + k + blockPenalty k η := by
  obtain ⟨v, hv, hn, hf⟩ := excitedMax_attained n
  let q := (n+1)/(k+1)
  let r := (n+1)%(k+1)
  have hdiv : q*(k+1)+r = n+1 := by
    dsimp [q,r]
    exact Nat.div_add_mod' _ _
  have hr : r ≤ k := by
    have hh := Nat.mod_lt (n+1) (show 0<k+1 by omega)
    dsimp [r]
    omega
  have h := disjoint_blocks_bound v 0 k q r (by omega) η hη
  have hb : blockForm v 0 (q*(k+1)+r) (by omega) =
      (pairing v (tripletSum (n+2) v)).re := by
    rw [← blockForm_full]
    congr 1
  have hs : singletBlockForm v 0 (q*(k+1)+r) (by omega) = gap (n+2) := by
    calc
      _ = singletBlockForm v 0 (n+1) (by omega) := by congr 1
      _ = _ := by
        rw [singletBlockForm_full, hv, pair_scale, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, ← l2_sq, hn, one_pow, mul_one]
  rw [hb, hf, hs, hn, one_pow, mul_one] at h
  have hp := mul_le_mul_of_nonneg_left (gap_le_one n) (blockPenalty_nonneg k η hη)
  have hr' : (r:ℝ) ≤ k := by exact_mod_cast hr
  change excitedTripletMax n ≤ (q:ℝ)*_ + _ + _
  linarith


end
end FN27269

end
