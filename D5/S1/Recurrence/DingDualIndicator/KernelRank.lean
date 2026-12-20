/- GID: D5/S1/Recurrence/DingDualIndicator/KernelRank
   generality: I
   mirror-B: D5/B/S1/Recurrence/DingDualIndicator/KernelRank
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Ding's full rational 2-kernel has rank r^2 + 3r + 3 for every positive r. -/

import D5.S1.Recurrence.DingDualIndicator.SuffixOutput
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
The rational rank of Ding's dual indicator sequence is computed by comparing its full
2-kernel span with the suffix observations of the reachable residue blocks.
-/

namespace D5.S1.Recurrence.DingDualIndicator

noncomputable section

/-! ## Binary suffix observations and the kernel span -/

private def wordSpan (r : ℕ) : Submodule ℚ (Module.Dual ℚ (StateSpace r)) :=
  Submodule.span ℚ (Set.range (wordOutput r))

private theorem ker_outputMap_eq_dualCoannihilator (r : ℕ) :
    (outputMap r).ker = (wordSpan r).dualCoannihilator := by
  apply SetLike.coe_injective
  rw [wordSpan, Submodule.coe_dualCoannihilator_span]
  ext v
  simp only [SetLike.mem_coe, LinearMap.mem_ker, Set.mem_ofPred_eq, Set.forall_mem_range]
  exact ⟨fun h w => congrFun h w, fun h => funext h⟩

private def appendIndex (n : ℕ) : List Bool → ℕ
  | [] => n
  | d :: w => appendIndex (2 * n + d.toNat) w

private theorem appendIndex_append (n : ℕ) (u w : List Bool) :
    appendIndex n (u ++ w) = appendIndex (appendIndex n u) w := by
  induction u generalizing n with
  | nil => rfl
  | cons d u ih => exact ih _

private theorem appendIndex_eq (n : ℕ) (w : List Bool) :
    appendIndex n w = 2 ^ w.length * n + appendIndex 0 w := by
  induction w generalizing n with
  | nil => simp [appendIndex]
  | cons d w ih =>
    simp only [appendIndex, List.length_cons, Nat.mul_zero, Nat.zero_add]
    rw [ih (2 * n + d.toNat), ih d.toNat, pow_succ]
    ring

private theorem appendIndex_lt (w : List Bool) : appendIndex 0 w < 2 ^ w.length := by
  induction w with
  | nil => decide
  | cons d w ih =>
    have hp : 0 < (2 : ℕ) ^ w.length := by positivity
    cases d <;> simp only [appendIndex, Bool.toNat, mul_zero, zero_add,
      List.length_cons, pow_succ] <;> rw [appendIndex_eq _ w] <;> simp at * <;> omega

private theorem exists_word_of_offset (e a : ℕ) (ha : a < 2 ^ e) :
    ∃ w : List Bool, w.length = e ∧ appendIndex 0 w = a := by
  induction e generalizing a with
  | zero =>
    have : a = 0 := by simp at ha; omega
    exact ⟨[], rfl, this.symm⟩
  | succ e ih =>
    have hd : a / 2 < 2 ^ e := by rw [pow_succ] at ha; omega
    obtain ⟨w, hw, hval⟩ := ih _ hd
    refine ⟨w ++ [a % 2 == 1], by simp [hw], ?_⟩
    rw [appendIndex_append, hval]
    change 2 * (a / 2) + (a % 2 == 1).toNat = a
    by_cases h : a % 2 = 1
    · rw [h]
      change 2 * (a / 2) + 1 = a
      omega
    · have h0 : a % 2 = 0 := by omega
      rw [h0]
      change 2 * (a / 2) + 0 = a
      omega

private theorem wordEnd_liftedState {r : ℕ} (hr : 1 ≤ r) (n : ℕ) (w : List Bool) :
    wordEnd r w (liftedState hr n) = liftedState hr (appendIndex n w) := by
  induction w generalizing n with
  | nil => rfl
  | cons d w ih =>
    cases d
    · simpa [wordEnd, appendIndex, stepLeft_liftedState] using ih (2 * n)
    · simpa [wordEnd, appendIndex, stepRight_liftedState] using ih (2 * n + 1)

private def evalOnStates {r : ℕ} (hr : 1 ≤ r) :
    Module.Dual ℚ (StateSpace r) →ₗ[ℚ] (ℕ → ℚ) where
  toFun f n := f (liftedState hr n)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem evalOnStates_injective {r : ℕ} (hr : 1 ≤ r) :
    Function.Injective (evalOnStates hr) := by
  intro f g h
  exact LinearMap.ext_on_range (span_liftedState hr) (congrFun h)

/-- Definition 1 of arXiv:2612.17056, with the integer terms represented in ℚ. -/
private def kernel2Span (r : ℕ) : Submodule ℚ (ℕ → ℚ) :=
  Submodule.span ℚ (Set.range (fun ea : (Σ e : ℕ, Fin (2 ^ e)) =>
    fun n : ℕ => (b r (2 ^ ea.1 * n + ea.2.val) : ℚ)))

private theorem evalOnStates_wordOutput {r : ℕ} (hr : 1 ≤ r) (w : List Bool) (n : ℕ) :
    evalOnStates hr (wordOutput r w) n = (b r (appendIndex n w) : ℚ) := by
  change readState r (wordEnd r w (liftedState hr n)) = _
  rw [wordEnd_liftedState, readState_liftedState]

private theorem kernel2Span_eq_map {r : ℕ} (hr : 1 ≤ r) :
    kernel2Span r = (wordSpan r).map (evalOnStates hr) := by
  rw [kernel2Span, wordSpan, Submodule.map_span]
  congr 1
  ext f
  constructor
  · rintro ⟨⟨e, a⟩, rfl⟩
    obtain ⟨w, hw, hval⟩ := exists_word_of_offset e a.val a.isLt
    refine ⟨wordOutput r w, ⟨w, rfl⟩, funext fun n => ?_⟩
    rw [evalOnStates_wordOutput, appendIndex_eq, hw, hval]
  · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
    refine ⟨⟨w.length, ⟨appendIndex 0 w, appendIndex_lt w⟩⟩, funext fun n => ?_⟩
    rw [evalOnStates_wordOutput]
    exact congrArg (fun k => (b r k : ℚ)) (appendIndex_eq n w).symm

instance (r : ℕ) : FiniteDimensional ℚ (StateSpace r) :=
  FiniteDimensional.of_finrank_pos (by rw [finrank_stateSpace]; omega)

private theorem finite_kernel2Span {r : ℕ} (hr : 1 ≤ r) :
    Module.Finite ℚ (kernel2Span r) := by
  rw [kernel2Span_eq_map hr]
  infer_instance

/-- The actual 2-kernel span and the nullity of the full suffix output
account for the entire reachable block space. -/
private theorem finrank_kernel2Span_add_finrank_outputKer {r : ℕ} (hr : 1 ≤ r) :
    Module.finrank ℚ (kernel2Span r) + Module.finrank ℚ (outputMap r).ker =
      r ^ 2 + 4 * r + 2 := by
  have he := (Submodule.equivMapOfInjective (evalOnStates hr)
    (evalOnStates_injective hr) (wordSpan r)).finrank_eq
  rw [kernel2Span_eq_map hr, ← he, ker_outputMap_eq_dualCoannihilator]
  have h := Subspace.finrank_add_finrank_dualCoannihilator_eq
    (K := ℚ) (V := StateSpace r) (wordSpan r)
  exact h.trans (finrank_stateSpace r)

/-- The rank in Ding's Question 4 is the dimension of the full 2-kernel span. -/
private theorem ding_q4 {r : ℕ} (hr : 1 ≤ r) :
    Module.Finite ℚ (kernel2Span r) ∧
      Module.finrank ℚ (kernel2Span r) = r ^ 2 + 3 * r + 3 := by
  refine ⟨finite_kernel2Span hr, ?_⟩
  have h := finrank_kernel2Span_add_finrank_outputKer hr
  rw [finrank_ker_outputMap hr] at h
  have he : 4 * r = 3 * r + r := by omega
  rw [he] at h
  omega

/-! ## The integer recurrence and its full 2-kernel rank -/

/-- The integer recurrence in Question 4 of arXiv:2612.17056. -/
def ArxivDingRecurrence (r : ℕ) (a : ℕ → ℤ) : Prop :=
  a 0 = 0 ∧ a 1 = 1 ∧ ∀ n : ℕ,
    a (2 * n) = a n ∧
      a (2 * n + 1) = a n + a (n + (if (2 : ℤ) ^ r ∣ a n then 1 else 0))

/-- The rational span of the 2-kernel from Definition 1. -/
def arxivKernel2Span (a : ℕ → ℤ) : Submodule ℚ (ℕ → ℚ) :=
  Submodule.span ℚ (Set.range (fun ea : (Σ e : ℕ, Fin (2 ^ e)) =>
    fun n : ℕ => (a (2 ^ ea.1 * n + ea.2.val) : ℚ)))

theorem cast_b_arxivDingRecurrence (r : ℕ) :
    ArxivDingRecurrence r (fun n => (b r n : ℤ)) := by
  refine ⟨by simp, by simp, fun n => ⟨?_, ?_⟩⟩
  · exact congrArg (fun x : ℕ => (x : ℤ)) (b_even r n)
  · change ((b r (2 * n + 1) : ℕ) : ℤ) =
      (b r n : ℤ) + (b r (n + (if (2 : ℤ) ^ r ∣ (b r n : ℤ) then 1 else 0)) : ℤ)
    have hm : ((modulus r : ℕ) : ℤ) = (2 : ℤ) ^ r := by simp [modulus]
    have hd : (2 : ℤ) ^ r ∣ (b r n : ℤ) ↔ modulus r ∣ b r n := by
      rw [← hm]
      exact Int.natCast_dvd_natCast
    rw [b_odd_dvd]
    by_cases h : modulus r ∣ b r n
    · simp [h, hd.mpr h]
    · have hn : ¬ (2 : ℤ) ^ r ∣ (b r n : ℤ) := fun he => h (hd.mp he)
      simp [h, hn, two_mul]

private theorem eq_cast_b_of_arxivDingRecurrence {r : ℕ} {a : ℕ → ℤ}
    (ha : ArxivDingRecurrence r a) : a = fun n => (b r n : ℤ) := by
  obtain ⟨h₀, h₁, h⟩ := ha
  obtain ⟨hb₀, hb₁, hb⟩ := cast_b_arxivDingRecurrence r
  funext k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hsmall : k ≤ 1
    · rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
      · exact h₀.trans hb₀.symm
      · exact h₁.trans hb₁.symm
    · let n := k / 2
      have hn : n < k := by dsimp [n]; omega
      have hpar : k = 2 * n ∨ k = 2 * n + 1 := by dsimp [n]; omega
      rcases hpar with hpar | hpar
      · rw [hpar, (h n).1]
        exact (ih n hn).trans (hb n).1.symm
      · have hn' : n + 1 < k := by omega
        rw [hpar, (h n).2]
        change a n + a (n + (if (2 : ℤ) ^ r ∣ a n then 1 else 0)) =
          (b r (2 * n + 1) : ℤ)
        have hbn := (hb n).2
        beta_reduce at hbn
        rw [hbn]
        by_cases hd : (2 : ℤ) ^ r ∣ a n
        · have hd' : (2 : ℤ) ^ r ∣ (b r n : ℤ) := (ih n hn) ▸ hd
          simp only [ite_eq_left hd, ite_eq_left hd']
          rw [ih n hn, ih (n + 1) hn']
        · have hd' : ¬ (2 : ℤ) ^ r ∣ (b r n : ℤ) := (ih n hn) ▸ hd
          simp only [ite_eq_right hd, ite_eq_right hd', Nat.add_zero]
          rw [ih n hn]

private theorem arxivKernel2Span_cast_b (r : ℕ) :
    arxivKernel2Span (fun n => (b r n : ℤ)) = kernel2Span r := by
  simp only [arxivKernel2Span, kernel2Span, Int.cast_natCast]

/-- Ding’s Question 4 for every positive exponent and the full rational 2-kernel. -/
theorem ding_q4_arxiv {r : ℕ} (hr : 1 ≤ r) {a : ℕ → ℤ} (ha : ArxivDingRecurrence r a) :
    Module.Finite ℚ (arxivKernel2Span a) ∧
      Module.finrank ℚ (arxivKernel2Span a) = r ^ 2 + 3 * r + 3 := by
  rw [eq_cast_b_of_arxivDingRecurrence ha, arxivKernel2Span_cast_b]
  exact ding_q4 hr

end

end D5.S1.Recurrence.DingDualIndicator
