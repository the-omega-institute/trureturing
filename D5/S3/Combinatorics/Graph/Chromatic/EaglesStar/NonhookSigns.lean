/- GID: D5/S3/Combinatorics/Graph/Chromatic/EaglesStar/NonhookSigns
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Chromatic/EaglesStar/NonhookSigns
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Maps, lit/eagles2022hchromatic]
   utility: none
   digest: An ordinary nonsingleton block cancels the alternating cutoff factor, giving the nonhook and edgeless signs. -/

import D5.S3.Combinatorics.Graph.Chromatic.EaglesStar.ColorPartitions
import D5.S3.Combinatorics.Graph.Chromatic.EaglesStar.RefinementCounts
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! An ordinary nonsingleton block cancels the alternating cutoff factor, giving the nonhook and edgeless signs. -/

set_option Elab.async false

namespace D5.S3.Combinatorics.Graph.Chromatic.EaglesStar
open Finset Polynomial
open scoped BigOperators

/-- The unsigned coefficient of the distinguished block with `h` leaves. -/
def distinguished (h k : ℕ) : ℤ := (k.factorial : ℤ) * Nat.stirlingSecond h k

/-- The unsigned coefficient of an ordinary block of size `q`. -/
def ordinary (q k : ℕ) : ℤ := (k.factorial : ℤ) * Nat.stirlingSecond q (k + 1)

/-- The quotient factor of an ordinary block of size `q + 2`. -/
def quotientFactor (q k : ℕ) : ℤ := distinguished (q + 1) (k + 1)

theorem ordinary_zero (q : ℕ) :
    ordinary (q + 2) 0 = quotientFactor q 0 := by
  simp [ordinary, quotientFactor, distinguished, Nat.stirlingSecond_succ_succ,
    Nat.stirlingSecond_succ_zero]

theorem ordinary_succ (q k : ℕ) :
    ordinary (q + 2) (k + 1) = quotientFactor q (k + 1) + quotientFactor q k := by
  unfold ordinary quotientFactor distinguished
  rw [Nat.stirlingSecond_succ_succ (q + 1) (k + 1), Nat.factorial_succ (k + 1)]
  simp only [Nat.cast_add, Nat.cast_mul]
  ring

/-- Signed coefficients in the refinement generating series. -/
def signed (c : ℕ → ℤ) (k : ℕ) : ℤ := (-1) ^ k * c k

def cumulative (f : ℕ → ℤ) (k : ℕ) : ℤ := ∑ s ∈ range (k + 1), f s

def convolution (f g : ℕ → ℤ) (k : ℕ) : ℤ :=
  ∑ s ∈ range (k + 1), f s * g (k - s)

/-- The signed ordinary factor is the difference of two adjacent quotient
coefficients. This is the coefficient form of `C_q(-z) = (1-z)A_{q-1}(-z)/(-z)`. -/
theorem signed_ordinary_eq_difference (q k : ℕ) :
    signed (ordinary (q + 2)) k =
      signed (quotientFactor q) k -
        (if k = 0 then 0 else signed (quotientFactor q) (k - 1)) := by
  cases k with
  | zero => simp [signed, ordinary_zero]
  | succ k =>
    simp only [ordinary_succ, signed, Nat.succ_ne_zero, ite_false, Nat.succ_sub_one, pow_succ]
    ring

private theorem cumulative_difference (f : ℕ → ℤ) (k : ℕ) :
    cumulative (fun j => f j - (if j = 0 then 0 else f (j - 1))) k = f k := by
  induction k with
  | zero => simp [cumulative]
  | succ k ih =>
    rw [cumulative, Finset.sum_range_succ]
    change cumulative _ k + _ = _
    rw [ih]
    simp

/-- An ordinary nonsingleton block cancels the cumulative cutoff, even after
convolution with the rest of the refinement series. -/
theorem cumulative_convolution_ordinary (f : ℕ → ℤ) (q k : ℕ) :
    cumulative (convolution f (signed (ordinary (q + 2)))) k =
      convolution f (signed (quotientFactor q)) k := by
  have hd (j : ℕ) :
      convolution f (signed (ordinary (q + 2))) j =
        convolution f (signed (quotientFactor q)) j -
          (if j = 0 then 0 else convolution f (signed (quotientFactor q)) (j - 1)) := by
    cases j with
    | zero => simp [convolution, signed_ordinary_eq_difference]
    | succ j =>
      simp only [convolution, signed_ordinary_eq_difference, mul_sub, Finset.sum_sub_distrib,
        Nat.succ_ne_zero, ite_false, Nat.succ_sub_one]
      congr 1
      rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, ite_true, mul_zero, add_zero]
      apply Finset.sum_congr rfl
      intro s hs
      have h := Finset.mem_range.mp hs
      rw [ite_eq_right (by omega : j + 1 - s ≠ 0), show j + 1 - s - 1 = j - s by omega]
  unfold cumulative
  simp_rw [hd]
  exact cumulative_difference _ _

theorem cumulative_signed_ordinary (q k : ℕ) :
    cumulative (signed (ordinary (q + 2))) k = signed (quotientFactor q) k := by
  unfold cumulative
  simp_rw [signed_ordinary_eq_difference]
  exact cumulative_difference _ _

theorem convolution_signed (f g : ℕ → ℤ) (k : ℕ) :
    convolution (signed f) (signed g) k = signed (convolution f g) k := by
  unfold convolution
  rw [signed, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  have he : s + (k - s) = k := by have := Finset.mem_range.mp hs; omega
  unfold signed
  calc
    (-1 : ℤ) ^ s * f s * ((-1) ^ (k - s) * g (k - s)) =
        (-1 : ℤ) ^ (s + (k - s)) * (f s * g (k - s)) := by rw [pow_add]; ring
    _ = _ := by rw [he]

theorem signed_nonhook_refinement_nonneg (f : ℕ → ℤ) (hf : ∀ i, 0 ≤ f i) (q k : ℕ) :
    0 ≤ (-1 : ℤ) ^ k *
      cumulative (convolution (signed f) (signed (ordinary (q + 2)))) k := by
  rw [cumulative_convolution_ordinary, convolution_signed, signed, ← mul_assoc, ← mul_pow]
  simp only [neg_mul, neg_neg, one_mul, one_pow]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hf i) (by
    unfold quotientFactor distinguished
    positivity)

/-- After applying omega, a refinement with an ordinary nonsingleton block
has the cutoff sign `(-1)^(N-L)`. -/
theorem omega_nonhook_refinement_nonneg (f : ℕ → ℤ) (hf : ∀ i, 0 ≤ f i)
    (q m L N : ℕ) (hm : m ≤ L) (hL : L ≤ N) :
    0 ≤ (-1 : ℤ) ^ (N - L) *
      ((-1 : ℤ) ^ (N - m) *
        cumulative (convolution (signed f) (signed (ordinary (q + 2)))) (L - m)) := by
  have he : N - m = (N - L) + (L - m) := by omega
  rw [he, pow_add, ← mul_assoc, ← mul_assoc, ← mul_pow]
  simp only [neg_mul, neg_neg, one_mul, one_pow]
  exact signed_nonhook_refinement_nonneg f hf q (L - m)


end D5.S3.Combinatorics.Graph.Chromatic.EaglesStar

namespace D5.S3.Combinatorics.Graph.Chromatic.EaglesStar

open Finset
open scoped BigOperators Classical

noncomputable section

variable {α : Type*} [Fintype α]

def extraBlocks (r : Setoid α) : ℕ := Fintype.card (Quotient r) - 1

def localSignedWeight (r : Setoid α) : ℚ :=
  (-1 : ℚ) ^ extraBlocks r * (extraBlocks r).factorial

omit [Fintype α] in
private theorem quotient_nonempty [Nonempty α] (r : Setoid α) : Nonempty (Quotient r) :=
  Nonempty.map (Quotient.mk r) inferInstance

private theorem extraBlocks_succ [Nonempty α] (r : Setoid α) :
    extraBlocks r + 1 = Fintype.card (Quotient r) := by
  let := quotient_nonempty r
  have hp : 0 < Fintype.card (Quotient r) := Fintype.card_pos
  unfold extraBlocks
  omega

theorem localWeight_cutoff {q : ℕ} [Nonempty α] (hq : Fintype.card α = q + 2) (K : ℕ) :
    (∑ r : Setoid α, if extraBlocks r ≤ K then localSignedWeight r else 0) =
      (-1 : ℚ) ^ K * (quotientFactor q K : ℚ) := by
  rw [← Finset.sum_filter]
  have he :
      (∑ r ∈ (Finset.univ : Finset (Setoid α)).filter (fun r => extraBlocks r ≤ K),
        localSignedWeight r) =
      ∑ k ∈ range (K + 1), (-1 : ℚ) ^ k * (ordinary (q + 2) k : ℚ) := by
    have hf : (Finset.univ : Finset (Setoid α)).filter (fun r => extraBlocks r ≤ K) =
        Finset.univ.filter (fun r => extraBlocks r ∈ range (K + 1)) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_range_succ_iff]
    rw [hf, ← Finset.sum_fiberwise_eq_sum_filter (s := Finset.univ) (t := range (K + 1))
      (g := extraBlocks) (f := localSignedWeight)]
    apply Finset.sum_congr rfl
    intro k _
    have hs : (Finset.univ : Finset (Setoid α)).filter (fun r => extraBlocks r = k) =
        Finset.univ.filter (fun r => Fintype.card (Quotient r) = k + 1) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hh := extraBlocks_succ r
      omega
    have hs' (r : Setoid α) (hr : r ∈ Finset.univ.filter (fun r => extraBlocks r = k)) :
        localSignedWeight r = (-1 : ℚ) ^ k * (k.factorial : ℚ) := by
      unfold localSignedWeight
      rw [(Finset.mem_filter.mp hr).2]
    rw [Finset.sum_congr rfl hs', Finset.sum_const, hs, nsmul_eq_mul]
    have hc :
        ((Finset.univ : Finset (Setoid α)).filter
          (fun r => Fintype.card (Quotient r) = k + 1)).card =
          Nat.stirlingSecond (q + 2) (k + 1) := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      exact (partitionCount_eq_stirlingSecond (k + 1)).trans (by rw [hq])
    rw [hc]
    simp only [ordinary, Int.cast_mul, Int.cast_natCast]
    ring
  rw [he]
  have h := congrArg (fun z : ℤ => (z : ℚ)) (cumulative_signed_ordinary q K)
  simpa only [cumulative, signed, Int.cast_sum, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one] using h

omit [Fintype α] in
private theorem block_nonempty' (s : Setoid α) (c : Quotient s) : Nonempty (Block s c) := by
  obtain ⟨x,hx⟩ := Quotient.mk_surjective c
  exact ⟨⟨x,hx⟩⟩

theorem refine_card_extras (s : Setoid α) (f : (c : Quotient s) → Setoid (Block s c)) :
    Fintype.card (Quotient (assembleRefinement s f)) =
      Fintype.card (Quotient s) + ∑ c, extraBlocks (f c) := by
  rw [card_assembleRefinement]
  have he (c : Quotient s) : Fintype.card (Quotient (f c)) = extraBlocks (f c) + 1 := by
    let := block_nonempty' s c
    exact (extraBlocks_succ (f c)).symm
  simp only [he, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, add_comm, Nat.cast_id]

theorem assemble_weight (s : Setoid α) (f : (c : Quotient s) → Setoid (Block s c)) :
    refinementWeight (assembleRefinement s f) s = ∏ c, localSignedWeight (f c) := by
  unfold refinementWeight localSignedWeight extraBlocks
  apply Finset.prod_congr rfl
  intro c _
  have he := congrFun ((refinementEquiv s).apply_symm_apply f) c
  change onBlock (assembleRefinement s f) s c = f c at he
  rw [he]

private theorem pi_cutoff_nonneg (s : Setoid α) (c : Quotient s)
    (q : ℕ) (hq : Fintype.card (Block s c) = q + 2)
    (P : ((j : Quotient s) → Setoid (Block s j)) → Prop)
    (hP : ∀ f g, (∀ j, j ≠ c → f j = g j) → (P f ↔ P g)) (K : ℕ) :
    0 ≤ (-1 : ℚ) ^ K *
      ∑ f : (j : Quotient s) → Setoid (Block s j),
        if P f ∧ (∑ j, extraBlocks (f j)) ≤ K then ∏ j, localSignedWeight (f j) else 0 := by
  let Y : Quotient s → Type _ := fun j => Setoid (Block s j)
  let e := Equiv.piSplitAt c Y
  have hsp : (∑ f : (j : Quotient s) → Setoid (Block s j),
       if P f ∧ (∑ j, extraBlocks (f j)) ≤ K then ∏ j, localSignedWeight (f j) else 0) =
      ∑ pair : Y c × ((j : {j // j ≠ c}) → Y j.1),
        if P (e.symm pair) ∧
            (∑ j : {j // j ≠ c}, extraBlocks (pair.2 j)) + extraBlocks pair.1 ≤ K then
          (∏ j : {j // j ≠ c}, localSignedWeight (pair.2 j)) * localSignedWeight pair.1 else 0 := by
    apply Fintype.sum_equiv e
    intro f
    rw [Equiv.symm_apply_apply]
    have hsum : (∑ j, extraBlocks (f j)) =
        (∑ j : {j // j ≠ c}, extraBlocks (f j)) + extraBlocks (f c) := by
      rw [← Finset.sum_subtype (Finset.univ.erase c) (fun j => by simp)
        (fun j => extraBlocks (f j)), Finset.sum_erase_add _ _ (Finset.mem_univ c)]
    have hprod : (∏ j, localSignedWeight (f j)) =
        (∏ j : {j // j ≠ c}, localSignedWeight (f j)) * localSignedWeight (f c) := by
      rw [← Finset.prod_subtype (Finset.univ.erase c) (fun j => by simp)
        (fun j => localSignedWeight (f j)), Finset.prod_erase_mul _ _ (Finset.mem_univ c)]
    rw [hsum, hprod]
    rfl
  rw [hsp, Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_nonneg
  intro rest _
  let B : ℕ := ∑ j, extraBlocks (rest j)
  let weight : ℚ := ∏ j, localSignedWeight (rest j)
  let seed : Y c := Setoid.ker id
  have hrest (v : Y c) : P (e.symm (v,rest)) ↔ P (e.symm (seed,rest)) := by
    apply hP
    intro j hj
    exact congrFun (congrArg Prod.snd (e.apply_symm_apply (v,rest))) ⟨j,hj⟩ |>.trans
      (congrFun (congrArg Prod.snd (e.apply_symm_apply (seed,rest))) ⟨j,hj⟩).symm
  by_cases hB : B ≤ K
  · by_cases hroot : P (e.symm (seed,rest))
    · have hs :
          (∑ v : Y c, if P (e.symm (v,rest)) ∧ B + extraBlocks v ≤ K then
              weight * localSignedWeight v else 0) =
            weight * ∑ v : Y c, if extraBlocks v ≤ K - B then localSignedWeight v else 0 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro v _
        have he : B + extraBlocks v ≤ K ↔ extraBlocks v ≤ K - B := by omega
        simp [hrest v, hroot, he, mul_ite]
      change 0 ≤ (-1 : ℚ) ^ K * (∑ v : Y c, if P (e.symm (v,rest)) ∧
        B + extraBlocks v ≤ K then weight * localSignedWeight v else 0)
      let := block_nonempty' s c
      rw [hs, localWeight_cutoff hq]
      have hw : weight = (-1 : ℚ) ^ B * ∏ j, ((extraBlocks (rest j)).factorial : ℚ) := by
        unfold weight localSignedWeight B
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      rw [hw]
      have he : B + (K - B) = K := by omega
      have hsign : (-1 : ℚ) ^ B * (-1 : ℚ) ^ (K - B) = (-1 : ℚ) ^ K := by rw [← pow_add, he]
      calc
        0 ≤ (∏ j, ((extraBlocks (rest j)).factorial : ℚ)) * (quotientFactor q (K - B) : ℚ) :=
          mul_nonneg (Finset.prod_nonneg fun j _ => by positivity)
            (by unfold quotientFactor distinguished; positivity)
        _ = _ := by
          have hsq : (-1 : ℚ) ^ K * (-1 : ℚ) ^ K = 1 := by rw [← mul_pow]; simp
          rw [show (-1 : ℚ) ^ K * (((-1 : ℚ) ^ B *
              ∏ j, ((extraBlocks (rest j)).factorial : ℚ)) *
              ((-1 : ℚ) ^ (K - B) * (quotientFactor q (K - B) : ℚ))) =
                ((-1 : ℚ) ^ K * ((-1 : ℚ) ^ B * (-1 : ℚ) ^ (K - B))) *
                  ((∏ j, ((extraBlocks (rest j)).factorial : ℚ)) * (quotientFactor q (K - B) : ℚ)) by ring,
            hsign, hsq, one_mul]
    · have hz : (∑ v : Y c, if P (e.symm (v,rest)) ∧ B + extraBlocks v ≤ K then
          weight * localSignedWeight v else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro v _
        exact ite_eq_right (fun h => hroot ((hrest v).mp h.1))
      change 0 ≤ (-1 : ℚ) ^ K * _
      rw [hz, mul_zero]
  · have hz : (∑ v : Y c, if P (e.symm (v,rest)) ∧ B + extraBlocks v ≤ K then
        weight * localSignedWeight v else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro v _
      exact ite_eq_right (fun h => hB (by have := h.2; omega))
    change 0 ≤ (-1 : ℚ) ^ K * _
    rw [hz, mul_zero]

/-- Each coarse partition with an ordinary nonsingleton block contributes
with the cutoff sign. The predicate only constrains the other blocks. -/
theorem coarse_refinement_nonhook (s : Setoid α) (c : Quotient s)
    (q : ℕ) (hq : Fintype.card (Block s c) = q + 2)
    (P : Setoid α → Prop)
    (hP : ∀ f g : (j : Quotient s) → Setoid (Block s j),
      (∀ j, j ≠ c → f j = g j) → (P (assembleRefinement s f) ↔ P (assembleRefinement s g)))
    (L : ℕ) :
    0 ≤ (-1 : ℚ) ^ (L - Fintype.card (Quotient s)) *
      ∑ r : {r : Setoid α // Refines r s},
        if P r.1 ∧ Fintype.card (Quotient r.1) ≤ L then refinementWeight r.1 s else 0 := by
  let m := Fintype.card (Quotient s)
  have he : (∑ r : {r : Setoid α // Refines r s},
        if P r.1 ∧ Fintype.card (Quotient r.1) ≤ L then refinementWeight r.1 s else 0) =
      ∑ f : (j : Quotient s) → Setoid (Block s j), if P (assembleRefinement s f) ∧
        m + (∑ j, extraBlocks (f j)) ≤ L then ∏ j, localSignedWeight (f j) else 0 := by
    symm
    apply Fintype.sum_equiv (refinementEquiv s).symm
    intro f
    change _ = (if P (assembleRefinement s f) ∧
      Fintype.card (Quotient (assembleRefinement s f)) ≤ L then
        refinementWeight (assembleRefinement s f) s else 0)
    rw [refine_card_extras, assemble_weight]
  rw [he]
  by_cases hm : m ≤ L
  · have hc (k : ℕ) : m + k ≤ L ↔ k ≤ L - m := by omega
    simp_rw [hc]
    exact pi_cutoff_nonneg s c q hq (fun f => P (assembleRefinement s f)) hP (L - m)
  · have hc (k : ℕ) : ¬ m + k ≤ L := by omega
    simp [hc]


end

end D5.S3.Combinatorics.Graph.Chromatic.EaglesStar

namespace D5.S3.Combinatorics.Graph.Chromatic.EaglesStar

open Finset
open scoped BigOperators Classical

noncomputable section

variable {α : Type*} [Fintype α]

def allowedRefinementSum (s : Setoid α) (P : Setoid α → Prop) (L : ℕ) : ℚ :=
  ∑ r : {r : Setoid α // Refines r s},
    if P r.1 ∧ Fintype.card (Quotient r.1) ≤ L then refinementWeight r.1 s else 0

theorem refines_card_le {r s : Setoid α} (h : Refines r s) :
    Fintype.card (Quotient s) ≤ Fintype.card (Quotient r) := by
  let f : Quotient r → Quotient s :=
    Quotient.lift (Quotient.mk s) (fun _ _ h' => Quotient.sound (h _ _ h'))
  apply Fintype.card_le_of_surjective f
  intro y
  obtain ⟨i,rfl⟩ := Quotient.mk_surjective y
  exact ⟨Quotient.mk r i, rfl⟩

theorem allowedRefinementSum_zero_of_lt (s : Setoid α) (P : Setoid α → Prop) (L : ℕ)
    (h : L < Fintype.card (Quotient s)) : allowedRefinementSum s P L = 0 := by
  unfold allowedRefinementSum
  apply Finset.sum_eq_zero
  intro r _
  exact ite_eq_right (fun hr => (h.trans_le (refines_card_le r.2)).not_ge hr.2)

theorem coarseParts_card (s : Setoid α) (w : α → ℕ) :
    (coarseParts s w).card = Fintype.card (Quotient s) := by
  simp [coarseParts]

theorem corrected_refinement_nonneg (s : Setoid α) (c : Quotient s)
    (q : ℕ) (hq : Fintype.card (Block s c) = q + 2) (P : Setoid α → Prop)
    (hP : ∀ f g : (j : Quotient s) → Setoid (Block s j),
      (∀ j, j ≠ c → f j = g j) → (P (assembleRefinement s f) ↔ P (assembleRefinement s g)))
    (L N : ℕ) (hL : L ≤ N) :
    0 ≤ (-1 : ℚ) ^ (N - L) * ((-1 : ℚ) ^ (N - Fintype.card (Quotient s)) *
      allowedRefinementSum s P L) := by
  by_cases hm : Fintype.card (Quotient s) ≤ L
  · have hp : N - Fintype.card (Quotient s) = (N - L) + (L - Fintype.card (Quotient s)) := by omega
    rw [hp, pow_add, ← mul_assoc, ← mul_assoc, ← mul_pow]
    simp only [neg_mul, neg_neg, one_mul, one_pow]
    exact coarse_refinement_nonhook s c q hq P hP L
  · rw [allowedRefinementSum_zero_of_lt s P L (by omega), mul_zero, mul_zero]

/-- The center singleton condition depends only on the refinement of the
coarse block containing the center. -/
theorem singletonCenter_independent {b : ℕ} (s : Setoid (Option (Fin b))) (c : Quotient s)
    (hc : c ≠ Quotient.mk s none)
    (f g : (j : Quotient s) → Setoid (Block s j))
    (he : ∀ j, j ≠ c → f j = g j) :
    singletonCenter (assembleRefinement s f) ↔ singletonCenter (assembleRefinement s g) := by
  let d := Quotient.mk s (none : Option (Fin b))
  have hfg : onBlock (assembleRefinement s f) s d = onBlock (assembleRefinement s g) s d := by
    have hf := congrFun ((refinementEquiv s).apply_symm_apply f) d
    have hg := congrFun ((refinementEquiv s).apply_symm_apply g) d
    exact hf.trans ((he d (Ne.symm hc)).trans hg.symm)
  have hr (i : Fin b) : (assembleRefinement s f).r none (some i) ↔
      (assembleRefinement s g).r none (some i) := by
    by_cases h : Quotient.mk s (some i) = d
    · let x : Block s d := ⟨none,rfl⟩
      let y : Block s d := ⟨some i,h⟩
      change (onBlock (assembleRefinement s f) s d).r x y ↔
        (onBlock (assembleRefinement s g) s d).r x y
      rw [hfg]
    · have hf : Refines (assembleRefinement s f) s := ((refinementEquiv s).symm f).2
      have hg : Refines (assembleRefinement s g) s := ((refinementEquiv s).symm g).2
      exact iff_of_false (fun h' => h (Quotient.sound (hf _ _ h')).symm)
        (fun h' => h (Quotient.sound (hg _ _ h')).symm)
  unfold singletonCenter
  simp_rw [hr]

def hasOrdinaryNonsingleton {b : ℕ} (s : Setoid (Option (Fin b))) : Prop :=
  ∃ c : Quotient s, c ≠ Quotient.mk s none ∧ 2 ≤ Fintype.card (Block s c)

/-- The part of the coefficient of a truncated weighted star contributed by
coarse partitions with a nonsingleton outside the center block. -/
def weightedNonhookCoefficient {n : ℕ} (a b L : ℕ) (p : n.Partition) : ℚ :=
  ∑ s : Setoid (Option (Fin b)), if coarseParts s (starWeight a b) = p.parts ∧
      hasOrdinaryNonsingleton s then allowedRefinementSum s singletonCenter L else 0

theorem weightedNonhookCoefficient_corrected {n : ℕ} (a b L : ℕ) (hL : L ≤ n)
    (p : n.Partition) :
    0 ≤ (-1 : ℚ) ^ (n - L) * ((-1 : ℚ) ^ (n - p.parts.card) *
      weightedNonhookCoefficient a b L p) := by
  unfold weightedNonhookCoefficient
  simp only [Finset.mul_sum]
  apply Finset.sum_nonneg
  intro s _
  split_ifs with hs
  · obtain ⟨c, hc, hcard⟩ := hs.2
    have hlen : p.parts.card = Fintype.card (Quotient s) := by
      rw [← hs.1, coarseParts_card]
    rw [hlen]
    exact corrected_refinement_nonneg s c (Fintype.card (Block s c) - 2) (by omega)
      singletonCenter (singletonCenter_independent s c hc) L n hL
  · simp

/-- The corresponding hook subtotal, where all ordinary blocks are singletons. -/
def weightedHookCoefficient {n : ℕ} (a b L : ℕ) (p : n.Partition) : ℚ :=
  ∑ s : Setoid (Option (Fin b)), if coarseParts s (starWeight a b) = p.parts ∧
      ¬hasOrdinaryNonsingleton s then allowedRefinementSum s singletonCenter L else 0

theorem weightedCoefficient_split {n : ℕ} (a b L : ℕ) (p : n.Partition) :
    coarseningCoefficient (starWeight a b) singletonCenter L p =
      weightedNonhookCoefficient a b L p + weightedHookCoefficient a b L p := by
  rw [coarseningCoefficient_eq_refinementSum]
  unfold weightedNonhookCoefficient weightedHookCoefficient allowedRefinementSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : coarseParts s (starWeight a b) = p.parts <;>
    by_cases h' : hasOrdinaryNonsingleton s <;> simp [h,h']

/-- The non-hook subtotal of the actual graph-to-star coefficient, with the
original labeling normalization. -/
def graphNonhookCoefficient {V : Type*} [Fintype V] (G : SimpleGraph V) (l : ℕ)
    (p : (Fintype.card V).Partition) : ℚ :=
  letI := Fintype.ofFinite (G →g (⊤ : SimpleGraph Bool))
  (l.factorial : ℚ) * ∑ f : G →g (⊤ : SimpleGraph Bool),
    weightedNonhookCoefficient (centerSize G f) (Fintype.card V - centerSize G f) (l + 1) p

def graphHookCoefficient {V : Type*} [Fintype V] (G : SimpleGraph V) (l : ℕ)
    (p : (Fintype.card V).Partition) : ℚ :=
  letI := Fintype.ofFinite (G →g (⊤ : SimpleGraph Bool))
  (l.factorial : ℚ) * ∑ f : G →g (⊤ : SimpleGraph Bool),
    weightedHookCoefficient (centerSize G f) (Fintype.card V - centerSize G f) (l + 1) p

theorem starPowerCoeff_hook_add_nonhook {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : ∃ v w, G.Adj v w) (l : ℕ) (p : (Fintype.card V).Partition) :
    starPowerCoeff G l p = graphNonhookCoefficient G l p + graphHookCoefficient G l p := by
  let := Fintype.ofFinite (G →g (⊤ : SimpleGraph Bool))
  rw [starPowerCoeff_eq_coarseningCoefficient G hG]
  unfold graphNonhookCoefficient graphHookCoefficient
  simp only [weightedCoefficient_split, Finset.sum_add_distrib, mul_add]

theorem graphNonhookCoefficient_corrected {V : Type*} [Fintype V] (G : SimpleGraph V) (l : ℕ)
    (hL : l + 1 ≤ Fintype.card V) (p : (Fintype.card V).Partition) :
    0 ≤ (-1 : ℚ) ^ (Fintype.card V - (l + 1)) *
      ((-1 : ℚ) ^ (Fintype.card V - p.parts.card) * graphNonhookCoefficient G l p) := by
  let := Fintype.ofFinite (G →g (⊤ : SimpleGraph Bool))
  unfold graphNonhookCoefficient
  rw [mul_left_comm ((-1 : ℚ) ^ (Fintype.card V - p.parts.card)),
    mul_left_comm ((-1 : ℚ) ^ (Fintype.card V - (l + 1)))]
  apply mul_nonneg (by positivity)
  simp only [Finset.mul_sum]
  exact Finset.sum_nonneg fun f _ => weightedNonhookCoefficient_corrected _ _ _ hL p


end

end D5.S3.Combinatorics.Graph.Chromatic.EaglesStar

namespace D5.S3.Combinatorics.Graph.Chromatic.EaglesStar

open Finset MvPolynomial
open scoped BigOperators Classical

noncomputable section

private theorem starPowerCoeff_bot_coarsening {V : Type*} [Fintype V] [DecidableEq V] (l : ℕ) :
    starPowerCoeff (⊥ : SimpleGraph V) l = fun p =>
      ((l + 1).factorial : ℚ) * coarseningCoefficient (fun _ : V => 1) (fun _ => True) (l + 1) p := by
  symm
  apply starPowerCoeff_unique
  simp only [map_mul, mul_assoc, ← Finset.mul_sum, ← constraintCoefficient_eq_coarseningCoefficient]
  rw [chromatic_bot_eq_cutoffTerms]
  congr 1
  exact cutoffTerms_expansion (fun _ : V => 1) (fun _ => Nat.zero_lt_one) (by simp) _ _

private theorem sum_block_cards {V : Type*} [Fintype V] (s : Setoid V) :
    ∑ c, Fintype.card (Block s c) = Fintype.card V := by
  rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk s))]

/-- For an edgeless graph, the common sign is `(-1)^(N-L)`, with natural
subtraction covering the untruncated case. -/
theorem starPowerCoeff_bot_corrected {V : Type*} [Fintype V] [DecidableEq V] (l : ℕ)
    (p : (Fintype.card V).Partition) :
    0 ≤ (-1 : ℚ) ^ (Fintype.card V - (l + 1)) * omegaCoeff (⊥ : SimpleGraph V) l p := by
  by_cases hl : Fintype.card V ≤ l + 1
  · simpa [Nat.sub_eq_zero_of_le hl] using omegaCoeff_bot_wide_nonneg l hl p
  · unfold omegaCoeff
    rw [starPowerCoeff_bot_coarsening]
    dsimp only
    rw [coarseningCoefficient_eq_refinementSum]
    rw [mul_left_comm ((-1 : ℚ) ^ (Fintype.card V - p.parts.card)),
      mul_left_comm ((-1 : ℚ) ^ (Fintype.card V - (l + 1)))]
    apply mul_nonneg (by positivity)
    simp only [Finset.mul_sum]
    apply Finset.sum_nonneg
    intro s _
    split_ifs with hs
    · have hm : p.parts.card = Fintype.card (Quotient s) := by rw [← hs, coarseParts_card]
      rw [hm]
      by_cases hcard : l + 1 < Fintype.card (Quotient s)
      · change 0 ≤ (_ : ℚ) * (_ * allowedRefinementSum s (fun _ => True) (l + 1))
        rw [allowedRefinementSum_zero_of_lt s _ _ hcard, mul_zero, mul_zero]
      · have hlarge : ∃ c : Quotient s, 2 ≤ Fintype.card (Block s c) := by
          by_contra! hn
          have hle : (∑ c : Quotient s, Fintype.card (Block s c)) ≤ ∑ _ : Quotient s, 1 :=
            Finset.sum_le_sum fun c _ => by have := hn c; omega
          simp [sum_block_cards] at hle
          omega
        obtain ⟨c,hc⟩ := hlarge
        exact corrected_refinement_nonneg s c (Fintype.card (Block s c) - 2) (by omega)
          (fun _ => True) (fun _ _ _ => Iff.rfl) (l + 1) (Fintype.card V) (by omega)
    · simp

theorem starPowerCoeff_no_edge_corrected {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : ¬ ∃ v w, G.Adj v w) (l : ℕ) (p : (Fintype.card V).Partition) :
    0 ≤ (-1 : ℚ) ^ (Fintype.card V - (l + 1)) * omegaCoeff G l p := by
  have he : G = ⊥ := by
    ext v w
    exact iff_of_false (fun h => hG ⟨v,w,h⟩) (by simp)
  subst G
  exact starPowerCoeff_bot_corrected l p


end

end D5.S3.Combinatorics.Graph.Chromatic.EaglesStar

namespace D5.S3.Combinatorics.Graph.Chromatic.EaglesStar

open Finset
open scoped BigOperators Classical

noncomputable section

private theorem ordinary_full_sum_zero {A : Type*} [Fintype A] (q : ℕ)
    (hq : Fintype.card A = q + 2) : (∑ r : Setoid A, localSignedWeight r) = 0 := by
  have hn : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  have hle (r : Setoid A) : extraBlocks r ≤ q + 1 := by
    have h := Fintype.card_le_of_surjective (Quotient.mk r) Quotient.mk_surjective
    unfold extraBlocks
    omega
  have hsum : (∑ r : Setoid A, if extraBlocks r ≤ q + 1 then localSignedWeight r else 0) =
      ∑ r : Setoid A, localSignedWeight r :=
    Finset.sum_congr rfl fun r _ => ite_eq_left (hle r)
  rw [← hsum, localWeight_cutoff hq]
  simp [quotientFactor, distinguished, Nat.stirlingSecond_eq_zero_of_lt (by omega : q + 1 < q + 1 + 1)]

private theorem star_refinement_full_zero {b : ℕ} (s : Setoid (Option (Fin b)))
    (c : Quotient s) (hc : c ≠ Quotient.mk s none) (hq : 2 ≤ Fintype.card (Block s c))
    (L : ℕ) (hL : b + 1 ≤ L) :
    allowedRefinementSum s singletonCenter L = 0 := by
  have hle (r : Setoid (Option (Fin b))) : Fintype.card (Quotient r) ≤ L := by
    apply le_trans (Fintype.card_le_of_surjective (Quotient.mk r) Quotient.mk_surjective)
    simpa using hL
  unfold allowedRefinementSum
  have hbuild : (∑ r : {r : Setoid (Option (Fin b)) // Refines r s}, if singletonCenter r.1 ∧
      Fintype.card (Quotient r.1) ≤ L then refinementWeight r.1 s else 0) =
      ∑ f : (j : Quotient s) → Setoid (Block s j),
        if singletonCenter (assembleRefinement s f) then ∏ j, localSignedWeight (f j) else 0 := by
    symm
    apply Fintype.sum_equiv (refinementEquiv s).symm
    intro f
    change _ = if singletonCenter (assembleRefinement s f) ∧
      Fintype.card (Quotient (assembleRefinement s f)) ≤ L then
        refinementWeight (assembleRefinement s f) s else 0
    simp only [hle, and_true, assemble_weight]
  rw [hbuild]
  let Y : Quotient s → Type := fun j => Setoid (Block s j)
  let e := Equiv.piSplitAt c Y
  have hsplit : (∑ f : (j : Quotient s) → Y j,
      if singletonCenter (assembleRefinement s f) then ∏ j, localSignedWeight (f j) else 0) =
      ∑ p : Y c × ((j : {j // j ≠ c}) → Y j.1),
        if singletonCenter (assembleRefinement s (e.symm p)) then
          (∏ j : {j // j ≠ c}, localSignedWeight (p.2 j)) * localSignedWeight p.1 else 0 := by
    apply Fintype.sum_equiv e
    intro f
    rw [Equiv.symm_apply_apply]
    have hp : (∏ j, localSignedWeight (f j)) =
        (∏ j : {j // j ≠ c}, localSignedWeight (f j)) * localSignedWeight (f c) := by
      rw [← Finset.prod_subtype (Finset.univ.erase c) (fun j => by simp)
        (fun j => localSignedWeight (f j)), Finset.prod_erase_mul _ _ (Finset.mem_univ c)]
    rw [hp]
    rfl
  rw [hsplit, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro rest _
  let seed : Y c := Setoid.ker id
  have hrest (v : Y c) : singletonCenter (assembleRefinement s (e.symm (v,rest))) ↔
      singletonCenter (assembleRefinement s (e.symm (seed,rest))) := by
    apply singletonCenter_independent s c hc
    intro j hj
    exact congrFun (congrArg Prod.snd (e.apply_symm_apply (v,rest))) ⟨j,hj⟩ |>.trans
      (congrFun (congrArg Prod.snd (e.apply_symm_apply (seed,rest))) ⟨j,hj⟩).symm
  have hsum : (∑ v : Y c, localSignedWeight v) = 0 :=
    ordinary_full_sum_zero (Fintype.card (Block s c) - 2) (by omega)
  simp_rw [hrest]
  rw [Finset.sum_ite_irrel, ← Finset.mul_sum, hsum]
  simp

theorem weightedNonhookCoefficient_wide_zero {n : ℕ} (a b L : ℕ) (p : n.Partition)
    (hL : b + 1 ≤ L) :
    weightedNonhookCoefficient a b L p = 0 := by
  unfold weightedNonhookCoefficient
  apply Finset.sum_eq_zero
  intro s _
  split_ifs with hs
  · obtain ⟨c,hc,hq⟩ := hs.2
    exact star_refinement_full_zero s c hc hq L hL
  · rfl


end

end D5.S3.Combinatorics.Graph.Chromatic.EaglesStar
