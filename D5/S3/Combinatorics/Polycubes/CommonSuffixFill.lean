/- GID: D5/S3/Combinatorics/Polycubes/CommonSuffixFill
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Polycubes/CommonSuffixFill
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Common suffix minima give an attained single-boundary optimum for rectangular fill probes. -/
import D5.S3.Combinatorics.Polycubes.MultiGapFill
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.CommonSuffixFill

open Finset

/-- Summation by parts written with suffix sums and forward coordinate differences. -/
private theorem score_expand (N : ℕ) (x s : ℕ → ℤ) :
    ∑ i ∈ range (N+1), x i * s i =
      x 0 * (∑ i ∈ range (N+1), s i) +
        ∑ j ∈ range N, (x (j+1) - x j) *
          ((∑ i ∈ range (N+1), s i) - ∑ i ∈ range (j+1), s i) := by
  have ht (F : ℕ → ℤ) : (∑ j ∈ range N, (F (j+1) - F j)) = F N - F 0 := by
    exact sum_range_sub F N
  have hparts := sum_range_by_parts (R := ℤ) (M := ℤ) x s (N+1)
  simp only [Nat.add_sub_cancel, smul_eq_mul] at hparts
  rw [hparts]
  simp_rw [mul_sub]
  rw [sum_sub_distrib, ← sum_mul, ht]
  ring

private theorem suffix_counts_mono (u v p q skip : ℕ)
    (hnext : u ≤ v) (hcurrent : u+p ≤ v+q) :
    u+(p-skip) ≤ v+(q-skip) := by omega

private theorem score_mono (N : ℕ) (x s t : ℕ → ℤ) (hn : 0 ≤ x 0)
    (hm : MonotoneOn x (Set.Iic N))
    (hS : ∀ j ≤ N, (∑ i ∈ range (N+1), s i) - ∑ i ∈ range j, s i ≤
      (∑ i ∈ range (N+1), t i) - ∑ i ∈ range j, t i) :
    (∑ i ∈ range (N+1), x i*s i) ≤ ∑ i ∈ range (N+1), x i*t i := by
  rw [score_expand, score_expand]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ hn
    simpa using hS 0 (Nat.zero_le _)
  · apply sum_le_sum
    intro j hj
    apply mul_le_mul_of_nonneg_left
    · exact hS _ (Nat.succ_le_of_lt (mem_range.mp hj))
    · apply sub_nonneg.mpr
      apply hm (Set.mem_Iic.mpr (Nat.le_of_lt (mem_range.mp hj)))
        (Set.mem_Iic.mpr (Nat.succ_le_of_lt (mem_range.mp hj))) (Nat.le_succ j)

private theorem score_upper (N : ℕ) (x s : ℕ → ℤ) (b R M : ℤ)
    (hb : b ≤ x 0) (hR : x N ≤ R) (hM : 0 ≤ M)
    (hm : MonotoneOn x (Set.Iic N))
    (hS : ∀ j ≤ N, (∑ i ∈ range (N+1), s i) - ∑ i ∈ range j, s i ≤ M) :
    (∑ i ∈ range (N+1), x i*s i) ≤ b*(∑ i ∈ range (N+1), s i) + (R-b)*M := by
  let S := ∑ i ∈ range (N+1), s i
  have htop : S ≤ M := by simpa [S] using hS 0 (Nat.zero_le _)
  have ht (F : ℕ → ℤ) : (∑ j ∈ range N, (F (j+1) - F j)) = F N - F 0 := by
    exact sum_range_sub F N
  have hincr : (∑ j ∈ range N, (x (j+1) - x j) * (S - ∑ i ∈ range (j+1), s i)) ≤
      (x N - x 0)*M := by
    rw [← ht x, sum_mul]
    apply sum_le_sum
    intro j hj
    have hjN := Nat.succ_le_of_lt (mem_range.mp hj)
    exact mul_le_mul_of_nonneg_left (hS _ hjN)
      (sub_nonneg.mpr (hm (Set.mem_Iic.mpr (Nat.le_of_lt (mem_range.mp hj)))
        (Set.mem_Iic.mpr hjN) (Nat.le_succ j)))
  rw [score_expand]
  change x 0 * S + _ ≤ b*S + (R-b)*M
  calc
    _ ≤ x 0 * S + (x N-x 0)*M := add_le_add_right hincr _
    _ = b*S + (x N-b)*M + (x 0-b)*(S-M) := by ring
    _ ≤ b*S + (R-b)*M := by
      apply (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hb)
        (sub_nonpos.mpr htop))).trans
      apply add_le_add_right
      exact mul_le_mul_of_nonneg_right (sub_le_sub_right hR b) hM

private theorem step_score (N j : ℕ) (s : ℕ → ℤ) (b R : ℤ) (hj : j ≤ N+1) :
    ∑ i ∈ range (N+1), ((if i < j then b else R) * s i) =
      b * (∑ i ∈ range (N+1), s i) +
      (R-b)*((∑ i ∈ range (N+1), s i) - ∑ i ∈ range j, s i) := by
  have h := sum_range_add_sum_Ico s hj
  rw [← sum_range_add_sum_Ico (f := fun i => (if i < j then b else R)*s i) hj]
  have hpre : (∑ i ∈ range j, ((if i < j then b else R) * s i)) =
      b*(∑ i ∈ range j, s i) := by
    rw [mul_sum]
    exact sum_congr rfl (fun i hi => by simp [mem_range.mp hi])
  have hsuf : (∑ i ∈ Ico j (N+1), ((if i < j then b else R) * s i)) =
      R*(∑ i ∈ Ico j (N+1), s i) := by
    rw [mul_sum]
    exact sum_congr rfl (fun i hi => by simp [not_lt.mpr (mem_Ico.mp hi).1])
  rw [hpre, hsuf, ← h]
  ring

private def suffix (N : ℕ) (s : ℕ → ℤ) (j : ℕ) : ℤ :=
  (∑ i ∈ range (N+1), s i) - ∑ i ∈ range j, s i

private theorem common_worst_optimum (N : ℕ) (F : Set (ℕ → ℤ)) (s : ℕ → ℤ)
    (hs : s ∈ F)
    (hdom : ∀ t ∈ F, ∀ j ≤ N, suffix N s j ≤ suffix N t j)
    (b R M : ℤ) (hb : 0 ≤ b) (hBR : b ≤ R) (hM : 0 ≤ M)
    (hS : ∀ j ≤ N, suffix N s j ≤ M)
    (j : ℕ) (hj : j ≤ N+1) (hjM : suffix N s j = M) :
    (∀ x : ℕ → ℤ, b ≤ x 0 → x N ≤ R → MonotoneOn x (Set.Iic N) →
      ∃ t ∈ F, (∑ i ∈ range (N+1), x i*t i) ≤ b*suffix N s 0+(R-b)*M) ∧
    (∀ t ∈ F, b*suffix N s 0+(R-b)*M ≤
      ∑ i ∈ range (N+1), (if i < j then b else R)*t i) := by
  constructor
  · intro x hx0 hxN hmono
    exact ⟨s, hs, by
      simpa [suffix] using score_upper N x s b R M hx0 hxN hM hmono hS⟩
  · intro t ht
    let x : ℕ → ℤ := fun i => if i < j then b else R
    have hx0 : 0 ≤ x 0 := by unfold x; split <;> omega
    have hxmono : MonotoneOn x (Set.Iic N) := by
      intro i _ k _ hik
      unfold x
      split <;> split <;> omega
    have hcompare := score_mono N x s t hx0 hxmono (hdom t ht)
    have he := step_score N j s b R hj
    change (∑ i ∈ range (N+1), x i*s i) = _ at he
    have hvalue : (∑ i ∈ range (N+1), x i*s i) = b*suffix N s 0+(R-b)*M := by
      rw [← hjM]
      simpa [suffix] using he
    rw [← hvalue]
    exact hcompare

private theorem suffix_count_prefix (n p skip : ℕ) (_hs : skip ≤ n) (hp : p ≤ n) :
    (∑ i ∈ Ico skip n, if i < p then (1 : ℕ) else 0) = p-skip := by
  have hi (i : ℕ) : (i ∈ Ico skip n ∧ i < p) ↔ i ∈ Ico skip p := by
    simp only [mem_Ico]
    omega
  rw [← sum_filter]
  have he : (Ico skip n).filter (fun i => i < p) = Ico skip p := by
    ext i
    rw [mem_filter, hi]
  rw [he]
  simp

section PrefixCounts

variable {n : ℕ} {m : Fin n → ℕ}

/-- Number of selected axes in the classes from the given boundary onward. -/
def suffixCount (p : Fin n → ℕ) (j : ℕ) : ℕ :=
  ∑ i : Fin n, if j ≤ i.val then p i else 0

private theorem suffixCount_step (p : Fin n → ℕ) (j : Fin n) :
    suffixCount p j.val = p j + suffixCount p (j.val+1) := by
  unfold suffixCount
  calc
    (∑ i : Fin n, if j.val ≤ i.val then p i else 0) =
        ∑ i : Fin n, ((if i = j then p i else 0) + (if j.val+1 ≤ i.val then p i else 0)) := by
      apply sum_congr rfl
      intro i _
      by_cases h : i = j
      · subst i
        simp
      · have hv : i.val ≠ j.val := fun he => h (Fin.ext he)
        by_cases h' : j.val+1 ≤ i.val <;> simp [h,h', show j.val ≤ i.val ↔ j.val+1 ≤ i.val by omega]
    _ = _ := by rw [sum_add_distrib]; simp

private theorem suffix_min_adjacent (F : Finset (Fin n → ℕ))
    (hm : ∀ p ∈ F, ∀ j, p j ≤ m j) (u : ℕ → ℕ)
    (hu : ∀ j ≤ n, (∃ p ∈ F, suffixCount p j = u j) ∧
      ∀ p ∈ F, u j ≤ suffixCount p j)
    (j : Fin n) : u (j.val+1) ≤ u j ∧ u j ≤ u (j.val+1)+m j := by
  obtain ⟨⟨p,hp,hpj⟩, hlow⟩ := hu j.val j.isLt.le
  obtain ⟨⟨q,hq,hqj⟩, hnext⟩ := hu (j.val+1) j.isLt
  have he := suffixCount_step p j
  have he' := suffixCount_step q j
  constructor
  · have h := hnext p hp
    omega
  · have h := hlow q hq
    have := hm q hq j
    omega

private theorem suffix_count_determine (p : Fin n → ℕ) (u : ℕ → ℕ)
    (hN : u n = 0) (hstep : ∀ j : Fin n, u j.val = p j + u (j.val+1)) :
    ∀ j ≤ n, suffixCount p j = u j := by
  intro j hj
  induction hj using Nat.decreasingInduction with
  | self =>
      unfold suffixCount
      rw [hN]
      apply sum_eq_zero
      intro i _
      simp [not_le.mpr i.isLt]
  | of_succ j hj ih =>
      rw [suffixCount_step p ⟨j,hj⟩, ih, hstep ⟨j,hj⟩]

private theorem suffix_common_witness (F : Finset (Fin n → ℕ))
    (hm : ∀ p ∈ F, ∀ j, p j ≤ m j) (u : ℕ → ℕ)
    (hu : ∀ j ≤ n, (∃ p ∈ F, suffixCount p j = u j) ∧
      ∀ p ∈ F, u j ≤ suffixCount p j) :
    let pstar : Fin n → ℕ := fun j => u j.val - u (j.val+1)
    (∀ j, pstar j ≤ m j) ∧
    ((∃ p ∈ F, ∀ j ≤ n, suffixCount p j = u j) ↔ pstar ∈ F) := by
  intro pstar
  have hstep := suffix_min_adjacent F hm u hu
  constructor
  · intro j
    have hj := (hstep j).2
    change u j.val - u (j.val+1) ≤ m j
    omega
  · constructor
    · rintro ⟨p,hp,h⟩
      have he : p = pstar := by
        funext j
        have h₀ := h j.val j.isLt.le
        have h₁ := h (j.val+1) j.isLt
        have hj := suffixCount_step p j
        change p j = u j.val-u (j.val+1)
        omega
      simpa [← he] using hp
    · intro hp
      refine ⟨pstar,hp,suffix_count_determine pstar u ?_ ?_⟩
      · obtain ⟨p, _, h⟩ := (hu n le_rfl).1
        rw [← h]
        apply sum_eq_zero
        intro i _
        simp [not_le.mpr i.isLt]
      · intro j
        have hj := (hstep j).1
        change u j.val = u j.val-u (j.val+1)+u (j.val+1)
        omega

end PrefixCounts

open D5.S3.Combinatorics.Polycubes.FillTimePeriodicity
open D5.S3.Combinatorics.Polycubes.OrderedFillProbe
open D5.S3.Combinatorics.Polycubes.OddBoundaryCapacity
open D5.S3.Combinatorics.Polycubes.CooperativeFillTime
open D5.S3.Combinatorics.Polycubes.ConvexFillRate

private def indexedSuffix {k : ℕ} (s : Fin k → ℤ) (j : ℕ) : ℤ :=
  ∑ i : Fin k, if j ≤ i.val then s i else 0


private def extendInt {n : ℕ} (a : Fin n → ℤ) (i : ℕ) : ℤ :=
  if hi : i < n then a ⟨i,hi⟩ else 0

private theorem extendInt_val {n : ℕ} (a : Fin n → ℤ) (i : Fin n) :
    extendInt a i.val = a i := by
  unfold extendInt
  rw [dite_eq_left i.isLt]

private theorem suffix_extend {k : ℕ} (a : Fin (k+1) → ℤ) (u : ℕ) (hu : u ≤ k+1) :
    suffix k (extendInt a) u = indexedSuffix a u := by
  have hh : (∑ i : Fin (k+1), if u ≤ i.val then a i else 0) =
      ∑ i ∈ range (k+1), if u ≤ i then extendInt a i else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [extendInt_val]
  unfold suffix indexedSuffix
  rw [hh, ← sum_range_add_sum_Ico (extendInt a) hu, add_sub_cancel_left]
  rw [← sum_range_add_sum_Ico (f := fun i => if u ≤ i then extendInt a i else 0) hu]
  have hp : (∑ i ∈ range u, if u ≤ i then extendInt a i else 0) = 0 := by
    exact sum_eq_zero fun i hi => by simp [not_le.mpr (mem_range.mp hi)]
  have ht : (∑ i ∈ Ico u (k+1), if u ≤ i then extendInt a i else 0) =
      ∑ i ∈ Ico u (k+1), extendInt a i := by
    exact sum_congr rfl fun i hi => by simp [(mem_Ico.mp hi).1]
  rw [hp, zero_add, ht]

private theorem rect_signed_optimum {d k : ℕ} {L R : Fin d → ℕ}
    (e : Fin (k+1) ≃ Axis L R) (he : Monotone (marginGap L R ∘ e))
    (D r : ℕ) (hA : (signFamily L R D).Nonempty)
    (hk : (bilateralAxes L R).card ≤ D)
    (s : Fin (k+1) → ℤ)
    (hs : s ∈ thresholdSigns (marginGap L R ∘ e) (2*(D : ℤ)-baseCapacity L R))
    (hDom : ∀ t ∈ thresholdSigns (marginGap L R ∘ e) (2*(D : ℤ)-baseCapacity L R),
      ∀ j ≤ k+1, indexedSuffix s j ≤ indexedSuffix t j)
    (j : ℕ) (hj : j ≤ k+1)
    (hmax : ∀ u ≤ k+1, indexedSuffix s u ≤ indexedSuffix s j) :
    gridLevel (signFamily L R D) hA r =
      (r % 2 : ℕ) * indexedSuffix s 0 + ((r : ℤ)-(r % 2 : ℕ)) * indexedSuffix s j ∧
    ∃ t : Axis L R → Fin (r+1),
      (∀ i : Fin (k+1), alignedCoordinate t (e i) =
        if i.val < j then ((r % 2 : ℕ) : ℤ) else (r : ℤ)) ∧
      probeMin (signFamily L R D) hA t = gridLevel (signFamily L R D) hA r := by
  let B := thresholdSigns (marginGap L R ∘ e) (2*(D : ℤ)-baseCapacity L R)
  have hB : B.Nonempty := ⟨s, hs⟩
  let F : Set (ℕ → ℤ) := {a | ∃ t ∈ B, extendInt t = a}
  have hFs : extendInt s ∈ F := ⟨s,hs,rfl⟩
  have hDom' : ∀ t ∈ F, ∀ u ≤ k, suffix k (extendInt s) u ≤ suffix k t u := by
    rintro _ ⟨t,ht,rfl⟩ u hu
    rw [suffix_extend _ _ (hu.trans (Nat.le_succ k)), suffix_extend _ _ (hu.trans (Nat.le_succ k))]
    exact hDom t ht u (hu.trans (Nat.le_succ k))
  have h0 : 0 ≤ indexedSuffix s j := by
    have he : indexedSuffix s (k+1) = 0 := by
      unfold indexedSuffix
      exact sum_eq_zero (fun i _ => by simp [not_le.mpr i.isLt])
    simpa [he] using hmax (k+1) le_rfl
  have hbR : (r % 2 : ℕ) ≤ r := Nat.mod_le _ _
  have hup : ∀ u ≤ k, suffix k (extendInt s) u ≤ indexedSuffix s j := by
    intro u hu
    rw [suffix_extend _ _ (hu.trans (Nat.le_succ k))]
    exact hmax u (hu.trans (Nat.le_succ k))
  have hjM := suffix_extend s j hj
  obtain ⟨upper,lower⟩ := common_worst_optimum k F (extendInt s) hFs hDom'
    (r%2 : ℕ) r (indexedSuffix s j) (by positivity) (by exact_mod_cast hbR) h0 hup j hj hjM
  rw [suffix_extend s 0 (Nat.zero_le _)] at upper lower
  let b : Fin (k+1) → Fin (r+1) :=
    fun i => ⟨if i.val < j then (r+1)/2 else r, by split <;> omega⟩
  have hb (i : Fin (k+1)) : centered (b i) = if i.val < j then ((r%2 : ℕ) : ℤ) else (r : ℤ) := by
    unfold centered b
    split <;> simp_all <;> omega
  have hu : gridLevel (signFamily L R D) hA r ≤
      (r % 2 : ℕ) * indexedSuffix s 0 + ((r : ℤ)-(r % 2 : ℕ)) * indexedSuffix s j := by
    obtain ⟨t, hn, hm, hval, _⟩ := ordered_fill_probe e he D r hA hk
    rw [← hval, min_aligned e D hA hB]
    let p := alignProbe e t
    let x (i : ℕ) := if hi : i < k+1 then centered (p ⟨i,hi⟩) else 0
    have hx (i : Fin (k+1)) : x i = alignedCoordinate t (e i) := by
      simp only [x, dite_eq_left i.isLt, p, alignProbe, centered_alignIndex]
      rfl
    have hbase : (r % 2 : ℕ) ≤ x 0 := by
      have hn₀ := hn (e 0)
      rw [← hx] at hn₀
      simp [x, centered] at hn₀ ⊢
      omega
    have hend : x k ≤ r := by simp [x, centered]; have := (p ⟨k, Nat.lt_succ_self _⟩).isLt; omega
    have hxmono : MonotoneOn x (Set.Iic k) := by
      intro i hi u hu hiu
      have hi' : i < k+1 := Nat.lt_succ_of_le hi
      have hu' : u < k+1 := Nat.lt_succ_of_le hu
      have hh := hm (show (⟨i,hi'⟩ : Fin (k+1)) ≤ ⟨u,hu'⟩ from hiu)
      rw [Function.comp_apply, Function.comp_apply, ← hx, ← hx] at hh
      exact hh
    obtain ⟨_, ⟨u,hu,rfl⟩, hupper⟩ := upper x hbase hend hxmono
    apply (probeMin_le_dot B hB p hu).trans
    rw [← Fin.sum_univ_eq_sum_range] at hupper
    simp only [extendInt_val] at hupper
    unfold probeDot
    have he : (∑ i : Fin (k+1), x i * u i) = ∑ i : Fin (k+1), u i * (2*(p i).val-(r : ℤ)) := by
      apply sum_congr rfl
      intro i _
      unfold x
      rw [dite_eq_left i.isLt, mul_comm]
      rfl
    rwa [← he]
  let t : Axis L R → Fin (r+1) := fun i => alignIndex i (b (e.symm i))
  have ht : alignProbe e t = b := by
    funext i
    simp [alignProbe,t,alignIndex_twice]
  have hm : (r % 2 : ℕ) * indexedSuffix s 0 + ((r : ℤ)-(r % 2 : ℕ)) * indexedSuffix s j ≤
      probeMin (signFamily L R D) hA (r := r) t := by
    rw [min_aligned e D hA hB, ht]
    apply le_min'
    intro z hz
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hz
    have H := lower _ (show extendInt u ∈ F from ⟨u,hu,rfl⟩)
    rw [← Fin.sum_univ_eq_sum_range] at H
    simp only [extendInt_val] at H
    unfold probeDot
    change (r % 2 : ℕ) * indexedSuffix s 0 + ((r : ℤ)-(r % 2 : ℕ)) * indexedSuffix s j ≤
      ∑ i, u i * centered (b i)
    simp_rw [hb, mul_comm (u _)]
    exact H
  have hle : probeMin (signFamily L R D) hA t ≤ gridLevel (signFamily L R D) hA r :=
    le_max' _ _ (mem_image.mpr ⟨t,mem_univ _,rfl⟩)
  refine ⟨le_antisymm hu (hm.trans hle), t, ?_, le_antisymm hle (hu.trans hm)⟩
  intro i
  have h := centered_alignIndex (e i) (t (e i))
  change centered (alignProbe e t i) = alignedCoordinate t (e i) at h
  rw [ht, hb] at h
  exact h.symm

private theorem empty_score {d : ℕ} {L R : Fin d → ℕ}
    (e : Fin 0 ≃ Axis L R) (D r : ℕ) (hA : (signFamily L R D).Nonempty) :
    gridLevel (signFamily L R D) hA r = 0 := by
  have hempty : IsEmpty (Axis L R) := ⟨fun x => Fin.elim0 (e.symm x)⟩
  have hdot (t : Axis L R → Fin (r+1)) (u : Axis L R → ℤ) : probeDot t u = 0 := by
    unfold probeDot
    exact Fintype.sum_empty _
  have hmin (t : Axis L R → Fin (r+1)) :
      probeMin (signFamily L R D) hA t = 0 := by
    obtain ⟨_, hm, he⟩ := mem_image.mp (min'_mem _ (hA.image (probeDot t)))
    change probeDot t _ = probeMin (signFamily L R D) hA t at he
    rw [← he, hdot]
  obtain ⟨t, _, he⟩ := mem_image.mp (max'_mem _ (univ_nonempty.image (probeMin _ hA (r := r))))
  change probeMin (signFamily L R D) hA t = gridLevel (signFamily L R D) hA r at he
  rw [← he, hmin]

section Grouped

variable {n k : ℕ} {m : Fin n → ℕ}
variable (b : (Σ j : Fin n, Fin (m j)) ≃ Fin k)

private def countPos {N : ℕ} (s : Fin N → ℤ) : ℕ :=
  ∑ i, if s i = 1 then 1 else 0

private def countTail {N : ℕ} (s : Fin N → ℤ) (i : ℕ) : ℕ :=
  ∑ x : Fin N, if i ≤ x.val ∧ s x = 1 then 1 else 0

private theorem countTail_zero {N : ℕ} (s : Fin N → ℤ) :
    countTail s 0 = countPos s := by simp [countTail,countPos]

private theorem tailNat {N : ℕ} (s : Fin N → ℤ) (i : ℕ) (hi : i ≤ N) :
    countTail s i =
      ∑ x ∈ Ico i N, if (if hx : x < N then s ⟨x,hx⟩ else 0) = 1 then (1 : ℕ) else 0 := by
  let f (x : ℕ) := if hx : x < N then s ⟨x,hx⟩ else 0
  have hf (x : Fin N) : f x.val = s x := by unfold f; rw [dite_eq_left x.isLt]
  have heq : countTail s i = ∑ x ∈ range N, if i ≤ x ∧ f x = 1 then (1 : ℕ) else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [hf, countTail]
  rw [heq, ← sum_range_add_sum_Ico (fun x => if i ≤ x ∧ f x = 1 then (1 : ℕ) else 0) hi]
  have hz : (∑ x ∈ range i, if i ≤ x ∧ f x = 1 then (1 : ℕ) else 0) = 0 := by
    apply sum_eq_zero
    intro x hx
    simp [not_le.mpr (mem_range.mp hx)]
  rw [hz, zero_add]
  exact sum_congr rfl (fun x hx => by simp [(mem_Ico.mp hx).1, f])

private theorem tail_count_prefix {N : ℕ} (p i : ℕ) (hp : p ≤ N) (hi : i ≤ N) :
    countTail (fun x : Fin N => if x.val < p then (1 : ℤ) else -1) i = p-i := by
  rw [tailNat _ _ hi, ← suffix_count_prefix N p i hi hp]
  apply sum_congr rfl
  intro x hx
  rw [dite_eq_left (mem_Ico.mp hx).2]
  dsimp only
  by_cases h : x < p <;> simp [h]

private theorem tail_count_at_least {N : ℕ} (s : Fin N → ℤ) (i : ℕ) (hi : i ≤ N) :
    countPos s-i ≤ countTail s i := by
  let f (x : ℕ) := if (if hx : x < N then s ⟨x,hx⟩ else 0) = 1 then (1 : ℕ) else 0
  have htotal : countPos s = ∑ x ∈ range N, f x := by
    unfold countPos
    rw [← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro x _
    unfold f
    rw [dite_eq_left x.isLt]
  rw [htotal, tailNat _ _ hi]
  change (∑ x ∈ range N, f x)-i ≤ ∑ x ∈ Ico i N, f x
  have hpre : ∑ x ∈ range i, f x ≤ i := by
    trans ∑ _ ∈ range i, (1 : ℕ)
    · apply sum_le_sum
      intro x _
      unfold f
      by_cases hx : (if h : x < N then s ⟨x,h⟩ else 0) = 1 <;> simp [hx]
    · simp
  have ht := sum_range_add_sum_Ico f hi
  omega

private def signOfCounts (p : Fin n → ℕ) (x : Fin k) : ℤ :=
  if (b.symm x).2.val < p (b.symm x).1 then 1 else -1

private theorem signOfCounts_apply (p : Fin n → ℕ) (j : Fin n) (i : Fin (m j)) :
    signOfCounts b p (b ⟨j,i⟩) = (if i.val < p j then 1 else -1) := by
  unfold signOfCounts
  rw [Equiv.symm_apply_apply]

private theorem signOfCounts_count (p : Fin n → ℕ) (hp : ∀ j, p j ≤ m j) (j : Fin n) :
    countPos (fun i : Fin (m j) => signOfCounts b p (b ⟨j,i⟩)) = p j := by
  rw [← countTail_zero]
  simp_rw [signOfCounts_apply]
  rw [tail_count_prefix _ _ (hp j) (Nat.zero_le _), Nat.sub_zero]

private theorem grouped_countTail
    (hblocks : ∀ j a : Fin n, j < a → ∀ i : Fin (m j), ∀ u : Fin (m a),
      b ⟨j,i⟩ < b ⟨a,u⟩)
    (hgroup : ∀ j : Fin n, StrictMono fun i : Fin (m j) => b ⟨j,i⟩)
    (s : Fin k → ℤ) (j : Fin n) (i : Fin (m j)) :
    countTail s (b ⟨j,i⟩).val =
      countTail (fun u : Fin (m j) => s (b ⟨j,u⟩)) i.val +
        suffixCount (fun a => countPos (fun u : Fin (m a) => s (b ⟨a,u⟩))) (j.val+1) := by
  classical
  unfold countTail suffixCount countPos
  let f (x : Fin k) := if (b ⟨j,i⟩).val ≤ x.val ∧ s x = 1 then (1 : ℕ) else 0
  change (∑ x, f x) = _
  rw [← b.sum_comp f, Fintype.sum_sigma]
  have hself :
      (∑ u : Fin (m j), if i.val ≤ u.val ∧ s (b ⟨j,u⟩) = 1 then (1 : ℕ) else 0) =
        ∑ a : Fin n, if a = j then (∑ u : Fin (m a),
          if i.val ≤ u.val ∧ s (b ⟨a,u⟩) = 1 then 1 else 0) else 0 := by simp
  rw [hself]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  rcases lt_trichotomy a j with ha | hae | ha
  · have h (u : Fin (m a)) : ¬ (b ⟨j,i⟩).val ≤ (b ⟨a,u⟩).val :=
      not_le.mpr (hblocks a j ha u i)
    simp only [f, h, false_and, ite_false, sum_const_zero, ne_of_lt ha,
      show ¬ j.val+1 ≤ a.val by have : a.val < j.val := ha; omega, add_zero]
  · subst a
    have h (u : Fin (m j)) :
        (b ⟨j,i⟩).val ≤ (b ⟨j,u⟩).val ↔ i.val ≤ u.val := (hgroup j).le_iff_le
    simp only [f, h, ite_true, Nat.not_succ_le_self, ite_false, add_zero]
  · have h (u : Fin (m a)) : (b ⟨j,i⟩).val ≤ (b ⟨a,u⟩).val :=
      (hblocks j a ha i u).le
    simp only [f,h,true_and,ne_of_gt ha, Nat.succ_le_of_lt (show j.val < a.val from ha),
      ite_true,ite_false,zero_add]

private def groupCounts (s : Fin k → ℤ) (j : Fin n) : ℕ :=
  countPos (fun i : Fin (m j) => s (b ⟨j,i⟩))

private theorem count_bound {N : ℕ} (s : Fin N → ℤ) :
    countPos s ≤ N := by
  unfold countPos
  trans ∑ _ : Fin N, (1 : ℕ)
  · apply sum_le_sum
    intro i _
    split <;> omega
  · simp

private theorem signed_counts {N : ℕ} (s : Fin N → ℤ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (u : ℕ) :
    indexedSuffix s u = 2*(countTail s u : ℤ) -
      ∑ i : Fin N, if u ≤ i.val then (1 : ℤ) else 0 := by
  unfold indexedSuffix countTail
  push_cast
  rw [mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : u ≤ i.val
  · rcases hs i with h | h <;> simp [h,hi]
  · simp [hi]

private theorem weighted_count (w : Fin k → ℤ) (g : Fin n → ℤ)
    (hw : ∀ j (i : Fin (m j)), w (b ⟨j,i⟩) = g j)
    (s : Fin k → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    ∑ i, w i * s i = ∑ j, g j * (2*(groupCounts b s j : ℤ)-m j) := by
  rw [← b.sum_comp (fun i => w i * s i), Fintype.sum_sigma]
  apply sum_congr rfl
  intro j _
  simp_rw [hw]
  rw [← mul_sum]
  congr 1
  have h := signed_counts (fun i : Fin (m j) => s (b ⟨j,i⟩)) (fun i => hs _) 0
  simpa [groupCounts, indexedSuffix, countTail_zero] using h

private theorem signOfCounts_signs (p : Fin n → ℕ) (i : Fin k) :
    signOfCounts b p i = 1 ∨ signOfCounts b p i = -1 := by
  unfold signOfCounts
  split <;> simp

private theorem grouped_suffix_dominance
    (hblocks : ∀ j a : Fin n, j < a → ∀ i : Fin (m j), ∀ u : Fin (m a),
      b ⟨j,i⟩ < b ⟨a,u⟩)
    (hgroup : ∀ j : Fin n, StrictMono fun i : Fin (m j) => b ⟨j,i⟩)
    (p : Fin n → ℕ) (hp : ∀ j, p j ≤ m j)
    (s : Fin k → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hDom : ∀ j ≤ n, suffixCount p j ≤ suffixCount (groupCounts b s) j) :
    ∀ j ≤ k, indexedSuffix (signOfCounts b p) j ≤ indexedSuffix s j := by
  intro j hj
  have hcount : countTail (signOfCounts b p) j ≤ countTail s j := by
    rcases (Nat.lt_or_eq_of_le hj) with hlt | heq
    · obtain ⟨⟨a,i⟩,h⟩ := b.surjective (⟨j,hlt⟩ : Fin k)
      have hval : (b ⟨a,i⟩).val = j := congrArg Fin.val h
      rw [← hval, grouped_countTail b hblocks hgroup, grouped_countTail b hblocks hgroup]
      simp_rw [show (fun j => countPos (fun u : Fin (m j) => signOfCounts b p (b ⟨j,u⟩))) = p from
        funext (signOfCounts_count b p hp)]
      simp_rw [signOfCounts_apply]
      rw [tail_count_prefix _ _ (hp a) i.isLt.le]
      let next := suffixCount (groupCounts b s) (a.val+1)
      have hcurr := hDom a.val a.isLt.le
      have hnext := hDom (a.val+1) a.isLt
      rw [suffixCount_step p a, suffixCount_step (groupCounts b s) a] at hcurr
      have hboth : suffixCount p (a.val+1)+p a ≤ next+groupCounts b s a := by
        dsimp [next]
        omega
      have horder := suffix_counts_mono (suffixCount p (a.val+1)) next
        (p a) (groupCounts b s a) i.val hnext hboth
      have hl := tail_count_at_least (fun u : Fin (m a) => s (b ⟨a,u⟩)) i.val i.isLt.le
      change (groupCounts b s a)-i.val ≤ _ at hl
      change p a-i.val+suffixCount p (a.val+1) ≤ _+next
      omega
    · rw [heq]
      have hzero (a : Fin k → ℤ) : countTail a k = 0 := by
        unfold countTail
        exact sum_eq_zero (fun i _ => by simp [not_le.mpr i.isLt])
      rw [hzero, hzero]
  rw [signed_counts _ (signOfCounts_signs b p), signed_counts s hs]
  exact sub_le_sub_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hcount) (by norm_num)) _

private theorem suffix_at_block
    (hblocks : ∀ j a : Fin n, j < a → ∀ i : Fin (m j), ∀ u : Fin (m a),
      b ⟨j,i⟩ < b ⟨a,u⟩)
    (hgroup : ∀ j : Fin n, StrictMono fun i : Fin (m j) => b ⟨j,i⟩)
    (p : Fin n → ℕ) (hp : ∀ a, p a ≤ m a) (j : Fin n) (i : Fin (m j)) :
    indexedSuffix (signOfCounts b p) (b ⟨j,i⟩).val =
      2*((suffixCount p (j.val+1) + (p j-i.val) : ℕ) : ℤ)
        - ((suffixCount m (j.val+1) + (m j-i.val) : ℕ) : ℤ) := by
  rw [signed_counts _ (signOfCounts_signs b p), grouped_countTail b hblocks hgroup]
  have h1 : (fun a => countPos (fun u : Fin (m a) => signOfCounts b p (b ⟨a,u⟩))) = p :=
    funext (signOfCounts_count b p hp)
  rw [h1]
  have hhead (l : Fin (m j)) :
      signOfCounts b p (b ⟨j,l⟩) = (if l.val < p j then 1 else -1) :=
    signOfCounts_apply b p j l
  simp_rw [hhead]
  rw [tail_count_prefix _ _ (hp j) i.isLt.le]
  have hm (x : Fin k) : signOfCounts b m x = 1 := by
    unfold signOfCounts
    rw [ite_eq_left (b.symm x).2.isLt]
  have hCard :
      ∑ x : Fin k, (if (b ⟨j,i⟩).val ≤ x.val then (1 : ℤ) else 0) =
        ((countTail (signOfCounts b m) (b ⟨j,i⟩).val : ℕ) : ℤ) := by
    unfold countTail
    push_cast
    simp [hm]
  rw [hCard, grouped_countTail b hblocks hgroup]
  have h2 : (fun a => countPos (fun u : Fin (m a) => signOfCounts b m (b ⟨a,u⟩))) = m :=
    funext (signOfCounts_count b m (fun _ => le_rfl))
  rw [h2]
  simp_rw [signOfCounts_apply b m j]
  rw [tail_count_prefix _ _ le_rfl i.isLt.le, add_comm (p j-i.val), add_comm (m j-i.val)]

private def netTail (m p : Fin n → ℕ) (j : ℕ) : ℤ :=
  2*(suffixCount p j : ℤ) - suffixCount m j

private theorem suffix_at_block_start
    (hblocks : ∀ j a : Fin n, j < a → ∀ i : Fin (m j), ∀ u : Fin (m a),
      b ⟨j,i⟩ < b ⟨a,u⟩)
    (hgroup : ∀ j : Fin n, StrictMono fun i : Fin (m j) => b ⟨j,i⟩)
    (p : Fin n → ℕ) (hp : ∀ a, p a ≤ m a) (j : Fin n) (hm : 0 < m j) :
    indexedSuffix (signOfCounts b p) (b ⟨j,⟨0,hm⟩⟩).val = netTail m p j.val := by
  rw [suffix_at_block b hblocks hgroup p hp, netTail, suffixCount_step p j, suffixCount_step m j]
  simp [add_comm]

private theorem suffix_at_most_boundary
    (hblocks : ∀ j a : Fin n, j < a → ∀ i : Fin (m j), ∀ u : Fin (m a),
      b ⟨j,i⟩ < b ⟨a,u⟩)
    (hgroup : ∀ j : Fin n, StrictMono fun i : Fin (m j) => b ⟨j,i⟩)
    (p : Fin n → ℕ) (hp : ∀ a, p a ≤ m a) (j : Fin n) (i : Fin (m j)) :
    indexedSuffix (signOfCounts b p) (b ⟨j,i⟩).val ≤
      max (netTail m p j.val) (netTail m p (j.val+1)) := by
  rw [suffix_at_block b hblocks hgroup p hp]
  unfold netTail
  rw [suffixCount_step p j, suffixCount_step m j]
  push_cast
  have hi := i.isLt
  have h₁ := le_max_left (2*((p j : ℤ)+suffixCount p (j.val+1))-(m j+suffixCount m (j.val+1)))
    (2*(suffixCount p (j.val+1) : ℤ)-suffixCount m (j.val+1))
  have h₂ := le_max_right (2*((p j : ℤ)+suffixCount p (j.val+1))-(m j+suffixCount m (j.val+1)))
    (2*(suffixCount p (j.val+1) : ℤ)-suffixCount m (j.val+1))
  by_cases h : i.val ≤ p j
  · rw [Nat.cast_sub h, Nat.cast_sub hi.le]
    omega
  · rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt (Nat.lt_of_not_ge h)), Nat.cast_sub hi.le]
    omega

private def countFeasible (m : Fin n → ℕ) (g : Fin n → ℤ) (H : ℤ) (p : Fin n → ℕ) : Prop :=
  (∀ j, p j ≤ m j) ∧ H ≤ ∑ j, g j * (2*(p j : ℤ)-m j)

private theorem signs_feasible_iff (w : Fin k → ℤ) (g : Fin n → ℤ) (H : ℤ)
    (hw : ∀ j (i : Fin (m j)), w (b ⟨j,i⟩) = g j)
    (s : Fin k → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    s ∈ thresholdSigns w H ↔ countFeasible m g H (groupCounts b s) := by
  rw [mem_thresholdSigns, and_iff_right hs]
  change H ≤ (∑ i, w i * s i) ↔ countFeasible m g H (groupCounts b s)
  rw [weighted_count b w g hw s hs]
  have h : ∀ j, groupCounts b s j ≤ m j := fun _ => count_bound _
  exact (and_iff_right h).symm

private theorem feasible_prefix_signs (w : Fin k → ℤ) (g : Fin n → ℤ) (H : ℤ)
    (hw : ∀ j (i : Fin (m j)), w (b ⟨j,i⟩) = g j)
    (p : Fin n → ℕ) (hp : countFeasible m g H p) :
    signOfCounts b p ∈ thresholdSigns w H := by
  rw [signs_feasible_iff b w g H hw _ (signOfCounts_signs b p)]
  have h : groupCounts b (signOfCounts b p) = p := funext (signOfCounts_count b p hp.1)
  rwa [h]

private theorem full_net_count (p : Fin n → ℕ) (hp : ∀ j, p j ≤ m j) :
    indexedSuffix (signOfCounts b p) 0 = netTail m p 0 := by
  have h := weighted_count b (fun _ => (1 : ℤ)) (fun _ => (1 : ℤ))
    (fun _ _ => rfl) (signOfCounts b p) (signOfCounts_signs b p)
  have he : groupCounts b (signOfCounts b p) = p := funext (signOfCounts_count b p hp)
  simp only [one_mul, he] at h
  simp only [indexedSuffix, Nat.zero_le, ite_true]
  rw [h]
  simp [netTail, suffixCount, sum_sub_distrib, mul_sum]


private theorem suffixCount_end (p : Fin n → ℕ) : suffixCount p n = 0 := by
  unfold suffixCount
  exact sum_eq_zero (fun i _ => by simp [not_le.mpr i.isLt])

private theorem indexedSuffix_end (s : Fin k → ℤ) : indexedSuffix s k = 0 := by
  unfold indexedSuffix
  exact sum_eq_zero (fun i _ => by simp [not_le.mpr i.isLt])

private theorem grouped_optimum {d : ℕ} {L R : Fin d → ℕ}
    (e : Fin k ≃ Axis L R) (he : Monotone (marginGap L R ∘ e)) (D r : ℕ)
    (hA : (signFamily L R D).Nonempty) (hk : (bilateralAxes L R).card ≤ D)
    (g : Fin n → ℤ) (hw : ∀ j (i : Fin (m j)), marginGap L R (e (b ⟨j,i⟩)) = g j)
    (hm : ∀ j, 0 < m j) (hstrict : StrictMono g)
    (hgroup : ∀ j : Fin n, Monotone fun i : Fin (m j) => b ⟨j,i⟩)
    (p : Fin n → ℕ)
    (hp : countFeasible m g (2*(D : ℤ)-baseCapacity L R) p)
    (hdom : ∀ q, countFeasible m g (2*(D : ℤ)-baseCapacity L R) q →
      ∀ j ≤ n, suffixCount p j ≤ suffixCount q j)
    (a : ℕ) (ha : a ≤ n) (haMax : ∀ j ≤ n, netTail m p j ≤ netTail m p a) :
    gridLevel (signFamily L R D) hA r =
      (r%2 : ℕ)*netTail m p 0 + ((r : ℤ)-(r%2 : ℕ))*netTail m p a ∧
      ∃ t : Axis L R → Fin (r+1),
        (∀ j (i : Fin (m j)), alignedCoordinate t (e (b ⟨j,i⟩)) =
          if j.val < a then ((r%2 : ℕ) : ℤ) else (r : ℤ)) ∧
        probeMin (signFamily L R D) hA t = gridLevel (signFamily L R D) hA r := by
  cases k with
  | zero =>
    have hn : n = 0 := by
      by_contra h
      let j : Fin n := ⟨0,Nat.pos_of_ne_zero h⟩
      exact Fin.elim0 (b ⟨j,⟨0,hm j⟩⟩)
    have hNet (j : ℕ) : netTail m p j = 0 := by
      unfold netTail suffixCount
      have : IsEmpty (Fin n) := ⟨fun i => by have hi := i.isLt; omega⟩
      simp
    have hz : gridLevel (signFamily L R D) hA r = 0 := empty_score e D r hA
    obtain ⟨t, _, ht⟩ := mem_image.mp (max'_mem _ (univ_nonempty.image (probeMin _ hA (r := r))))
    refine ⟨by rw [hz,hNet a,hNet 0]; ring, t, ?_, ht⟩
    intro j i
    exact Fin.elim0 (b ⟨j,i⟩)
  | succ k =>
    let w := marginGap L R ∘ e
    let H := 2*(D : ℤ)-baseCapacity L R
    have hblocks (j a : Fin n) (ha : j < a) (i : Fin (m j)) (u : Fin (m a)) :
        b ⟨j,i⟩ < b ⟨a,u⟩ := by
      by_contra! h
      have hh := he h
      change marginGap L R (e (b ⟨a,u⟩)) ≤ marginGap L R (e (b ⟨j,i⟩)) at hh
      rw [hw,hw] at hh
      exact (not_le.mpr (hstrict ha)) hh
    have hgroup' (j : Fin n) : StrictMono fun i : Fin (m j) => b ⟨j,i⟩ := by
      intro i u hi
      refine lt_of_le_of_ne (hgroup j hi.le) (fun h => ?_)
      have heq := b.injective h
      exact hi.ne (by injection heq)
    let s := signOfCounts b p
    have hs : s ∈ thresholdSigns w H := feasible_prefix_signs b w g H hw p hp
    have hS : ∀ t ∈ thresholdSigns w H, ∀ j ≤ k+1, indexedSuffix s j ≤ indexedSuffix t j := by
      intro t ht
      have hx := (mem_thresholdSigns w H t).mp ht
      have hq := (signs_feasible_iff b w g H hw t hx.1).mp ht
      exact grouped_suffix_dominance b hblocks hgroup' p hp.1 t hx.1 (hdom _ hq)
    have hBound (j : ℕ) (hj : j ≤ k+1) : indexedSuffix s j ≤ netTail m p a := by
      rcases Nat.lt_or_eq_of_le hj with h | h
      · obtain ⟨⟨u,i⟩, heq⟩ := b.surjective (⟨j,h⟩ : Fin (k+1))
        have hv : (b ⟨u,i⟩).val = j := congrArg Fin.val heq
        rw [← hv]
        exact (suffix_at_most_boundary b hblocks hgroup' p hp.1 u i).trans
          (max_le (haMax u.val u.isLt.le) (haMax (u.val+1) u.isLt))
      · rw [h,indexedSuffix_end]
        have hzero : netTail m p n = 0 := by simp [netTail, suffixCount_end]
        simpa [hzero] using haMax n le_rfl
    obtain ⟨j,hj,hjscore,hcut⟩ :
        ∃ j ≤ k+1, indexedSuffix s j = netTail m p a ∧
          ∀ u (i : Fin (m u)), (b ⟨u,i⟩).val < j ↔ u.val < a := by
      rcases Nat.lt_or_eq_of_le ha with h | h
      · let u : Fin n := ⟨a,h⟩
        let x := b ⟨u,⟨0,hm u⟩⟩
        refine ⟨x.val,x.isLt.le,suffix_at_block_start b hblocks hgroup' p hp.1 u (hm u),?_⟩
        intro v i
        change b ⟨v,i⟩ < x ↔ v < u
        rcases lt_trichotomy v u with hl | heq | hg
        · simp [hl, show b ⟨v,i⟩ < x from hblocks v u hl i _]
        · subst v
          have hi : (⟨0,hm u⟩ : Fin (m u)) ≤ i := Nat.zero_le _
          have hle : x ≤ b ⟨u,i⟩ := hgroup u hi
          simp [not_lt.mpr hle]
        · have hlt : x < b ⟨v,i⟩ := hblocks u v hg ⟨0,hm u⟩ i
          exact iff_of_false (not_lt.mpr hlt.le) (not_lt.mpr hg.le)
      · refine ⟨k+1,le_rfl,by simp [indexedSuffix_end,h,netTail,suffixCount_end],?_⟩
        intro u i
        simp [h, (b ⟨u,i⟩).isLt, u.isLt]
    have hMax : ∀ u ≤ k+1, indexedSuffix s u ≤ indexedSuffix s j := by
      intro u hu
      rw [hjscore]
      exact hBound u hu
    obtain ⟨hval,t,ht,hopt⟩ := rect_signed_optimum e he D r hA hk s hs hS j hj hMax
    rw [hjscore, full_net_count b p hp.1] at hval
    refine ⟨hval,t,?_,hopt⟩
    intro u i
    rw [ht]
    simp only [hcut]

end Grouped

section GreedyCapacity

variable {n : ℕ}

/-- Fill the classes before the cut, then take up to the given count from the heaviest suffix axes. -/
def topCounts (m : Fin n → ℕ) (j h : ℕ) (i : Fin n) : ℕ :=
  if i.val < j then m i else min (m i) (h - suffixCount m (i.val+1))

private theorem topCounts_le (m : Fin n → ℕ) (j h : ℕ) (i : Fin n) :
    topCounts m j h i ≤ m i := by
  unfold topCounts
  split <;> omega

private theorem topCounts_tail (m : Fin n → ℕ) (j h u : ℕ) (hu : u ≤ n) :
    suffixCount (topCounts m j h) u =
      if u < j then suffixCount m u - suffixCount m j + min h (suffixCount m j)
      else min h (suffixCount m u) := by
  induction hu using Nat.decreasingInduction with
  | self =>
    rw [suffixCount_end, suffixCount_end]
    split
    · have hzero : suffixCount m j = 0 := by
        unfold suffixCount
        exact sum_eq_zero (fun i _ => by have := i.isLt; split <;> omega)
      simp [hzero]
    · simp
  | of_succ u hu ih =>
    let i : Fin n := ⟨u,hu⟩
    show suffixCount (topCounts m j h) i.val = _
    rw [suffixCount_step _ i]
    change topCounts m j h i + suffixCount (topCounts m j h) (u+1) = _
    rw [ih]
    unfold topCounts
    change (if u < j then m i else min (m i) (h - suffixCount m (u+1))) + _ = _
    have hstep := suffixCount_step m i
    change suffixCount m u = m i + suffixCount m (u+1) at hstep
    by_cases hj : u < j
    · by_cases huv : u+1 < j
      · simp only [hj,huv,ite_true]
        have hh : suffixCount m j ≤ suffixCount m (u+1) := by
          unfold suffixCount
          exact sum_le_sum fun a _ => by
            by_cases ha : j ≤ a.val
            · simp [ha, (Nat.succ_le_of_lt hj).trans ha]
            · simp [ha]
        omega
      · have hEq : j = u+1 := by omega
        simp only [hj,huv,ite_true,ite_false]
        rw [hEq]
        omega
    · have huv : ¬ u+1 < j := by omega
      simp only [hj,huv,ite_false]
      omega

private theorem suffixCount_mono {p q : Fin n → ℕ} (h : ∀ i, p i ≤ q i) (j : ℕ) :
    suffixCount p j ≤ suffixCount q j := by
  unfold suffixCount
  exact sum_le_sum fun i _ => by split <;> simp [h i]

private theorem suffixCount_antitone (p : Fin n → ℕ) : Antitone (suffixCount p) := by
  intro i j hij
  unfold suffixCount
  exact sum_le_sum fun a _ => by
    by_cases h : j ≤ a.val
    · simp [h,hij.trans h]
    · simp [h]

private theorem topCounts_dominates (m p : Fin n → ℕ) (hp : ∀ i, p i ≤ m i)
    (j h : ℕ) (hcap : suffixCount p j ≤ h) :
    ∀ u ≤ n, suffixCount p u ≤ suffixCount (topCounts m j h) u := by
  intro u hu
  rw [topCounts_tail m j h u hu]
  by_cases huj : u < j
  · rw [ite_eq_left huj]
    have h_diff :
        suffixCount p u - suffixCount p j ≤ suffixCount m u - suffixCount m j := by
      have splitTail (q : Fin n → ℕ) :
          suffixCount q u = suffixCount q j + ∑ i : Fin n, if u ≤ i.val ∧ i.val < j then q i else 0 := by
        unfold suffixCount
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro i _
        by_cases hi : j ≤ i.val <;> by_cases hx : u ≤ i.val <;>
          simp_all [not_lt.mpr, show u < j → j ≤ i.val → u ≤ i.val by omega]
      have hd : (∑ i : Fin n, if u ≤ i.val ∧ i.val < j then p i else 0) ≤
          ∑ i : Fin n, if u ≤ i.val ∧ i.val < j then m i else 0 := by
        exact sum_le_sum fun i _ => by split <;> simp [hp i]
      rw [splitTail p, splitTail m]
      omega
    have hm := suffixCount_mono hp j
    have hp' := suffixCount_antitone p (Nat.le_of_lt huj)
    omega
  · rw [ite_eq_right huj]
    have hm := suffixCount_mono hp u
    have hcut := suffixCount_antitone p (Nat.le_of_not_gt huj)
    omega

private theorem weighted_suffix_order {n : ℕ}
    (g : Fin n → ℤ) (hg : Monotone g) (h0 : ∀ i, 0 ≤ g i)
    (p q : Fin n → ℕ)
    (h : ∀ j ≤ n, suffixCount p j ≤ suffixCount q j) :
    (∑ i, g i*(p i : ℤ)) ≤ ∑ i, g i*(q i : ℤ) := by
  cases n with
  | zero => simp
  | succ n =>
    let A (i : Fin (n+1)) : ℤ := p i
    let B (i : Fin (n+1)) : ℤ := q i
    have hm : MonotoneOn (extendInt g) (Set.Iic n) := by
      intro i hi j hj hij
      change i ≤ n at hi
      change j ≤ n at hj
      exact (extendInt_val g ⟨i,Nat.lt_succ_of_le hi⟩).trans_le
        ((hg (show (⟨i,Nat.lt_succ_of_le hi⟩ : Fin (n+1)) ≤ ⟨j,Nat.lt_succ_of_le hj⟩ from hij)).trans_eq
          (extendInt_val g ⟨j,Nat.lt_succ_of_le hj⟩).symm)
    have hn : 0 ≤ extendInt g 0 := (h0 0).trans_eq (extendInt_val g 0).symm
    have hcast (p : Fin (n+1) → ℕ) (j : ℕ) (hj : j ≤ n) :
        suffix n (extendInt (fun i => (p i : ℤ))) j = (suffixCount p j : ℤ) := by
      rw [suffix_extend _ j (hj.trans (Nat.le_succ n))]
      unfold indexedSuffix suffixCount
      push_cast
      rfl
    have hdom : ∀ j ≤ n, suffix n (extendInt A) j ≤ suffix n (extendInt B) j := by
      intro j hj
      dsimp only [A,B]
      rw [hcast p j hj,hcast q j hj]
      exact_mod_cast h j (hj.trans (Nat.le_succ n))
    have hscore := score_mono n (extendInt g) (extendInt A) (extendInt B) hn hm hdom
    rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range] at hscore
    exact (by simpa only [extendInt_val,A,B] using hscore)

private theorem greedy_capacity (m : Fin n → ℕ) (g : Fin n → ℤ) (H : ℤ)
    (hg : Monotone g) (h0 : ∀ i, 0 ≤ g i) (j c : ℕ) (hj : j ≤ n) :
    (∃ p, countFeasible m g H p ∧ suffixCount p j ≤ c) ↔
      countFeasible m g H (topCounts m j c) := by
  constructor
  · rintro ⟨p,hp,hcap⟩
    refine ⟨topCounts_le m j c, hp.2.trans ?_⟩
    have h := weighted_suffix_order g hg h0 p (topCounts m j c) (topCounts_dominates m p hp.1 j c hcap)
    have formula (p : Fin n → ℕ) :
        (∑ i, g i*(2*(p i : ℤ)-m i)) =
          2*(∑ i, g i*(p i : ℤ)) - (∑ i, g i*(m i : ℤ)) := by
      rw [mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      ring
    rw [formula, formula]
    omega
  · intro h
    refine ⟨_,h,?_⟩
    rw [topCounts_tail m j c j hj, ite_eq_right (lt_irrefl j)]
    omega

end GreedyCapacity

open D5.S3.Combinatorics.Polycubes.MultiGapFill

private theorem capacity_iff_signed {n : ℕ} (m g p : Fin n → ℕ) (H : ℤ) :
    ((∀ j, p j ≤ m j) ∧ requiredCapacity m g H ≤ ∑ j, g j * p j) ↔
      countFeasible m (fun j => (g j : ℤ)) H p := by
  unfold countFeasible
  apply and_congr_right
  intro _
  rw [requiredCapacity, Int.toNat_le, Nat.cast_sum]
  push_cast
  have hform :
      (∑ j, (g j : ℤ)*(2*(p j : ℤ)-m j)) =
        2*(∑ j, (g j : ℤ)*p j) - ∑ j, (g j : ℤ)*m j := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl (fun j _ => by ring)
  rw [hform]
  omega

private theorem feasible_minima {n : ℕ} (m g : Fin n → ℕ) (H : ℤ)
    (h : ∃ p : Fin n → ℕ, (∀ j, p j ≤ m j) ∧ requiredCapacity m g H ≤ ∑ j, g j*p j) :
    ∃ F : Finset (Fin n → ℕ), F.Nonempty ∧
      (∀ p, p ∈ F ↔ (∀ j, p j ≤ m j) ∧ requiredCapacity m g H ≤ ∑ j, g j*p j) ∧
      ∃ u : ℕ → ℕ, ∀ j ≤ n, (∃ p ∈ F, suffixCount p j = u j) ∧ ∀ p ∈ F, u j ≤ suffixCount p j := by
  classical
  let T := requiredCapacity m g H
  let F := (univ.image (fun f : (j : Fin n) → Fin (m j+1) => fun j => (f j).val)).filter
    (fun p => T ≤ ∑ j, g j*p j)
  have hF (p : Fin n → ℕ) : p ∈ F ↔ (∀ j, p j ≤ m j) ∧ T ≤ ∑ j, g j*p j := by
    simp only [F, mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨⟨f,rfl⟩,hf⟩
      exact ⟨fun j => Nat.le_of_lt_succ (f j).isLt,hf⟩
    · rintro ⟨hm,hcap⟩
      exact ⟨⟨fun j => ⟨p j,Nat.lt_succ_of_le (hm j)⟩,rfl⟩,hcap⟩
  have hne : F.Nonempty := by
    obtain ⟨p,hp⟩ := h
    exact ⟨p,(hF p).mpr hp⟩
  let u (j : ℕ) := (F.image fun p => suffixCount p j).min' (hne.image _)
  refine ⟨F,hne,hF,u,?_⟩
  intro j _
  constructor
  · exact mem_image.mp (min'_mem _ _)
  · intro p hp
    exact min'_le _ _ (mem_image_of_mem _ hp)

/-- Common suffix minima give an attained one-jump parity-grid optimum and exact fill times. -/
theorem common_suffix_fill {d k : ℕ} {L R : Fin d → ℕ} (e : Fin k ≃ Axis L R)
    (he : Monotone (marginGap L R ∘ e)) (D : ℕ) (hA : (signFamily L R D).Nonempty)
    (hk : (bilateralAxes L R).card ≤ D) :
    ∃ (n : ℕ) (m g : Fin n → ℕ) (b : (Σ j : Fin n, Fin (m j)) ≃ Fin k) (u : ℕ → ℕ),
      StrictMono g ∧ (∀ j, 0 < m j) ∧ (∀ j i, marginGap L R (e (b ⟨j,i⟩)) = g j) ∧
      let H := 2*(D : ℤ)-baseCapacity L R
      let T := requiredCapacity m g H
      let feasible (p : Fin n → ℕ) := (∀ j, p j ≤ m j) ∧ T ≤ ∑ j, g j*p j
      let pstar (j : Fin n) := u j.val-u (j.val+1)
      let S (j : ℕ) := 2*(u j : ℤ)-suffixCount m j
      (∀ j ≤ n, (∃ p, feasible p ∧ suffixCount p j = u j) ∧
        ∀ p, feasible p → u j ≤ suffixCount p j) ∧
      (∀ j ≤ n, ∀ c, u j ≤ c ↔ feasible (topCounts m j c)) ∧
      (∀ j, pstar j ≤ m j) ∧
      ((∃ p, feasible p ∧ ∀ j ≤ n, suffixCount p j = u j) ↔ feasible pstar) ∧
      (feasible pstar →
        ∃ a ≤ n, (∀ j ≤ n, S j ≤ S a) ∧
          ∀ r,
            let P := (r%2 : ℕ)*S 0 + ((r : ℤ)-(r%2 : ℕ))*S a
            gridLevel (signFamily L R D) hA r = P ∧
            (∃ t : Axis L R → Fin (r+1),
              (∀ j i, alignedCoordinate t (e (b ⟨j,i⟩)) =
                if j.val < a then ((r%2 : ℕ) : ℤ) else (r : ℤ)) ∧
                probeMin (signFamily L R D) hA t = P) ∧
            ∀ tick, AttainableBy L R (r+1) D tick ↔
              (2 : ℤ)*(r+1)*D + P ≤ 2*tick+(bilateralAxes L R).card*(r : ℤ)) := by
  obtain ⟨n,m,g,b,hg,hm,horder,hw,_,_⟩ := multi_gap_fill e he D hA hk
  let H := 2*(D : ℤ)-baseCapacity L R
  let T := requiredCapacity m g H
  let weight := marginGap L R ∘ e
  let gZ (j : Fin n) : ℤ := g j
  have hexists : ∃ p : Fin n → ℕ, (∀ j, p j ≤ m j) ∧ T ≤ ∑ j, g j*p j := by
    obtain ⟨s,hs⟩ := hA
    obtain ⟨t,ht⟩ : (thresholdSigns weight H).Nonempty := ⟨_,alignedSigns_mem e hs⟩
    have htSigns := (mem_thresholdSigns weight H t).mp ht
    exact ⟨_, (capacity_iff_signed m g _ H).mpr
      ((signs_feasible_iff b weight gZ H hw t htSigns.1).mp ht)⟩
  obtain ⟨F,_,hF,u,hu⟩ := feasible_minima m g H hexists
  refine ⟨n,m,g,b,u,hg,hm,hw,?_⟩
  intro H' T' feasible pstar S
  have hf (p : Fin n → ℕ) : p ∈ F ↔ feasible p := hF p
  have hsign (p : Fin n → ℕ) : feasible p ↔ countFeasible m gZ H p :=
    capacity_iff_signed m g p H
  have hmin (j : ℕ) (hj : j ≤ n) :
      (∃ p, feasible p ∧ suffixCount p j = u j) ∧
        ∀ p, feasible p → u j ≤ suffixCount p j := by
    simpa only [hf] using hu j hj
  have hstar := suffix_common_witness F (fun p hp => ((hf p).mp hp).1) u hu
  refine ⟨hmin, ?_, hstar.1, ?_, ?_⟩
  · intro j hj c
    have hgreed := greedy_capacity m gZ H (fun i j hij => by dsimp [gZ]; exact_mod_cast hg.monotone hij)
      (fun j => by dsimp [gZ]; exact_mod_cast Nat.zero_le (g j)) j c hj
    rw [← hsign] at hgreed
    simp_rw [← hsign] at hgreed
    rw [← hgreed]
    obtain ⟨⟨p,hp,heq⟩,hl⟩ := hmin j hj
    exact ⟨fun h => ⟨p,hp,heq ▸ h⟩, fun ⟨q,hq,hc⟩ => (hl q hq).trans hc⟩
  · have h' : (∃ p ∈ F, ∀ j ≤ n, suffixCount p j = u j) ↔ pstar ∈ F := hstar.2
    simpa only [hf] using h'
  · intro hp
    have h' : (∃ p ∈ F, ∀ j ≤ n, suffixCount p j = u j) ↔ pstar ∈ F := hstar.2
    obtain ⟨p,hpF,hpu⟩ := h'.mpr ((hf pstar).mpr hp)
    have hDom q (hq : countFeasible m gZ H q) (j : ℕ) (hj : j ≤ n) : suffixCount p j ≤ suffixCount q j := by
      rw [hpu j hj]
      exact (hmin j hj).2 q ((hsign q).mpr hq)
    have hNet j (hj : j ≤ n) : netTail m p j = S j := by
      change 2*(suffixCount p j : ℤ)-suffixCount m j = 2*(u j : ℤ)-suffixCount m j
      rw [hpu j hj]
    let V := (range (n+1)).image S
    have hV : V.Nonempty := ⟨S 0, mem_image_of_mem _ (mem_range.mpr (Nat.succ_pos n))⟩
    obtain ⟨a,ha,haV⟩ := mem_image.mp (max'_mem V hV)
    have ha' := Nat.le_of_lt_succ (mem_range.mp ha)
    have hmax (j : ℕ) (hj : j ≤ n) : S j ≤ S a :=
      (le_max' V _ (mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le hj)))).trans_eq haV.symm
    refine ⟨a,ha',hmax,?_⟩
    intro r P
    have hgZ : StrictMono gZ := fun _ _ hij => by dsimp [gZ]; exact_mod_cast hg hij
    have hres := grouped_optimum b e he D r hA hk gZ hw hm hgZ horder p
      ((hsign p).mp ((hf p).mp hpF)) hDom a ha'
      (fun j hj => by rw [hNet j hj, hNet a ha']; exact hmax j hj)
    rw [hNet 0 (Nat.zero_le _), hNet a ha'] at hres
    obtain ⟨hP, t, ht, hopt⟩ := hres
    refine ⟨hP, ⟨t,ht,hopt.trans hP⟩, fun tick => ?_⟩
    rw [exact_timing_inequality L R D r tick hk hA, hP]



end D5.S3.Combinatorics.Polycubes.CommonSuffixFill
