import Mathlib.Analysis.SpecificLimits.Normed
namespace NativeHopfMinimax
open Finset
noncomputable section

def readout (N : ℕ) (w f : ℕ → ℝ) := ∑ j ∈ range N, w j * f j

def respects (N : ℕ) (w : ℕ → ℝ) :=
  ∀ (f : ℕ → ℝ) (k : ℕ → ℤ), ∃ z : ℤ,
    readout N w (fun j => f j + 256*(k j:ℝ)) = readout N w f + 256*(z:ℝ)

theorem integral (N : ℕ) (w : ℕ → ℝ) :
    respects N w ↔ ∀ j < N, ∃ z : ℤ, w j = z := by
  constructor
  · intro h j hj
    obtain ⟨z,hz⟩ := h (fun _ => 0) (fun i => if i = j then 1 else 0)
    refine ⟨z,?_⟩
    simp [readout,mul_ite,hj] at hz
    linarith
  · intro h f k
    have a (i : ℕ) : ∃ z : ℤ, i < N → w i = z := by
      by_cases hi : i < N
      · obtain ⟨z,hz⟩ := h i hi
        exact ⟨z,fun _ => hz⟩
      exact ⟨0,fun u => (hi u).elim⟩
    choose z hz using a
    refine ⟨∑ i ∈ range N, z i * k i,?_⟩
    unfold readout
    simp only [mul_add,sum_add_distrib,Int.cast_sum,mul_sum]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    rw [hz i (mem_range.mp hi),Int.cast_mul]
    ring

def diff (e : ℕ → ℝ) (j : ℕ) := (e j-e (j+1)) - (e (j+1)-e (j+2))

theorem lower (N : ℕ) (w : ℕ → ℝ) (hn : 0 < N) (hw : w 0 = 1)
    (hr : respects N w) (ε : ℝ) (he : 0 ≤ ε) :
    ∃ e : ℕ → ℝ, (∀ j, |e j| ≤ ε) ∧ 4*ε ≤ readout N w (diff e) := by
  let s := (range N).filter fun j => 0 < w j
  have hs : s.Nonempty := ⟨0,by simp [s,hn,hw]⟩
  let k := s.max' hs
  obtain ⟨hk,hp⟩ := mem_filter.mp (show k ∈ s from max'_mem s hs)
  obtain ⟨z,hz⟩ := (integral N w).mp hr k (mem_range.mp hk)
  have h1 : 1 ≤ w k := by
    rw [hz] at hp ⊢
    have hz' : (0:ℤ) < z := by exact_mod_cast hp
    exact_mod_cast (show (1:ℤ) ≤ z by omega)
  have h2 : (if k+1 < N then w (k+1) else 0) ≤ 0 := by
    split
    · next h =>
        by_contra! h'
        have hl : k+1 ≤ k := le_max' s _ (mem_filter.mpr ⟨mem_range.mpr h,h'⟩)
        omega
    · exact le_rfl
  let e := fun j : ℕ => if j = 0 ∨ k+1 < j then ε else -ε
  refine ⟨e,fun j => by unfold e; split <;> simp [abs_of_nonneg he],?_⟩
  have d (j : ℕ) : e j - e (j+1) =
      (if j = 0 then 2*ε else 0) - (if j = k+1 then 2*ε else 0) := by
    unfold e
    split_ifs <;> simp only [false_or] at * <;> first | omega | ring
  have u (j : ℕ) : diff e j = (if j = 0 then 2*ε else 0) -
      (if j = k+1 then 2*ε else 0) + (if j = k then 2*ε else 0) := by
    rw [diff,d,d (j+1)]
    simp
  have hkn := mem_range.mp hk
  simp only [readout,u,mul_add,mul_sub,mul_ite,mul_zero,sum_add_distrib,sum_sub_distrib,
    sum_ite_eq',mem_range,ite_eq_left hn,ite_eq_left hkn,hw]
  split_ifs at h2 ⊢ <;> nlinarith

theorem minimax (N : ℕ) (hn : 0 < N) (ε : ℝ) (he : 0 ≤ ε) :
    IsLeast {B : ℝ | ∃ w : ℕ → ℝ, w 0 = 1 ∧ respects N w ∧
      ∀ e : ℕ → ℝ, (∀ j, |e j| ≤ ε) → |readout N w (diff e)| ≤ B} (4*ε) := by
  constructor
  · refine ⟨fun _ => 1,rfl,(integral N _).mpr (fun _ _ => ⟨1,by simp⟩),?_⟩
    intro e h
    have a (m : ℕ) : readout m (fun _ => 1) (diff e) =
        e 0-e 1-(e m-e (m+1)) := by
      induction m with
      | zero => simp [readout]
      | succ m ih =>
        unfold readout at *
        rw [sum_range_succ,ih,diff]
        ring
    rw [a,abs_le]
    constructor <;> linarith [abs_le.mp (h 0),abs_le.mp (h 1),
      abs_le.mp (h N),abs_le.mp (h (N+1))]
  · rintro B ⟨w,hw,hr,h⟩
    obtain ⟨e,a,b⟩ := lower N w hn hw hr ε he
    exact b.trans ((le_abs_self _).trans (h e a))

#print axioms minimax
#print axioms integral
#print axioms lower
end
end NativeHopfMinimax
