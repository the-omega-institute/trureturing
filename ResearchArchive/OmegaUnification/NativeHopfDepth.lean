import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace NativeHopfDepth
open Finset
noncomputable section

def risk (d : ℕ → ℝ) (ε : ℝ) (j : ℕ) := min 128 (d j + 2*((j:ℝ)+1)*ε)

theorem stop (d : ℕ → ℝ) (hd : ∀ j, 0 ≤ d j) (ε : ℝ) (he : 0 ≤ ε)
    (N k : ℕ) (_hk : k ∈ Icc 1 N)
    (best : ∀ i ∈ Icc 1 N, risk d ε k ≤ risk d ε i)
    (cut : risk d ε k ≤ 2*((N:ℝ)+2)*ε) :
    ∀ j : ℕ, 1 ≤ j → risk d ε k ≤ risk d ε j := by
  intro j hj
  by_cases h : j ≤ N
  · exact best j (mem_Icc.mpr ⟨hj,h⟩)
  have a : (N:ℝ)+1 ≤ j := by exact_mod_cast (show N+1 ≤ j by omega)
  apply le_min (min_le_left _ _)
  apply cut.trans
  linarith [hd j,mul_le_mul_of_nonneg_right a he]

theorem finite (d : ℕ → ℝ) (hd : ∀ j, 0 ≤ d j) (ε : ℝ) (he : 0 < ε) :
    let N := max 1 (⌈64/ε⌉₊ - 2)
    ∃ k ∈ Icc 1 N, ∀ j : ℕ, 1 ≤ j → risk d ε k ≤ risk d ε j := by
  intro N
  have h : 1 ≤ N := le_max_left _ _
  obtain ⟨k,hk,b⟩ := exists_min_image (Icc 1 N) (risk d ε)
    ⟨1,mem_Icc.mpr ⟨le_rfl,h⟩⟩
  refine ⟨k,hk,stop d hd ε he.le N k hk b ?_⟩
  have ha : ⌈64/ε⌉₊ ≤ N+2 := by unfold N; omega
  have u : 64/ε ≤ (N:ℝ)+2 := (Nat.le_ceil _).trans (by exact_mod_cast ha)
  apply (min_le_left _ _).trans
  linarith [(div_le_iff₀ he).mp u]

#print axioms finite
end
end NativeHopfDepth
