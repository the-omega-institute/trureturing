/- GID: D5/S3/Combinatorics/Graph/Distances/SixAdjacency/RecursivePacking
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Distances/SixAdjacency/RecursivePacking
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Bound the uncovered pairs in a recursively constructed four-point packing at each depth. -/

module

public import D5.S3.Combinatorics.Graph.Distances.SixAdjacency.FourPacking
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.Distances.SixAdjacency.Packing

private def groupSize (n : ℕ) : ℕ := 2 * ((n / 4 - 1) / 2) + 1

private theorem groupSize_odd (n : ℕ) : Odd (groupSize n) := by
  exact ⟨(n / 4 - 1) / 2, rfl⟩

private theorem groupSize_bounds {n : ℕ} (hn : 4 ≤ n) :
    4 * groupSize n ≤ n ∧ n - 4 * groupSize n ≤ 7 := by
  unfold groupSize
  omega

private theorem odd_ne_zero {m : ℕ} (hm : Odd m) : m ≠ 0 := by
  obtain ⟨k, hk⟩ := hm
  omega

private noncomputable def zmodEquivFin (m : ℕ) [NeZero m] : ZMod m ≃ Fin m :=
  Fintype.equivOfCardEq (by rw [ZMod.card, Fintype.card_fin])

private def sumLeft (V W : Type) : V ↪ V ⊕ W :=
  ⟨Sum.inl, Sum.inl_injective⟩

noncomputable private def extendPacking {n m : ℕ} (hm : Odd m) (hfit : 4 * m ≤ n)
    (P : FourPacking (Fin m)) : FourPacking (Fin n) := by
  letI : NeZero m := ⟨odd_ne_zero hm⟩
  let A := FourPacking.layer (two_mul_inv_zmod hm) (P.map (zmodEquivFin m).symm.toEmbedding)
  let e : (Fin 4 × ZMod m) ⊕ Fin (n - 4 * m) ≃ Fin n :=
    Fintype.equivOfCardEq (by simp [ZMod.card, Nat.add_sub_of_le hfit])
  exact A.map ((sumLeft _ _).trans e.toEmbedding)

private theorem extendPacking_count {n m : ℕ} (hm : Odd m) (hfit : 4 * m ≤ n)
    (P : FourPacking (Fin m)) : (extendPacking hm hfit P).count = m * m + 4 * P.count := by
  let _ : NeZero m := ⟨odd_ne_zero hm⟩
  simp [extendPacking, ZMod.card]

noncomputable def depthPacking : ℕ → (n : ℕ) → FourPacking (Fin n)
  | 0, n => FourPacking.empty (Fin n)
  | d+1, n =>
      if hn : 4 ≤ n then
        extendPacking (groupSize_odd n) (groupSize_bounds hn).1 (depthPacking d (groupSize n))
      else FourPacking.empty (Fin n)

private theorem twice_choose_rat (n : ℕ) : 2 * (n.choose 2 : ℚ) + n = (n : ℚ) ^ 2 := by
  rw [Nat.cast_choose_two]
  ring

private theorem split_pairs_bound {n m : ℕ} (hfit : 4 * m ≤ n) (hrest : n - 4 * m ≤ 7) :
    (n.choose 2 : ℚ) ≤ 6 * (m : ℚ) ^ 2 + 4 * (m.choose 2 : ℚ) + 7 * n := by
  have hn : (4 : ℚ) * m ≤ n := by exact_mod_cast hfit
  have hrNat : n ≤ 4 * m + 7 := by omega
  have hr : (n : ℚ) ≤ 4 * m + 7 := by exact_mod_cast hrNat
  have hp := mul_nonneg (show 0 ≤ 7 - ((n : ℚ) - 4 * m) by linarith)
    (show 0 ≤ (n : ℚ) + 4 * m by positivity)
  nlinarith only [twice_choose_rat n, twice_choose_rat m, hn, hp]

private theorem leaf_bound {n m d : ℕ} (hfit : 4 * m ≤ n) :
    4 * ((m : ℚ)^2 / (2 * 4^d)) ≤ (n : ℚ)^2 / (2 * 4^(d+1)) := by
  have hn : (4 : ℚ) * m ≤ n := by exact_mod_cast hfit
  rw [show (4 : ℚ)^(d+1) = 4^d * 4 from pow_succ _ _]
  calc
    4 * ((m : ℚ)^2 / (2 * 4^d)) =
        (4 * (m : ℚ))^2 / (2 * ((4 : ℚ)^d * 4)) := by
      field_simp
    _ ≤ _ := by gcongr

theorem depthPacking_uncovered (d n : ℕ) :
    ((depthPacking d n).uncovered.card : ℚ) ≤ 7 * d * n + (n : ℚ)^2 / (2 * 4^d) := by
  induction d generalizing n with
  | zero =>
    have h := (depthPacking 0 n).uncovered_add_covered
    simp [depthPacking] at h
    rw [depthPacking, h]
    push_cast
    norm_num
    linarith [twice_choose_rat n, (show (0 : ℚ) ≤ n by positivity)]
  | succ d ih =>
    by_cases hn : 4 ≤ n
    · let m := groupSize n
      have hfit : 4 * m ≤ n := (groupSize_bounds hn).1
      have hrest : n - 4 * m ≤ 7 := (groupSize_bounds hn).2
      have hc : (depthPacking (d+1) n).count = m * m + 4 * (depthPacking d m).count := by
        simp [depthPacking, hn, extendPacking_count, m]
      have hnew := (depthPacking (d+1) n).uncovered_add_covered
      have hold := (depthPacking d m).uncovered_add_covered
      rw [hc, Fintype.card_fin] at hnew
      rw [Fintype.card_fin] at hold
      have hnewQ :
          ((depthPacking (d+1) n).uncovered.card : ℚ)
              + 6 * ((m : ℚ) * m + 4 * (depthPacking d m).count) = (n.choose 2 : ℚ) := by
        exact_mod_cast hnew
      have holdQ :
          ((depthPacking d m).uncovered.card : ℚ) + 6 * (depthPacking d m).count =
            (m.choose 2 : ℚ) := by
        exact_mod_cast hold
      have hstep : ((depthPacking (d+1) n).uncovered.card : ℚ) ≤
          7 * n + 4 * ((depthPacking d m).uncovered.card : ℚ) := by
        linarith [split_pairs_bound hfit hrest]
      have hlinear : 4 * (7 * (d : ℚ) * m) ≤ 7 * (d : ℚ) * n := by
        have hnQ : (4 : ℚ) * m ≤ n := by exact_mod_cast hfit
        nlinarith [mul_nonneg (show (0 : ℚ) ≤ 7 * d by positivity) (sub_nonneg.mpr hnQ)]
      push_cast
      linarith [ih m, leaf_bound (d := d) hfit]
    · have h := (depthPacking (d+1) n).uncovered_add_covered
      simp [depthPacking, hn] at h
      rw [depthPacking, dite_eq_right hn, h]
      have hsmall : (n.choose 2 : ℚ) ≤ 7 * n := by
        interval_cases n <;> norm_num [Nat.choose]
      have hlinear : (7 : ℚ) * n ≤ 7 * (↑(d+1) : ℚ) * n := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        push_cast
        linarith [show (0 : ℚ) ≤ d by positivity]
      linarith [show (0 : ℚ) ≤ (n : ℚ)^2 / (2 * 4^(d+1)) by positivity]

end D5.S3.Combinatorics.Graph.Distances.SixAdjacency.Packing
