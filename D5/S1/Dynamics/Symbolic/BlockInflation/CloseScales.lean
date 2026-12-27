/- GID: D5/S1/Dynamics/Symbolic/BlockInflation/CloseScales
   generality: G
   mirror-B: D5/B/S1/Dynamics/Symbolic/BlockInflation/CloseScales
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two multiplicatively independent members force close pairs with a gap divisible by h. -/

import D5.S1.Dynamics.Symbolic.BlockInflation.ScaleSets
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# Close pairs in a multiplicative set of integers

Let `S` be a set of natural numbers that contains 1 and is closed under multiplication. If it
contains two multiplicatively independent integers, such as 2 and 3, then it is not lacunary: it
has members `b < b + t` with `t / b` as small as one likes. The theorem of this file adds that the
gap `t` can be made divisible by any prescribed `h`.

* `HasClosePairs S`: for all `K`, `B` and `h ≥ 1` there are `b` and `b + t` in `S` with `t ≥ 1`,
  `b ≥ B`, `h ∣ t` and `K * t ≤ b`.
* `exists_close_pair`: two multiplicatively independent members are enough.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S1.Dynamics.Symbolic.BlockInflation.CloseScales

open D5.S1.Dynamics.Symbolic.BlockInflation.ScaleSets

/-- `S` contains two elements `b < b + t`, both beyond any bound `B`, whose difference `t` is a
multiple of any prescribed `h ≥ 1` and arbitrarily small relative to `b`. -/
def HasClosePairs (S : Submonoid ℕ) : Prop :=
  ∀ K B h : ℕ, 0 < h → ∃ b ∈ S, ∃ t, 1 ≤ t ∧ b + t ∈ S ∧ B ≤ b ∧ h ∣ t ∧ K * t ≤ b

/-- **Close pairs.** A submonoid of the natural numbers under multiplication that contains two
multiplicatively independent integers contains arbitrarily large pairs `b < b + t` whose
difference is a multiple of a prescribed `h ≥ 1` and arbitrarily small relative to `b`. -/
theorem exists_close_pair {S : Submonoid ℕ} {α β : ℕ} (hα : α ∈ S) (hβ : β ∈ S)
    (hα2 : 2 ≤ α) (hβ2 : 2 ≤ β) (hind : MultIndep α β) {h : ℕ} (hh : 0 < h) (K B : ℕ) :
    ∃ b ∈ S, ∃ t, 1 ≤ t ∧ b + t ∈ S ∧ B ≤ b ∧ h ∣ t ∧ K * t ≤ b := by
  have hpow : ∀ a ∈ S, ∀ n, a ^ n ∈ S := fun a ha n => pow_mem ha n
  have hmul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S := fun a ha b hb => mul_mem ha hb
  have hα0 : (0 : ℝ) < α := by exact_mod_cast (by omega : 0 < α)
  have hβ0 : (0 : ℝ) < β := by exact_mod_cast (by omega : 0 < β)
  have hlβ : 0 < Real.log β := Real.log_pos (by exact_mod_cast (by omega : 1 < β))
  have hlα : 0 < Real.log α := Real.log_pos (by exact_mod_cast (by omega : 1 < α))
  -- the ratio of the logarithms is irrational
  have hirr : Irrational (Real.log α / Real.log β) := by
    rintro ⟨q, hq⟩
    have hq0 : 0 < q := by
      have : (0 : ℝ) < q := hq ▸ div_pos hlα hlβ
      exact_mod_cast this
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (Rat.num_nonneg.2 hq0.le)
    have h2 : (q.den : ℝ) * Real.log α = n * Real.log β := by
      have h3 : (q : ℝ) = (n : ℝ) / q.den := by
        conv_lhs => rw [← Rat.num_div_den q]
        rw [hn]
        push_cast
        rfl
      rw [h3, div_eq_div_iff (by exact_mod_cast q.den_ne_zero) hlβ.ne'] at hq
      linarith
    rw [← Real.log_pow, ← Real.log_pow] at h2
    have h4 := Real.log_injOn_pos (Set.mem_Ioi.2 (pow_pos hα0 _))
      (Set.mem_Ioi.2 (pow_pos hβ0 _)) h2
    exact q.den_ne_zero (hind q.den n (by exact_mod_cast h4)).1
  -- a small positive combination of the logarithms
  have hK0 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hε : 0 < Real.log (((K : ℝ) + 2) / (K + 1)) / h := by
    refine div_pos (Real.log_pos ?_) (by exact_mod_cast hh)
    rw [lt_div_iff₀ hK0]
    linarith
  obtain ⟨z, hz, hz0, hzε⟩ := (dense_addSubgroupClosure_pair_iff.2 hirr).exists_between hε
  obtain ⟨m, n, hmn⟩ := AddSubgroup.mem_closure_pair.1 hz
  obtain ⟨u, hu⟩ : ∃ u, u = α ^ m.toNat * β ^ n.toNat := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = α ^ (-m).toNat * β ^ (-n).toNat := ⟨_, rfl⟩
  have huS : u ∈ S := hu ▸ hmul _ (hpow _ hα _) _ (hpow _ hβ _)
  have hvS : v ∈ S := hv ▸ hmul _ (hpow _ hα _) _ (hpow _ hβ _)
  have hu0 : 0 < u := hu ▸ Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  have hv0 : 0 < v := hv ▸ Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  have hu0' : (0 : ℝ) < u := by exact_mod_cast hu0
  have hv0' : (0 : ℝ) < v := by exact_mod_cast hv0
  have hlog : Real.log u - Real.log v = z := by
    rw [hu, hv]
    push_cast
    rw [Real.log_mul (pow_pos hα0 _).ne' (pow_pos hβ0 _).ne',
      Real.log_mul (pow_pos hα0 _).ne' (pow_pos hβ0 _).ne', Real.log_pow, Real.log_pow,
      Real.log_pow, Real.log_pow, ← hmn, zsmul_eq_mul, zsmul_eq_mul]
    have h5 : ((m.toNat : ℕ) : ℝ) - ((-m).toNat : ℕ) = m := by
      exact_mod_cast (by omega : ((m.toNat : ℕ) : ℤ) - ((-m).toNat : ℕ) = m)
    have h6 : ((n.toNat : ℕ) : ℝ) - ((-n).toNat : ℕ) = n := by
      exact_mod_cast (by omega : ((n.toNat : ℕ) : ℤ) - ((-n).toNat : ℕ) = n)
    rw [← h5, ← h6]
    ring
  have hvu : v < u := by
    have : Real.log v < Real.log u := by linarith
    exact_mod_cast (Real.log_lt_log_iff hv0' hu0').1 this
  have huvh : (K + 1) * u ^ h < (K + 2) * v ^ h := by
    have h5 : Real.log u * h - Real.log v * h < Real.log (((K : ℝ) + 2) / (K + 1)) := by
      rw [← sub_mul, hlog]
      exact (lt_div_iff₀ (by exact_mod_cast hh)).1 hzε
    rw [Real.log_div (by positivity) hK0.ne'] at h5
    have h6 : Real.log ((K + 1) * (u : ℝ) ^ h) < Real.log ((K + 2) * (v : ℝ) ^ h) := by
      rw [Real.log_mul hK0.ne' (pow_pos hu0' _).ne', Real.log_mul (by positivity)
        (pow_pos hv0' _).ne', Real.log_pow, Real.log_pow]
      linarith
    have h7 := (Real.log_lt_log_iff (by positivity) (by positivity)).1 h6
    exact_mod_cast h7
  -- two of the numbers `M u^i v^(h-i)` agree modulo `h`
  obtain ⟨i, j, hij, hmod⟩ : ∃ i j : Fin (h + 1), i < j ∧
      (α ^ B * (u ^ (i : ℕ) * v ^ (h - i))) % h = (α ^ B * (u ^ (j : ℕ) * v ^ (h - j))) % h := by
    obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (h + 1) =>
        (⟨(α ^ B * (u ^ (i : ℕ) * v ^ (h - i))) % h, Nat.mod_lt _ hh⟩ : Fin h))
      (by simp)
    have heq' := congrArg Fin.val heq
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨i, j, hlt, heq'⟩
    · exact ⟨j, i, hlt, heq'.symm⟩
  obtain ⟨d, hd⟩ : ∃ d : ℕ, (j : ℕ) = i + d := ⟨j - i, by have := Fin.lt_def.1 hij; omega⟩
  have hd1 : 1 ≤ d := by have := Fin.lt_def.1 hij; omega
  have hjh : (i : ℕ) + d ≤ h := by have := j.2; omega
  obtain ⟨c, hc⟩ : ∃ c, h = i + d + c := ⟨h - (i + d), by omega⟩
  have e1 : h - (i : ℕ) = d + c := by omega
  have e2 : h - (j : ℕ) = c := by omega
  rw [e1, e2, hd] at hmod
  set N := α ^ B * u ^ (i : ℕ) * v ^ c with hN
  have hN0 : 0 < N := Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos hu0))
    (Nat.pow_pos hv0)
  have e3 : α ^ B * (u ^ (i : ℕ) * v ^ (d + c)) = N * v ^ d := by rw [hN]; ring
  have e4 : α ^ B * (u ^ ((i : ℕ) + d) * v ^ c) = N * u ^ d := by rw [hN]; ring
  rw [e3, e4] at hmod
  have hlt : N * v ^ d < N * u ^ d :=
    Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hvu (by omega)) hN0
  -- the ratio stays below `(K + 2) / (K + 1)`
  have hratio : (K + 1) * u ^ d ≤ (K + 2) * v ^ d := by
    by_contra hgt
    push Not at hgt
    have h5 : (K + 2) * v ^ h ≤ (K + 1) * u ^ h := by
      have h6 : ∀ w : ℕ, w ^ h = w ^ d * w ^ ((i : ℕ) + c) := fun w => by
        rw [← pow_add]
        exact congrArg _ (by omega)
      rw [h6, h6, ← Nat.mul_assoc, ← Nat.mul_assoc]
      exact Nat.mul_le_mul hgt.le (Nat.pow_le_pow_left hvu.le _)
    omega
  have hmem : ∀ a e : ℕ, α ^ B * (u ^ a * v ^ e) ∈ S := fun a e =>
    hmul _ (hpow _ hα _) _ (hmul _ (hpow _ huS _) _ (hpow _ hvS _))
  refine ⟨N * v ^ d, e3 ▸ hmem _ _, N * u ^ d - N * v ^ d, by omega, ?_, ?_, ?_, ?_⟩
  · rw [Nat.add_sub_cancel' hlt.le]
    exact e4 ▸ hmem _ _
  · have h5 : B < α ^ B := Nat.lt_pow_self (by omega)
    have h6 : α ^ B ∣ N * v ^ d := e3 ▸ Dvd.intro _ rfl
    exact h5.le.trans (Nat.le_of_dvd (Nat.mul_pos hN0 (Nat.pow_pos hv0)) h6)
  · exact (Nat.modEq_iff_dvd' hlt.le).1 hmod
  · have h5 := Nat.mul_le_mul_left N hratio
    have h6 : N * ((K + 1) * u ^ d) = (K + 1) * (N * u ^ d) := by ring
    have h7 : N * ((K + 2) * v ^ d) = (K + 1) * (N * v ^ d) + N * v ^ d := by ring
    rw [h6, h7] at h5
    have h8 : (K + 1) * (N * u ^ d) =
        (K + 1) * (N * v ^ d) + (K + 1) * (N * u ^ d - N * v ^ d) := by
      rw [← Nat.mul_add, Nat.add_sub_cancel' hlt.le]
    have h9 : (K + 1) * (N * u ^ d - N * v ^ d) = K * (N * u ^ d - N * v ^ d) +
        (N * u ^ d - N * v ^ d) := by ring
    omega

end D5.S1.Dynamics.Symbolic.BlockInflation.CloseScales
