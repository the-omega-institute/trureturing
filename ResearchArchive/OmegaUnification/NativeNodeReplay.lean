import NativeNodeLog
import NativeDriveRounding

namespace NativeDrive
open NativeWords Real Filter Finset
open scoped Topology

def pick (up : Bool) (t : ℤ × ℤ) := if up then t.2 else t.1

theorem weight_limit (up : Bool) (q w d : ℕ) (hq : 0 < q) (hd : 0 < d) :
    Tendsto (fun p => normalized p (pick up (weightI q w d p))) atTop
      (𝓝 (log q*((w:ℝ)/d))) := by
  have hz : Tendsto (fun p : ℕ => (2:ℝ)/2^p) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv,inv_pow] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 2⁻¹ by norm_num)
        (by norm_num)).const_mul (2:ℝ)
  have he := ((width_zero.const_mul (1+(Nat.log 2 q:ℝ))).mul_const ((w:ℝ)/d)).add hz
  simp only [mul_zero,zero_mul,add_zero] at he
  have hc : Tendsto (fun _ : ℕ => log q*((w:ℝ)/d)) atTop (𝓝 (log q*((w:ℝ)/d))) :=
    tendsto_const_nhds
  have hm := hc.sub he
  have hp := hc.add he
  rw [sub_zero] at hm
  rw [add_zero] at hp
  change Tendsto (fun p => scaledInt p (pick up (weightI q w d p))) _ _
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hm hp
  all_goals
    intro p
    obtain ⟨⟨a,b⟩,c⟩ := weight_bounds q w d p hq hd
    cases up <;> simp only [pick,Bool.false_eq_true,↓reduceIte] <;> linarith

noncomputable def contribution (S : Finset ℕ) (up : Bool) (p j k w : ℕ) : ℤ := by
  classical
  exact if k ∈ S then 0 else if IsPrimePow k then
    pick up (weightI k.minFac w (128*k*(2*j+1)) p) else 0

theorem contribution_limit (S : Finset ℕ) (up : Bool) (j k w : ℕ) (hk : 0 < k) :
    Tendsto (fun p => normalized p (contribution S up p j k w)) atTop
      (𝓝 (primeMass S k*w/(2*(j:ℝ)+1)/128)) := by
  classical
  unfold contribution primeMass
  rw [ArithmeticFunction.vonMangoldt_apply]
  by_cases hs : k ∈ S
  · simp [hs,normalized]
  by_cases h : IsPrimePow k
  · simp only [hs,h,↓reduceIte]
    have t := weight_limit up k.minFac w (128*k*(2*j+1)) (Nat.minFac_pos _) (by positivity)
    convert t using 2
    push_cast
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  · simp [hs,h,normalized]

noncomputable def cellZ (S : Finset ℕ) (up : Bool) (j : ℕ) (w : ℕ → ℕ) (p : ℕ) :=
  ∑ k ∈ Ioc (j^2) ((j+1)^2), contribution S up p j k (w k)

theorem cell_limit (S : Finset ℕ) (up : Bool) (j : ℕ) (w : ℕ → ℕ) :
    Tendsto (fun p => normalized p (cellZ S up j w p)) atTop
      (𝓝 (∑ k ∈ Ioc (j^2) ((j+1)^2), primeMass S k*w k/(2*(j:ℝ)+1)/128)) := by
  have t := tendsto_finsetSum (Ioc (j^2) ((j+1)^2)) (fun k hk =>
    contribution_limit S up j k (w k) (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hk).1))
  simpa only [cellZ,normalized,Int.cast_sum,div_eq_mul_inv,sum_mul] using t

noncomputable def inputZ (S : Finset ℕ) (up : Bool) : ZStream := fun p j =>
  cellZ S up (j-1) (fun k => k-(j-1)^2) p +
  cellZ S up j (fun k => (j+1)^2-k) p

theorem input_limit (S : Finset ℕ) (up : Bool) (j : ℕ) (hj : 0 < j) :
    Tendsto (fun p => scaled (inputZ S up) p j) atTop (𝓝 (primeInput S j)) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  have t := (cell_limit S up i (fun k => k-i^2)).add
    (cell_limit S up (i+1) (fun k => (i+1+1)^2-k))
  simp only [scaled,inputZ,normalized,Int.cast_add,add_div,Nat.succ_sub_one]
  unfold normalized at t
  convert t using 2
  unfold primeInput nodeMass leftTail
  simp only [Nat.succ_sub_one, Nat.cast_succ,add_div,← sum_sub_distrib]
  congr 1
  · rw [div_eq_mul_inv,sum_mul]
    apply sum_congr rfl
    intro k hk
    rw [Nat.cast_sub (mem_Ioc.mp hk).1.le,Nat.cast_pow,
      show ((i:ℝ)+1)^2-i^2 = 2*(i:ℝ)+1 by ring]
    field_simp
    ring
  · rw [div_eq_mul_inv,sum_mul]
    apply sum_congr rfl
    intro k hk
    rw [Nat.cast_sub (mem_Ioc.mp hk).2]
    push_cast
    rw [show ((i:ℝ)+1+1)^2-((i:ℝ)+1)^2 = 2*((i:ℝ)+1)+1 by ring]
    ring

theorem weight_nonneg (up : Bool) (q w d p : ℕ) (hq : 0 < q) (hd : 0 < d) :
    0 ≤ pick up (weightI q w d p) := by
  have h (a b : ℕ) : 0 ≤ (ratioI a b p).1 := by
    simp only [ratioI,bottom]
    apply sum_nonneg
    intro i _
    exact Int.ediv_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have hl : 0 ≤ (logI q p).1 := add_nonneg (h _ _) (mul_nonneg (by positivity) (h _ _))
  have hw : 0 ≤ (weightI q w d p).1 :=
    Int.ediv_nonneg (mul_nonneg hl (by positivity)) (by positivity)
  cases up
  · exact hw
  · have hu := (weight_bounds q w d p hq hd).1.2
    have hp : 0 ≤ scaledInt p (weightI q w d p).2 :=
      (mul_nonneg (Real.log_nonneg (by exact_mod_cast hq : (1:ℝ) ≤ q)) (by positivity)).trans hu
    unfold scaledInt at hp
    rw [le_div_iff₀ (by positivity),zero_mul] at hp
    exact_mod_cast hp

theorem input_nonneg (S : Finset ℕ) (up : Bool) (p j : ℕ) : 0 ≤ inputZ S up p j := by
  have h (i : ℕ) (w : ℕ → ℕ) : 0 ≤ cellZ S up i w p := by
    apply sum_nonneg
    intro k hk
    have hk' := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hk).1
    unfold contribution
    split
    · exact le_rfl
    split
    · exact weight_nonneg _ _ _ _ _ (Nat.minFac_pos _) (by positivity)
    · exact le_rfl
  exact add_nonneg (h _ _) (h _ _)

theorem node_prefix_resolved (S : Finset ℕ) (u v : ZStream)
    (hu : ∀ p j, 0 < j → u p j = inputZ S false p j + quotient false (num u v p j))
    (hv : ∀ p j, 0 < j → v p j = inputZ S true p j + quotient true (num v u p j))
    (n : ℕ) : ∀ᶠ p in atTop, ∀ j, 0 < j → j ≤ n →
      resolved (signal S j) (scaled u p j) (scaled v p j) :=
  rounded_prefix S _ _ u v (input_limit S false) (input_limit S true)
    (fun p => ⟨input_nonneg S false p 1,input_nonneg S true p 1⟩) hu hv n

#print axioms node_prefix_resolved
#print axioms input_limit
#print axioms contribution_limit
#print axioms weight_limit
end NativeDrive
