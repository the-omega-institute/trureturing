import NativePrimeMajority
namespace NativePrimeHalf
open NativeWords NativePrimeMajority Filter
noncomputable section

def corrupted (n : ℕ) : ℝ :=
  if n%64 < 32 then squareError n else 1 + n * windowRate n

theorem half : many 32 (fun n => corrupted n = squareError n) := by
  apply Eventually.of_forall
  intro k
  refine ⟨Finset.univ.filter (fun i : Fin 64 => i.val < 32),by decide,?_⟩
  intro i hi
  have a := (Finset.mem_filter.mp hi).2
  unfold corrupted
  split <;> first | rfl | omega

theorem bad (C : ℝ) : many 32 (fun n => C * windowRate n < |corrupted n|) := by
  obtain ⟨N,hN⟩ := exists_nat_gt C
  filter_upwards [eventually_ge_atTop N] with k hk
  refine ⟨Finset.univ.filter (fun i : Fin 64 => 32 ≤ i.val),by decide,?_⟩
  intro i hi
  have a := (Finset.mem_filter.mp hi).2
  let n := 64*k+i.val
  have h : N ≤ n := by unfold n; omega
  have b : C ≤ (n:ℝ) := hN.le.trans (by exact_mod_cast h)
  have w : 0 ≤ windowRate n := by unfold windowRate; positivity
  have e : corrupted n = 1 + n * windowRate n := by
    unfold corrupted
    rw [ite_eq_right (by unfold n; omega)]
  change C * windowRate n < |corrupted n|
  rw [e]
  exact lt_of_lt_of_le (by linarith [mul_le_mul_of_nonneg_right b w] :
    C * windowRate n < 1 + n * windowRate n) (le_abs_self _)

theorem failure : ¬ ∃ C : ℝ, 0 ≤ C ∧ many 33 (fun n => |corrupted n| ≤ C*windowRate n) := by
  rintro ⟨C,_,h⟩
  obtain ⟨j,i,a,b⟩ := (overlap _ _ _ _ (bad C) h (by decide)).exists
  exact a.not_ge b

#print axioms half
#print axioms failure
end
end NativePrimeHalf
