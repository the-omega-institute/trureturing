import NativeHopfErase
namespace NativeHopfBudget
open NativeWords NativeHopfScalar NativeHopfCanonical NativeHopfErase
open NativeHopfOriented NativeHopfRaw Filter Real
open scoped Topology
noncomputable section

theorem reverse {u v : ℕ → ℝ} (h : fine u v) : fine v u := by
  intro ε he
  filter_upwards [h ε he] with n i
  rwa [abs_sub_comm]

theorem delta {u v : ℕ → ℝ} (h : fine u v) : fine (delta2 u) (delta2 v) := by
  intro ε he
  have a := h _ (half_pos he)
  filter_upwards [a,twice_top.eventually a,rate_contract] with n i j k
  have p : 0 ≤ windowRate n := by unfold windowRate; positivity
  have t := mul_le_mul_of_nonneg_left (show windowRate (2*n) ≤ windowRate n by linarith) he.le
  unfold delta2
  rw [sub_sub_sub_comm]
  have e := abs_sub_le (u n - v n) 0 (u (2*n) - v (2*n))
  rw [sub_zero,zero_sub,abs_neg] at e
  linarith

def signal (S : Finset ℕ) := threeScale (observed S blockBase)

theorem close (S T : Finset ℕ) : fine (signal S) (signal T) := by
  have h := delta (delta (NativeHopfErase.trans (center S) (reverse (center T))))
  intro ε he
  filter_upwards [h ε he,cancel_trend (observed S blockBase) (primeCenter S),
    cancel_trend (observed T blockBase) (primeCenter T)] with n i j k
  rw [signal,signal,j,k]
  unfold delta2 remainder at i
  rw [show 2*(2*n) = 4*n by omega] at i
  unfold threeScale
  convert i using 2
  ring

theorem sq (S : Finset ℕ) (n : ℕ) :
    traceOne S n ^ 2 - 1 = sin (π * signal S n / 64) := by
  have b : NativeHopfBit.bit 1 = true := by
    norm_num [NativeHopfBit.bit,NativeHopfBit.left,NativeHopfBit.right]
  simp [traceOne,sensor,signal,square,NativeHopfBit.law,b,NativeHopfBit.sign]

theorem positive (S : Finset ℕ) : ∀ᶠ n in atTop, 1/2 < traceOne S n := by
  have z : Tendsto (traceOne S) atTop (𝓝 1) := by
    have u := (raw_rate (observed S blockBase) (primeCenter S) (limit S)).1
    apply (atZero.comp u).congr'
    exact Eventually.of_forall fun n => by simp [traceOne,sensor,obs]
  exact z.eventually (lt_mem_nhds (by norm_num))

theorem sameTrace (S T : Finset ℕ) : fine (traceOne S) (traceOne T) := by
  intro ε he
  filter_upwards [positive S,positive T,close S T (64*ε/π) (by positivity)] with n i j k
  have m := abs_sin_sub_sin_le (π*signal S n/64) (π*signal T n/64)
  rw [← sq,← sq,sub_sub_sub_cancel_right,sq_sub_sq,abs_mul,
      abs_of_pos (show 0 < traceOne S n + traceOne T n by linarith),
      ← sub_div,← mul_sub,abs_div,abs_mul,abs_of_pos pi_pos,
      abs_of_pos (by norm_num : (0:ℝ)<64)] at m
  calc
    _ ≤ (traceOne S n + traceOne T n)*|traceOne S n - traceOne T n| :=
      le_mul_of_one_le_left (abs_nonneg _) (by linarith)
    _ ≤ _ := m
    _ ≤ π*(64*ε/π*windowRate n)/64 := by gcongr
    _ = _ := by field_simp

theorem noIdentification (C : ℝ) (hc : 0 < C) :
    ¬ ∃ D : (ℕ → ℝ) → ℕ → Finset ℕ, ∀ (S : Finset ℕ) (y : ℕ → ℝ),
      (∀ᶠ n in atTop, |y n - traceOne S n| ≤ C*windowRate n) →
      ∀ᶠ n in atTop, D y n = S := by
  rintro ⟨D,h⟩
  have a := h ∅ (traceOne ∅) (sameTrace ∅ ∅ C hc)
  have b := h {2} (traceOne ∅) (sameTrace ∅ {2} C hc)
  obtain ⟨n,i,j⟩ := (a.and b).exists
  exact (Finset.singleton_ne_empty 2) (j.symm.trans i)

#print axioms noIdentification
#print axioms sameTrace
end
end NativeHopfBudget
