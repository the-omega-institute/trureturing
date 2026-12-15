import NativeHopfTruncate
namespace NativeHopfSamples
open NativeHopfTruncate NativeHopfLogPhase NativeHopfFinitePhase
noncomputable section

theorem cutEq (u v : ℕ → ℝ) (J n : ℕ)
    (h : ∀ i < J, u (2^i*n) = v (2^i*n)) : cut u J n = cut v J n := by
  induction J generalizing n with
  | zero => rfl
  | succ J ih =>
    have e := h 0 (by omega)
    simp only [pow_zero,one_mul] at e
    rw [cut,cut,e]
    congr 1
    apply ih
    intro i hi
    simpa only [pow_succ,mul_assoc] using h (i+1) (by omega)

theorem readEq (d J n : ℕ) (u v : ℕ → ℝ × ℝ)
    (h : ∀ i ≤ d*J, u (2^i*n) = v (2^i*n)) :
    finiteRead d u J n = finiteRead d v J n := by
  induction d generalizing u v n with
  | zero =>
    have e := h 0 (by omega)
    simp only [pow_zero,one_mul] at e
    simp only [finiteRead,decode,e]
  | succ d ih =>
    rw [Nat.succ_mul] at h
    simp only [finiteRead]
    apply cutEq
    intro i hi
    apply ih
    intro j hj
    have e := h (j+i) (by omega)
    have f := h (j+i+1) (by omega)
    rw [pow_add,mul_assoc] at e
    rw [pow_succ',pow_add,mul_assoc,mul_assoc] at f
    unfold turn
    rw [e,f]

def width (d J : ℕ) := (d+2)*J-1

theorem sufficient (d J n : ℕ) (u v : ℕ → ℝ × ℝ)
    (h : ∀ i < width d J, u (2^i*n) = v (2^i*n)) :
    estimate d u J n = estimate d v J n := by
  unfold estimate
  apply cutEq
  intro i hi
  apply cutEq
  intro j hj
  apply readEq
  intro k hk
  unfold width at h
  rw [Nat.add_mul] at h
  simpa only [pow_add,mul_assoc] using h (k+(j+i)) (by omega)

def sites (d J n : ℕ) := (Finset.range (width d J)).image (fun i => 2^i*n)

theorem budget (d J n : ℕ) : (sites d J n).card ≤ width d J := by
  exact Finset.card_image_le.trans (Finset.card_range _).le

def fromTable (d J n : ℕ) (y : {k // k ∈ sites d J n} → ℝ × ℝ) :=
  estimate d (fun k => if h : k ∈ sites d J n then y ⟨k,h⟩ else (0,0)) J n

theorem tableEq (d J n : ℕ) (y : ℕ → ℝ × ℝ) :
    fromTable d J n (fun k => y k.val) = estimate d y J n := by
  unfold fromTable
  apply sufficient
  intro i hi
  have t : 2^i*n ∈ sites d J n :=
    Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩
  simp [t]

#print axioms tableEq
#print axioms budget
#print axioms sufficient
end
end NativeHopfSamples
