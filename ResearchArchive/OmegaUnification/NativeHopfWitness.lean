import NativeHopfInfluence
namespace NativeHopfWitness
open NativeHopfBridge NativeHopfTwoSides NativeHopfInfluence Finset
noncomputable section
open scoped Classical

def atom (m n : ℕ) : ℝ := if ∃ k : ℕ, 2^k*n = m then 1 else 0

theorem diff (m n : ℕ) (hn : 0 < n) :
    atom m n - atom m (2*n) = if m = n then 1 else 0 := by
  by_cases e : m = n
  · subst m
    have z : ¬ ∃ k : ℕ, 2^k*(2*n) = n := by
      rintro ⟨k,h⟩
      have : 2*n ≤ 2^k*(2*n) := Nat.le_mul_of_pos_left _ (by positivity)
      omega
    simp [atom,z,show ∃ k : ℕ, 2^k*n = n from ⟨0,by simp⟩]
  · have u : (∃ k : ℕ, 2^k*n = m) ↔ ∃ k : ℕ, 2^k*(2*n) = m := by
      constructor
      · rintro ⟨k,h⟩
        cases k with
        | zero => simp at h; exact (e h.symm).elim
        | succ k => exact ⟨k,by rwa [pow_succ,mul_assoc] at h⟩
      · rintro ⟨k,h⟩
        exact ⟨k+1,by rwa [pow_succ,mul_assoc]⟩
    simp [atom,u,e]

def test (t : ℝ) (F : Finset ℕ) :=
  ∃ h : ℕ → ℝ, (∀ m, |h m| ≤ 1) ∧
    ∀ n ∈ F, bridge 0 (fun _ => 1) (raw h) n = if n = 0 then 0 else t

theorem readout (h : ℕ → ℝ) (b : ∀ m, |h m| ≤ 1) (n : ℕ) :
    bridge 0 (fun _ => 1) (raw h) n = h n - h (2*n) := by
  rw [formula,Function.iterate_zero_apply,change,jump,pow_one]
  apply linear
  exact (abs_sub _ _).trans (by linarith [b n,b (2*n)])

theorem feasible (t : ℝ) (ht : 0 ≤ t) (F : Finset ℕ) (small : F.card*t ≤ 2) :
    test t F := by
  let h := fun n => (∑ m ∈ F, atom m n)*t - 1
  have b (n : ℕ) : |h n| ≤ 1 := by
    have z : 0 ≤ ∑ m ∈ F, atom m n := by
      apply sum_nonneg
      intro m _
      unfold atom
      split <;> norm_num
    have u : (∑ m ∈ F, atom m n) ≤ (F.card:ℝ) := by
      calc
        _ ≤ ∑ _m ∈ F, (1:ℝ) := by
          apply sum_le_sum
          intro m _
          unfold atom
          split <;> norm_num
        _ = _ := by simp
    unfold h
    rw [abs_le]
    constructor <;> linarith [mul_nonneg z ht,mul_le_mul_of_nonneg_right u ht]
  refine ⟨h,b,fun n hn => ?_⟩
  rw [readout h b]
  by_cases q : n = 0
  · simp [q]
  have e : (∑ m ∈ F, atom m n) - (∑ m ∈ F, atom m (2*n)) = 1 := by
    rw [← sum_sub_distrib]
    simp only [diff _ _ (Nat.pos_of_ne_zero q)]
    simp [hn]
  rw [ite_eq_right q]
  unfold h
  linarith [congrArg (fun x : ℝ => x*t) e]

theorem threshold (N : ℕ) :
    ∃ t : ℝ, 0 < t ∧ (∀ F : Finset ℕ, F.card ≤ N → test t F) ∧
      ∃ F : Finset ℕ, F.card = N+1 ∧ ¬ test t F := by
  let t : ℝ := 4/(2*N+1:ℝ)
  have p : 0 < (2*N+1:ℝ) := by positivity
  have tp : 0 < t := by unfold t; positivity
  refine ⟨t,tp,?_,?_⟩
  · intro F hF
    apply feasible _ tp.le
    have h : (F.card:ℝ) ≤ N := by exact_mod_cast hF
    unfold t
    rw [← mul_div_assoc,div_le_iff₀ p]
    linarith
  · let F := (range (N+1)).image (fun k => (2:ℕ)^k)
    refine ⟨F,?_,?_⟩
    · unfold F
      rw [card_image_of_injective _ (pow_right_strictMono₀ (by decide : (1:ℕ)<2)).injective,card_range]
    · rintro ⟨h,b,e⟩
      have path (k : ℕ) (hk : k ≤ N+1) : h 1 - h (2^k) = k*t := by
        induction k with
        | zero => simp
        | succ k ih =>
          have u := e (2^k) (mem_image.mpr ⟨k,mem_range.mpr (by omega),rfl⟩)
          rw [readout _ b,ite_eq_right (by positivity : (2:ℕ)^k ≠ 0)] at u
          rw [pow_succ',Nat.cast_succ]
          linarith [ih (by omega)]
      have q : (↑(N+1 : ℕ):ℝ)*t > 2 := by
        unfold t
        rw [← mul_div_assoc,gt_iff_lt,lt_div_iff₀ p,Nat.cast_succ]
        linarith
      linarith [path (N+1) le_rfl,(abs_le.mp (b 1)).2,(abs_le.mp (b (2^(N+1)))).1]

#print axioms threshold
#print axioms feasible
end
end NativeHopfWitness
