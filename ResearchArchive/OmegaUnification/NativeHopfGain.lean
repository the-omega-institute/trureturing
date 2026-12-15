import NativeHopfInfluence
namespace NativeHopfGain
open NativeWords NativeHopfBridge NativeHopfTwoSides NativeHopfInfluence Real Finset
noncomputable section

def gain (d j : ℕ) := ∑ k ∈ range (d+j+1), |coeff d j k|

theorem expand (d n : ℕ) (hn : 0 < n) (a : ℕ → ℕ) (f : ℕ → ℝ) :
    bridge d a (raw f) n =
      fold (∑ k ∈ range (d+a n+1), coeff d (a n) k * f (2^k*n)) := by
  let p := fun (r m : ℕ) => if ∃ k < r, m = 2^k*n then f m else 0
  have val (r i : ℕ) (hi : i < r) : p r (2^i*n) = f (2^i*n) :=
    ite_eq_left ⟨i,hi,rfl⟩
  have e (r : ℕ) : change a (delta2^[d] (p r)) n =
      ∑ k ∈ range r, coeff d (a n) k * f (2^k*n) := by
    induction r with
    | zero =>
      have z (i : ℕ) : delta2^[i] (p 0) = p 0 := by
        induction i with
        | zero => rfl
        | succ i ih =>
          rw [Function.iterate_succ_apply',ih]
          funext m
          simp [delta2,p]
      rw [z]
      simp [change,p]
    | succ r ih =>
      have h (m : ℕ) (hm : m ≠ 2^r*n) : p (r+1) m = p r m := by
        have q : (∃ k < r+1, m = 2^k*n) ↔ ∃ k < r, m = 2^k*n := by
          constructor
          · rintro ⟨k,hk,h⟩
            have : k ≠ r := by rintro rfl; exact hm h
            exact ⟨k,by omega,h⟩
          · rintro ⟨k,hk,h⟩
            exact ⟨k,by omega,h⟩
        simp only [p,q]
      have t : p r (2^r*n) = 0 := by
        unfold p
        apply ite_eq_right
        rintro ⟨k,hk,h⟩
        exact (pow_right_strictMono₀ (by decide : (1:ℕ)<2) hk).ne (Nat.eq_of_mul_eq_mul_right hn h.symm)
      have u := sensitivity d n r hn a _ _ h
      rw [val _ _ (by omega),t,sub_zero,ih] at u
      rw [sum_range_succ]
      linarith
  let R := d+a n+1
  have atSite (i : ℕ) (hi : i < R) : raw f (2^i*n) = raw (p R) (2^i*n) := by
    simp only [raw,NativeHopfFinitePhase.view,val R i hi]
  have h : bridge d a (raw f) n = bridge d a (raw (p R)) n := by
    apply support
    intro k hk
    refine ⟨atSite k (by unfold R; omega),?_⟩
    rw [jump,← mul_assoc,← pow_add]
    exact atSite _ (by unfold R; omega)
  rw [h,formula,e]

theorem cap (x : ℝ) : |fold x| ≤ min 64 |x| := by
  have t : |fold x| ≤ 64 := by
    have u (y : ℝ) := arcsin_le_pi_div_two y
    have l := u (-sin (π*x/128))
    rw [arcsin_neg] at l
    rw [NativeHopfInfluence.fold,abs_le]
    constructor
    · rw [le_div_iff₀ pi_pos]; linarith
    · rw [div_le_iff₀ pi_pos]; linarith [u (sin (π*x/128))]
  refine le_min t ?_
  by_cases h : |x| ≤ 64
  · rw [linear _ h]
  · exact t.trans (le_of_not_ge h)

theorem sharp (d n : ℕ) (hn : 0 < n) (a : ℕ → ℕ) (ε : ℝ) (he : 0 ≤ ε) :
    IsGreatest {z : ℝ | ∃ f : ℕ → ℝ, (∀ m, |f m| ≤ ε) ∧
      z = |bridge d a (raw f) n|} (min 64 (gain d (a n)*ε)) := by
  let G := gain d (a n)
  have hg : 0 ≤ G := by unfold G gain; exact sum_nonneg fun _ _ => abs_nonneg _
  constructor
  · obtain ⟨t,ht,te,eq⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ≤ ε ∧ G*t = min 64 (G*ε) := by
      by_cases h : G*ε ≤ 64
      · exact ⟨ε,he,le_rfl,(min_eq_right h).symm⟩
      have gp : 0 < G := lt_of_le_of_ne hg (by intro e; rw [← e,zero_mul] at h; norm_num at h)
      refine ⟨64/G,by positivity,(div_le_iff₀ gp).mpr (by linarith),?_⟩
      rw [min_eq_left (by linarith : (64:ℝ) ≤ G*ε),mul_div_cancel₀ _ gp.ne']
    let f := fun m : ℕ => if 0 ≤ coeff d (a n) (Nat.log 2 (m/n)) then t else -t
    refine ⟨f,fun m => ?_,?_⟩
    · unfold f
      split <;> simpa [abs_of_nonneg ht] using te
    have u : (∑ k ∈ range (d+a n+1), coeff d (a n) k * f (2^k*n)) = G*t := by
      unfold G gain
      rw [sum_mul]
      apply sum_congr rfl
      intro k _
      unfold f
      rw [Nat.mul_div_cancel _ hn,Nat.log_pow (by decide : 1 < (2:ℕ))]
      split
      · next h => rw [abs_of_nonneg h]
      · next h => rw [abs_of_neg (lt_of_not_ge h)]; ring
    have l := mul_nonneg hg ht
    have b : |G*t| ≤ 64 := by rw [abs_of_nonneg l,eq]; exact min_le_left _ _
    rw [expand _ _ hn,u,linear _ b,abs_of_nonneg l]
    exact eq.symm
  · rintro z ⟨f,hf,rfl⟩
    rw [expand _ _ hn]
    apply (cap _).trans
    apply min_le_min le_rfl
    unfold gain
    rw [sum_mul]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro k _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hf _) (abs_nonneg _)

#print axioms sharp
#print axioms expand
end
end NativeHopfGain
