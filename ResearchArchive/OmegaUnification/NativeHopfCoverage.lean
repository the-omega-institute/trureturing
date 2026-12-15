import NativeHopfDyadicHits
namespace NativeHopfCoverage
open NativeWords NativeHopfPeriodThree NativeHopfResonance NativeHopfSparseTrace
open NativeHopfDyadicHits Filter
open scoped Topology Classical
noncomputable section

def ray (m n : ℕ) := ∃ j : ℕ, n = 2^j*m
def mask (m n : ℕ) : ℝ := if ray m n then f n else 0

theorem same (m n j : ℕ) (hm : 0 < m) (hn : m ≤ n) :
    ray m (2^j*n) ↔ ray m n := by
  constructor
  · rintro ⟨k,hk⟩
    have h : j ≤ k := by
      by_contra! t
      have lt := Nat.mul_lt_mul_of_pos_right
        (pow_lt_pow_right₀ (by decide : (1:ℕ)<2) t) hm
      exact (not_lt_of_ge ((Nat.mul_le_mul_left (2^j) hn).trans_eq hk)) lt
    refine ⟨k-j, Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2:ℕ)^j) ?_⟩
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le h,hk]
  · rintro ⟨k,rfl⟩
    exact ⟨j+k,by rw [pow_add,mul_assoc]⟩

theorem vanishesMask (m : ℕ) : Tendsto (mask m) atTop (𝓝 0) := by
  have t := NativeHopfPeriodThree.vanishes.norm
  rw [norm_zero] at t
  apply squeeze_zero_norm _ t
  intro n
  unfold mask
  split
  · exact le_rfl
  · simp

theorem silent (m : ℕ) (hm : 0 < m) : ∀ᶠ n in atTop, signal (mask m) n = 0 := by
  filter_upwards [eventually_ge_atTop m] with n hn
  simp only [signal,mask,same m n _ hm hn]
  split
  · exact blind n (hm.trans_le hn)
  · ring

theorem unseen (P : ℕ → Prop) (m : ℕ) (hm : 0 < m) (miss : ∀ j : ℕ, ¬ P (2^j*m)) :
    ∀ᶠ n in atTop, P n → probe (mask m) n = 0 := by
  filter_upwards [eventually_ge_atTop m] with n hn
  intro p
  have h : ¬ ray m n := by
    rintro ⟨j,rfl⟩
    exact miss j p
  have u := (same m n 3 hm hn).not.mpr h
  have v := (same m n 6 hm hn).not.mpr h
  norm_num at u v
  simp [probe,mask,h,u,v]

theorem escapes (m : ℕ) (hm : 0 < m) : ¬ controlled (mask m) := by
  intro h
  obtain ⟨N,hN⟩ := eventually_atTop.1 (necessary _ h)
  let n := 2^N*m
  have hn : N ≤ n := (Nat.lt_two_pow_self (n := N)).le.trans
    (Nat.le_mul_of_pos_right _ hm)
  have hp : 0 < n := by unfold n; positivity
  have eq (j : ℕ) : (2:ℝ)^j * mask m (8^j*n) = f n := by
    have r : ray m (8^j*n) := by
      refine ⟨3*j+N,?_⟩
      unfold n
      rw [pow_add,pow_mul,mul_assoc]
      rfl
    simp only [mask,r,ite_true]
    clear r
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ,pow_succ' 8,mul_assoc (8:ℕ),mul_assoc,half _ (by positivity),ih]
  have l := hN n hn
  simp only [eq] at l
  have pos : 0 < f n := by unfold f value; split <;> positivity
  exact pos.ne' (tendsto_nhds_unique tendsto_const_nhds l)

theorem universal (P : ℕ → Prop) :
    visits P ↔ ∀ g : ℕ → ℝ, Tendsto g atTop (𝓝 0) →
      controlled (signal g) → sampled P g → controlled g := by
  constructor
  · intro hp g hg r p
    have d := eliminate g hg r
    exact propagate _ _ (bridge P hp) d (back _ _ r d (back _ _ r d p))
  intro h
  filter_upwards [eventually_gt_atTop 0] with m hm
  by_contra! miss
  apply escapes m hm
  apply h _ (vanishesMask m)
  · refine ⟨0,le_rfl,?_⟩
    filter_upwards [silent m hm] with n hn
    simp [hn]
  · refine ⟨0,le_rfl,?_⟩
    filter_upwards [unseen P m hm miss] with n hn
    intro p
    simp [hn p]

#print axioms universal
#print axioms escapes
#print axioms silent
#print axioms unseen
end
end NativeHopfCoverage
