import NativeHopfMoving
namespace NativeHopfIndependent
open NativeWords NativeHopfFiniteMass NativeHopfMoving Filter
noncomputable section

def mixed (S A B D : Finset ℕ) (n : ℕ) :=
  observed (S ∪ A) blockBase n - 2*observed (S ∪ B) blockBase (2*n) +
    observed (S ∪ D) blockBase (4*n)

def bias (S A B D : Finset ℕ) := mass S A - 2*mass S B + mass S D
def ok (P : Finset ℕ) (n : ℕ) := ∀ p ∈ P, 0 < p ∧ 2*p ≤ n

theorem uniform (S : Finset ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ A B D, ok A n → ok B (2*n) → ok D (4*n) →
      |raw S n - (mixed S A B D n + bias S A B D)| ≤ 360000/(n:ℝ) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 block_valid
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 4] with n hn hn4
  intro A B D ha hb hd
  have b (m : ℕ) (hm : n ≤ m) (P : Finset ℕ) (hp : ok P m) :
      |observed S blockBase m - observed (S ∪ P) blockBase m - mass S P| ≤ 90000/(n:ℝ) := by
    obtain ⟨hx,hl,hu⟩ := hN m (hn.trans hm)
    let h := Nat.sqrt (blockBase m)
    have hs : 0 < h := Nat.sqrt_pos.mpr hx
    have ht : h^2 ≤ m := (Nat.sqrt_le' _).trans hl
    have h2 : 2*h ≤ m := by nlinarith
    have hc : m ≤ 8*h^2 := by
      have ha : blockBase m < (h+1)*(h+1) := Nat.lt_succ_sqrt _
      nlinarith
    have d : (n:ℝ) ≤ 8*(h:ℝ)^2 := by exact_mod_cast hm.trans hc
    apply (recovery S P m h hs (by omega) (fun p hmem => by have := hp p hmem; omega)).trans
    have nn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    rw [div_le_div_iff₀ (by positivity) nn]
    linarith

  have a := abs_le.mp (b n le_rfl A ha)
  have c := abs_le.mp (b (2*n) (by omega) B hb)
  have d := abs_le.mp (b (4*n) (by omega) D hd)
  unfold raw threeScale mixed bias
  rw [abs_le]
  simp only [div_eq_mul_inv] at *
  constructor <;> linarith

theorem corrected (S : Finset ℕ) (A B D : ℕ → Finset ℕ)
    (h : ∀ᶠ n in atTop, ok (A n) n ∧ ok (B n) (2*n) ∧ ok (D n) (4*n)) :
    rate (fun n => mixed S (A n) (B n) (D n) n + bias S (A n) (B n) (D n)) ↔
      RiemannHypothesis := by
  have base : rate (raw S) ↔ RiemannHypothesis := by
    simpa [rate,raw] using readout_iff_rh S (fun _ => 0)
  rw [← base]
  constructor
  · apply transfer
    filter_upwards [uniform S,h] with n e hn
    rw [abs_sub_comm]
    exact e _ _ _ hn.1 hn.2.1 hn.2.2
  · apply transfer
    filter_upwards [uniform S,h] with n e hn
    exact e _ _ _ hn.1 hn.2.1 hn.2.2

open scoped Topology
theorem missing_two :
    Tendsto (fun n => circular (mixed ∅ {2} ∅ ∅ n)) atTop (𝓝 (Real.log 2 / 2)) := by
  let S : Finset ℕ := ∅
  have hz : Tendsto (raw S) atTop (𝓝 0) := by
    obtain ⟨_,hg⟩ := transfer_gap _ _ (gap_bound S blockBase (primeCenter S) block_valid)
    have ha : Tendsto (primeAverage S blockBase (primeCenter S)) atTop (𝓝 0) := by
      apply mean_zero _ _ (square_converges S)
      filter_upwards [block_valid] with n hn
      exact ⟨Nat.sqrt_pos.mpr hn.1, (Nat.sqrt_le' _).trans hn.2.1⟩
    have hu : Tendsto (centered (observed S blockBase) (primeCenter S)) atTop (𝓝 0) := by
      simpa using hg.add ha
    exact (raw_rate _ _ hu).1
  have b : bias S {2} ∅ ∅ = Real.log 2 / 2 := by
    simp [bias,mass,primeMass,S,ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
  have e : Tendsto (fun n => raw S n - (mixed S {2} ∅ ∅ n + Real.log 2 / 2)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ)) : Tendsto (fun n : ℕ => 360000/(n:ℝ)) atTop (𝓝 0))
    filter_upwards [uniform S,eventually_ge_atTop 4] with n h hn
    rw [Real.norm_eq_abs,← b]
    apply h <;> simp [ok]
    omega
  have t : Tendsto (fun n => mixed S {2} ∅ ∅ n) atTop (𝓝 (-(Real.log 2 / 2))) := by
    simpa using (hz.sub e).sub_const (Real.log 2 / 2)
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have l : |-(Real.log 2 / 2)| = Real.log 2 / 2 := by rw [abs_neg,abs_of_pos (by positivity)]
  have q : |-(Real.log 2 / 2)| < 128 := by
    rw [l]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have u := t.abs
  rw [l] at u
  apply u.congr'
  filter_upwards [t.abs.eventually (gt_mem_nhds q)] with n hn
  exact (circular_small _ hn.le).symm

#print axioms missing_two
#print axioms corrected
end
end NativeHopfIndependent
