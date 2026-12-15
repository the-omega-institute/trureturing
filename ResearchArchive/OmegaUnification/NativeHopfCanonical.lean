import NativePrimeLimit
import NativeHopfUnique
namespace NativeHopfCanonical
open NativeWords NativeHopfNormal NativeHopfUnique Filter
open scoped Topology
noncomputable section
def remainder (S : Finset ℕ) := centered (observed S blockBase) (primeCenter S)
def signedArc (S : Finset ℕ) (n : ℕ) :=
  reduceArc (threeScale (observed S blockBase) n)

theorem limit (S : Finset ℕ) : Tendsto (remainder S) atTop (𝓝 0) := by
  obtain ⟨_,hg⟩ := transfer_gap _ _ (gap_bound S blockBase (primeCenter S) block_valid)
  have ha : Tendsto (primeAverage S blockBase (primeCenter S)) atTop (𝓝 0) := by
    apply mean_zero _ _ (square_converges S)
    filter_upwards [block_valid] with n hn
    exact ⟨Nat.sqrt_pos.mpr hn.1, (Nat.sqrt_le' _).trans hn.2.1⟩
  simpa [remainder] using hg.add ha

theorem compatible (S : Finset ℕ) : fits (observed S blockBase) (remainder S) := by
  filter_upwards [cancel_trend (observed S blockBase) (primeCenter S)] with n hn
  refine ⟨0,?_⟩
  unfold remainder
  unfold threeScale at hn ⊢
  push_cast
  linarith

theorem speed (S : Finset ℕ) : controlled (remainder S) ↔ RiemannHypothesis := by
  have h := modular_rate (observed S blockBase) (primeCenter S) (fun _ => 0) (limit S)
  exact h.symm.trans (readout_iff_rh S _)

theorem reconstruct (S : Finset ℕ) (rh : RiemannHypothesis) :
    tail (tail (signedArc S)) =ᶠ[atTop] remainder S := by
  have ha : controlled (signedArc S) := by
    have h := (readout_iff_rh S (fun _ => 0)).mpr rh
    simpa [controlled,signedArc,nearest] using h
  obtain ⟨hb,b⟩ := invert _ ha
  obtain ⟨hc,c⟩ := invert _ hb
  apply NativeHopfUnique.unique _ _ _ (vanishes _ hc) (limit S) _ (compatible S)
  filter_upwards [b,c,twice_top.eventually c] with n hn h1 h2
  refine ⟨branch (threeScale (observed S blockBase) n),?_⟩
  have e : delta2 (delta2 (tail (tail (signedArc S)))) n = signedArc S n := by
    rw [delta2,h1,h2]
    exact hn
  unfold delta2 at e
  rw [show 2*(2*n) = 4*n by omega] at e
  conv_rhs at e => unfold signedArc reduceArc threeScale
  unfold threeScale
  linarith

def dyadicSum (f : ℕ → ℝ) (n J : ℕ) := ∑ j ∈ Finset.range J, f (2^j*n)

theorem ordered (f : ℕ → ℝ) (hf : Tendsto f atTop (𝓝 0)) (n : ℕ) (hn : 0 < n) :
    Tendsto (dyadicSum (delta2 f) n) atTop (𝓝 (f n)) := by
  have ht : Tendsto (fun j : ℕ => 2^j*n) atTop atTop := by
    apply tendsto_atTop_mono (fun j => Nat.le_mul_of_pos_right (2^j) hn)
    exact tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2)
  have e (J : ℕ) : dyadicSum (delta2 f) n J = f n - f (2^J*n) := by
    induction J with
    | zero => simp [dyadicSum]
    | succ J ih =>
      unfold dyadicSum at *
      rw [Finset.sum_range_succ,ih,delta2,pow_succ',mul_assoc]
      ring
  simp only [funext e]
  simpa [Function.comp_def] using (hf.comp ht).const_sub (f n)

theorem ordered_reconstruction (S : Finset ℕ) :
    ∀ᶠ n in atTop, Tendsto (dyadicSum (signedArc S) n) atTop (𝓝 (delta2 (remainder S) n)) ∧
      Tendsto (dyadicSum (delta2 (remainder S)) n) atTop (𝓝 (remainder S n)) := by
  have hd := delta_zero _ (limit S)
  have ht := delta_zero _ hd
  have e : signedArc S =ᶠ[atTop] delta2 (delta2 (remainder S)) := by
    filter_upwards [cancel_trend (observed S blockBase) (primeCenter S),
      ht.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < 128 by norm_num))] with n a b
    have u : threeScale (observed S blockBase) n = delta2 (delta2 (remainder S)) n := by
      rw [a]
      unfold threeScale delta2 remainder
      rw [show 2*(2*n) = 4*n by omega]
      ring
    let x := delta2 (delta2 (remainder S)) n
    have hx : |x| < 128 := b
    have h0 : branch x = 0 := by
      unfold branch
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith [abs_lt.mp hx]
    rw [signedArc,u,reduceArc,h0]
    simp
  obtain ⟨N,hN⟩ := eventually_atTop.1 e
  filter_upwards [eventually_ge_atTop (N+1)] with n hn
  refine ⟨(ordered _ hd n (by omega)).congr' ?_,ordered _ (limit S) n (by omega)⟩
  refine Eventually.of_forall fun J => Finset.sum_congr rfl fun j _ => ?_
  exact (hN _ (le_trans (by omega : N ≤ n) (Nat.le_mul_of_pos_left _ (by positivity)))).symm

#print axioms ordered_reconstruction
#print axioms compatible
#print axioms speed
#print axioms reconstruct
end
end NativeHopfCanonical
