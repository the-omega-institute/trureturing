import NativeHopfUniversal
import NativeHopfCanonical
namespace NativeHopfRectangleRH
open NativeWords NativeHopfCanonical NativeHopfNormal NativeHopfReadout NativeHopfRectangle
open NativeHopfMinimax NativeHopfUniversal Filter Finset
open scoped Topology
noncomputable section

def obs (S : Finset ℕ) (n a b : ℕ) :=
  rect a b (fun j => signedArc S (2^j*n))

def orbit (S : Finset ℕ) (n j : ℕ) := remainder S (2^j*n)

theorem lift (S : Finset ℕ) :
    ∀ᶠ n in atTop, ∀ a b, obs S n a b = rect a b (NativeHopfMinimax.diff (orbit S n)) := by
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
  filter_upwards [eventually_ge_atTop N] with n hn
  intro a b
  unfold obs
  congr 1
  funext j
  rw [hN _ (hn.trans (Nat.le_mul_of_pos_left _ (by positivity)))]
  simp only [NativeHopfMinimax.diff,orbit,delta2,pow_succ',mul_assoc]

theorem boundary (S : Finset ℕ) :
    ∀ᶠ n in atTop, ∀ a b, obs S n a b = remainder S n - orbit S n a -
      orbit S n b + orbit S n (a+b) := by
  filter_upwards [lift S] with n h
  intro a b
  rw [h,rect,rectangle]
  simp [orbit]

theorem convergence (S : Finset ℕ) (a b : ℕ → ℕ) (ha : Tendsto a atTop atTop)
    (hb : Tendsto b atTop atTop) :
    ∀ᶠ n in atTop, Tendsto (fun j => obs S n (a j) (b j)) atTop (𝓝 (remainder S n)) := by
  filter_upwards [lift S,eventually_gt_atTop 0] with n h hn
  have ht : Tendsto (fun j : ℕ => 2^j*n) atTop atTop := by
    apply tendsto_atTop_mono (fun j => Nat.le_mul_of_pos_right (2^j) hn)
    exact tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2)
  have u := (universal a b).mpr ⟨ha,hb⟩ (orbit S n) ((limit S).comp ht)
  rw [show orbit S n 0 = remainder S n by simp [orbit]] at u
  exact u.congr' (Eventually.of_forall fun j => (h _ _).symm)

theorem uniform (S : Finset ℕ) (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ a b, |obs S n a b| ≤ C*windowRate n := by
  obtain ⟨C,hC,h⟩ := (speed S).mpr rh
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.and rate_contract)
  refine ⟨4*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop N,boundary S] with n hn eqn
  have large (j : ℕ) : N ≤ 2^j*n := hn.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have step (j : ℕ) : windowRate (2^j*n) ≤ windowRate n := by
    induction j with
    | zero => simp
    | succ j ih =>
      have t := (hN _ (large j)).2
      rw [pow_succ',mul_assoc]
      have h0 : 0 ≤ windowRate n := by unfold windowRate; positivity
      linarith
  have bd (j : ℕ) : |orbit S n j| ≤ C*windowRate n :=
    (hN _ (large j)).1.trans (mul_le_mul_of_nonneg_left (step j) hC)
  intro a b
  rw [eqn,abs_le]
  constructor <;> linarith [abs_le.mp (hN n hn).1,abs_le.mp (bd a),
    abs_le.mp (bd b),abs_le.mp (bd (a+b))]

theorem criterion (S : Finset ℕ) (a b : ℕ → ℕ) (ha : Tendsto a atTop atTop)
    (hb : Tendsto b atTop atTop) :
    RiemannHypothesis ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ᶠ j in atTop,
      |obs S n (a j) (b j)| ≤ C*windowRate n := by
  constructor
  · intro rh
    obtain ⟨C,hC,h⟩ := uniform S rh
    refine ⟨C,hC,?_⟩
    filter_upwards [h] with n hn
    exact Eventually.of_forall fun j => hn _ _
  · rintro ⟨C,hC,h⟩
    apply (speed S).mp
    refine ⟨C,hC,?_⟩
    filter_upwards [h,convergence S a b ha hb] with n hn ht
    exact le_of_tendsto ht.abs hn

#print axioms uniform
#print axioms criterion
#print axioms boundary
#print axioms convergence
end
end NativeHopfRectangleRH
