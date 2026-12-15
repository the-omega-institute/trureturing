import NativeHopfRectangleRH
namespace NativeHopfFixedRH
open NativeWords NativeHopfCanonical NativeHopfRectangleRH Filter
open scoped Topology
noncomputable section

def stride (a : ℕ) (f : ℕ → ℝ) (n : ℕ) := f n - f (2^a*n)

theorem invert_stride (a : ℕ) (ha : 0 < a) (f : ℕ → ℝ)
    (hf : Tendsto f atTop (𝓝 0)) (hd : controlled (stride a f)) : controlled f := by
  obtain ⟨C,hC,h⟩ := hd
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.and rate_contract)
  have step (n : ℕ) (hn : N ≤ n) :
      4*windowRate (2^a*n) ≤ 3*windowRate n := by
    have weak (j : ℕ) : windowRate (2^j*n) ≤ windowRate n := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ',mul_assoc]
        have t := (hN _ (hn.trans (Nat.le_mul_of_pos_left n (by positivity : 0 < (2:ℕ)^j)))).2
        have hn0 : 0 ≤ windowRate n := by unfold windowRate; positivity
        linarith
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    rw [pow_succ',mul_assoc]
    exact (hN _ (hn.trans (Nat.le_mul_of_pos_left _ (by positivity)))).2.trans
      (mul_le_mul_of_nonneg_left (weak j) (by norm_num))
  have bound (j n : ℕ) (hn : N ≤ n) :
      |f n - f ((2^a)^j*n)| ≤ 4*C*windowRate n := by
    induction j generalizing n with
    | zero =>
      simp only [pow_zero,one_mul,sub_self,abs_zero]
      unfold windowRate
      positivity
    | succ j ih =>
      rw [pow_succ,mul_assoc]
      apply (abs_sub_le _ (f (2^a*n)) _).trans
      have u := (hN n hn).1
      unfold stride at u
      have v := ih (2^a*n) (hn.trans (Nat.le_mul_of_pos_left _ (by positivity)))
      linarith [mul_le_mul_of_nonneg_left (step n hn) hC]
  refine ⟨4*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with n hn hp
  have ht : Tendsto (fun j : ℕ => (2^a)^j*n) atTop atTop := by
    apply tendsto_atTop_mono (fun j => Nat.le_mul_of_pos_right ((2^a)^j) hp)
    exact tendsto_pow_atTop_atTop_of_one_lt (one_lt_pow₀ (by decide : (1:ℕ)<2) ha.ne')
  have t := ((hf.comp ht).const_sub (f n)).abs
  rw [sub_zero] at t
  exact le_of_tendsto t (Eventually.of_forall fun j => bound j n hn)

theorem fixed (S : Finset ℕ) (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    RiemannHypothesis ↔ controlled (fun n => obs S n a b) := by
  constructor
  · intro rh
    obtain ⟨C,hC,h⟩ := uniform S rh
    exact ⟨C,hC,h.mono fun _ hn => hn a b⟩
  · rintro ⟨C,hC,h⟩
    have ht : Tendsto (fun n : ℕ => 2^a*n) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n (by positivity)) tendsto_id
    have hu : Tendsto (stride a (remainder S)) atTop (𝓝 0) := by
      unfold stride
      simpa [Function.comp_def] using (limit S).sub ((limit S).comp ht)
    apply (speed S).mp
    apply invert_stride a ha _ (limit S)
    apply invert_stride b hb _ hu
    refine ⟨C,hC,?_⟩
    filter_upwards [h,boundary S] with n hn eqn
    rw [eqn,orbit,orbit,orbit,pow_add,mul_assoc] at hn
    unfold stride
    rwa [show remainder S n - remainder S (2^a*n) - (remainder S (2^b*n) -
        remainder S (2^a*(2^b*n))) = remainder S n - remainder S (2^a*n) -
        remainder S (2^b*n) + remainder S (2^a*(2^b*n)) by ring]

theorem optimal (S : Finset ℕ) (N : ℕ) (w : ℕ → ℝ) (hn : 0 < N) (hw : w 0 = 1)
    (hr : NativeHopfMinimax.respects N w)
    (hg : ∀ e : ℕ → ℝ, (∀ j, |e j| ≤ 1) →
      |NativeHopfMinimax.readout N w (NativeHopfMinimax.diff e)| ≤ 4) :
    RiemannHypothesis ↔ controlled (fun n =>
      NativeHopfMinimax.readout N w (fun j => signedArc S (2^j*n))) := by
  obtain ⟨a,b,ha,hb,_,eq⟩ := (NativeHopfReadout.all_inputs N w hn hw hr).mp hg
  simp only [eq]
  exact fixed S a b ha hb

#print axioms optimal
#print axioms fixed
#print axioms invert_stride
end
end NativeHopfFixedRH
