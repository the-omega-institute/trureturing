import NativeHopfFixedRH
namespace NativeHopfAdaptiveRH
open NativeWords NativeHopfCanonical NativeHopfRectangleRH NativeHopfFixedRH Filter
open scoped Topology
noncomputable section

theorem adaptive (f : ℕ → ℝ) (hf : Tendsto f atTop (𝓝 0))
    (hd : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∃ a : ℕ, 0 < a ∧
      |stride a f n| ≤ C*windowRate n) : controlled f := by
  obtain ⟨C,hC,h⟩ := hd
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.and rate_contract)
  have step (a : ℕ) (ha : 0 < a) (n : ℕ) (hn : N ≤ n) :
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
  refine ⟨4*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with n hn hp
  have reach (j : ℕ) : ∃ m ≥ n+j, |f n-f m| + 4*C*windowRate m ≤ 4*C*windowRate n := by
    induction j with
    | zero => exact ⟨n,le_rfl,by simp⟩
    | succ j ih =>
      obtain ⟨m,hm,hu⟩ := ih
      have hmn : N ≤ m := by omega
      obtain ⟨a,ha,t⟩ := (hN m hmn).1
      have hgt : m < 2^a*m := by
        simpa using Nat.mul_lt_mul_of_pos_right
          (one_lt_pow₀ (by decide : (1:ℕ)<2) ha.ne') (show 0 < m by omega)
      refine ⟨2^a*m,by omega,?_⟩
      unfold stride at t
      linarith [abs_sub_le (f n) (f m) (f (2^a*m)),
        mul_le_mul_of_nonneg_left (step a ha m hmn) hC]
  choose m hm hu using reach
  have ht : Tendsto m atTop atTop :=
    tendsto_atTop_mono (fun j => (Nat.le_add_left j n).trans (hm j)) tendsto_id
  have t := ((hf.comp ht).const_sub (f n)).abs
  rw [sub_zero] at t
  apply le_of_tendsto t
  refine Eventually.of_forall fun j => ?_
  exact (le_add_of_nonneg_right (show 0 ≤ 4*C*windowRate (m j) by
    unfold windowRate; positivity)).trans (hu j)

theorem criterion (S : Finset ℕ) (a : ℕ) (ha : 0 < a) :
    RiemannHypothesis ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∃ b : ℕ, 0 < b ∧
      |obs S n a b| ≤ C*windowRate n := by
  constructor
  · intro rh
    obtain ⟨C,hC,h⟩ := uniform S rh
    exact ⟨C,hC,h.mono fun _ hn => ⟨1,by decide,hn a 1⟩⟩
  · rintro ⟨C,hC,h⟩
    have ht : Tendsto (fun n : ℕ => 2^a*n) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n (by positivity)) tendsto_id
    have hu : Tendsto (stride a (remainder S)) atTop (𝓝 0) := by
      unfold stride
      simpa [Function.comp_def] using (limit S).sub ((limit S).comp ht)
    apply (speed S).mp
    apply invert_stride a ha _ (limit S)
    apply adaptive _ hu
    refine ⟨C,hC,?_⟩
    filter_upwards [h,boundary S] with n hn eqn
    obtain ⟨b,hb,v⟩ := hn
    refine ⟨b,hb,?_⟩
    rw [eqn,orbit,orbit,orbit,pow_add,mul_assoc] at v
    unfold stride
    rw [sub_sub_eq_add_sub]
    convert v using 2
    ring

theorem schedule (S : Finset ℕ) (a : ℕ) (ha : 0 < a)
    (b : ℕ → ℕ) (hb : ∀ᶠ n in atTop, 0 < b n) :
    RiemannHypothesis ↔ controlled (fun n => obs S n a (b n)) := by
  constructor
  · intro rh
    obtain ⟨C,hC,h⟩ := uniform S rh
    exact ⟨C,hC,h.mono fun n hn => hn a (b n)⟩
  · rintro ⟨C,hC,h⟩
    apply (criterion S a ha).mpr
    refine ⟨C,hC,?_⟩
    filter_upwards [h,hb] with n hn hp
    exact ⟨b n,hp,hn⟩

#print axioms schedule
#print axioms criterion
#print axioms adaptive
end
end NativeHopfAdaptiveRH
