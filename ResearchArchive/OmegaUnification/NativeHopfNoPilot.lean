import NativeHopfBinary
import NativeHopfOnePilot

namespace NativeHopfNoPilot
open NativeWords NativeHopfCanonical NativeHopfOriented NativeHopfRectangleRH
open NativeHopfChord NativeHopfBinary Real Filter Quaternion
open scoped Topology
noncomputable section

def nearest (u : Quaternion ℝ) : ℝ :=
  ⨅ h : Fin 64, √(normSq (u-output h 0))

theorem sep (S : Finset ℕ) :
    ∀ᶠ n in atTop, ∀ g h : Fin 64, ∀ a b : ℕ,
      output g 0 ≠ output h 0 →
      4*(π/128*|obs S n a b|)^2 < normSq (output g 0-output h 0) := by
  apply eventually_all.mpr
  intro g
  apply eventually_all.mpr
  intro h
  by_cases eq : output g 0 = output h 0
  · exact Eventually.of_forall fun _ _ _ ne => (ne eq).elim
  have pos : 0 < normSq (output g 0-output h 0) := by
    exact lt_of_le_of_ne normSq_nonneg (normSq_ne_zero.mpr (sub_ne_zero.mpr eq)).symm
  have ct : ContinuousAt (fun x : ℝ => 4*(π/128*(4*x))^2) 0 := by fun_prop
  have small := ct.eventually (gt_mem_nhds (show 4*(π/128*(4*(0:ℝ)))^2 <
    normSq (output g 0-output h 0) by simpa using pos))
  obtain ⟨δ,hδ,e⟩ := Metric.eventually_nhds_iff.mp small
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((limit S).abs.eventually
    (gt_mem_nhds (show |(0:ℝ)| < δ/2 by simpa using half_pos hδ)))
  filter_upwards [eventually_ge_atTop N,boundary S] with n hn t
  intro a b _
  have u (i : ℕ) : |orbit S n i| < δ/2 :=
    hN _ (hn.trans (Nat.le_mul_of_pos_left _ (by positivity)))
  have v : |remainder S n| < δ/2 := hN n hn
  have r : |obs S n a b| < 2*δ := by
    rw [t,abs_lt]
    constructor <;> linarith [abs_lt.mp v,abs_lt.mp (u a),abs_lt.mp (u b),abs_lt.mp (u (a+b))]
  have q := e (y := |obs S n a b|/4) (by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
    linarith)
  simpa only [mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)] using q

theorem exactChord (S : Finset ℕ) :
    ∀ᶠ n in atTop, ∀ (g : Fin 64) (a b : ℕ) (k : ℤ),
      nearest (output g (obs S n a b + 256*k)) = chord g (obs S n a b + 256*k) 0 := by
  filter_upwards [sep S,NativeHopfOnePilot.uniform_small S] with n hs ht
  intro g a b k
  let x := obs S n a b
  let u := output g (x+256*k)
  have bound := (comparison g (x+256*k) 0).2
  rw [sub_zero,circular_shift,circular_small x (by unfold x; linarith [ht a b])] at bound
  apply le_antisymm
  · exact ciInf_le (Set.finite_range _).bddBelow g
  apply le_ciInf
  intro h
  by_cases e : output g 0 = output h 0
  · rw [← e]; exact le_rfl
  change √(normSq (u-output g 0)) ≤ √(normSq (u-output h 0))
  apply Real.sqrt_le_sqrt
  by_contra! lt
  have w : normSq (u-output g 0) ≤ (π/128*|x|)^2 := by
    exact (Real.sqrt_le_iff.mp bound).2
  have p : normSq (u-output g 0) + normSq (u-output h 0) =
      (normSq (output g 0-output h 0) + normSq ((u-output g 0)+(u-output h 0)))/2 := by
    simp [normSq_def']
    ring
  have d := hs g h a b e
  unfold x at w
  linarith [show 0 ≤ normSq ((u-output g 0)+(u-output h 0)) from normSq_nonneg]

theorem estimate (S : Finset ℕ) :
    ∀ᶠ n in atTop, ∀ (g : Fin 64) (a b : ℕ) (k : ℤ),
      let x := obs S n a b
      let d := nearest (output g (x+256*k))
      |x|/64 ≤ d ∧ d ≤ π/128*|x| := by
  filter_upwards [exactChord S,NativeHopfOnePilot.uniform_small S] with n he ht
  intro g a b k
  dsimp only
  rw [he]
  have t := comparison g (obs S n a b+256*k) 0
  rw [sub_zero,circular_shift,circular_small _ (by linarith [ht a b])] at t
  exact t

theorem criterion (S : Finset ℕ) (g : ℕ → Fin 64) (k : ℕ → ℤ) :
    RiemannHypothesis ↔ controlled (fun n =>
      nearest (output (g n) (obs S n (pick n) (pick n) + 256*k n))) := by
  rw [NativeHopfBinary.criterion S]
  constructor
  · rintro ⟨C,hC,h⟩
    refine ⟨π/128*C,by positivity,?_⟩
    filter_upwards [h,estimate S] with n hn he
    obtain ⟨l,u⟩ := he (g n) (pick n) (pick n) (k n)
    have p := (show 0 ≤ |obs S n (pick n) (pick n)|/64 by positivity).trans l
    rw [abs_of_nonneg p,mul_assoc]
    exact u.trans (mul_le_mul_of_nonneg_left hn (by positivity))
  · rintro ⟨C,hC,h⟩
    refine ⟨64*C,by positivity,?_⟩
    filter_upwards [h,estimate S] with n hn he
    have t := (he (g n) (pick n) (pick n) (k n)).1
    have b := t.trans ((le_abs_self _).trans hn)
    linarith only [b]

#print axioms criterion
#print axioms estimate
#print axioms exactChord
#print axioms sep
end
end NativeHopfNoPilot
