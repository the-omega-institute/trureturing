import NativeHopfAdaptiveRH
namespace NativeHopfPairedRH
open NativeWords NativeHopfRectangleRH NativeHopfReadout Filter Finset
noncomputable section

theorem peel (S : Finset ℕ) (n a b : ℕ) :
    obs S n (a+1) b - obs S (2*n) a b = obs S n 1 b := by
  unfold obs rect
  rw [sum_range_succ']
  have h (i j : ℕ) : 2^(i+1+j)*n = 2^(i+j)*(2*n) := by
    rw [show i+1+j = i+j+1 by omega,pow_succ,mul_assoc]
  simp only [h,add_sub_cancel_left,sum_range_one]

theorem difference (S : Finset ℕ) (a b : ℕ → ℕ) (hb : ∀ᶠ n in atTop, 0 < b n) :
    RiemannHypothesis ↔ controlled (fun n =>
      obs S n (a n+1) (b n) - obs S (2*n) (a n) (b n)) := by
  simp only [peel]
  exact NativeHopfAdaptiveRH.schedule S 1 (by decide) b hb

theorem paired (S : Finset ℕ) (a b : ℕ → ℕ) (hb : ∀ᶠ n in atTop, 0 < b n) :
    RiemannHypothesis ↔ controlled (fun n =>
      max |obs S n (a n+1) (b n)| |obs S (2*n) (a n) (b n)|) := by
  constructor
  · intro rh
    obtain ⟨C,hC,h⟩ := uniform S rh
    refine ⟨C,hC,?_⟩
    filter_upwards [h,twice_top.eventually h,rate_contract] with n hn ht hc
    rw [abs_of_nonneg (le_max_of_le_left (abs_nonneg _))]
    refine max_le (hn _ _) ((ht _ _).trans ?_)
    apply mul_le_mul_of_nonneg_left _ hC
    have h0 : 0 ≤ windowRate n := by unfold windowRate; positivity
    linarith
  · rintro ⟨C,hC,h⟩
    apply (difference S a b hb).mpr
    refine ⟨2*C,by positivity,?_⟩
    filter_upwards [h] with n hn
    have p := (le_abs_self _).trans hn
    obtain ⟨u,v⟩ := max_le_iff.mp p
    apply (abs_sub _ _).trans
    linarith

#print axioms peel
#print axioms difference
#print axioms paired
end
end NativeHopfPairedRH
