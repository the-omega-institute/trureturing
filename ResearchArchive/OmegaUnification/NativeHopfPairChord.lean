import NativeHopfPairedRH
import NativeHopfChord
namespace NativeHopfPairChord
open NativeWords NativeHopfCanonical NativeHopfRectangleRH NativeHopfPairedRH
open NativeHopfChord Filter Real
open scoped Topology
noncomputable section

theorem small (S : Finset ℕ) :
    ∀ᶠ n in atTop, ∀ a b, |obs S n (a+1) b - obs S (2*n) a b| ≤ 128 := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((limit S).abs.eventually
    (gt_mem_nhds (show |(0:ℝ)| < 32 by norm_num)))
  filter_upwards [eventually_ge_atTop N,boundary S] with n hn h
  have u (i : ℕ) : |orbit S n i| < 32 :=
    hN _ (hn.trans (Nat.le_mul_of_pos_left _ (by positivity)))
  intro a b
  rw [peel,h,abs_le]
  have v : |remainder S n| < 32 := hN n hn
  constructor <;> linarith [abs_lt.mp v,abs_lt.mp (u 1),abs_lt.mp (u b),abs_lt.mp (u (1+b))]

theorem criterion (S : Finset ℕ) (a b : ℕ → ℕ) (hb : ∀ᶠ n in atTop, 0 < b n)
    (g : ℕ → Fin 64) :
    RiemannHypothesis ↔ controlled (fun n =>
      chord (g n) (obs S n (a n+1) (b n)) (obs S (2*n) (a n) (b n))) := by
  rw [difference S a b hb]
  have h (n : ℕ) := comparison (g n) (obs S n (a n+1) (b n)) (obs S (2*n) (a n) (b n))
  constructor
  · rintro ⟨C,hC,hc⟩
    refine ⟨π/128*C,by positivity,?_⟩
    filter_upwards [hc,small S] with n hn hs
    have t := (h n).2
    rw [circular_small _ (hs _ _)] at t
    rw [abs_of_nonneg (show 0 ≤ chord _ _ _ from Real.sqrt_nonneg _),mul_assoc]
    exact t.trans (mul_le_mul_of_nonneg_left hn (by positivity))
  · rintro ⟨C,hC,hc⟩
    refine ⟨64*C,by positivity,?_⟩
    filter_upwards [hc,small S] with n hn hs
    have t := (h n).1
    rw [circular_small _ (hs _ _)] at t
    linarith [t.trans ((le_abs_self _).trans hn)]

#print axioms small
#print axioms criterion
end
end NativeHopfPairChord
