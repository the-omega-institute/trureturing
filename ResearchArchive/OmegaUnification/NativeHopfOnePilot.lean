import NativeHopfPilots
namespace NativeHopfOnePilot
open NativeWords NativeHopfCanonical NativeHopfOriented NativeHopfPilots
open NativeHopfRectangleRH NativeHopfPairedRH Filter Real
open scoped Topology
noncomputable section

def recover (u q : Quaternion ℝ) := 128 * arcsin (sample u q) / π

theorem local_recovery (g : Fin 64) (x : ℝ) (k : ℤ) (hx : |x| ≤ 64) :
    recover (output g (x+256*k)) (output g 64) = x := by
  rw [recover,quarter,oriented,show π*(x+256*k)/128 = π*x/128 + k*(2*π) by ring,
    sin_add_int_mul_two_pi,← oriented g x]
  exact NativeHopfOriented.small g x hx

theorem uniform_small (S : Finset ℕ) :
    ∀ᶠ n in atTop, ∀ a b, |obs S n a b| ≤ 64 := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((limit S).abs.eventually
    (gt_mem_nhds (show |(0:ℝ)| < 16 by norm_num)))
  filter_upwards [eventually_ge_atTop N,boundary S] with n hn h
  have u (i : ℕ) : |orbit S n i| < 16 :=
    hN _ (hn.trans (Nat.le_mul_of_pos_left _ (by positivity)))
  intro a b
  rw [h,abs_le]
  have v : |remainder S n| < 16 := hN n hn
  constructor <;> linarith [abs_lt.mp v,abs_lt.mp (u a),abs_lt.mp (u b),abs_lt.mp (u (a+b))]

theorem criterion (S : Finset ℕ) (a b : ℕ → ℕ) (hb : ∀ᶠ n in atTop, 0 < b n)
    (g h : ℕ → Fin 64) (k l : ℕ → ℤ) :
    RiemannHypothesis ↔ controlled (fun n =>
      recover (output (g n) (obs S n (a n+1) (b n)+256*k n)) (output (g n) 64) -
      recover (output (h n) (obs S (2*n) (a n) (b n)+256*l n)) (output (h n) 64)) := by
  rw [difference S a b hb]
  constructor <;> rintro ⟨C,hC,hc⟩ <;> refine ⟨C,hC,?_⟩ <;>
    filter_upwards [hc,uniform_small S,twice_top.eventually (uniform_small S)] with n hn hs ht
  · rw [local_recovery _ _ _ (hs _ _),local_recovery _ _ _ (ht _ _)]
    exact hn
  · rw [local_recovery _ _ _ (hs _ _),local_recovery _ _ _ (ht _ _)] at hn
    exact hn

#print axioms local_recovery
#print axioms uniform_small
#print axioms criterion
end
end NativeHopfOnePilot
