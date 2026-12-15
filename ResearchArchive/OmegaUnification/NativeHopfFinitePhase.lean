import NativeHopfLogPhase
namespace NativeHopfFinitePhase
open NativeWords NativeHopfQuadrature NativeHopfRelative NativeHopfCanonical
open NativeHopfNormal NativeHopfOrientedRelative NativeHopfLogPhase NativeHopfUnique
open Real Quaternion Filter
open scoped Topology
local notation "Q" => Quaternion ℝ
noncomputable section

def decode : ℕ → (ℕ → ℝ × ℝ) → ℕ → ℝ
  | 0, y => fun n => 128*arcsin (y n).2/π
  | d+1, y => tail (decode d (turn y))

def phase (d : ℕ) (b : ℕ → ℝ) :=
  ∀ᶠ n in atTop, ∃ k : ℤ, (delta2^[d]) b n = 256*k

def view (f b : ℕ → ℝ) (g : ℕ → Fin 64) (p : ℕ → Q) (n : ℕ) :=
  sample (g n) (p n) (f n+b n)

theorem step (f b : ℕ → ℝ) (g : ℕ → Fin 64) (p : ℕ → Q) (hp : ∀ n, normSq (p n) = 1) :
    turn (view f b g p) = view (delta2 f) (delta2 b) g p := by
  funext n
  unfold turn view
  simp only [coordinates _ _ (hp _),← cos_sub,← sin_sub,delta2]
  congr 2 <;> ring

theorem restore (d : ℕ) (f b : ℕ → ℝ) (hf : controlled f) (hb : phase d b)
    (g : ℕ → Fin 64) (p : ℕ → Q) (hp : ∀ n, normSq (p n) = 1) :
    decode d (view f b g p) =ᶠ[atTop] f := by
  induction d generalizing f b with
  | zero =>
    unfold phase at hb
    filter_upwards [hb,(vanishes f hf).abs.eventually
      (gt_mem_nhds (show |(0:ℝ)| < 64 by norm_num))] with n h t
    obtain ⟨k,hk⟩ := h
    change b n = 256*k at hk
    have l := mul_lt_mul_of_pos_left (abs_lt.mp t).1 pi_pos
    have u := mul_lt_mul_of_pos_left (abs_lt.mp t).2 pi_pos
    simp only [decode,view,hk,coordinates _ _ (hp n)]
    rw [show π*(f n+256*k)/128 = π*f n/128 + k*(2*π) by ring,
      sin_add_int_mul_two_pi,arcsin_sin (by linarith) (by linarith)]
    field_simp
  | succ d ih =>
    rw [decode,step _ _ _ _ hp]
    apply integrate _ _ hf
    apply ih _ _ (forward _ hf)
    simpa only [phase,Function.iterate_succ_apply] using hb

theorem primeFinite (S : Finset ℕ) (d : ℕ) (b : ℕ → ℝ) (hb : phase d b)
    (g : ℕ → Fin 64) (p : ℕ → Q) (hp : ∀ n, normSq (p n) = 1) (rh : RiemannHypothesis) :
    let y := view (threeScale (observed S blockBase)) b g p
    tail (tail (decode d y)) =ᶠ[atTop] remainder S := by
  have hr := (speed S).mpr rh
  have hc := (raw_rate (observed S blockBase) (primeCenter S) (limit S)).2
  apply integrate _ _ hr
  apply integrate _ _ (forward _ hr)
  apply (restore d _ b (hc.mpr hr) hb g p hp).trans
  filter_upwards [cancel_trend (observed S blockBase) (primeCenter S)] with n hn
  rw [hn]
  unfold threeScale delta2 remainder
  rw [show 2*(2*n) = 4*n by omega]
  ring

#print axioms restore
#print axioms primeFinite
end
end NativeHopfFinitePhase
