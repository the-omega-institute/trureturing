import NativeHopfCyclePrime
import NativeHopfCanonical
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
namespace NativeHopfBias
open NativeWords NativeHopfCyclePrime NativeHopfRaw NativeHopfNormal NativeHopfCanonical
open Quaternion Real Filter
open scoped Topology
local notation "Q" => Quaternion ℝ
noncomputable section

def decode (e : ℝ) := 128 * arcsin (e/4-1) / π

theorem bias (g : Fin 64) (p : Q) (hp : normSq p = 1) (x : ℝ) :
    energy3 g p (x+64) / 4 - 1 = sin (π*x/128) := by
  rw [invariant _ _ hp]
  have e := cos_two_mul' (π*(x+64)/256)
  rw [show 2*(π*(x+64)/256) = π*x/128 + π/2 by ring,
    cos_add,cos_pi_div_two,sin_pi_div_two] at e
  linarith [sin_sq_add_cos_sq (π*(x+64)/256)]

theorem signed (g : Fin 64) (p : Q) (hp : normSq p = 1) (x : ℝ) (k : ℤ)
    (hx : |x| ≤ 64) : decode (energy3 g p (x+256*k+64)) = x := by
  have a := mul_le_mul_of_nonneg_left (abs_le.mp hx).1 pi_pos.le
  have b := mul_le_mul_of_nonneg_left (abs_le.mp hx).2 pi_pos.le
  rw [decode,bias _ _ hp,show π*(x+256*k)/128 = π*x/128 + k*(2*π) by ring,
    sin_add_int_mul_two_pi,arcsin_sin (by linarith) (by linarith)]
  field_simp

def readArc (S : Finset ℕ) (k : ℕ → ℤ) (g : ℕ → Fin 64) (p : ℕ → Q) (n : ℕ) :=
  decode (energy3 (g n) (p n) (signal S k n + 64))

theorem eventual (S : Finset ℕ) (k : ℕ → ℤ) (g : ℕ → Fin 64) (p : ℕ → Q)
    (hp : ∀ n, normSq (p n) = 1) :
    readArc S k g p =ᶠ[atTop] signedArc S := by
  have ht := (raw_rate (observed S blockBase) (primeCenter S) (limit S)).1
  filter_upwards [ht.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < 64 by norm_num))] with n hn
  have h0 : branch (threeScale (observed S blockBase) n) = 0 := by
    rw [branch,Int.floor_eq_iff]
    push_cast
    constructor <;> linarith [abs_lt.mp hn]
  have e : signal S k n = threeScale (observed S blockBase) n +
      256*((k n-2*k (2*n)+k (4*n):ℤ):ℝ) := by
    unfold signal threeScale
    push_cast
    ring
  rw [readArc,e,signed _ _ (hp n) _ _ hn.le,signedArc,reduceArc,h0]
  simp

theorem prime (S : Finset ℕ) (k : ℕ → ℤ) (g : ℕ → Fin 64) (p : ℕ → Q)
    (hp : ∀ n, normSq (p n) = 1) (rh : RiemannHypothesis) :
    tail (tail (readArc S k g p)) =ᶠ[atTop] remainder S := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (eventual S k g p hp)
  filter_upwards [eventually_ge_atTop N,reconstruct S rh] with n hn h
  apply Eq.trans _ h
  unfold tail
  apply tsum_congr
  intro i
  apply tsum_congr
  intro j
  exact hN _ ((hn.trans (Nat.le_mul_of_pos_left _ (by positivity : 0 < (2:ℕ)^i))).trans
    (Nat.le_mul_of_pos_left _ (by positivity)))

#print axioms prime
#print axioms signed
end
end NativeHopfBias
