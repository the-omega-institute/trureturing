import NativeHopfRaw

namespace NativeHopfStream
open NativeWords NativeHopfRaw NativeHopfHex NativeHopfStability NativeHopfRigidity
open Finset Quaternion Filter Real
local notation "Q" => Quaternion ℝ
noncomputable section

def scan (f : ℕ → Q) : ℕ → Q
  | 0 => 1
  | n+1 => scan f n * f n

theorem accumulate (f : ℕ → Q) (a : ℕ → ℝ) (h : ∀ i, f i = rot (a i)) (n : ℕ) :
    scan f n = rot (∑ i ∈ range n, a i) := by
  induction n with
  | zero => ext <;> simp [scan,rot]
  | succ n ih => rw [scan,ih,h,sum_range_succ,compose_raw]

def word (S : Finset ℕ) (h m : ℕ) :=
  scan (fun i => rot (128*bitSign (drive (primeInput S) (bitState (primeInput S)) (i+1))/(h:ℝ)^2)) m

def packet (S : Finset ℕ) (n h : ℕ) :=
  scan (fun i => scan (fun j => word S h (n+i-j)) h) h

theorem word_eq (S : Finset ℕ) (h m : ℕ) :
    word S h m = rot (primeReading S m / (h:ℝ)^2) := by
  unfold word primeReading
  rw [accumulate _ _ (fun i => rfl),← Finset.sum_div,← Finset.mul_sum]

theorem packet_eq (S : Finset ℕ) (n h : ℕ) :
    packet S n h = rot (symmetricMean (primeReading S) n h) := by
  unfold packet symmetricMean
  rw [Finset.sum_div]
  apply accumulate
  intro i
  rw [Finset.sum_div]
  exact accumulate _ _ (fun j => word_eq S h (n+i-j)) h

def localRot (S : Finset ℕ) (k : ℕ → ℤ) (n : ℕ) :=
  packet S n (Nat.sqrt (blockBase n)) * rot (256*(k n:ℝ))

def stream (S : Finset ℕ) (k : ℕ → ℤ) (n : ℕ) :=
  let u := localRot S k
  u n * star (u (2*n)) * star (u (2*n)) * u (4*n)

theorem star_rot (x : ℝ) : star (rot x) = rot (-x) := by
  ext <;> simp [rot, mul_neg, neg_div]

theorem stream_eq (S : Finset ℕ) (k : ℕ → ℤ) (n : ℕ) :
    stream S k n = rot (signal S k n) := by
  simp only [stream,localRot,packet_eq,← compose_raw,star_rot,signal,threeScale,observed]
  congr 1
  ring

def reading (S : Finset ℕ) (k : ℕ → ℤ) (n : ℕ) (g : Fin 64) :=
  √(loss (spin (g.val/8)*1*star (spin (g.val%8)))
    (spin (g.val/8)*stream S k n*star (spin (g.val%8))) axisI)

theorem invariant (S : Finset ℕ) (k : ℕ → ℤ) (n : ℕ) (g : Fin 64) :
    reading S k n g = 2*|sin (π*threeScale (observed S blockBase) n/256)| := by
  rw [reading,stream_eq]
  change √(second g (signal S k n)) = _
  rw [distance]
  let m := k n - 2*k (2*n) + k (4*n)
  have e : π*signal S k n/256 =
      π*threeScale (observed S blockBase) n/256 + (m:ℝ)*π := by
    unfold signal threeScale m
    push_cast
    ring
  rw [e,sin_add_int_mul_pi,abs_mul,abs_zpow,abs_neg,abs_one,one_zpow,one_mul]

theorem stream_iff_rh (S : Finset ℕ) (k : ℕ → ℤ) (g : ℕ → Fin 64) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      reading S k n (g n) ≤ C*windowRate n) ↔ RiemannHypothesis := by
  simp only [reading,stream_eq]
  exact raw_iff_rh S k g

#print axioms word_eq
#print axioms packet_eq
#print axioms stream_eq
#print axioms invariant
#print axioms stream_iff_rh
end
end NativeHopfStream
