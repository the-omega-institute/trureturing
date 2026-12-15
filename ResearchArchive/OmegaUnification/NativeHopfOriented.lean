import NativeHopfRaw
import NativeHopfCanonical
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

namespace NativeHopfOriented
open NativeWords NativeHopfHex NativeHopfFrame NativeHopfTime NativeHopfRigidity
open NativeHopfRaw NativeHopfCanonical NativeHopfNormal Quaternion Filter Real
open scoped Topology
local notation "Q" => Quaternion ℝ
noncomputable section

def output (g : Fin 64) (x : ℝ) :=
  H (spin (g.val/8)*rot x*star (spin (g.val%8))) axisI

def ref (g : Fin 64) := H (star (spin (g.val%8))) axisI

def area (g : Fin 64) (y : Q) :=
  let z := H (star (spin (g.val/8))) y
  (ref g).imJ*z.imK - (ref g).imK*z.imJ

theorem oriented (g : Fin 64) (x : ℝ) :
    area g (output g x) = sin (π*x/128) := by
  have hn : dot axisI axisI = 1 := by norm_num [axisI,dot]
  have hr : normSq (star (spin (g.val%8))) = 1 := by rw [normSq_star,unit]
  have hu : dot (ref g) (ref g) = 1 := direction hr rfl hn
  have hd : dot axisI (ref g) = 0 := by
    unfold ref
    rw [formula]
    simp [response,axisI]
  have hi : (ref g).imI = 0 := by simpa [dot,axisI] using hd
  have hs : (ref g).imJ^2 + (ref g).imK^2 = 1 := by
    unfold dot at hu
    rw [hi] at hu
    linarith
  unfold area output
  rw [recover (unit _)]
  change (ref g).imJ*(H (rot x) (ref g)).imK - (ref g).imK*(H (rot x) (ref g)).imJ = _
  rw [show π*x/128 = 2*(π*x/256) by ring,sin_two_mul]
  simp [H,rot]
  linear_combination 2*sin (π*x/256)*cos (π*x/256)*hs

def decode (g : Fin 64) (y : Q) := 128*arcsin (area g y)/π

theorem small (g : Fin 64) (x : ℝ) (hx : |x| ≤ 64) : decode g (output g x) = x := by
  have b := mul_le_mul_of_nonneg_left (abs_le.mp hx).1 pi_pos.le
  have c := mul_le_mul_of_nonneg_left (abs_le.mp hx).2 pi_pos.le
  rw [decode,oriented,arcsin_sin (by linarith) (by linarith)]
  field_simp

def readArc (S : Finset ℕ) (g : ℕ → Fin 64) (n : ℕ) :=
  decode (g n) (output (g n) (threeScale (observed S blockBase) n))

theorem eventual (S : Finset ℕ) (g : ℕ → Fin 64) :
    readArc S g =ᶠ[atTop] signedArc S := by
  have ht := (raw_rate (observed S blockBase) (primeCenter S) (limit S)).1
  filter_upwards [ht.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < 64 by norm_num))] with n hn
  have h0 : branch (threeScale (observed S blockBase) n) = 0 := by
    rw [branch,Int.floor_eq_iff]
    push_cast
    constructor <;> linarith [abs_lt.mp hn]
  rw [readArc,small _ _ hn.le,signedArc,reduceArc,h0]
  simp

theorem recover_prime (S : Finset ℕ) (g : ℕ → Fin 64) (rh : RiemannHypothesis) :
    tail (tail (readArc S g)) =ᶠ[atTop] remainder S := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (eventual S g)
  filter_upwards [eventually_ge_atTop N,reconstruct S rh] with n hn h
  apply Eq.trans _ h
  unfold tail
  apply tsum_congr
  intro i
  apply tsum_congr
  intro j
  exact hN _ ((hn.trans (Nat.le_mul_of_pos_left _ (by positivity : 0 < (2:ℕ)^i))).trans
    (Nat.le_mul_of_pos_left _ (by positivity)))

#print axioms eventual
#print axioms recover_prime
#print axioms oriented
#print axioms small
end
end NativeHopfOriented
