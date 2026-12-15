import NativeHopfTwoBit
namespace NativeHopfThreeBit
open NativeHopfOriented NativeHopfTwoBit Real Quaternion
noncomputable section

abbrev Label := Tag × Bool
def label (g : Fin 64) : Label := (tag g, NativeHopfBit.bit g)

def angle (s d : ℝ) :=
  if s = 0 then 0 else if 0 < s then arccos (d/(2*s)) else -arccos (d/(2*s))

theorem recover (a : ℝ) (lo : -π < a) (hi : a < π) :
    angle (sin a) (sin (2*a)) = a := by
  rcases lt_trichotomy a 0 with h|h|h
  · have p := sin_pos_of_pos_of_lt_pi (neg_pos.mpr h) (show -a < π by linarith)
    rw [Real.sin_neg] at p
    have n : sin a < 0 := by linarith
    rw [angle,ite_eq_right n.ne,ite_eq_right (not_lt.mpr n.le),sin_two_mul,
      mul_div_cancel_left₀ _ (mul_ne_zero (show (2:ℝ) ≠ 0 by norm_num) n.ne)]
    rw [← Real.cos_neg a,arccos_cos (by linarith) (by linarith),neg_neg]
  · simp [h,angle]
  · have p := sin_pos_of_pos_of_lt_pi h hi
    rw [angle,ite_eq_right p.ne',ite_eq_left p,sin_two_mul,
      mul_div_cancel_left₀ _ (mul_ne_zero (show (2:ℝ) ≠ 0 by norm_num) p.ne'),arccos_cos h.le hi.le]

def decode (l : Label) (q : Quaternion ℝ) :=
  128 * angle (project l.1 q) (NativeHopfBit.sign (l.2 = true)*NativeHopfBit.pair q) / π

theorem exactThree (g : Fin 64) (x : ℝ) (k : ℤ) (hx : |x| < 128) :
    decode (label g) (output g (x+256*k)) = x := by
  have e : ∀ y : ℝ, project (tag g) (output g y) = sin (π*y/128) :=
    Classical.choose_spec (projectable g)
  have u : NativeHopfBit.sign (NativeHopfBit.bit g = true) *
      NativeHopfBit.sign (NativeHopfBit.bit g = true) = 1 := by
    unfold NativeHopfBit.sign; split <;> norm_num
  have a := mul_lt_mul_of_pos_left (abs_lt.mp hx).1 pi_pos
  have b := mul_lt_mul_of_pos_left (abs_lt.mp hx).2 pi_pos
  simp only [decode,label,e,NativeHopfBit.law,← mul_assoc,u,one_mul]
  rw [show π*(x+256*k)/128 = π*x/128 + k*(2*π) by ring,
    show π*(x+256*k)/64 = 2*(π*x/128) + ((2*k:ℤ):ℝ)*(2*π) by push_cast; ring,
    sin_add_int_mul_two_pi,sin_add_int_mul_two_pi,recover _ (by linarith) (by linarith)]
  field_simp

theorem endpointBound {T : Type} (t : Fin 64 → T) (D : T → Quaternion ℝ → ℝ)
    (r : ℝ) (ok : ∀ (g : Fin 64) (x : ℝ) (k : ℤ), |x| ≤ r →
      D (t g) (output g (x+256*k)) = x) : r < 128 := by
  by_contra! h
  have a := ok 0 (-128) 1 (by simpa using h)
  have b := ok 0 128 0 (by simpa using h)
  norm_num at a b
  linarith

theorem threshold (r : ℝ) :
    (∃ (t : Fin 64 → Label) (D : Label → Quaternion ℝ → ℝ),
      ∀ (g : Fin 64) (x : ℝ) (k : ℤ), |x| ≤ r →
        D (t g) (output g (x+256*k)) = x) ↔ r < 128 := by
  constructor
  · rintro ⟨t,D,ok⟩
    exact endpointBound t D r ok
  · intro h
    exact ⟨label,decode,fun g x k hx => exactThree g x k (hx.trans_lt h)⟩

open NativeWords NativeHopfHex NativeHopfFrame NativeHopfTime NativeHopfRigidity
open NativeHopfRaw NativeHopfCanonical NativeHopfNormal Filter
open scoped Topology

def oneArc (S : Finset ℕ) (g : ℕ → Fin 64) (k : ℕ → ℤ) (n : ℕ) :=
  NativeHopfBit.read (NativeHopfBit.bit (g n))
    (output (g n) (threeScale (observed S blockBase) n + 256*k n))

theorem oneEventual (S : Finset ℕ) (g : ℕ → Fin 64) (k : ℕ → ℤ) :
    oneArc S g k =ᶠ[atTop] signedArc S := by
  have ht := (raw_rate (observed S blockBase) (primeCenter S) (limit S)).1
  filter_upwards [ht.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < 32 by norm_num))] with n hn
  have h0 : branch (threeScale (observed S blockBase) n) = 0 := by
    rw [branch,Int.floor_eq_iff]
    push_cast
    constructor <;> linarith [abs_lt.mp hn]
  rw [oneArc,NativeHopfBit.exactBit _ _ _ hn.le,signedArc,reduceArc,h0]
  simp

theorem recover_prime_one (S : Finset ℕ) (g : ℕ → Fin 64) (k : ℕ → ℤ) (rh : RiemannHypothesis) :
    tail (tail (oneArc S g k)) =ᶠ[atTop] remainder S := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (oneEventual S g k)
  filter_upwards [eventually_ge_atTop N,reconstruct S rh] with n hn h
  apply Eq.trans _ h
  unfold tail
  apply tsum_congr
  intro i
  apply tsum_congr
  intro j
  exact hN _ ((hn.trans (Nat.le_mul_of_pos_left _ (by positivity : 0 < (2:ℕ)^i))).trans
    (Nat.le_mul_of_pos_left _ (by positivity)))


#print axioms recover_prime_one
#print axioms threshold
#print axioms exactThree
#print axioms endpointBound
end
end NativeHopfThreeBit
