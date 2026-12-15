import NativeHopfBit
namespace NativeHopfScalar
open NativeWords NativeHopfOriented NativeHopfHex NativeHopfFrame NativeHopfTime NativeHopfRigidity
open NativeHopfRaw NativeHopfCanonical NativeHopfNormal Filter Real Quaternion
open scoped Topology
noncomputable section

def beam (q : Quaternion ℝ) := q.imI + q.imJ + q.imK

theorem square (g : Fin 64) (x : ℝ) :
    beam (output g x)^2 - 1 = NativeHopfBit.pair (output g x) := by
  have h : NativeHopfFrame.dot (output g x) (output g x) = 1 := by
    unfold output
    apply direction
    · rw [map_mul,map_mul,normSq_star,unit,unit,normalized]; norm_num
    · rfl
    · norm_num [axisI,NativeHopfFrame.dot]
  unfold NativeHopfFrame.dot at h
  unfold beam NativeHopfBit.pair
  linear_combination h

def readScalar (b : Bool) (z : ℝ) :=
  64 * arcsin (NativeHopfBit.sign (b = true) * (z^2-1)) / π

theorem scalarExact (g : Fin 64) (x : ℝ) (k : ℤ) (hx : |x| ≤ 32) :
    readScalar (NativeHopfBit.bit g) (beam (output g (x+256*k))) = x := by
  rw [readScalar,square]
  exact NativeHopfBit.exactBit g x k hx

def sensor (S : Finset ℕ) (g : ℕ → Fin 64) (k : ℕ → ℤ) (n : ℕ) :=
  beam (output (g n) (threeScale (observed S blockBase) n + 256*k n))

def oneArc (S : Finset ℕ) (g : ℕ → Fin 64) (k : ℕ → ℤ) (n : ℕ) :=
  readScalar (NativeHopfBit.bit (g n)) (sensor S g k n)

theorem oneEventual (S : Finset ℕ) (g : ℕ → Fin 64) (k : ℕ → ℤ) :
    oneArc S g k =ᶠ[atTop] signedArc S := by
  have ht := (raw_rate (observed S blockBase) (primeCenter S) (limit S)).1
  filter_upwards [ht.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < 32 by norm_num))] with n hn
  have h0 : branch (threeScale (observed S blockBase) n) = 0 := by
    rw [branch,Int.floor_eq_iff]
    push_cast
    constructor <;> linarith [abs_lt.mp hn]
  rw [oneArc,sensor,scalarExact _ _ _ hn.le,signedArc,reduceArc,h0]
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



theorem criterion (S : Finset ℕ) (g : ℕ → Fin 64) (k : ℕ → ℤ) :
    controlled (fun n => readScalar true (sensor S g k n)) ↔ RiemannHypothesis := by
  have eq : ∀ᶠ n in atTop, |readScalar true (sensor S g k n)| = |signedArc S n| := by
    filter_upwards [oneEventual S g k] with n h
    rw [← h,oneArc]
    cases NativeHopfBit.bit (g n) <;>
      simp [readScalar,NativeHopfBit.sign,abs_div]
    rw [← neg_sub (sensor S g k n ^ 2) 1,Real.arcsin_neg,abs_neg]
  have c : controlled (signedArc S) ↔ RiemannHypothesis := by
    simpa [controlled,signedArc,nearest] using readout_iff_rh S (fun _ => 0)
  rw [← c]
  constructor
  · rintro ⟨C,hC,h⟩
    refine ⟨C,hC,?_⟩
    filter_upwards [h,eq] with n hn he
    exact he ▸ hn
  · rintro ⟨C,hC,h⟩
    refine ⟨C,hC,?_⟩
    filter_upwards [h,eq] with n hn he
    rw [he]
    exact hn

#print axioms square
#print axioms scalarExact
#print axioms criterion
#print axioms recover_prime_one
end
end NativeHopfScalar
