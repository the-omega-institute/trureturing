import NativeHopfCarry
namespace NativeHopfEliminate
open NativeWords NativeHopfCanonical NativeHopfRectangleRH NativeHopfFixedRH
open NativeHopfCarry Filter
noncomputable section

def side (n : ℕ) := if n % 3 = 1 then 1 else 2

theorem fails : ¬ ∃ P, carries side side P := by
  rintro ⟨P,h⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  let n := 3*N+1
  have hn : N ≤ n := by unfold n; omega
  have s : side n = 1 := by unfold side n; split <;> omega
  have t : side (2*n) = 2 := by unfold side n; split <;> omega
  obtain ⟨k,_,hk⟩ := (hN n hn).1
  obtain ⟨d,_,hd,e⟩ := (hN n hn).2 k hk
  simp only [s,or_self] at e
  rw [e.1,e.2,pow_one] at hd
  obtain ⟨r,_,_,g⟩ := (hN (2*n) (by omega)).2 1 hd
  simp [t] at g

def readout (S : Finset ℕ) (n : ℕ) := obs S n (side n) (side n)

theorem recover (S : Finset ℕ) :
    ∀ᶠ n in atTop, obs S n 2 4 =
      if n % 3 = 1 then readout S n - 2*readout S (4*n) + readout S (16*n) +
        2*readout S (2*n) else readout S n + readout S (4*n) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (boundary S)
  filter_upwards [eventually_ge_atTop N] with n hn
  have e : side (4*n) = side n := by unfold side; rw [show 4*n%3 = n%3 by omega]
  have f : side (16*n) = side n := by unfold side; rw [show 16*n%3 = n%3 by omega]
  unfold readout
  split
  · rename_i h
    have b : side (2*n) = 2 := by unfold side; split <;> omega
    rw [e,f,b,show side n = 1 by simp [side,h],hN n hn,hN n hn,hN (4*n) (by omega),
      hN (16*n) (by omega),hN (2*n) (by omega)]
    norm_num [orbit,← mul_assoc]
    ring
  · rename_i h
    rw [e,show side n = 2 by simp [side,h],hN n hn,hN n hn,hN (4*n) (by omega)]
    norm_num [orbit,← mul_assoc]
    ring

theorem equivalent (S : Finset ℕ) :
    RiemannHypothesis ↔ controlled (readout S) := by
  constructor
  · intro rh
    obtain ⟨C,hC,h⟩ := uniform S rh
    exact ⟨C,hC,h.mono fun n hn => hn _ _⟩
  rintro ⟨C,hC,h⟩
  apply (fixed S 2 4 (by decide) (by decide)).mpr
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.and rate_contract)
  refine ⟨6*C,by positivity,?_⟩
  filter_upwards [recover S,eventually_ge_atTop N] with n e hn
  have weak (j : ℕ) : windowRate (2^j*n) ≤ windowRate n := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',mul_assoc]
      have t := (hN _ (hn.trans (Nat.le_mul_of_pos_left n (by positivity : 0 < (2:ℕ)^j)))).2
      have hn0 : 0 ≤ windowRate n := by unfold windowRate; positivity
      linarith
  have b (j : ℕ) : |readout S (2^j*n)| ≤ C*windowRate n :=
    (hN _ (hn.trans (Nat.le_mul_of_pos_left n (by positivity)))).1.trans
      (mul_le_mul_of_nonneg_left (weak j) hC)
  have b0 := b 0
  have b1 := b 1
  have b2 := b 2
  have b4 := b 4
  norm_num [abs_le] at b0 b1 b2 b4
  rw [e,abs_le]
  split <;> constructor <;> linarith

#print axioms equivalent
#print axioms fails
#print axioms recover
end
end NativeHopfEliminate
