import NativeHopfResidue

namespace NativeHopfLocal
open NativeWords NativeHopfResidue Finset Filter
noncomputable section

def start (n h : ℕ) := n+1-h

def short (f : ℕ → ℤ) (n h : ℕ) : ℤ :=
  ∑ i ∈ range h, ∑ j ∈ range h, ((start n h : ℤ) +
    ∑ a ∈ range (n+i-j-start n h), f (start n h+a))

theorem parity (S : Finset ℕ) (m : ℕ) :
    ∃ t : ℤ, (∑ a ∈ range m, bit S a) = (m:ℤ) + 2*t := by
  induction m with
  | zero => exact ⟨0,by simp⟩
  | succ m ih =>
    obtain ⟨t,ht⟩ := ih
    rw [sum_range_succ,ht]
    unfold bit
    split
    · exact ⟨t,by push_cast; ring⟩
    · exact ⟨t-1,by push_cast; ring⟩

theorem trim (S : Finset ℕ) (n h : ℕ) :
    ∃ t : ℤ, tally S n h = short (bit S) n h + 2*(h:ℤ)^2*t := by
  obtain ⟨t,ht⟩ := parity S (start n h)
  refine ⟨t,?_⟩
  have e : 2*(h:ℤ)^2*t = ∑ _i ∈ range h, ∑ _j ∈ range h, 2*t := by
    simp
    ring
  rw [e,tally,short,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  have a : start n h ≤ n+i-j := by unfold start; omega
  have b := sum_range_add (bit S) (start n h) (n+i-j-start n h)
  rw [Nat.add_sub_of_le a,ht] at b
  rw [b]
  ring

theorem local_eq (S : Finset ℕ) (n : ℕ) :
    residue S n = short (bit S) n (width n) % modulus n := by
  obtain ⟨t,ht⟩ := trim S n (width n)
  rw [NativeHopfResidue.residue,ht,modulus,Int.add_mul_emod_self_left]

theorem support (n h : ℕ) (f g : ℕ → ℤ)
    (he : ∀ a, start n h ≤ a → a < n+h-1 → f a = g a) :
    short f n h = short g n h := by
  unfold short
  refine sum_congr rfl fun i hi => sum_congr rfl fun j _ => ?_
  congr 1
  refine sum_congr rfl fun a ha => he _ (by omega) ?_
  have ai := mem_range.mp hi
  have aa := mem_range.mp ha
  omega

def localPhase (S : Finset ℕ) (n : ℕ) : ℝ :=
  128*((short (bit S) n (width n) % modulus n : ℤ) : ℝ)/(width n : ℝ)^2

theorem local_iff_rh (S : Finset ℕ) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      circular (threeScale (localPhase S) n) ≤ C*windowRate n) ↔ RiemannHypothesis := by
  have e : localPhase S = phase S := by
    funext n
    rw [phase,local_eq]
    rfl
  rw [e,residue_iff_rh]

#print axioms local_eq
#print axioms support
#print axioms local_iff_rh
end
end NativeHopfLocal
