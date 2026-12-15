import NativePrimeGray
import OmegaMath.Computability.Fractran
namespace NativeGrayFixed
open NativePrimeGray Omega.Fractran NativeWords Filter
noncomputable section

def edge (g : Fin 64) : Rule :=
  ⟨code (gray (back g + 1))-1,code g-1⟩

def table := (List.finRange 64).reverse.map edge

def compile : List Rule → Program
  | [] => .nil
  | r :: rs => .cons r (compile rs)

def check (n m : ℕ) : List Rule → Bool
  | [] => false
  | r :: rs => if n % r.denominator = 0 then
      decide (r.denominator = n ∧ r.numerator = m)
    else check n m rs

theorem sound (n m : ℕ) (rs : List Rule) (h : check n m rs = true) :
    Step (compile rs) n m := by
  induction rs with
  | nil => simp [check] at h
  | cons r rs ih =>
    rw [check] at h
    rw [compile]
    split at h
    · obtain ⟨d,v⟩ := of_decide_eq_true h
      have e := Step.fire (rule := r) (rest := compile rs) (q := 1)
        (show r.denominator * 1 = n by simpa using d)
      simpa [v] using e
    · rename_i e
      apply Step.skip _ (ih h)
      rintro ⟨q,a⟩
      exact e (Nat.mod_eq_zero_of_dvd ⟨q,a.symm⟩)

set_option maxHeartbeats 4000000 in
theorem certificate : ∀ i : Fin 64, check (code (gray i)) (code (gray (i+1))) table = true := by
  decide

def machine := compile table

theorem tick (n : ℕ) : step machine (state n) = .some (state (n+1)) := by
  let i : Fin 64 := ⟨n%64,Nat.mod_lt _ (by decide)⟩
  have e : (⟨(n+1)%64,Nat.mod_lt _ (by decide)⟩ : Fin 64) = i+1 := by
    apply Fin.ext
    change (n+1)%64 = (n%64+1)%64
    omega
  unfold state
  rw [e]
  exact (sound _ _ table (certificate i)).sound

theorem trajectory (n : ℕ) : run machine n 1 = state n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Omega.Fractran.advance machine (run machine n 1) = state (n+1)
    rw [ih, Omega.Fractran.advance, tick]

theorem period (m n : ℕ) : run machine m 1 = run machine n 1 ↔ m%64=n%64 := by
  rw [trajectory,trajectory,state,state,uniqueCode.eq_iff,cycle.injective.eq_iff,Fin.ext_iff]

theorem fixedRH (g : Fin 64) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, run machine n 1 = code g →
      |squareError n| ≤ C*windowRate n) ↔ RiemannHypothesis := by
  simp only [trajectory]
  exact stateRH g

#print axioms trajectory
#print axioms period
#print axioms fixedRH
#print axioms certificate
#print axioms sound
end
end NativeGrayFixed
