import NativePrimeGray
import OmegaMath.Computability.Fractran
namespace NativeGrayOmega
open NativePrimeGray Omega.Fractran
noncomputable section

def first (p : ℕ) : Rule := ⟨0,17*p-1⟩
def second (p : ℕ) : Rule := ⟨p-1,16⟩
def prog (p : ℕ) : Program := .cons (first p) (.cons (second p) .nil)
def encode : Option ℕ → Result
  | none => .none
  | some n => .some n

theorem bridge (p n : ℕ) (hp : 0 < p) :
    step (prog p) n = encode (gate p n) := by
  have d : (first p).denominator = 17*p := by
    change (17*p-1)+1 = 17*p
    omega
  have m : (second p).numerator = p := by
    change (p-1)+1 = p
    omega
  have div (d : ℕ) (a : n % d = 0) : d*(n/d) = n := by
    simpa [a] using Nat.mod_add_div n d
  unfold prog gate
  split
  next a =>
    apply Step.sound
    have e : (first p).denominator*(n/(17*p)) = n := by
      rw [d,div _ a]
    simpa [first,Rule.numerator] using
      (Step.fire (rest := Program.cons (second p) .nil) e)
  next a =>
    have f : ¬ Divides (first p) n := by
      rintro ⟨q,h⟩
      apply a
      exact Nat.mod_eq_zero_of_dvd ⟨q,by rw [← d]; exact h.symm⟩
    split
    next b =>
      apply Step.sound
      apply Step.skip f
      have e : (second p).denominator*(n/17) = n :=
        div _ b
      change Step _ _ (n/17*p)
      have s := Step.fire (rest := Program.nil) e
      rw [m] at s
      exact s
    next b =>
      apply (halts_iff _ _).mp
      refine ⟨f,?_,True.intro⟩
      rintro ⟨q,h⟩
      exact b (Nat.mod_eq_zero_of_dvd ⟨q,h.symm⟩)

theorem nativeTick (n : ℕ) :
    let i : Fin 64 := ⟨n%64,Nat.mod_lt _ (by decide)⟩
    let P := prog (channel i)
    step P (17*state n) = .some (state (n+1)) ∧
    step P (state (n+1)) = .none ∧
    ∀ k : ℕ, run P k (state (n+1)) = state (n+1) := by
  let i : Fin 64 := ⟨n%64,Nat.mod_lt _ (by decide)⟩
  have pos : 0 < channel i := by
    have a := (edges i).1
    simp at a
    omega
  have a := NativePrimeGray.advance n
  have b : step (prog (channel i)) (state (n+1)) = .none := by
    rw [bridge _ _ pos]
    exact congrArg encode a.2
  refine ⟨?_,b,run_fixed_of_halts _ _ ((halts_iff _ _).mpr b)⟩
  exact (bridge _ _ pos).trans (congrArg encode a.1)

#print axioms nativeTick
#print axioms bridge
end
end NativeGrayOmega
