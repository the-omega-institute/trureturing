import OmegaMath.Arithmetic.Factorization.PrimeDivisors
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! The prime two in the sense of `Omega.Arithmetic.IsPrime`, and the list that contains it alone.
These data refute the rejected realizations in the registrations of theorems on prime exponents. -/

compile_only_with_mathlib

namespace Reg.Support.PrimeExponents.SmallPrimes

open Omega.Arithmetic (IsPrime NatList)

theorem two_prime : IsPrime 2 := (Omega.Arithmetic.primeTest_iff 2).1 rfl

/-- The list with the single entry two. -/
abbrev onlyTwo : NatList := .cons 2 .nil

theorem all_prime : ∀ p, NatList.Mem p onlyTwo → IsPrime p := by
  intro p h
  rcases h with rfl | h
  · exact two_prime
  · exact h.elim

theorem all_distinct : NatList.Distinct onlyTwo := ⟨fun h => h, trivial⟩

/-- Two is the only prime divisor of two. -/
theorem mem_of_dvd {p : ℕ} (prime : IsPrime p) (h : Omega.Arithmetic.Dvd p 2) :
    NatList.Mem p onlyTwo := by
  rcases two_prime.2 p h with rfl | h
  · exact absurd prime.1 (Nat.lt_irrefl 1)
  · exact .inl h

end Reg.Support.PrimeExponents.SmallPrimes
