/- GID: D5/S0/Certificates/Combinatorics/LiberCyclicProgressionRefutation
   generality: I
   mirror-B: D5/B/S0/Certificates/Combinatorics/LiberCyclicProgressionRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: [mathlib/module/Mathlib.Data.Set.Operations]
   utility: kind=certified-instance; basis=refutes=gid:D5/S0/Certificates/Combinatorics/LiberCyclicProgressionRefutation.claim; result=D5/S0/Certificates/Combinatorics/LiberCyclicProgressionRefutation.result; claim=D5/S0/Certificates/Combinatorics/LiberCyclicProgressionRefutation.claim
   digest: No eight-term cyclic progression modulo twelve has a representing step with gcd two. -/

import Mathlib.Data.Set.Operations

/-! Benjamin Liber, arXiv:2509.07926v2, §§1.1, 1.3 and 5, Conjecture 5.1. -/

set_option autoImplicit false

namespace D5.S0.Certificates.Combinatorics.LiberCyclicProgressionRefutation

/-- The position with index `i` in a cyclic arithmetic progression. -/
def position {N l : Nat} (base : Fin N) (d : Nat) (i : Fin l) : Fin N :=
  ⟨(base.val + i.val * d) % N, Nat.mod_lt _ (Nat.zero_lt_of_lt base.isLt)⟩

/-- A positive step represents the set if its first `l` positions list the set without repetition. -/
def Represents {N : Nat} (l : Nat) (A : Set (Fin N)) (d : Nat) : Prop :=
  0 < d ∧ ∃ base : Fin N,
    Function.Injective (position (l := l) base d) ∧ A = Set.range (position (l := l) base d)

/-- Compare every positive step representing the same set, allowing the base to vary. -/
def IsLeastStep {N : Nat} (l : Nat) (A : Set (Fin N)) (d : Nat) : Prop :=
  Represents l A d ∧ ∀ e : Nat, Represents l A e → d ≤ e

/-- The gcds of the least positive common differences with the progression length. -/
def gcds (N l : Nat) : Set Nat :=
  {g | ∃ (A : Set (Fin N)) (d : Nat), IsLeastStep l A d ∧ Nat.gcd d l = g}

/-- Liber's Conjecture 5.1 with the parameters and bounds from its preceding paragraph. -/
def claim : Prop :=
  ∀ m n k : Nat, 0 < m → 0 < n → 0 < k → n < m → 3 ≤ n * k →
    gcds (m * k) (n * k) = {g | 1 ≤ g ∧ g ≤ m ∧ g ∣ n * k}

private theorem not_represents_of_period {N l d p : Nat} {A : Set (Fin N)}
    (hp : 0 < p) (hl : p < l) (hperiod : N ∣ p * d) : ¬ Represents l A d := by
  intro hrep
  obtain ⟨factor, hfactor⟩ := hperiod
  obtain ⟨_, base, hinj, _⟩ := hrep
  let first : Fin l := ⟨0, Nat.lt_trans hp hl⟩
  let later : Fin l := ⟨p, hl⟩
  have collision : position base d first = position base d later := by
    apply Fin.ext
    change (base.val + 0 * d) % N = (base.val + p * d) % N
    rw [Nat.zero_mul, Nat.add_zero, hfactor, Nat.add_mul_mod_self_left]
  have sameIndex : (0 : Nat) = p := congrArg Fin.val (hinj collision)
  exact Nat.ne_of_lt hp sameIndex

private theorem no_representing_gcd_two {A : Set (Fin 12)} {d : Nat}
    (hgcd : Nat.gcd d 8 = 2) : ¬ Represents 8 A d := by
  have evenStep := Nat.gcd_dvd_left d 8
  rw [hgcd] at evenStep
  obtain ⟨factor, hd⟩ := evenStep
  have period : 12 ∣ 6 * d :=
    ⟨factor, (congrArg (fun step : Nat => 6 * step) hd).trans (Nat.mul_assoc 6 2 factor).symm⟩
  exact not_represents_of_period (p := 6) (by decide) (by decide) period

/-- The claimed gcd `2` is impossible at `(m,n,k) = (3,2,4)`. -/
theorem result : ¬ claim := by
  intro hclaim
  have h : gcds 12 8 = {g : Nat | 1 ≤ g ∧ g ≤ 3 ∧ g ∣ 8} :=
    hclaim 3 2 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have htwo : 2 ∈ gcds 12 8 := by
    rw [h]
    exact ⟨by decide, by decide, ⟨4, rfl⟩⟩
  obtain ⟨A, d, hleast, hgcd⟩ := htwo
  exact no_representing_gcd_two (A := A) hgcd hleast.1

end D5.S0.Certificates.Combinatorics.LiberCyclicProgressionRefutation
