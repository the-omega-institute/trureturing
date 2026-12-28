/- GID: D5/S3/Arith/Coding/ResidueWordRedundancy
   generality: G
   mirror-B: D5/B/S3/Arith/Coding/ResidueWordRedundancy
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: The remainders of a number for pairwise coprime moduli have no redundancy when all numbers below the product are in use: blind selections, distance, undetected errors and unseen overflow. -/

module
prelude
public import OmegaMath.Arithmetic.Euclidean.ResidueCode

/-! The code that sends a number to its remainders.

The moduli are the entries of a finite list `s` of natural numbers with product `s.prod`, and the
word of a number is the list of its remainders. A Boolean function `A` on positions selects the
list `NatList.select A s` of the moduli at the positions where it is true. `NatList.distance s x y`
is the number of positions at which the words of `x` and `y` differ. `NatList.Separates s N` says
that different numbers below `N` have different words, and `NatList.SameResidues s x y` that the
words of `x` and `y` are equal. A family `r` is a word of remainders when its value at every
position is below the modulus there, and it passes the check for `N` when it is the word of some
number below `N`.

The theorems apply proofs from `Omega.Arithmetic.NatList` of OmegaMath. Four of these proofs assume
that the product is positive. The case of the product zero is added here.
-/

noncomputable section

@[expose] public section

namespace D5.S3.Arith.Coding.ResidueWordRedundancy

open Omega Omega.Arithmetic

/-- Let pairwise coprime moduli have a product `M` greater than one, for instance because there is
at least one modulus and every modulus is greater than one. Some selection that leaves out exactly
one modulus has a product below `M`, and every selection with a product below `M` leaves out at
least one modulus. Two different numbers below `M` have words at distance at least one, all moduli
together give them different words, and some two of them have words at distance exactly one. -/
theorem blind_selections_and_distance {s : NatList} (coprime : NatList.PairwiseCoprime s)
    (large : Omega.Nat.lt Omega.Nat.one s.prod) :
    Omega.And
      (Omega.And
        (Omega.Exists fun A : Omega.Nat → Omega.Bool => Omega.And
          (Omega.Nat.lt (NatList.select A s).prod s.prod)
          (Omega.Eq (NatList.length (NatList.select A s)).succ (NatList.length s)))
        (∀ A : Omega.Nat → Omega.Bool, Omega.Nat.lt (NatList.select A s).prod s.prod →
          Omega.Nat.lt (NatList.length (NatList.select A s)) (NatList.length s)))
      (Omega.And
        (∀ x y, Omega.Nat.lt x y → Omega.Nat.lt y s.prod →
          Omega.Nat.le Omega.Nat.one (NatList.distance s x y))
        (Omega.And (NatList.Separates s s.prod)
          (Omega.Exists fun x => Omega.Exists fun y => Omega.And (Omega.Nat.lt x y)
            (Omega.And (Omega.Nat.lt y s.prod)
              (Omega.Eq (NatList.distance s x y) Omega.Nat.one))))) :=
  NatList.full_crt_blind_count_distance_and_detection_limit coprime large

/-- For pairwise coprime moduli with product `M`, the remainders for the selected moduli fail to
tell all numbers below `M` apart exactly when the product of the selected moduli is below `M`. -/
theorem selection_is_blind_iff {s : NatList} (coprime : NatList.PairwiseCoprime s)
    (A : Omega.Nat → Omega.Bool) :
    Omega.Iff (Omega.Not (NatList.Separates (NatList.select A s) s.prod))
      (Omega.Nat.lt (NatList.select A s).prod s.prod) :=
  (Omega.Arithmetic.eq_zero_or_pos s.prod).elim
    (fun zero =>
      have none {x : Omega.Nat} (small : Omega.Nat.lt x s.prod) : Omega.False :=
        Omega.Nat.not_succ_le_zero x
          (Omega.Eq.subst (motive := fun p => Omega.Nat.lt x p) zero small)
      Omega.Iff.intro (fun blind => Omega.False.elim
          (blind (fun _ _ small _ _ => Omega.False.elim (none small))))
        (fun small => Omega.False.elim (none small)))
    (fun positive => NatList.not_separates_select_iff coprime positive A)

/-- For pairwise coprime moduli, every word of remainders is the word of a number below `N` exactly
when `N` is at least the product. Hence a check against the numbers below `N` can reject some word
exactly when `N` is smaller than the product. -/
theorem every_word_passes_iff {s : NatList} (coprime : NatList.PairwiseCoprime s)
    (N : Omega.Nat) :
    Omega.Iff (∀ r : Omega.Nat → Omega.Nat, NatList.IsWord s r → NatList.PassesCheck s N r)
      (Omega.Nat.le s.prod N) :=
  Omega.Iff.intro
    (fun passes => (Omega.Arithmetic.eq_zero_or_pos s.prod).elim
      (fun zero => Omega.Eq.subst (motive := fun p => Omega.Nat.le p N) zero.symm
        (Omega.Nat.zero_le N))
      (fun positive => (NatList.every_word_passes_iff coprime positive N).mp passes))
    (fun reach r word => (NatList.every_word_passes_iff coprime
      (NatList.prod_pos (fun m member => ((NatList.mem_iff_at m s).mp member).elim
        (fun i position =>
          Omega.Arithmetic.lt_of_le_of_lt (Omega.Nat.zero_le _) (word i m position))))
      N).mpr reach r word)

/-- For pairwise coprime moduli with product `M`, change the remainder of a number `x` at one
position to any other number below the modulus there. The result is the word of a number `y` below
`M`: the remainders of `y` are the changed one at this position and those of `x` at all other
positions, and the words of `x` and `y` are at distance one. -/
theorem single_change_is_a_word {s : NatList} (coprime : NatList.PairwiseCoprime s)
    {x i m t : Omega.Nat} (position : NatList.At s i m)
    (small : Omega.Nat.lt t m) (changed : Omega.Not (Omega.Eq t (divMod x m).remainder)) :
    Omega.Exists fun y => Omega.And (Omega.Nat.lt y s.prod)
      (Omega.And (Omega.Eq (divMod y m).remainder t)
        (Omega.And
          (∀ j n, NatList.At s j n → Omega.Not (Omega.Eq j i) →
            Omega.Eq (divMod x n).remainder (divMod y n).remainder)
          (Omega.Eq (NatList.distance s x y) Omega.Nat.one))) :=
  have here : Omega.Nat.lt Omega.Nat.zero m :=
    Omega.Arithmetic.lt_of_le_of_lt (Omega.Nat.zero_le t) small
  have below_one {k : Omega.Nat} (h : Omega.Nat.lt k Omega.Nat.one) : Omega.Eq k Omega.Nat.zero :=
    Omega.Nat.le_antisymm (Omega.Nat.le_of_succ_le_succ h) (Omega.Nat.zero_le k)
  have not_one (one : Omega.Eq m Omega.Nat.one) : Omega.False :=
    changed ((below_one (Omega.Eq.subst (motive := fun k => Omega.Nat.lt t k) one small)).trans
      (below_one (Omega.Eq.subst (motive := fun k => Omega.Nat.lt (divMod x m).remainder k) one
        (Omega.Arithmetic.divMod_spec x m here).right)).symm)
  have positive : Omega.Nat.lt Omega.Nat.zero s.prod := NatList.prod_pos (fun n member =>
    ((NatList.mem_iff_at n s).mp member).elim (fun j other => Omega.Arithmetic.natEq_cases i j
      (fun _ => Omega.Nat.lt Omega.Nat.zero n)
      (fun same => Omega.Eq.subst (motive := fun k => Omega.Nat.lt Omega.Nat.zero k)
        (NatList.at_unique (Omega.Eq.subst (motive := fun k => NatList.At s k m) same position)
          other) here)
      (fun different =>
        have coprime_here : Omega.Eq (Omega.Arithmetic.gcd m n) Omega.Nat.one :=
          (NatList.pairwiseCoprime_iff s).mp coprime i j m n position other different
        Omega.Arithmetic.pos_of_ne_zero (fun zero => not_one
          ((Omega.Arithmetic.gcd_zero_right m).symm.trans (Omega.Eq.subst
            (motive := fun k => Omega.Eq (Omega.Arithmetic.gcd m k) Omega.Nat.one) zero
            coprime_here))))))
  NatList.single_error_undetected coprime positive position small changed

/-- For pairwise coprime moduli with product `M`, consider sums of two numbers below `M`. The
remainders of the two summands for the selected moduli decide whether the sum reaches `M` exactly
when the product of the selected moduli is at least `M`. -/
theorem overflow_is_readable_iff {s : NatList} (coprime : NatList.PairwiseCoprime s)
    (A : Omega.Nat → Omega.Bool) :
    Omega.Iff
      (∀ x x' y y', Omega.Nat.lt x s.prod → Omega.Nat.lt x' s.prod → Omega.Nat.lt y s.prod →
        Omega.Nat.lt y' s.prod → NatList.SameResidues (NatList.select A s) x x' →
        NatList.SameResidues (NatList.select A s) y y' →
        Omega.Iff (Omega.Nat.le s.prod (Omega.Nat.add x y))
          (Omega.Nat.le s.prod (Omega.Nat.add x' y')))
      (Omega.Nat.le s.prod (NatList.select A s).prod) :=
  (Omega.Arithmetic.eq_zero_or_pos s.prod).elim
    (fun zero => Omega.Iff.intro
      (fun _ => Omega.Eq.subst (motive := fun p => Omega.Nat.le p (NatList.select A s).prod)
        zero.symm (Omega.Nat.zero_le _))
      (fun _ x _ _ _ small => Omega.False.elim (Omega.Nat.not_succ_le_zero x
        (Omega.Eq.subst (motive := fun p => Omega.Nat.lt x p) zero small))))
    (fun positive => NatList.overflow_readable_select_iff coprime positive A)

/-- For any moduli with product `M`, let the selected moduli have a product `P` below `M`. The
numbers `0` and `P` have the same remainders for the selected moduli. After adding `M - P`, the
first sum stays below `M` and the second is exactly `M`. -/
theorem partial_reading_misses_overflow (s : NatList) (A : Omega.Nat → Omega.Bool)
    (small : Omega.Nat.lt (NatList.select A s).prod s.prod) :
    Omega.And (NatList.SameResidues (NatList.select A s) Omega.Nat.zero (NatList.select A s).prod)
      (Omega.And
        (Omega.Nat.lt (Omega.Nat.add Omega.Nat.zero
          (Omega.Nat.sub s.prod (NatList.select A s).prod)) s.prod)
        (Omega.Eq (Omega.Nat.add (NatList.select A s).prod
          (Omega.Nat.sub s.prod (NatList.select A s).prod)) s.prod)) :=
  NatList.partial_channels_miss_overflow s A small

end D5.S3.Arith.Coding.ResidueWordRedundancy
