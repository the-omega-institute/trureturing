/- GID: D5/S3/Analysis/PeakWindowBisection
   generality: G
   mirror-B: D5/B/S3/Analysis/PeakWindowBisection
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: A window whose reported sum of peaks stays below 8/5 with its error holds at most one occurrence, and halving with given levels ends with a cover or a refused window. -/

module
prelude
public import OmegaMath.Arithmetic.WindowBisection

/-! Halving an interval until every part holds at most one occurrence.

The interval from `0` to `w` is cut into `2 ^ d` closed windows of equal length, numbered from
zero. `InWindow w d k y` says that the integer position `y` lies in the window with number `k`. The
peak of height `h` at the horizontal distance `x` has the value `h² / (h² + x²)`, and `reading w y
n d k` is the exact sum of the peaks of the `n` occurrences `y 0, …, y (n-1)` at the centre of the
window, with the length of the window as the height. Occurrences are counted by their number in the
list, so equal positions count separately. Rational endpoints and positions are covered after a
shift that moves the left end to zero and multiplication by a common denominator.

`certify accept levels d k` accepts the window with number `k` of level `d`, or else halves it as
long as levels remain and requires both halves to succeed. The function `accept` decides about each
window.

The theorems apply proofs from `Omega.WindowBisection` of OmegaMath. The place of the refused window
is proved here.
-/

noncomputable section

@[expose] public section

namespace D5.S3.Analysis.PeakWindowBisection

open Omega
open Omega.WindowBisection

/-- If the exact reading of a window is at most the report plus its error bound, and the report plus
its error bound is less than `8/5`, the window holds at most one of the `n` occurrences. The
positions of the occurrences do not have to lie in the interval. -/
theorem at_most_one_occurrence (w : Omega.Int) (positive : Omega.Not (Omega.Eq w Omega.Int.zero))
    (y : Omega.Nat → Omega.Int) (n d k : Omega.Nat) (report error : FiniteRatio)
    (bound : FiniteRatio.Le (reading w y n d k) (report.add error))
    (small : FiniteRatio.Lt (report.add error) (fourFifths.add fourFifths)) :
    AtMostOne w y n d k :=
  atMostOne_of_report w positive y n d k report error bound small

/-- If the halving with a given number of levels fails, one of the windows of the last level into
which the starting window is cut was not accepted. -/
private theorem refused_window (accept : Omega.Nat → Omega.Nat → Omega.Bool)
    (levels : Omega.Nat) : ∀ d k : Omega.Nat,
      Omega.Eq (certify accept levels d k) Omega.Bool.false →
        Omega.Exists (fun k' => Omega.And (Omega.Eq (accept (d.add levels) k') Omega.Bool.false)
          (Omega.And (Omega.Nat.le ((Omega.Nat.pow 2 levels).mul k) k')
            (Omega.Nat.lt k' ((Omega.Nat.pow 2 levels).mul k.succ)))) :=
  Omega.Nat.rec (motive := fun levels => ∀ d k : Omega.Nat,
      Omega.Eq (certify accept levels d k) Omega.Bool.false →
        Omega.Exists (fun k' => Omega.And (Omega.Eq (accept (d.add levels) k') Omega.Bool.false)
          (Omega.And (Omega.Nat.le ((Omega.Nat.pow 2 levels).mul k) k')
            (Omega.Nat.lt k' ((Omega.Nat.pow 2 levels).mul k.succ)))))
    (fun _ k h => Omega.Exists.intro k (Omega.And.intro h
      (Omega.And.intro (Omega.Nat.le_of_eq (Omega.Nat.one_mul k))
        (Omega.Nat.le_of_eq (Omega.Nat.one_mul k.succ).symm))))
    (fun levels ih d k h =>
      let half := Omega.Nat.pow 2 levels
      have double : ∀ m : Omega.Nat,
          Omega.Eq ((Omega.Nat.pow 2 levels.succ).mul m) (half.mul (Omega.Nat.mul 2 m)) :=
        fun m => (Omega.congrArg (fun p : Omega.Nat => p.mul m) (Omega.Nat.pow_succ 2 levels)).trans
          (Omega.Nat.mul_assoc half 2 m)
      have step : ∀ m : Omega.Nat, Omega.Nat.le (half.mul m) (half.mul m.succ) :=
        fun m => Omega.Nat.mul_le_mul_left half (Omega.Nat.le_succ m)
      have found : ∀ k' m : Omega.Nat, Omega.Eq (accept (d.succ.add levels) k') Omega.Bool.false →
          Omega.Nat.le (half.mul (Omega.Nat.mul 2 k)) (half.mul m) →
          Omega.Nat.le (half.mul m.succ) (half.mul (Omega.Nat.mul 2 k.succ)) →
          Omega.Nat.le (half.mul m) k' → Omega.Nat.lt k' (half.mul m.succ) →
          Omega.Exists (fun k' => Omega.And
            (Omega.Eq (accept (d.add levels.succ) k') Omega.Bool.false)
            (Omega.And (Omega.Nat.le ((Omega.Nat.pow 2 levels.succ).mul k) k')
              (Omega.Nat.lt k' ((Omega.Nat.pow 2 levels.succ).mul k.succ)))) :=
        fun k' _ refused low high left right => Omega.Exists.intro k' (Omega.And.intro
          (Omega.Eq.subst (motive := fun t => Omega.Eq (accept t k') Omega.Bool.false)
            (Omega.Nat.succ_add d levels) refused)
          (Omega.And.intro
            (Omega.Nat.le_trans (Omega.Nat.le_of_eq (double k)) (Omega.Nat.le_trans low left))
            (Omega.Nat.le_trans right (Omega.Nat.le_trans high
              (Omega.Nat.le_of_eq (double k.succ).symm)))))
      have split : ∀ a b c : Omega.Bool,
          Omega.Eq (Omega.Bool.rec (motive := fun _ => Omega.Bool)
            (Omega.Bool.rec (motive := fun _ => Omega.Bool) .false c b) .true a)
              Omega.Bool.false →
          Omega.Or (Omega.Eq b Omega.Bool.false) (Omega.Eq c Omega.Bool.false) := fun a b _ =>
        match a, b with
        | .true, _ => fun e => Omega.Bool.noConfusion e
        | .false, .false => fun _ => Omega.Or.inl (Omega.Eq.refl _)
        | .false, .true => fun e => Omega.Or.inr e
      (split (accept d k) (certify accept levels d.succ (Omega.Nat.mul 2 k))
          (certify accept levels d.succ (Omega.Nat.mul 2 k).succ) h).elim
        (fun first => (ih d.succ (Omega.Nat.mul 2 k) first).elim (fun k' g =>
          found k' (Omega.Nat.mul 2 k) g.left (Omega.Nat.le_refl _) (step (Omega.Nat.mul 2 k).succ)
            g.right.left g.right.right))
        (fun second => (ih d.succ (Omega.Nat.mul 2 k).succ second).elim (fun k' g =>
          found k' (Omega.Nat.mul 2 k).succ g.left (step (Omega.Nat.mul 2 k)) (Omega.Nat.le_refl _)
            g.right.left g.right.right)))
    levels

/-- The halving with a given number of levels always ends with an answer. If the answer is yes,
every position in the starting window lies in an accepted window of a level between `d` and
`d + levels`. If the answer is no, the test refused one of the windows `k'` with
`2 ^ levels * k ≤ k' < 2 ^ levels * (k + 1)` of the last level, into which the starting window is
cut. A refused window is not claimed to hold a repeated occurrence. -/
theorem halving_ends_with_cover_or_refusal (w : Omega.Int)
    (accept : Omega.Nat → Omega.Nat → Omega.Bool) (levels d k : Omega.Nat) :
    Omega.And
      (Omega.Eq (certify accept levels d k) Omega.Bool.true → ∀ y, InWindow w d k y →
        Omega.Exists (fun d' => Omega.Exists (fun k' =>
          Omega.And (Omega.And (Omega.Nat.le d d') (Omega.Nat.le d' (d.add levels)))
            (Omega.And (Omega.Eq (accept d' k') Omega.Bool.true) (InWindow w d' k' y)))))
      (Omega.Eq (certify accept levels d k) Omega.Bool.false →
        Omega.Exists (fun k' => Omega.And (Omega.Eq (accept (d.add levels) k') Omega.Bool.false)
          (Omega.And (Omega.Nat.le ((Omega.Nat.pow 2 levels).mul k) k')
            (Omega.Nat.lt k' ((Omega.Nat.pow 2 levels).mul k.succ))))) :=
  Omega.And.intro (certify_cases w accept levels d k).left (refused_window accept levels d k)

/-- A successful run excludes repeated occurrences in the interval. If every window has a report
that is valid up to its error bound, the sum of both is less than `8/5` for every accepted window,
and the run on the whole interval succeeds, then two occurrences at the same position of the
interval are the same occurrence. -/
theorem successful_run_excludes_repetition (w : Omega.Int)
    (positive : Omega.Not (Omega.Eq w Omega.Int.zero)) (y : Omega.Nat → Omega.Int)
    (n : Omega.Nat) (accept : Omega.Nat → Omega.Nat → Omega.Bool)
    (report error : Omega.Nat → Omega.Nat → FiniteRatio)
    (bound : ∀ d k, FiniteRatio.Le (reading w y n d k) ((report d k).add (error d k)))
    (small : ∀ d k, Omega.Eq (accept d k) Omega.Bool.true →
      FiniteRatio.Lt ((report d k).add (error d k)) (fourFifths.add fourFifths))
    (levels : Omega.Nat) (success : Omega.Eq (certify accept levels 0 0) Omega.Bool.true)
    (i j : Omega.Nat) (hi : Omega.Nat.lt i n) (hj : Omega.Nat.lt j n)
    (inside : InWindow w 0 0 (y i)) (same : Omega.Eq (y i) (y j)) : Omega.Eq i j :=
  no_repetition_of_certify w positive y n accept report error bound small levels success i j hi hj
    inside same

end D5.S3.Analysis.PeakWindowBisection
