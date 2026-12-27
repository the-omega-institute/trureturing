/- GID: D5/S3/Combinatorics/IntegerCones/LinearReadings
   generality: I
   mirror-B: D5/B/S3/Combinatorics/IntegerCones/LinearReadings
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Eight integer rows span the vectors with one parity condition, and five is the least number and 29 the least cost of tabulated rows that determine a solution. -/

module
prelude
public import OmegaMath.Combinatorics.SevenInequalities.Parity
public import OmegaMath.Combinatorics.SevenInequalities.MinimalReadings
public import OmegaMath.Combinatorics.SevenInequalities.IntegralInverse

/-! Which linear readings determine an integer vector with five coordinates.

`(row i).dot v` is the reading of `v = (a,b,c,d,e)` by the row `i` of a fixed table with seventeen
integer rows. `Cyclic i` selects the first eight rows

`(1,3,3,4,5)`, `(1,1,1,2,3)`, `(0,2,2,2,2)`, `(1,1,1,2,1)`, `(0,1,1,1,2)`, `(1,1,1,0,1)`,
`(0,1,0,1,1)`, `(0,0,1,1,1)`.

`Admissible v` says that `a`, `e`, `a+d`, `b+c`, `b+c+d`, `b+d+e` and `c+d+e` are nonnegative, and
`Separates rows` that two solutions of these inequalities with equal readings are equal. The costs
of the seventeen rows in table order are `60, 30, 30, 20, 20, 12, 12, 12, 15, 15, 10, 10, 6, 6, 5,
5, 1`. They are given numbers here.

The theorems apply proofs from `Omega.SevenInequalities` of OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.Combinatorics.IntegerCones.LinearReadings

open Omega
open Omega.SevenInequalities

/-- The integer combinations of the eight cyclic rows are exactly the integer vectors
`(a,b,c,d,e)` with `a+b+c+e` even. -/
theorem cyclic_rows_span_iff_even (v : Vec5) :
    Omega.Iff (Omega.Exists (fun k : Index → Omega.Int => Omega.Eq v (cyclicCombination k)))
      (Omega.Exists (fun k : Omega.Int =>
        Omega.Eq (((v.a.add v.b).add v.c).add v.e) ((Omega.Int.ofNat 2).mul k))) :=
  cyclic_span_iff v

/-- Let `v` be an integer vector and `q` an integer. All eight cyclic readings of `v` are multiples
of `q` exactly when `v = q w` or `2 v = q (2 w + (1,1,1,0,1))` for an integer vector `w`. For
`q ≠ 0` this describes the rational vectors `v/q` with integer cyclic readings: they are the integer
vectors and the integer vectors shifted by `(1/2, 1/2, 1/2, 0, 1/2)`. -/
theorem integer_cyclic_readings_iff (q : Omega.Int) (v : Vec5) :
    Omega.Iff
      (∀ i, Cyclic i → Omega.Exists (fun m : Omega.Int => Omega.Eq ((row i).dot v) (q.mul m)))
      (Omega.Or (Omega.Exists (fun w : Vec5 => Omega.Eq v (w.scale q)))
        (Omega.Exists (fun w : Vec5 => Omega.Eq (v.scale (.ofNat 2))
          (((w.scale (.ofNat 2)).add (.ofNat 1 1 1 0 1)).scale q)))) :=
  divides_cyclic_readings_iff q v

/-- The arrays of cyclic readings. Eight integers `y₁, …, y₈` are the cyclic readings of an integer
vector exactly when `y₂ - y₆` is even, `y₁ = y₆ + 2y₇ + 2y₈`, `y₃ = y₁ - y₂` and
`y₄ = y₁ - 2y₅`. The vector is then unique. -/
theorem cyclic_arrays_iff :
    Omega.And
      (∀ y : Index → Omega.Int,
        Omega.Iff
          (Omega.Exists (fun v : Vec5 => ∀ i, Cyclic i → Omega.Eq ((row i).dot v) (y i)))
          (Omega.And
            (Omega.Exists (fun k : Omega.Int =>
              Omega.Eq ((y .i2).sub (y .i6)) ((Omega.Int.ofNat 2).mul k)))
            (Omega.And
              (Omega.Eq (y .i1) (((y .i6).add ((Omega.Int.ofNat 2).mul (y .i7))).add
                ((Omega.Int.ofNat 2).mul (y .i8))))
              (Omega.And (Omega.Eq (y .i3) ((y .i1).sub (y .i2)))
                (Omega.Eq (y .i4) ((y .i1).sub ((Omega.Int.ofNat 2).mul (y .i5))))))))
      (∀ v w : Vec5, (∀ i, Cyclic i → Omega.Eq ((row i).dot v) ((row i).dot w)) →
        Omega.Eq v w) :=
  Omega.And.intro cyclic_readings_iff (fun _ _ => cyclic_readings_injective)

/-- The five readings `A = a`, `H = e`, `P = a+d`, `J = b+c` and `R = b+d+e` have an integer
inverse. Any five integers are the readings of exactly one integer vector, and this vector is
`a = A`, `b = R-P+A-H`, `c = J-R+P-A+H`, `d = P-A`, `e = H`. -/
theorem five_readings_integer_inverse (w : Vec5) :
    Omega.And (Omega.Eq (fiveReadings (recover w)) w)
      (∀ v : Vec5, Omega.Eq (fiveReadings v) w → Omega.Eq v (recover w)) :=
  fiveReadings_bijective w

/-- Fewer than five linear readings with integer coefficients never determine a vector, not even
among the solutions of the seven inequalities: two different solutions have the same readings.
Rows that determine every solution are therefore at least five in number. The rows need not come
from the table. -/
theorem fewer_than_five_readings_fail :
    Omega.And
      (∀ rows : Omega.List Vec5, Omega.Nat.lt rows.length 5 →
        Omega.Exists (fun v : Vec5 => Omega.Exists (fun w : Vec5 =>
          Omega.And (Admissible v) (Omega.And (Admissible w) (Omega.And (Omega.Not (Omega.Eq v w))
            (∀ r, Omega.List.Mem r rows → Omega.Eq (r.dot v) (r.dot w)))))))
      (∀ rows : Omega.List Vec5, Separates rows → Omega.Nat.le 5 rows.length) :=
  Omega.And.intro indistinguishable_of_length_lt_five (fun _ => five_le_length_of_separates)

/-- The least total cost. Every list of tabulated readings that determines the solutions of the
seven inequalities has total cost at least twenty-nine, where repeated readings are counted each
time. The five readings `a`, `e`, `a+d`, `b+c` and `b+d+e` determine the solutions and cost
twenty-nine. -/
theorem least_total_cost_is_twenty_nine :
    Omega.And
      (∀ l : Omega.List Index, Separates (Omega.List.map row l) → Omega.Nat.le 29 (totalCost l))
      (Omega.And
        (Separates (Omega.List.map row
          (.cons .i17 (.cons .i16 (.cons .i15 (.cons .i14 (.cons .i7 .nil)))))))
        (Omega.Eq (totalCost
          (.cons .i17 (.cons .i16 (.cons .i15 (.cons .i14 (.cons .i7 .nil)))))) 29)) :=
  Omega.And.intro cost_ge_of_separates fiveReadings_optimal

end D5.S3.Combinatorics.IntegerCones.LinearReadings
