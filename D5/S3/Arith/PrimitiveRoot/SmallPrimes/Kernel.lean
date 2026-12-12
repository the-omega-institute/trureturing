/- GID: D5/S3/Arith/PrimitiveRoot/SmallPrimes/Kernel
   generality: G
   mirror-B: none(waiver:finite-reduction-premise-in-main-proof-closure)
   mirror-E: none(waiver:kernel-checked-literal-certificates)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Arith/PrimitiveRoot/SmallPrimes/Checker.checkPrime_sound; instance=D5/S3/Arith/PrimitiveRoot/SmallPrimes/NaturalBlocks00/Block000.checked000
   digest: Finite prime-certificate trees and modular-order checking. -/

import Init.Data.List.Lemmas

set_option autoImplicit false

namespace D5.S3.Arith.PrimitiveRoot.SmallPrimes

/-- Fuel bounds recursion only; the residual branch preserves exact semantics. -/
def powLoop : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, b, e, m, r => (r * b ^ e) % m
  | k + 1, b, e, m, r =>
    if e == 0 then r % m
    else powLoop k ((b * b) % m) (e / 2) m
      (if e % 2 == 1 then (r * b) % m else r)

/-- Repeated squaring with enough fuel for the finite certificate interval. -/
def powMod (a e m : Nat) : Nat := powLoop 24 (a % m) e m 1

/-- Remove at most the supplied fuel's number of copies; exhaustion returns zero. -/
def stripOne : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k + 1, n, l =>
    if n % l == 0 then stripOne k (n / l) l else n

/-- Remove the full powers of all supplied natural factors. -/
def stripAllNat (n : Nat) (ls : List Nat) : Nat :=
  ls.foldl (fun m l => stripOne 24 m l) n

/-- Returning power, complete factor support, and prime-divisor power tests. -/
def checkPrimeNat (p q : Nat) (ls : List Nat) : Bool :=
  3 ≤ p && q < p && stripAllNat (p - 1) ls == 1 &&
  powMod q (p - 1) p == 1 &&
  ls.all (fun l => powMod q ((p - 1) / l) p != 1)

/-- A finite proof tree of checked Lucas certificates. -/
inductive PrimeCertificate : Nat → Prop where
  | two : PrimeCertificate 2
  | step {p q : Nat} {ls : List Nat}
      (root : PrimeCertificate q)
      (factors : ∀ l ∈ ls, PrimeCertificate l)
      (checked : checkPrimeNat p q ls = true) : PrimeCertificate p

/-- A shared literal with its finite primality certificate. -/
structure PrimeValue where
  val : Nat
  certificate : PrimeCertificate val

/-- Check the natural data of the supplied certified values. -/
def checkPrime (p : Nat) (q : PrimeValue) (ls : List PrimeValue) : Bool :=
  checkPrimeNat p q.val (ls.map PrimeValue.val)

end D5.S3.Arith.PrimitiveRoot.SmallPrimes
