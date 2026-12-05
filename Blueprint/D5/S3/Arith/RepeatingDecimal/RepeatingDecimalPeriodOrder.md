# Exact periods of long division

## Abstract

Long-division remainder and digit periods are the multiples of a modular order.

Fix natural numbers b, p, q with p<q. Long division of p by q in base b produces the remainders r(0)=p, r(n+1)=(b r(n)) mod q and the digits d(n)=(b r(n)) div q. Write ord for the multiplicative order of b in ZMod(q/gcd(p,q)); it is 0 when no positive power of b equals 1 there. The three statements below say that the shifts k preserving the remainder stream, and for b>0 the digit stream, are exactly the multiples of ord. When ord>0 it is therefore the least positive period of these streams; when ord=0 none of them has a positive period.

**Theorem 1.1 (Periods of the remainder stream).**

$$\forall b\in \mathbb{N}, \forall p\in \mathbb{N}, \forall q\in \mathbb{N}, p< q\Rightarrow \forall k\in \mathbb{N}, ((\forall n\in \mathbb{N}, \operatorname{remainder}(b, p, q, n+ k)= \operatorname{remainder}(b, p, q, n))\iff \operatorname{orderOf}(b: \operatorname{ZMod}(q/\gcd(p, q)))\mid k)$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/RepeatingDecimal/RepeatingDecimalPeriodOrder.remainder_periodic_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Eric W. Weisstein (2026). *Repeating Decimal*. URL: <https://mathworld.wolfram.com/RepeatingDecimal.html>.

*Commentary.*

For natural b, p, q with p<q and every natural k, r(n+k)=r(n) holds for every n exactly when ord divides k. From position k on, the stream is long division restarted at r(k), so k is a period exactly when r(k)=r(0)=p. Reading the conserved invariant q P(n)+r(n)=b^n p modulo q gives r(n)=b^n p in ZMod q. Since r(k) and p both lie below q, the equality r(k)=p of natural numbers is equivalent to b^k p=p in ZMod q, which after cancelling gcd(p,q) is b^k=1 in ZMod(q/gcd(p,q)). No coprimality of b or p with q is assumed: for b=10, p=2, q=14 the remainders 2,6,4,12,8,10 repeat with period 6, the order of 10 modulo 7, although 10 is not a unit modulo 14; for b=10, p=1, q=6 the order is 0 and no positive shift is a period. The hypothesis p<q is necessary because r(0)=p: for b=10, p=8, q=7 the stream 8,3,2,6,4,5,1,3 has no period 6, although 10 has order 6 modulo 7. More generally, if 0<q<=p then r(0)=p while every later remainder lies below q, so k=0 is the only period.

**Theorem 1.2 (Periods of the digit stream).**

$$\forall b\in \mathbb{N}, \forall p\in \mathbb{N}, \forall q\in \mathbb{N}, 0< b\land p< q\Rightarrow \forall k\in \mathbb{N}, ((\forall n\in \mathbb{N}, \operatorname{digit}(b, p, q, n+ k)= \operatorname{digit}(b, p, q, n))\iff \operatorname{orderOf}(b: \operatorname{ZMod}(q/\gcd(p, q)))\mid k)$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/RepeatingDecimal/RepeatingDecimalPeriodOrder.digit_periodic_iff` (`✓ std3`). ∎

*Citation.* Eric W. Weisstein (2026). *Repeating Decimal*. URL: <https://mathworld.wolfram.com/RepeatingDecimal.html>.

*Commentary.*

For natural b>0, p<q and every natural k, d(n+k)=d(n) holds for every n exactly when ord divides k. A period of the remainders is a period of the digits. Conversely, for b>1 the bound q<b^q makes the window statement below apply with m=q; for b=1 every remainder equals p, every digit is 0, and the order of 1 is 1. The hypothesis b>0 is necessary: in base 0 every digit is 0, so b=0, p=1, q=2 has digit period 1, while 0 has order 0 in ZMod 2. The hypothesis p<q is necessary as well: for b=10, p=8, q=7, by direct computation the digits d(0)=11 and d(6)=1 differ, so 6 is not a digit period, although 10 has order 6 modulo 7.

**Theorem 1.3 (A finite digit window detects the periods).**

$$\forall b\in \mathbb{N}, \forall p\in \mathbb{N}, \forall q\in \mathbb{N}, \forall m\in \mathbb{N}, p< q\land q/\gcd(p, q)\leq b^{m}\Rightarrow \forall k\in \mathbb{N}, ((\forall i\in \mathbb{N}, i< m\Rightarrow \operatorname{digit}(b, p, q, i+ k)= \operatorname{digit}(b, p, q, i))\iff \operatorname{orderOf}(b: \operatorname{ZMod}(q/\gcd(p, q)))\mid k)$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/RepeatingDecimal/RepeatingDecimalPeriodOrder.digit_window_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Eric W. Weisstein (2026). *Repeating Decimal*. URL: <https://mathworld.wolfram.com/RepeatingDecimal.html>.

*Commentary.*

For natural p<q and m with q/gcd(p,q)<=b^m, and every natural k, d(i+k)=d(i) holds for every i<m exactly when ord divides k; m digits already decide whether k is a period. The digits depend only on the reduced fraction: scaling p and q by g>0 scales every remainder by g and leaves every digit unchanged, so it suffices to treat coprime p and q with q<=b^m. The decisive fact concerns two remainders r, s below q with the same first m digits. Their digit prefixes P(m) coincide, so the invariant gives b^m r-b^m s=r(m)-s(m), where r(m), s(m) are the m-th remainders started at r and s. The right side is less than q in absolute value, while b^m |r-s| is at least b^m>=q unless r=s. The digits from position k are the digits of long division started at r(k), so agreement on the window forces r(k)=p. For b=10, p=2, q=14 and m=1 the bound holds since 14/gcd(2,14)=7<=10, although 10<14, and the first digit returns exactly at the multiples of 6. The bound cannot be dropped: for b=10, p=3, q=17 and m=1, where 17/gcd(3,17)=17>10, the expansion 3/17=0.1764705882352941... has d(15)=d(0)=1, although 10 has order 16 modulo 17. The hypothesis p<q cannot be dropped either: for b=10, p=8, q=7 and m=1 the bound 7/gcd(8,7)=7<=10 holds and the order 6 of 10 modulo 7 divides 6, but by direct computation d(6)=1 differs from d(0)=11.

In base 10 with p=1 and q=7, the remainders 1,3,2,6,4,5 and the digits 1,4,2,8,5,7 both have least period 6, the order of 10 modulo 7. Since 10>=7, the first digit alone detects the periods: it returns exactly at the multiples of 6.

For base ten the classical statement is that a fraction in lowest terms whose denominator is prime to 10 has decimal period equal to the multiplicative order of 10 modulo the denominator; the cited MathWorld entry states the general period after removing the factors 2 and 5 from the denominator. The arbitrary base, the unreduced numerator through q/gcd(p,q), the order-zero boundary for purely periodic streams and the finite digit window are proved here for the recursively generated long-division state. The period in the MathWorld entry is the eventual period of the expansion, whereas the statements here concern pure periods of the streams from position 0: for 1/6=0.1666... the entry gives period 1, while here ord=0 and the streams have no positive pure period. Eventual periods and preperiods are not formalized here. No novelty claim is made.

## References

- Truth anchor: `D5/S3/Arith/RepeatingDecimal/RepeatingDecimalPeriodOrder.digit_periodic_iff`
- Truth anchor: `D5/S3/Arith/RepeatingDecimal/RepeatingDecimalPeriodOrder.digit_window_iff`
- Truth anchor: `D5/S3/Arith/RepeatingDecimal/RepeatingDecimalPeriodOrder.remainder_periodic_iff`
- Dependency: [D5/S3/Arith/RepeatingDecimal/RepeatingDecimalQuotient](RepeatingDecimalQuotient.md)
