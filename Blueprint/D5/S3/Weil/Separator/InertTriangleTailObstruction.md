# A prime square and positive triangular reconstruction

## Abstract

Positive triangular reconstruction has a native source obstruction after all square dilations.

**Theorem 1.1 (Complete repair of a single prime-square sample).**

$$\forall p \in \operatorname{Nat}\left(\right), f \in \operatorname{WeilTestFunction}\left(\right), B \in \operatorname{Real}\left(\right),\; \operatorname{Prime}\left(p\right) \Rightarrow \left(\left(\forall n \in \operatorname{Nat}\left(\right),\; 2 \le n \Rightarrow \operatorname{nativePrimeWeight}\left(f, n\right) = \operatorname{ite}\left(n = p^{2}, B, 0\right)\right) \Rightarrow \left(\forall n \in \operatorname{Nat}\left(\right),\; 2 \le n \Rightarrow \operatorname{squareRepair}\left(f, n\right) = \operatorname{ite}\left(n = p^{2}, B, 0\right) + \operatorname{ite}\left(n = p, B, 0\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Weil/Separator/InertTriangleTailObstruction.repair_samples` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the native samples vanish off p² for prime p, the complete square repair has the same weight exactly at p² and p, for integer addresses n≥2. The only solutions of n^(2^j)=p² in this range are (n,j)=(p²,0) and (p,1). This source-transport helper is used by the native majorant stability theorem.

**Theorem 1.2 (A quantitative obstruction beyond a fixed head).**

$$\forall p \in \operatorname{Nat}\left(\right), q \in \operatorname{Nat}\left(\right), N \in \operatorname{Nat}\left(\right),\; \operatorname{Prime}\left(p\right) \Rightarrow \left(2 \le q \Rightarrow \left(q < p \Rightarrow \left(N < q \Rightarrow \left(\exists f \in \operatorname{WeilTestFunction}\left(\right), m \in \operatorname{Real}\left(\right),\; 0 < m \land \left(\left(\forall x \in \operatorname{Real}\left(\right),\; \operatorname{im}\left(f\left(x\right)\right) = 0 \land 0 \le \operatorname{re}\left(f\left(x\right)\right)\right) \land \left(\left(\forall n \in \operatorname{Nat}\left(\right),\; 2 \le n \Rightarrow \operatorname{nativePrimeWeight}\left(f, n\right) = \operatorname{ite}\left(n = p^{2}, \frac{m}{p}, 0\right)\right) \land \left(\operatorname{squareRepair}\left(f, q\right) = 0 \land \left(\operatorname{squareRepair}\left(f, p\right) = \frac{m}{p} \land \left(\forall k \in \operatorname{Nat}\left(\right), a \in \operatorname{Function}\left(\operatorname{Fin}\left(k\right), \operatorname{Real}\left(\right)\right), z \in \operatorname{Function}\left(\operatorname{Fin}\left(k\right), \operatorname{Real}\left(\right)\right),\; \left(\forall i \in \operatorname{Fin}\left(k\right),\; 0 \le a\left(i\right)\right) \Rightarrow \left(\left(\forall i \in \operatorname{Fin}\left(k\right),\; 0 < z\left(i\right)\right) \Rightarrow \left(\forall c \in \operatorname{Function}\left(\operatorname{Nat}\left(\right), \operatorname{Real}\left(\right)\right),\; \left(\forall n \in \operatorname{Nat}\left(\right),\; N < n \Rightarrow c\left(n\right) = 0\right) \Rightarrow \frac{m}{p + q} < \operatorname{max}\left(\operatorname{abs}\left(\operatorname{triangleMixture}\left(a, z, q\right) + c\left(q\right) - \operatorname{squareRepair}\left(f, q\right)\right), \operatorname{abs}\left(\operatorname{triangleMixture}\left(a, z, p\right) + c\left(p\right) - \operatorname{squareRepair}\left(f, p\right)\right)\right)\right)\right)\right)\right)\right)\right)\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Weil/Separator/InertTriangleTailObstruction.native_square_repair_triangle_tail_obstruction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a native even smooth compact complex test f, write w_f(n)=Re C_f(log n)/sqrt(n), where C_f(t)=integral f(x) conjugate(f(x-t)) dx. For integer n≥2, its complete square repair is U_f(n)=sum over j≥0 of w_f(n^(2^j)); compact support makes this sum finite. For positive scales z_i, V(n)=sum a_i max(1/n-1/z_i,0) is a positive triangular mixture when a_i≥0. The integer q need not be prime in the theorem.

Choose a nonzero nonnegative even smooth bump b of outer radius e=1/(4(p²+1)), and set f(x)=b(x-log p)+b(x+log p). Let m=integral b²>0. The two self-correlation peaks lie at zero; the cross peaks lie at ±2 log p. The logarithmic gap between unequal positive integers isolates exactly p² among all integer samples n≥2. Consequently w_f(n)=m/p at p² and is zero at every other such integer. The source is real and nonnegative everywhere.

Primality of p makes n^(2^j)=p² possible only at (n,j)=(p²,0) or (p,1). For n≥2 the infinite square repair therefore has only these two levels: U_f(q)=0 for 2≤q<p, while U_f(p)=m/p. This calculation preserves the square-root weight in the original native prime functional.

Every triangular generator satisfies p T_z(p)≤q T_z(q), since n T_z(n)=max(1-n/z,0) decreases with n. Nonnegative finite sums preserve this ordering. If δ bounds the two sample errors, then V(q)≤δ and V(p)≥m/p-δ, hence m≤(p+q)δ. A correction vanishing above N<q changes neither sample. If V(p)>0, at least one active generator has finite scale z>p and satisfies the strict ordering p T_z(p)<q T_z(q); the finite mixture inherits it. If V(p)=0, its error is at least m/p. Thus every finite mixture has error strictly larger than m/(p+q). This constant is the sharp infimum approached by a single suitably weighted generator as its scale tends to infinity.

The original prime-square summand has value 2 log(p)m/p, using Λ(p²)=log p and the two equal signed-log evaluations. Under an inert-prime coefficient λ(p)=2 log p in the allowed residue class, the repaired value λ(p)U_f(p) is the same 2 log(p)m/p. This arithmetic interpretation is distinct from the formal source and cone theorem. No assertion of universal inert-prime availability, full explicit-formula transport, or positivity of the complete Weil form is included. The obstruction restricts positive triangular reconstruction. The head correction may depend on f, while remaining supported on n≤N<q. Mixtures with signed coefficients or corrections whose support reaches q fall outside the theorem.

## References

- Truth anchor: `D5/S3/Weil/Separator/InertTriangleTailObstruction.native_square_repair_triangle_tail_obstruction`
- Truth anchor: `D5/S3/Weil/Separator/InertTriangleTailObstruction.repair_samples`
- Dependency: [D5/S3/Weil/InterpolationJets/QuantitativeEvenSeed](../InterpolationJets/QuantitativeEvenSeed.md)
- Dependency: [D5/S3/Weil/Separator/SparsePrimeLocalization](SparsePrimeLocalization.md)
