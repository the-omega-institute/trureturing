# Fourth-harmonic cancellation on a rational circle

## Abstract

For a rational direction panel with vanishing fourth harmonic, the total multiplicity is divisible by 2304, and 2304 is the least positive total.

**Theorem 1.1 (Sharp divisibility of the total multiplicity).**

$$H_{w}=0, K_{w}=0\Rightarrow 2304\mid N,\quad 1054+625+625=2304$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Congruence/RationalTangentPanel.sharp_panel_size` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix any positive integral radius r. For each of finitely many indices choose integer coordinates (a,b) satisfying a²+b²=r² and a natural multiplicity w. Its rational unit direction is (a/r,b/r). The frequency-four harmonic has integral numerator H+iK=(a+ib)⁴. Write H_w and K_w for the weighted sums of H and K. If both vanish, the total multiplicity N is divisible by 2304. Zero weights, repeated coordinates and N=0 are allowed. Clearing the finitely many rational denominators gives one common radius.

At radius 5 take (5,0), (3,4) and (3,−4) with multiplicities 1054, 625 and 625. Their fourth powers have real parts 625, −527 and −527 and imaginary parts 0, −336 and 336, respectively. Both weighted sums are zero and the counts add to 2304. Thus 2304 is the smallest positive total.

When r is coprime to 6, the Pythagorean identity gives 12 dividing ab and a²−b² odd. Put u=ab/12. Since u(u−1) is even, the identities r⁴−H=8(ab)² and K=4ab(a²−b²) imply r⁴−H−24K is a multiple of 2304. Summing with the multiplicities and cancelling r⁴ gives the divisibility of N. If 2 or 3 divides r, the circle equation forces the same prime to divide both coordinates at every site. Dividing the coordinates and radius by this prime scales each fourth power by its inverse fourth power and preserves the vanishing sums. Descent on the positive radius reaches the coprime case.

## References

- Truth anchor: `D5/S3/Arith/Congruence/RationalTangentPanel.sharp_panel_size`
