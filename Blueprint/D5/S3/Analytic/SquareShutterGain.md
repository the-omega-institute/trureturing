# Sharp recovery of speed at four square-number times

An unknown signed position moves affinely. We observe only its magnitude, and the sample labels are discarded. Fix the times $0,1,4,9$. If a permutation matches two unsigned sample vectors within $E$ in every coordinate, their nonnegative speeds differ by at most $2E$. For the unit-duration schedule $0,1/9,4/9,1$, the optimal multiplier is $18$. Both statements apply to the increasing-order match, including repeated observations.

Suppose that $h\ge k\ge0$. For each pair of matched readings choose $s_i\in\{-1,1\}$ such that the signed residual has absolute value equal to the absolute difference of the magnitudes. For two indices sharing the same sign, subtract the residuals to obtain
$$h(T_j-T_i)-ks_i(T_{p(j)}-T_{p(i)})\le 2E.$$
For each of the 24 permutations and 16 sign patterns the proof checks two directed pairs with integer weights summing to 30. Their combined coefficients $A,B$ satisfy $A\ge30$ and $A+B\ge0$. Thus
$$30(h-k)\le Ah+Bk\le 60E.$$
For 377 patterns a single pair suffices. Each of the other seven uses two. Applying the same argument in reversed order handles $h\le k$.

For the tracks $-17/2+2t$ and $-10+t$ the two sorted magnitude vectors are $(1,13,17,19)/2$ and $(1,6,9,10)$. All four discrepancies are exactly $1/2$, while the speeds differ by one. On the unit interval use the same starts and speeds $18$ and $9$ to obtain exactly the same readings. Any constant $C$ bounding the speed difference by $CE$ on that schedule must therefore satisfy $C\ge18$. A common positive rescaling of both tracks preserves attainment under any prescribed positive angular cap.
