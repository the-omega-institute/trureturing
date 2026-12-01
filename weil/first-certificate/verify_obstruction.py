"""Verify a dyadic direction for the exact finite-solve Schur estimate."""

from buffered_weil import Weil, arb, arb_mat, ctx


# Coordinates in the orthonormal e_i basis. Divide each numerator by 2^56.
NUMERATORS = [
    0, -48415954853534130, 0, 0, 72057594037927936, 4261833040039188,
    0, -14747797087844228, -17395104695298425, -7892020017158822,
    9460197393463196, 1569987474475369, 1608356565214246,
    -247357063568841, -151585640928556, -31080650550288,
    -64238989694852, -4351372575583, -5295600153526, -2722109476214,
    -557876041434, -92157200300, -256124105291, -26000132616,
    -14932921684, -5790104787, -4279642694, 345943069, 158812423,
    402145790, -582731173, -736328235, -896000103, -1379016651,
    -2865172618, -2055959869, -1988647024, -1484736700, -2612809940,
    -376780114, -975702871, -811788337, -576302800, -170338040,
    335272996, 413969520, 1158789863, 708070762, -332497388, 470484552,
    868232736, 521447777, 1665602810, 1471936947, 2393953122,
    981476413, 1854309906, 1578862539, 1172194982, 1528225697,
    4549954416, 1428624798, 1846429599, 1901163768,
]


def main():
    ctx.prec = 224
    ctx.threads = 1
    N, M, L = 64, 128, 512
    weil = Weil(L)
    assert len(NUMERATORS) == N and weil.modes[N][-1] > 0
    u = arb_mat([[arb(c)/2**56] for c in NUMERATORS])
    head = weil.block(0, N, 0, N)
    cross_u = weil.block(N, M, 0, N)*u
    complement = weil.block(N, M, N, M)
    y_u = complement.solve(cross_u)
    upper = (u.transpose()*head*u-cross_u.transpose()*y_u)[0, 0]
    v_u = arb_mat([[u[i, 0]] for i in range(N)] + [[-y_u[i, 0]] for i in range(M-N)])
    residual = weil.block(M, L, 0, M)*v_u
    penalty = sum(residual[i, 0]**2/weil.modes[M+i][-1] for i in range(L-M))
    partial_lower = upper-penalty
    assert arb("-2.267e-14") < partial_lower < arb("-2.266e-14")
    print("Arb bits", ctx.prec, "N", N, "M", M, "L", L)
    print("Exact finite-solve U on the dyadic direction", upper.str(24))
    print("Positive residual penalty for modes 128 to 511", penalty.str(24))
    print("Partial-residual estimate on the dyadic direction", partial_lower.str(24))
    print("The infinite diagonal-residual estimate on this direction is < -2.266e-14.")


if __name__ == "__main__":
    main()
