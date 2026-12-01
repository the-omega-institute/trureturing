"""Ball calculations for the even Weil form on an interval of length log(9)."""

import argparse
import os

for variable in (
    "OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS",
    "VECLIB_MAXIMUM_THREADS", "BLIS_NUM_THREADS",
):
    os.environ[variable] = "1"

from flint import acb, arb, arb_mat, ctx, __version__ as flint_version


SHIFTS = ((2, 2), (3, 3), (4, 2), (5, 5), (7, 7), (8, 2))


class Weil:
    def __init__(self, largest):
        self.pi = arb.pi()
        self.T = arb(9).log()
        self.step = 2 * self.pi / self.T
        self.normal = (2 / self.T).sqrt()
        self.shifts = [(arb(n).log(), arb(p).log()/arb(n).sqrt()) for n, p in SHIFTS]
        self.W = sum(w for _, w in self.shifts)
        assert self.shifts[3][1] > self.shifts[0][1]
        self.modes = [self.mode(i) for i in range(largest + 1)]

    def mode(self, i):
        k = self.step * i
        x = k * k
        a = arb(1)/4
        z = acb(a, k/2)
        psi = z.digamma()
        trigamma = z.polygamma(1).real
        m = psi.real - self.pi.log()
        sines = [(k*s).sin_cos() for s, _ in self.shifts]
        shift_sine = sum(w*ss for (_, w), (ss, _) in zip(self.shifts, sines))
        if i == 0:
            normal = 1/self.T.sqrt()
            U = trigamma/4
            diag_arch = U
            diag_shift = sum(w*(self.T-s) for s, w in self.shifts)
        else:
            normal = self.normal
            U = psi.imag/(2*k)
            diag_arch = U/2 + trigamma/8
            diag_shift = sum(
                w*((self.T-s)*cc-ss/k)/2
                for (s, w), (ss, cc) in zip(self.shifts, sines)
            )

        # e^(-bT) is exactly 1/(3*81^r). Each omitted summand in
        # either correction is bounded by 4/(3*81^r) since b >= 1/2.
        count = 32
        weight = arb(1)/3
        for r in range(count):
            b = arb(4*r+1)/2
            b2 = b*b
            denominator = b2+x
            term = weight/denominator
            U -= term
            diag_arch -= term*b2/denominator
            weight /= 81
        omitted = arb(0, 4*weight*81/80)
        U += omitted
        diag_arch += omitted

        h = x*U + k*shift_sine
        pole = 1/(a+x)
        diag = m + 2*normal*normal*(diag_arch + pole*pole/3 - diag_shift)
        return x, normal, h, pole, diag, m-self.W

    def entry(self, i, j):
        x, c, h, p, diagonal, _ = self.modes[i]
        if i == j:
            return diagonal
        y, d, t, q, _, _ = self.modes[j]
        # Factor k_i^2-k_j^2 using exact integer indices.
        return 2*c*d*((h-t)/(self.step**2*((i-j)*(i+j))) + p*q/3)

    def block(self, start, end, left, right):
        return arb_mat(end-start, right-left, [
            self.entry(i, j) for i in range(start, end) for j in range(left, right)
        ])

    def moment_far_penalty(self, v, L, order):
        M, N = v.nrows(), v.ncols()
        assert L >= 2*M and order > 0
        kL = self.step*L
        gL = self.modes[L][-1]
        assert gL > 0
        ratio = (arb(M-1)/L)**2
        cstar = self.pi/2 + 2*self.W + 2/kL
        first = [c for _, c, _, _, _, _ in self.modes[:M]]
        second = [-2*c*h/kL for _, c, h, _, _, _ in self.modes[:M]]
        powers = [(arb(i)/L)**2 for i in range(M)]
        pole = [2*c*p/(3*kL) for _, c, _, p, _, _ in self.modes[:M]]
        pole_power = -1/(4*kL**2)
        assert abs(pole_power) < ratio

        def normalized_sum(p):
            # Sum of (L/j)^p, j >= L, bounded by the integral from L-1.
            return arb(L)**p/((p-1)*(L-1)**(p-1))

        def gram(coefficients):
            row = arb_mat(1, M, coefficients)*v
            return row.transpose()*row

        penalty = arb_mat(N, N)
        weight = 1/(1-ratio)
        for h in range(order):
            penalty += weight*(
                cstar**2*normalized_sum(2+4*h)*gram(first)
                + normalized_sum(4+4*h)*gram([x+y for x, y in zip(second, pole)])
            )
            first = [c*s for c, s in zip(first, powers)]
            second = [c*s for c, s in zip(second, powers)]
            pole = [p*pole_power for p in pole]
            weight /= ratio

        error_norm_sq = sum(
            (c*(cstar+(2*abs(h)+2*p/3)/kL))**2
            for _, c, h, p, _, _ in self.modes[:M]
        )
        penalty += (ratio**order/(1-ratio))**2*normalized_sum(2+4*order)*(
            error_norm_sq*(v.transpose()*v)
        )
        return (6/(self.T*gL*kL**2))*penalty

    def far_penalty(self, v, L):
        M, N = v.nrows(), v.ncols()
        assert L >= 2*M
        kL = self.step*L
        gL = self.modes[L][-1]
        assert gL > 0
        cstar = self.pi/2 + 2*self.W + 2/kL
        first, second = [], []
        dstar = arb(0)
        for x, c, h, pole, _, _ in self.modes[:M]:
            first.append(c)
            second.append(c*(2*pole/3 - 2*h))
            di = (self.pi/2 + 4*self.W + 2/kL)*x + pole/(6*kL)
            dstar += (c*di)**2
        ell0 = arb_mat(1, M, first)*v
        ell1 = arb_mat(1, M, second)*v

        def J(p):
            return 1/(self.step**p*(p-1)*(L-1)**(p-1))

        return (6/(self.T*gL))*(
            (cstar**2*J(2))*(ell0.transpose()*ell0)
            + J(4)*(ell1.transpose()*ell1)
            + (dstar*J(6))*(v.transpose()*v)
        )


def graph(weil, N, M):
    head = weil.block(0, N, 0, N)
    cross = weil.block(N, M, 0, N)
    complement = weil.block(N, M, N, M)
    # The midpoint is an exact dyadic matrix. Any such trial solve is
    # valid provided the residual on its buffered rows is included.
    y = complement.solve(cross, algorithm="approx").mid()
    v = arb_mat(M, N, [
        int(i == j) if i < N else -y[i-N, j]
        for i in range(M) for j in range(N)
    ])
    correction = cross.transpose()*y
    upper = head-correction-correction.transpose()+y.transpose()*complement*y
    return v, upper


def residual_penalty(weil, v, start, end):
    N, M = v.ncols(), v.nrows()
    total = arb_mat(N, N)
    for lo in range(start, end, 64):
        hi = min(lo+64, end)
        entries = weil.block(lo, hi, 0, M)
        weighted = arb_mat(hi-lo, M, [
            entries[i, j]/weil.modes[lo+i][-1].sqrt()
            for i in range(hi-lo) for j in range(M)
        ])
        residual = weighted*v
        total += residual.transpose()*residual
    return total


def ball_inertia(matrix):
    """Symmetric elimination with diagonal pivoting, by congruence."""
    n = matrix.nrows()
    rows = [[matrix[i, j] for j in range(n)] for i in range(n)]
    pivots = []
    permutation = list(range(n))
    for k in range(n):
        pivot = max(range(k, n), key=lambda i: rows[i][i].abs_upper())
        if pivot != k:
            rows[pivot], rows[k] = rows[k], rows[pivot]
            permutation[pivot], permutation[k] = permutation[k], permutation[pivot]
            for row in rows:
                row[pivot], row[k] = row[k], row[pivot]
        d = rows[k][k]
        if d.contains(0):
            break
        pivots.append(d)
        for i in range(k+1, n):
            t = rows[i][k]/d
            for j in range(i, n):
                val = rows[i][j]-t*rows[k][j]
                rows[i][j] = val
                rows[j][i] = val
    return pivots, permutation


def print_inertia(label, matrix):
    pivots, _ = ball_inertia(matrix)
    n = matrix.nrows()
    print(label, "positive", sum(d > 0 for d in pivots),
          "negative", sum(d < 0 for d in pivots),
          "unresolved", n-len(pivots),
          "last/failing-scale pivots", [p.str(8) for p in pivots[-8:]], flush=True)
    return pivots


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--head", type=int, default=64)
    parser.add_argument("--buffers", type=int, nargs="+", default=[384])
    parser.add_argument("--cutoff", type=int, default=4096)
    parser.add_argument("--order", type=int, default=20)
    parser.add_argument("--compare", action="store_true")
    parser.add_argument("--margin", default="1e-40")
    parser.add_argument("--bits", type=int, default=224)
    args = parser.parse_args()
    ctx.prec = args.bits
    ctx.threads = 1
    N, L = args.head, args.cutoff
    assert 0 < N < min(args.buffers)
    assert L >= 2*max(args.buffers)
    weil = Weil(L)
    assert weil.modes[N][-1] > 0
    print("python-flint", flint_version, "Arb precision", ctx.prec, "threads", ctx.threads, "N", N, "L", L, "g_N", weil.modes[N][-1].str(10),
          "W_*", weil.W.str(12), flush=True)
    for M in args.buffers:
        print("M", M, flush=True)
        v, upper = graph(weil, N, M)
        if args.compare:
            print_inertia("  U", upper)
        partial = upper-residual_penalty(weil, v, N, L)
        if args.compare:
            print_inertia("  partial", partial)
            print_inertia("  supplied far majorant", partial-weil.far_penalty(v, L))
        lower = partial-weil.moment_far_penalty(v, L, args.order)
        margin = arb(args.margin)
        shifted = arb_mat(N, N, [
            lower[i, j]-margin if i == j else lower[i, j]
            for i in range(N) for j in range(N)
        ])
        pivots = print_inertia("  complete with moment majorant minus margin I", shifted)
        if len(pivots) == N and all(d > 0 for d in pivots):
            least = min(d.lower() for d in pivots)
            print("CERTIFIED LOWER MATRIX > margin I", args.margin,
                  "minimum verified pivot lower endpoint", least.str(18), flush=True)
        else:
            raise SystemExit("Certificate did not verify at the selected parameters")


if __name__ == "__main__":
    main()
