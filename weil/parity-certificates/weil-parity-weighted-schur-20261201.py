"""Ball certificates for the two reflection parities of the Weil form."""

import argparse
from bisect import bisect_right
import os
from fractions import Fraction
from math import isqrt

for variable in (
    "OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS",
    "VECLIB_MAXIMUM_THREADS", "BLIS_NUM_THREADS",
):
    os.environ[variable] = "1"

from flint import acb, arb, arb_mat, ctx, __version__ as flint_version


def prime_powers(cutoff):
    """Enumerate (prime power, prime) below the open right endpoint."""
    result = []
    for p in range(2, cutoff):
        if any(p % candidate == 0 for candidate in range(2, isqrt(p) + 1)):
            continue
        power = p
        while power < cutoff:
            result.append((power, p))
            power *= p
    return sorted(result)


def step_shift(cutoff, powers, weights, points, values):
    """Evaluate the positive shift operator on one step function."""
    first, last = Fraction(1), Fraction(cutoff)
    boundaries = {first, last}
    for n, _ in powers:
        for x in points:
            if first < x * n < last:
                boundaries.add(x * n)
            if first < x / n < last:
                boundaries.add(x / n)
    cells = sorted(boundaries)
    next_values = []
    for left, right in zip(cells, cells[1:]):
        z = (left + right) / 2
        value = arb(0)
        for (n, _), w in zip(powers, weights):
            if z / n > first:
                value += w * values[bisect_right(points, z / n) - 1]
            if z * n < last:
                value += w * values[bisect_right(points, z * n) - 1]
        next_values.append(value)
    return cells, next_values


def prime_norm_upper(cutoff, powers, weights, steps):
    """Use the weighted Schur test, with weights given by shift iterates."""
    points = [Fraction(1), Fraction(cutoff)]
    values = [arb(1)]
    upper = None
    for exponent in range(1, steps + 1):
        cells, next_values = step_shift(cutoff, powers, weights, points, values)
        row_upper = max(value.upper() for value in next_values)
        if row_upper == 0:
            return row_upper, len(next_values)
        power_bound = row_upper.root(exponent).upper()
        if upper is None:
            upper = power_bound
        else:
            upper = min(upper, power_bound)

        if all(value > 0 for value in values):
            union = sorted(set(points).union(cells))
            ratios = []
            for left, right in zip(union, union[1:]):
                z = (left + right) / 2
                previous = values[bisect_right(points, z) - 1]
                current = next_values[bisect_right(cells, z) - 1]
                ratios.append((current / previous).upper())
            upper = min(upper, max(ratios))
        points, values = cells, next_values
    return upper, len(values)


class Weil:
    def __init__(self, largest, cutoff, head, odd, prime_steps=1):
        self.pi = arb.pi()
        self.cutoff = cutoff
        self.odd = odd
        self.offset = arb(1)/2 if odd else arb(0)
        self.exponential_mass = 1/(arb(cutoff).sqrt()*(1-arb(cutoff)**-2))
        self.T = arb(cutoff).log()
        self.pole_factor = -(self.T/4).cosh()**2 if odd else (self.T/4).sinh()**2
        self.pole_tail = (
            4*abs(self.pole_factor)/(3*self.T)
            * (self.T/(2*self.pi))**4/(head-arb(1)/2)**3 if odd else arb(0)
        )
        self.step = 2 * self.pi / self.T
        self.normal = (2 / self.T).sqrt()
        shift_powers = prime_powers(cutoff)
        self.shifts = [
            (arb(n).log(), arb(p).log()/arb(n).sqrt()) for n, p in shift_powers
        ]
        weights = [w for _, w in self.shifts]
        self.W = sum(weights, arb(0))
        self.prime_bound, self.prime_cells = prime_norm_upper(cutoff, shift_powers, weights, prime_steps)
        self.modes = [self.mode(i) for i in range(largest + 1)]

    def mode(self, i):
        k = self.step * (i+self.offset)
        x = k * k
        a = arb(1)/4
        z = acb(a, k/2)
        psi = z.digamma()
        trigamma = z.polygamma(1).real
        m = psi.real - self.pi.log()
        sines = [(k*s).sin_cos() for s, _ in self.shifts]
        shift_sine = sum(w*ss for (_, w), (ss, _) in zip(self.shifts, sines))
        if i == 0 and not self.odd:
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

        # e^(-bT) is cutoff^(-1/2) times cutoff^(-2r).
        # Each omitted summand has size at most four times this weight.
        count = 40
        weight = 1/arb(self.cutoff).sqrt()
        ratio = arb(self.cutoff)**2
        for r in range(count):
            b = arb(4*r+1)/2
            b2 = b*b
            denominator = b2+x
            term = weight/denominator
            U += term if self.odd else -term
            diag_arch += (term if self.odd else -term)*b2/denominator
            weight /= ratio
        omitted = arb(0, 4*weight*ratio/(ratio-1))
        U += omitted
        diag_arch += omitted

        h = x*U + k*shift_sine
        pole = 1/(a+x)
        diag = m + 2*normal*normal*(diag_arch + self.pole_factor*pole*pole - diag_shift)
        return x, normal, h, pole, diag, m-self.prime_bound-self.pole_tail

    def entry(self, i, j):
        x, c, h, p, diagonal, _ = self.modes[i]
        if i == j:
            return diagonal
        y, d, t, q, _, _ = self.modes[j]
        # Factor k_i^2-k_j^2 using exact integer indices.
        return 2*c*d*((h-t)/(self.step**2*((i-j)*(i+j+int(self.odd)))) + self.pole_factor*p*q)

    def block(self, start, end, left, right):
        return arb_mat(end-start, right-left, [
            self.entry(i, j) for i in range(start, end) for j in range(left, right)
        ])

    def moment_far_penalty(self, v, L, order):
        M, N = v.nrows(), v.ncols()
        assert L >= 2*M and order > 0
        kL = self.step*(L+self.offset)
        gL = self.modes[L][-1]
        assert gL > 0
        ratio = ((M-1+self.offset)/(L+self.offset))**2
        cstar = self.pi/2 + 2*self.W + 2*(1+self.exponential_mass)/kL
        first = [c for _, c, _, _, _, _ in self.modes[:M]]
        second = [-2*c*h/kL for _, c, h, _, _, _ in self.modes[:M]]
        powers = [((i+self.offset)/(L+self.offset))**2 for i in range(M)]
        pole = [2*self.pole_factor*c*p/kL for _, c, _, p, _, _ in self.modes[:M]]
        pole_power = -1/(4*kL**2)
        assert abs(pole_power) < ratio

        def normalized_sum(p):
            # Sum of (L/j)^p, j >= L, bounded by the integral from L-1.
            return (L+self.offset)**p/((p-1)*(L+self.offset-1)**(p-1))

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
            (c*(cstar+(2*abs(h)+2*abs(self.pole_factor)*p)/kL))**2
            for _, c, h, p, _, _ in self.modes[:M]
        )
        penalty += (ratio**order/(1-ratio))**2*normalized_sum(2+4*order)*(
            error_norm_sq*(v.transpose()*v)
        )
        return (6/(self.T*gL*kL**2))*penalty

    def far_penalty(self, v, L):
        M, N = v.nrows(), v.ncols()
        assert L >= 2*M
        kL = self.step*(L+self.offset)
        gL = self.modes[L][-1]
        assert gL > 0
        cstar = self.pi/2 + 2*self.W + 2*(1+self.exponential_mass)/kL
        first, second = [], []
        dstar = arb(0)
        for x, c, h, pole, _, _ in self.modes[:M]:
            first.append(c)
            second.append(c*(2*self.pole_factor*pole - 2*h))
            di = (self.pi/2 + 4*self.W + 2*(1+self.exponential_mass)/kL)*x + abs(self.pole_factor)*pole/(2*kL)
            dstar += (c*di)**2
        ell0 = arb_mat(1, M, first)*v
        ell1 = arb_mat(1, M, second)*v

        def J(p):
            return 1/(self.step**p*(p-1)*(L+self.offset-1)**(p-1))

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
    parser.add_argument("--odd", action="store_true")
    parser.add_argument("--support", type=int, default=9)
    parser.add_argument("--head", type=int, default=64)
    parser.add_argument("--prime-steps", type=int, default=1)
    parser.add_argument("--buffers", type=int, nargs="+", default=[384])
    parser.add_argument("--cutoff", type=int, default=4096)
    parser.add_argument("--order", type=int, default=20)
    parser.add_argument("--compare", action="store_true")
    parser.add_argument("--margin", default="1e-40")
    parser.add_argument("--bits", type=int, default=224)
    args = parser.parse_args()
    assert args.support >= 2 and args.prime_steps >= 1
    ctx.prec = args.bits
    ctx.threads = 1
    N, L = args.head, args.cutoff
    assert 0 < N < min(args.buffers)
    assert L >= 2*max(args.buffers)
    weil = Weil(L, args.support, N, args.odd, args.prime_steps)
    assert weil.modes[N][-1] > 0
    print("python-flint", flint_version, "Arb precision", ctx.prec, "threads", ctx.threads, "N", N, "L", L, "g_N", weil.modes[N][-1].str(10),
          "prime norm upper", weil.prime_bound.str(12), "cells", weil.prime_cells,
          "sum of shift weights", weil.W.str(12), flush=True)
    for M in args.buffers:
        print("M", M, flush=True)
        v, upper = graph(weil, N, M)
        if args.compare:
            print_inertia("  U", upper)
        finite_penalty = residual_penalty(weil, v, N, L)
        partial = upper-finite_penalty
        if args.compare:
            print_inertia("  partial", partial)
            print_inertia("  supplied far majorant", partial-weil.far_penalty(v, L))
        infinite_penalty = weil.moment_far_penalty(v, L, args.order)
        lower = partial-infinite_penalty
        margin = arb(args.margin)
        shifted = arb_mat(N, N, [
            lower[i, j]-margin if i == j else lower[i, j]
            for i in range(N) for j in range(N)
        ])
        pivots = print_inertia("  complete with moment majorant minus margin I", shifted)
        if len(pivots) == N and all(d > 0 for d in pivots):
            least = min(d.lower() for d in pivots)
            y_norm_sq = sum(v[i, j]**2 for i in range(N, M) for j in range(N))
            z_norm_sq = sum(finite_penalty[i, i]+infinite_penalty[i, i]
                            for i in range(N)) / weil.modes[N][-1]
            full_constant = 1+4*(y_norm_sq+z_norm_sq)
            assert full_constant > 0
            full_margin = min((margin/full_constant).lower(), (weil.modes[N][-1]/2).lower())
            assert full_margin > 0
            print("Full L2 coercivity", full_margin.str(18),
                  "using norm comparison", full_constant.str(12), flush=True)
            print("CERTIFIED LOWER MATRIX > margin I", args.margin,
                  "minimum verified pivot lower endpoint", least.str(18), flush=True)
        else:
            raise SystemExit("Certificate did not verify at the selected parameters")


if __name__ == "__main__":
    main()
