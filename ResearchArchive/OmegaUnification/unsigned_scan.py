"""Unsigned recovery on a positive 18-slot log grid. Computer-assisted proof.

Let y,h > 0. Put a_k = log(p)/sqrt(p^e) when exp(y+k*h) = p^e
for prime p and positive integer e, and zero otherwise. For 0 <= i <= 17
let S_i = sum_k (-1)^k |i-k| a_k (18 times the arithmetic reading).
Claim: equality of |S_i| at every i for two such grids implies equality
of the a_k at every k. This does not assert equality of grid parameters.

1. At each i choose a sign relating the two real scans. The real logarithms
of distinct primes are rationally independent by unique factorization.
By Baker's linear independence theorem for logarithms of algebraic numbers
they are linearly independent over the algebraic numbers. All multipliers
here are algebraic, so the signed equality holds separately at each p.
For e=2n+r, r in {0,1}, the multiplier is p^(-n) times p^(-r/2).
Independence of 1 and 1/sqrt(p) over Q separates the two parities too.

2. Fix p,r. If present, the contributing slots form a singleton or a full
residue class modulo d in [0,17]. Indeed (y+k*h)/log(p) must belong to
r+2Z, and positivity makes every such value a positive exponent. Given
one solution, the differences of solutions on the integer line form the
subgroup of l with l*h/log(p) in 2Z. For two or more hits its positive
generator d is at most 17. Write j for the last hit and n_max for its n.
Multiplying the component scans by p^n_max gives signed integer rows
R_i = sum_m (-1)^(j-md) |i-(j-md)| q^m, q = p^(d*h/(2 log(p))),
with m=0,...,floor(j/d). Here q is a positive power of p. For a singleton
only m=0 occurs. At any neighbor of j the row is a unit modulo p.
Thus the component cannot equal an empty one, and n_max must agree on
both sides (otherwise clearing denominators forces all entries on one
side divisible by p). We now compare absolute integer rows.

3. Let M be the first power of p greater than 34. Call singletons and
q >= M large. Modulo M a large signed row is (-1)^j |i-j|. Folding each
residue to min(r,M-r) therefore gives the singleton distance vector.
For two large rows with identical absolute values this determines j.
Away from j their signs must also agree since 0 < 2|i-j| < M. Their
difference is supported at j. To see it vanishes there too, extend any
signed row by R_(-1)=R_0+(R_0+R_17)/17 and analogously at 18 using R_17.
This is the distance formula at these two outside slots by linearity.
The centered second difference at k equals twice the signed coefficient
at k. At j those coefficients already agree. A difference supported at
j has second difference there equal to -2 times its value for interior j
and -16/17 times its value at either endpoint. Hence it vanishes. Taking
all second differences recovers the coefficients.

4. Only p <= 34 can have small rows. For each such prime the exact checks
below verify pairwise distinct absolute vectors for all small parameters
and exclude folded residues equal to any singleton. Thus small versus
large cannot collide. For N=18 the first M works in every case, with
1458 small parameter tuples total. The checks allow all powers q below M
without restricting n_max, hence impose no bound on actual grid heights.
Together the recovered parity components give the claimed equality.

Consequence under RH via NativeSlotFreePhase.grid: arbitrary independent
azimuths give vanishing normalized squared half-chords in every channel
iff the atoms agree and each nonzero arithmetic reading has relative
cosine tending to 1. Zero readings allow arbitrary angles. This uses the
external Baker theorem and the finite calculation, not a Lean certificate.
"""
N = 18
slots = range(N)


def scan(j, step, length, q):
    return tuple(abs(sum((-1)**k * abs(i-k) * q**m
                         for m in range(length)
                         for k in [j-m*step])) for i in slots)


def shapes(q):
    for j in slots:
        for step in range(1, j+1):
            if j + step < N:
                continue
            yield (j, step, j//step+1, q)


def residue(row, modulus):
    return tuple(min(x % modulus, (-x) % modulus) for x in row)


def check(p):
    powers = []
    modulus = p
    while modulus <= 2*(N-1):
        powers.append(modulus)
        modulus *= p
    singletons = {scan(j, 1, 1, 1) for j in slots}
    small = {}
    for q in powers:
        for params in shapes(q):
            row = scan(*params)
            if row in small or row in singletons:
                raise ValueError(params, row, small.get(row))
            small[row] = params
    for row, params in small.items():
        if residue(row, modulus) in singletons:
            raise ArithmeticError(p, params)
    return modulus, len(small)


if __name__ == "__main__":
    for prime in range(2, 2*(N-1)+1):
        if all(prime % d for d in range(2, prime)):
            print(prime, *check(prime))
