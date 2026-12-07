---
bibkey: trureturing2026guefourmodes
authors: trureturing contributors
year: 2026
title: Effective weak- and strong-noise positivity for four-mode GUE crosstalk
doi: null
url: https://github.com/the-omega-institute/trureturing
claim: Every four-mode adjoint-tower multiplier is positive on the two explicit weak- and strong-noise intervals.
strata_touched:
  - D5/S3/Quantum/Tomography/InformationalCompletenessEquivalence
license: repository-original
triage: anchor
---

# Effective weak- and strong-noise positivity for four-mode GUE crosstalk

This note uses the character, wrapped-density, HCIZ and partial Poisson formulas developed for Proposition 6. [GUE crosstalk and reconstruction](baumannkiskoltaivattay2026guecrosstalk.md) · [Source §V.2](https://arxiv.org/html/2612.03989v1#S5.SS2)

In the variance-one model, at four modes every rank $k≥0$ has a strictly positive multiplier on $0≤x=σ²≤1/512$ and on $x≥3$. For fixed positive noise the earlier high-rank theorem still applies. The explicit bounds below are uniform in rank on the stated two strength ranges.

### Weak-noise estimates

#### Exact four-mode normalization

Set x=sigma^2, K=k+3/2, s(m)=||m||_1/2 on A_3=sum-zero Z^4,
B_k=(k+1)(k+2)/2 and H_k=binom(k+3,3). The numerator is

 N_k=dim(V_k)epsilon_k=sum_(s<=k) binom(k-s+2,2) Phi_x(m),
 dim(V_k)=B_k(H_k+H_(k-1)).

With f(z)=prod_(i<j)(z_i-z_j)^2 and L=sum partial_i^2,

 F(z)=sum_(j=0)^6 (-1)^j L^j f(z)/(2^j j!),
 Phi_x(m)=exp(-x||m||^2/2)F(sqrt(x)m)/288.

The coefficient l1 norm of f is <=2^12. Applying L repeatedly and
bounding its total derivative coefficient by d(d-1) at degree d gives

 ||F||_coeff,1 <=2^12 sum_(j=0)^6 12!/[(12-2j)!2^j j!]
                 =574062592 < 2^30 < 2^33.                 (1)

The exact coefficient norm is 23568. We only need the larger bound.
For complex w, |F(w)|<=2^33(1+||w||)^12.

Put M_j=(-1)^j sum_m s(m)^j Phi_x(m). The completed polynomial sum is

 C_k=[(k+1)(k+2)M_0+(2k+3)M_1+M_2]/2.                   (2)

The difference N_k=C_k-T_k is exact. M_0>0 by the positive wrapped
density and any lift with four distinct coordinates.

#### Quantitative winding bounds for M_1 and M_2

The density with respect to Lebesgue measure in three difference
coordinates is

 p_x(y)=x^(-15/2)Delta(y_1,y_2,y_3,0)^2 exp(-Q(y)/x)
                   /[576(2pi)^(3/2)],
 Q(y)=[sum y_i^2-(sum y_i)^2/4]/2 >= ||y||^2/8.

Let g_r be the Haar-periodized density slice with r free phases and
4-r phases zero. The Haar periodization multiplies p_x by (2pi)^3.
Pinned lifts must be distinct, or their summand vanishes identically.
The minimum pinned costs are E_1=4pi^2 for r=1 and E_2=pi^2 for r=2.
Their minimizing pinned integers are consecutive; all other pinned
costs have gaps at least 2pi^2/(4-r).

For every minimizing pinned tuple let mu be
its mean and u_i=y_i-mu. Define chi(u)=1 for |u|<=17/12, chi(u)=0 for
|u|>=3/2 and, in between,

 t=12|u|-17,
 chi(u)=1-126t^5+420t^6-540t^7+315t^8-70t^9.

It is even, C^4 and takes values in [0,1]. Define F_r as the sum of
minimizing pinned lift terms multiplied by prod chi(u_i), and let
R_r=g_r-F_r. These are torus functions, by periodizing their free
coordinates. The support of F_2 misses both coordinate axes, since its
center is pi and 3/2<pi; F_1 vanishes at zero because of its pinned
middle Vandermonde zero.

Write B=2^248. For every marked multiindex |alpha|<=4,

 ||partial^alpha R_r||_infty
       <=B x^-12 exp[-(E_r+1/2)/x],  0<x<=1.             (3)

Also, through order two,

 ||partial^alpha g_1||_infty
       <=B x^-12 exp(-4pi^2/x).                         (4)

Details giving explicit constants in (3). The free quadratic form is
(3/8)u^2 for r=1 and (3u_1^2-2u_1u_2+3u_2^2)/8 for r=2. If a
localization removes mass, some |u_i|>=17/12. The extra cost is
therefore at least 289/432, also in the r=2 case by minimizing over
the other coordinate. Nonminimal pinned tuples have larger gaps.
Since E_r<40, on every remainder term or derivative support,

 Q-E_r-1/2 >= Q/256 >= ||y||^2/2048.                    (5)

For the first inequality it suffices at the least allowed Q to check
73*256>40*432+289. Derivatives through order four of the polynomial
Gaussian, after removing its exponential, are bounded by
2^33 x^-4(1+||y||)^16. This follows by the coefficient norm 2^12 of
the squared Vandermonde, derivative factors at most 12^j, and the
Gaussian derivative partition factors through order four. For example
the largest fourth-order coefficient sum is bounded by
12^4+4*12^3*2+6*12^2*6+4*12*20+76<2^16.

The coefficient l1 norm of the transition polynomial is 1472<2^11,
so a positive-order j derivative is bounded by 2^11*108^j. For a
product of at most two cutoffs with total order <=4 the bound is 2^50;
Leibniz adds at most 2^4. Thus 2^87 x^-4(1+||y||)^16 suffices before
the density factor. That factor, after Haar normalization, is less
than x^(-15/2). Finally, uniformly in shifts of the lattice (2pi Z)^3,

 sum_l (1+||y||)^16 exp(-||y||^2/2048) <2^151.

Indeed split off exp(-||y||^2/4096), use
(1+r)^16<=2^15(1+r^16), max r^16 exp(-r^2/4096)<2^120,
and bound each remaining one-dimensional Gaussian sum by
1+32/sqrt(pi)<32. This gives total constant below 2^238, dominated by
B. The remaining x power is x^(-23/2)<=x^-12. This proves (3).

For (4), all surviving pinned costs are >=4pi^2. After extracting this
cost at x<=1, bound the residual by e^(4pi^2) exp(-Q), use Q>=||y||^2/8,
and the same derivative estimate through degree 14. The factors can
be bounded by 2^60, 2^33 and 2^70 respectively, all below B.

For a smooth circle function define

 Df(0)=int [f(0)-(f(theta)+f(-theta))/2]/(1-cos theta) dHaar.

Taylor's theorem and 1-cos theta>=2theta^2/pi^2 give
|Df(0)|<=3||f''||_infty, and the double operator has bound 9 on the
mixed fourth derivative. The exact permutation-symmetric identities are

 M_1=-2Dg_1(0),
 M_2=-g_1''(0)+3D_1D_2g_2(0,0).                         (6)

Let I_1=int F_1/(1-cos theta)dHaar and
I_2=int F_2/[(1-cos theta_1)(1-cos theta_2)]dHaar^2. They are positive,
and their signs in (6) are respectively positive and positive.
Use just the pinned lifts (-2pi,0,2pi) and (0,2pi). On the free boxes

 sqrt(x)<=u<=2sqrt(x),
 -2sqrt(x)<=u_1<=-sqrt(x), sqrt(x)<=u_2<=2sqrt(x),

the cutoffs are one if x<=1/512. In the first box the pinned squared
Vandermonde is 256pi^6, its remaining factors are at least
9pi^4 u^2, 1-cos u<=u^2/2 and free cost <=3x/2. In the second box
the squared Vandermonde is >=pi^10 x, the denominator <=4, area=x,
and free cost <=4x. Including all density and Haar constants yields

 I_1>=x^-7 exp(-4pi^2/x),
 I_2>=2^-10 x^(-11/2) exp(-pi^2/x).                     (7)

For example the second constant before weakening is
pi^10 e^-4/[2304 sqrt(2pi)]>2^-10, using 3<pi<22/7 and e<3.
Equations (3)--(7) give

 M_1 >= 2I_1-6B x^-12 exp[-(4pi^2+1/2)/x]>0,
 M_2 >= 3I_2-B x^-12 exp(-4pi^2/x)
                 -27B x^-12 exp[-(pi^2+1/2)/x]
     >= 2^-11 x^(-11/2) exp(-pi^2/x).                   (8)

To verify the last comparisons without floating arithmetic, the
relative error for M_1 is at most 3B x^-5 exp[-1/(2x)]. For M_2,
relative to 2^-10 x^(-11/2)exp(-pi^2/x), it is at most
2^15 B x^(-13/2)exp[-1/(2x)]. Both increase up to x=1/512.
At that endpoint the latter is <2^322 e^-256<2^-36, since
e>8/3 and (8/3)^5>2^7 imply e^256>2^358. The former is <2^-63.
In particular,

 C_k >= 2^-12 x^(-11/2) exp(-pi^2/x).                   (9)

#### Explicit higher-free-group bound from partial Poisson

In the exact sign-restriction inclusion-exclusion, separate T_2, the
terms having one free coordinate in each sign group. The exact two-coordinate sign bound below controls the sum

 T_2=12 sum_(h>=3) binom(h-1,2) sum_(u in Z^2)
           Phi_x(k+h+u_minus,-k-h-u_plus,u_1,u_2)<0       (10)

whenever (k+3)sqrt(x)>=6.

The remaining terms have free-group sizes (3,1) or (2,2) and no wrong
coordinate, or sizes (2,1) with one fixed wrong coordinate. There are
at most 14+48<2^7 index choices. The free space V has dimension d<=2.
Write m=m_0+v, with m_0 perpendicular to V and z=2pi eta for its dual
point. Partial Gaussian transformation gives the exact prefactor

 (2pi/x)^(d/2) exp[-x||m_0||^2/2-||z||^2/(2x)]
       * E F(sqrt(x)m_0+U-i z/sqrt(x))/288,              (11)

where U is the standard Gaussian in V. Since E||U||^12<=2^6*6!,
(1) implies that the absolute value of the polynomial prefactor in
(11) is bounded by

 2^63 x^(-d/2) (1+a)^12 (1+b)^12,
 a=sqrt(x)||m_0||, b=||z||/sqrt(x).                     (12)

The partial transform is exactly zero when any two dual coordinates
within a free group coincide: the inverse density integral then has
an identically zero Vandermonde factor. Every surviving z therefore
has ||z||^2/2>=pi^2. Moreover,

 (1+a)^12 exp(-a^2/8)<2^37,
 sum_surviving (1+||z||)^12
       exp[-(||z||^2/2-pi^2)/x]<2^50,  0<x<=1.          (13)

For the first bound, use 2^11[1+(48/e)^6]<2^37 and e>5/2.
For the second replace x by 1 in the residual exponent, use
exp(pi^2)<2^15 and
sup_r(1+r)^12 exp(-r^2/4)<2^31, then sum exp(-||z||^2/4)<16.
The last sum bound follows directly from the dual root-lattice bases:
for A_2*, ||z||^2=(8pi^2/3)(n^2-nm+m^2)>=12(n^2+m^2);
for A_1* direct sums, ||z||^2=2pi^2 sum n_i^2>=18 sum n_i^2.
These bounds also check all covolumes: the original root-lattice
covolumes are >=1, hence their Poisson prefactors cost no extra factor.

Since (1+b)^12<=x^-6(1+||z||)^12, (11)--(13) bound each free-lattice sum by

 2^150 x^(-d/2-6) exp[-3x||m_0||^2/8-pi^2/x].           (14)

The perpendicular group-mean inequality gives
||m_0||^2 >= ||u||^2+(1/p+1/q)s^2 >= ||u||^2+s^2.
There is at most one fixed coordinate u; its Gaussian sum is at most
5x^-1/2. Summing the index choices, and using x<=1, yields

 |T_rest| <= 2^160 x^-7 exp(-pi^2/x)
                  sum_(s>=k+3) s^2 exp(-3xs^2/8).       (15)

Here W_k(s)=binom(k-s+2,2) vanishes at s=k+1,k+2 and is <=s^2
for s>=k+3. No cancellation in a denominator is used.

If c=Kx>=1, then s>=k+3>K, and splitting 3/8=1/3+1/24 gives

 sum_(s>=k+3) s^2 exp(-3xs^2/8)
      <= 2^8 x^(-3/2) exp(-K^2 x/3).

For the Gaussian moment sum use the integral of (t+1)^2 exp(-xt^2/24),
which is below 2^8 x^(-3/2) for x<=1. Combining with (9),

 |T_rest|/C_k <= 2^180 x^-3 exp[-1/(3x)] < 2^-31,
                    0<x<=1/512, Kx>=1.                (16)

The function increases on this interval. At its endpoint it is at
most 2^207 exp(-512/3)<2^207 e^-170<2^-31, using e^5>2^7.
Also (k+3)sqrt(x)>1/sqrt(x)>=sqrt(512)>6, so T_2<0. Therefore
N_k=C_k-T_2-T_rest>0 throughout this outer regime.

#### Inner regime c=Kx<=1: bounded Gaussian contour

Use the traceless GUE G, with 15 independent standard Gaussian
Hilbert-Schmidt coordinates, Lambda=diag(K,1/2,-1/2,-K), and h=1/J,
J(A)=prod_(i<j)sinc[(lambda_i(A)-lambda_j(A))/2]. Truncate to
||sqrt(x)G||<=2 and use the exact Weyl-HCIZ identity from the note.
Shift the one-dimensional Gaussian contour in the Lambda direction
by i sqrt(x)||Lambda||. In the whole rectangle the Hermitian part
of the matrix argument has Frobenius norm <=2, so every half-gap has
real part of absolute value <=sqrt(2). The elementary inequality
|sinc w|>=sin(sqrt(2))/sqrt(2)>=2/3 on this strip gives

 |h|<12.                                                (17)

There are no poles there; symmetry of the eigenvalue product gives a
single-valued holomorphic reciprocal with collisions removable.
At the center B_0=xLambda, every half-gap has magnitude <=c<=1, so

 h(iB_0)>=(4/5)^6>1/4,                                 (18)

using sinh(1)<5/4. For a Hermitian unit vector V apply the Cauchy
coefficient bound to h(iB_0+zV) on |z|=2. If ||A||<=1, its even part
satisfies

 |[h(iB_0+A)+h(iB_0-A)]/2-h(iB_0)|
          <=12||A||^2/(4-||A||^2)<=4||A||^2.

The truncated Gaussian ball is symmetric. Its portion with ||A||>1
costs at most 13 times its probability, by (17) and h(iB_0)<=1.
Since E||A||^2=15x and the chi-square mgf gives
P(||A||>1)<=2^8 exp[-1/(4x)],

 Re E[1_(||sqrt(x)G||<=2) h(iB_0+sqrt(x)G)]
       >=1/4-60x-13*2^8 exp[-1/(4x)]>1/8,
                         0<x<=1/512.                  (19)

Here 60/512=15/128 and the exponential term is below 1/128.

For clarity, all contour errors have explicit bounds. The original
radial tail is <=2^15 exp[-3/(2x)] by the chi-square mgf at 3/8.
Each vertical edge has Gaussian modulus exp(-2/x) after including
the transverse Gaussian. Bound the transverse 14-dimensional ball
by its cube, its edge length using sqrt(x)||Lambda||<=2/sqrt(x),
and use (17). Their combined error is at most

 2^34 x^-8 exp(-2/x).

Write a^2/2=x||Lambda||^2/2=c^2/x+x/4<=1/x+1/4. Dividing both errors
by exp(-a^2/2) gives at most

 2^16 exp[-1/(2x)]+2^35 x^-8 exp(-1/x)<1/16.             (20)

These functions increase up to x=1/512, where e^5>2^7 verifies the
inequality with a large margin. From (19)--(20),

 epsilon_k(4,sqrt(x)) > (1/16)exp[-x(K^2+1/4)]>0,
                         Kx<=1, 0<x<=1/512.            (21)

Together (16) and (21) prove the theorem. At x=0 the multiplier is 1.
Rank k=0 is identically 1.

### Sign of the two-coordinate cutoff term

Put Z_4=1!2!3!4!=288, and let X_1,...,X_4 be independent N(0,1).
For a sum-zero integer vector m write

    Phi_x(m)=exp(-x*||m||^2/2) E Delta(X+i sqrt(x)m)^2 / 288.

For integer s>0 and u=(u_1,u_2) in Z^2, put

    m(s,u)=(s+u_minus,-s-u_plus,u_1,u_2),
    u_minus=sum max(-u_i,0), u_plus=sum max(u_i,0).

CLAIM. For every x>0 and s*sqrt(x)>=6,

    sum_(u in Z^2) Phi_x(m(s,u)) < 0.                       (1)

The inequality holds for every positive x in the stated range of s√x.

Proof. Put p=s sqrt(x), v_i=sqrt(x)u_i, a=|v_1|, b=|v_2|.
Up to permutations and simultaneous sign reversal there are two cases:

    same:     z=(p,-p-a-b,a,b),
    opposite: z=(p+b,-p-a,a,-b).

Their Gaussian penalties, minus p^2, are respectively

    p(a+b)+a^2+b^2+ab,
    p(a+b)+a^2+b^2.

Let f(z)=Delta(z)^2 and L=sum_i partial_(z_i)^2. Since f is homogeneous
of degree 12, the Gaussian expectation polynomial is exactly

    F(z)=sum_(j=0)^6 (-1)^j L^j f(z)/(2^j j!).              (2)

In particular F(0)=288. In both cases F has degree ten in p and the
coefficient of p^10 with a=b=0 is -8. At a=b=0 one obtains

    F=-8p^10+100p^8-512p^6+1104p^4-1152p^2+288.

Use the probability measure on u proportional to
exp[-p(a+b)-a^2-b^2-ab*1_(u_1 u_2>0)]. Call its expectation E_w.
For fixed u_2, the conditional law of |u_1| is stochastically dominated
by the absolute value under the signed discrete Laplace law with mass
proportional to exp(-s*x*|u_1|). Indeed its density relative to that
absolute Laplace law is a constant times

    exp(-a^2) [1+exp(-a*b)]/2,

which is decreasing in a>=0 and equals one at a=0. This also handles
zero entries with their correct multiplicities. The same argument holds
with the indices exchanged. The absolute discrete Laplace tail satisfies

    P(sqrt(x)*|u_i|>t) <= 2 exp(-p*t),  t>=0.

Consequently, for positive integers r,q,

    E_w[a^r] <= 2 r!/p^r,
    E_w[b^q] <= 2 q!/p^q,
    E_w[a^r b^q] <= 4 r!q!/p^(r+q).                       (3)

The last bound follows by conditioning first on u_2, so it does not
assume independence.

Expand the two polynomials (2) in p,a,b. Keep the common constant term
-8p^10; for every other monomial take the larger of its two coefficients
and zero. Applying (3) gives the exact upper bound

    E_w F / p^10 <= -8 + R(1/p^2),

where, listing the coefficients from y^1 through y^11,

    R(y) = 164 y + 3040 y^2 + 31056 y^3 + 192384 y^4
         + 748320 y^5 + 2708736 y^6 + 18130176 y^7
         + 109808640 y^8 + 437640192 y^9
         + 1217064960 y^10 + 1669939200 y^11.

All coefficients are nonnegative, and

    R(1/36)=2289653766481/297538935552,
    8-R(1/36)=90657717935/297538935552 > 0.

Thus E_w F<0 for p>=6. Multiplication by the positive normalizing sum,
exp(-p^2), and 1/288 proves (1).

### Strong-noise estimates

#### Exact winding positivity and the rank-uniform comparison

Reuse the character identity in the companion note to write
    N_k=sum_m w_k(s(m))*Phi_x(m),
    w_k(s)=binom(k-s+2,2) for s<=k, and zero otherwise,
    N_k=dim(V_k)*epsilon_k,
    dim(V_k)=B_k*(H_k+H_(k-1)).
Let r_s=w_k(s)/B_k and delta_s=1-r_s. For k>=1,
    delta_1=2/(k+2),
    delta_s/delta_1 <= s for every integer s>=1.            (2)
For s<=k this follows from
 delta_s/delta_1=s*(2k+3-s)/(2(k+1))<=s;
for s>k it follows from (k+2)/2<=s.

Poisson periodization of the exact nonnegative GUE difference density
makes A_x>0 for every x>0. More explicitly the lift (2pi,4pi,6pi)
has nonzero Vandermonde and positive Gaussian density, giving a strictly positive summand of A_x. This use of exact winding positivity
avoids lower-bounding the exponentially small cancellation in A_x.

There are precisely twelve weights of q=||m||^2/2=1; all have s=1.
Their sum is -Q(x)*exp(-x), with

    Q(x)=x^5/3-25x^4/6+64x^3/3-46x^2+48x-12.

We use the bound
    sum_{q(m)>=2} s(m)*|Phi_x(m)|
       < (39/40)*Q(x)*exp(-x),  x>=7/2.                  (3)
Then absolute convergence and (2) imply
    sum_m delta_s Phi_x(m)
      < -delta_1*Q(x)*exp(-x)/40.
Since N_k/B_k=A_x-sum_m delta_s Phi_x(m), this gives

    N_k/B_k > A_x + Q(x)*exp(-x)/(20(k+2)) > 0.
For k=0 the multiplier is exactly one.

#### Four-coordinate polynomial formula and a uniform envelope

Use orthonormal Hadamard coordinates on the sum-zero subspace:
    a=m1+m2, b=m1+m3, c=m1+m4.
Then a^2+b^2+c^2=||m||^2=2q and
    Delta(m)^2=(a^2-b^2)^2(a^2-c^2)^2(b^2-c^2)^2.
The Gaussian shift polynomial is
    P_m(x)=F(sqrt(x)*m)/288,
    F=exp(-L/2)Delta^2=sum_{ell=0}^6
        (-1)^ell L^ell Delta^2/(2^ell ell!),
where L is the ordinary Laplacian in a,b,c. Thus
Phi_x(m)=exp(-xq)P_m(x).
The degree-j homogeneous components, in A=a^2,B=b^2,C=c^2,
are bounded in absolute value by c_j q^j with
    (c0,c1,c2,c3,c4,c5,c6)
       =(1,4,14/3,8/3,5/9,8/45,1/486).                  (4)
For j<=5 the assertion is the coefficientwise inequality
    c_j*((A+B+C)/2)^j +/- G_j(A,B,C)>=0
on A,B,C>=0; four_mode_strong_certificate.py verifies every coefficient is nonnegative.
For j=6 use the discriminant inequality. Subtract the smallest of A,B,C;
this leaves all differences invariant and reduces their sum. At fixed
sum t, with one variable zero, the squared discriminant is
 d^2*(t^2-d^2)^2/16 <= t^6/108,
since v(1-v)^2<=4/27 on 0<=v<=1. Therefore Delta(A,B,C)^2<=16q^6/27,
and division by288 gives c6=1/486.

Consequently, with y=xq,
    |Phi_x(m)|<=exp(-y) B(y),
    B(y)=1+4y+14y^2/3+8y^3/3+5y^4/9+8y^5/45+y^6/486.
B(y)/y^6 decreases, and direct rational arithmetic gives
    B(35)<35^6/100.
Thus for x>=7/2 and q>=10,
    |Phi_x(m)| <= (xq)^6*exp(-xq)/100.                  (5)

The exact root polynomial is
    P_(1,-1,0,0)(x)=1-4x+23x^2/6-16x^3/9+25x^4/72-x^5/36.
Write x=7/2+u. The positive polynomial Q=-12P_root has expansion
    Q(7/2+u)=2735/48+2185u/48+44u^2/3
                         +23u^3/6+5u^4/3+u^5/3.        (6)
In particular Q is strictly positive and increasing here.

#### Exactly the finite orbits q=2,...,9

The table includes permutations and simultaneous negation. The columns
are a representative m, q, s, number n, and P_m(7/2).

 (1,1,-1,-1)       2  2   6       1129/9
 (2,-1,-1,0)       3  2  24       25595/192
 (2,-2,0,0)        4  2  12      -52043/9
 (2,1,-2,-1)       5  3  24       3725269/576
 (3,-1,-1,-1)      6  3   8      -17497/3
 (3,0,-1,-2)       7  3  48       17863477/576
 (2,2,-2,-2)       8  4   6       910009/9
 (3,-3,0,0)        9  3  12      -36577043/64
 (3,1,-2,-2)       9  4  24      -94244581/192

Completeness follows by listing the sum-zero vectors in [-4,4]^4;
q<10 forces every coordinate to have absolute value<sqrt(20)<5.
The finite orbit list is
checked in four_mode_strong_certificate.py.

For each table row expand P_m(7/2+u)=sum_j b_j u^j and let
H_m(u)=sum_j |b_j|u^j. Write Qs(u)=Q(7/2+u).
The exact polynomial
    [H_m'-(q-1)H_m]*Qs-H_m*Qs'
has every coefficient nonpositive for each of these nine rows.
This is the finite polynomial certificate checked by four_mode_strong_certificate.py;
full P_m and H_m are printed in orbit_polynomials.txt.
It proves that e^{-(q-1)u}H_m(u)/Qs(u) decreases for u>=0.
Since |P_m|<=H_m and H_m(0)=|P_m(7/2)|, each orbit satisfies
    e^x s*n*|Phi_x(m)| / Q(x)
      <= s*n*|P_m(7/2)|*exp[-(q-1)*7/2]/Q(7/2).
The sum of the nine numerators on the right is <5551/100. This is
verified with the entirely rational upper bound
    exp(-v) < [sum_(j=0)^100 v^j/j!]^-1, v>0.             (7)


#### The infinite q>=10 tail

There are at most (2sqrt(2q)+1)^3 sum-zero weights with a specified q,
because the first three coordinates determine the fourth. Also
s<=sqrt(2q), by Cauchy-Schwarz. For q>=10 this gives
    sum_(m:q(m)=q) s(m) <=48q^2.                         (8)
For an elementary rational check, use sqrt(2)<10/7 and
1/sqrt(q)<1/3; the resulting constant
(10/7)*(67/21)^3 is <48.
By (5),
    sum_(q(m)>=10) s|Phi_x(m)|
       <=(48/100)x^6 sum_(q>=10)q^8 exp(-qx).
For every q>=10, x^6 exp[-(q-1)x]/Q(x) decreases on x>=7/2:
its logarithmic derivative is 6/x-(q-1)-Q'/Q<0.
Therefore its contribution after multiplication by e^x/Q(x)
is bounded by its value at7/2. The series at that endpoint has
successive term ratio at most
    (11/10)^8 exp(-7/2) <1/15.
It follows that the numerator corresponding to the table bound is
at most
    (48/100)*(7/2)^6*10^8*exp(-63/2)*(15/14) <1/500.
Both inequalities follow from (7) by rational arithmetic.

Combining the finite and infinite pieces,
    e^x sum_(q>=2)s|Phi_x(m)| / Q(x)
       < [5551/100+1/500]/(2735/48) <39/40.
This proves (3), hence the theorem and quantitative bound (1).

SCOPE. The result supplies an explicit analytic all-rank strong-noise
range x>=7/2. It does not close the interval 2^-30<x<7/2, and it does
not claim an effective all-strength rank cutoff. The input character,
shift-polynomial and exact winding-density identities are reused from
the pinned note. The new step is the rank-independent deficit comparison
and four-coordinate signed-root dominance with finite algebraic and
infinite analytic bounds. No depolarization calculation is involved.

### The range from 3 to 7/2

The rank comparison is unchanged: delta_s/delta_1<=s and
N/B=A_x-sum_s delta_s S_s. Here S_s=sum_{m:s(m)=s}Phi_x(m).
Keep the sign of the complete shell s=2 when bounding its contribution.

The complete shell s=2 consists of the q=2,3,4 rows in the orbit table above. Write their polynomials as P2,P3,P4. Exactly,
    S2(x)=6 e^(-2x)P2(x)+24 e^(-3x)P3(x)+12 e^(-4x)P4(x).
On [3,7/2], P3>0, P2>=49 and P4>-5783. The first assertion follows
from the positive Bernstein coefficients of P3(3+u/2), 0<=u<=1;
the others from those of P2(3+u/2)-49 and P4(3+u/2)+5783.
Since e^6>400, proved by its degree100 positive Taylor sum,
    e^(2x)P2+4 e^x P3+2P4 >400*49-2*5783>0.
Thus S2>0 throughout this interval.

For the other rows q=5,...,9 the signs are, in table order,
positive, negative, positive, positive, negative, negative.
Their fixed signs on [3,7/2] follow from positive Bernstein
coefficients after substituting x=3+u/2 and multiplying by that sign.
The generic q>=10 bound above also improves here to
    e^x sum_(q>=10)s|Phi_x(m)| <1/12.                     (E2)
Indeed xq>=30 and B(30)<30^6/100. The function
x^6 exp[-(q-1)x] decreases for x>=3,q>=10. The successive endpoint
series ratio is bounded by
    (11/10)^8 e^-3 <1/9,
and its first term gives
    (48/100)*3^6*10^8*e^-27*(9/8)<1/12.
All are rational inequalities after using a positive Taylor sum
as the denominator of an upper bound for exp(-t).

It remains to prove on 3<=x<=7/2 the explicit inequality
    (49/50)Q(x)-2e^x S2(x)
      -sum_(table rows with s>=3) s*n*|P_m(x)|e^[-(q-1)x]
      -1/12 >0.                                         (E3)
The following is a single exact polynomial certificate for (E3).
Set x=3+u/2, 0<=u<=1, and replace exp[-(q-1)x] by
    l_q sum_(j=0)^20 [-(q-1)u/2]^j/j!.
Here l_q and h_q are rational bounds for exp[-3(q-1)]: writing
v=3(q-1),
    T=sum_(j=0)^100 v^j/j!,
    R=v^101/[101!*(1-v/102)],
    l_q=1/(T+R), h_q=1/T.
Taylor's theorem bounds the absolute error of each exponential
replacement by
    h_q-l_q+l_q*((q-1)/2)^21/21!.
After multiplying by each shifted P_m, a uniform error bound is
the previous quantity times s*n times the sum of absolute values
of the shifted polynomial's power coefficients. For the signed
s=2 terms use the same absolute-error rule.
Subtract the sum of these errors from the constant coefficient of
the polynomial representing the left side of (E3). The resulting
polynomial has degree26. All27 of its Bernstein coefficients on
[0,1] exceed1. In exact terms, if its power coefficients are a_j,
its degree26 Bernstein coefficients are
    b_i=sum_(j=0)^i a_j*binom(i,j)/binom(26,j)>1,
    i=0,...,26.
four_mode_strong_extension.py constructs these rational coefficients and
checks every inequality without any floating arithmetic. The
minimum coefficient and exact total error are exported in
extension_bounds.txt. This proves (E3), including a strict margin.

By (E2), (E3) and S2>=0,
    sum_s delta_s S_s
      <=delta1[-Q e^-x+2S2+sum_(s>=3)s sum_|m| |Phi|]
      <-delta1 Q e^-x/50.
Consequently N_k/B_k > A_x + Q(x)*exp(-x)/(25(k+2)) on [3,7/2]. For x>=7/2, the strong-noise proof gives the stronger
margin Qe^-x/[20(k+2)], and therefore implies (E1) there as well.

### Reproducing the four-mode checks

Save the four Python blocks below in one directory. Run them in Python 3.12 with SymPy. The strong-noise extension invokes the strong-noise coefficient check.

```sh
python3.12 -B four_mode_two_free.py
python3.12 -B four_mode_weak_constants.py
python3.12 -B four_mode_strong_extension.py
```

#### `four_mode_two_free.py`

```python
from math import factorial
import sympy as S
from pathlib import Path
z=S.symbols('z:4')
p,a,b=S.symbols('p a b', nonnegative=True)
f=S.Poly(S.prod((z[i]-z[j])**2 for i in range(4) for j in range(i)),*z)
heat=f
ans=f
for j in range(1,7):
    heat=sum((heat.diff(v).diff(v) for v in z),S.Poly(0,*z))
    ans+=heat*S.Rational((-1)**j,2**j*factorial(j))
assert ans.eval(dict(zip(z,[0,0,0,0])))==288
# Use the unnormalized Gaussian expectation: Phi=e^-q ans/288.
polys=[]
for name,zz in [('same',(p,-p-a-b,a,b)),('opposite',(p+b,-p-a,a,-b))]:
    expression=S.Poly(S.expand(ans.as_expr().subs(dict(zip(z,zz)),simultaneous=True)),p,a,b)
    assert expression.coeff_monomial(p**10)==-8
    assert expression.degree(p)==10
    polys.append(expression)
    Path(__file__).with_name(name+'_polynomial.txt').write_text(str(expression.as_expr())+'\n')
    print(name,len(expression.terms()),'terms',flush=True)
# Conditional radial stochastic domination by the signed discrete Laplace
# law implies E[a^r b^s] <= (2*r!/p^r if r else 1)*(2*s!/p^s if s else 1).
# Taking the max of zero and the two quadrant coefficients is valid
# pointwise, so this combines both quadrants without conditioning on signs.
terms=set().union(*(set(q.monoms()) for q in polys))
errors={}
for j,r,s in terms:
    if (j,r,s)==(10,0,0): continue
    coefficient=max([S.Integer(0)]+[q.coeff_monomial(p**j*a**r*b**s) for q in polys])
    moment=(2*factorial(r) if r else 1)*(2*factorial(s) if s else 1)
    power=10-j+r+s
    assert power>=2
    errors[power]=errors.get(power,0)+coefficient*moment
expected={2:164,4:3040,6:31056,8:192384,10:748320,12:2708736,14:18130176,16:109808640,18:437640192,20:1217064960,22:1669939200}
assert errors==expected, errors
print('relative error coefficients:',dict(sorted(errors.items())),flush=True)
for threshold in range(1,501):
    error=sum(v*S.Rational(1,threshold)**j for j,v in errors.items())
    if error<8:
        print('first integer threshold:',threshold,'exact error:',error,'margin:',8-error,flush=True)
        break
assert threshold==6
assert 8-error==S.Rational(90657717935,297538935552)
out={str(k):str(v) for k,v in sorted(errors.items())}
import json
Path(__file__).with_name('two_free_bounds.json').write_text(json.dumps({'error_coefficients':out,'threshold':threshold,'error_at_threshold':str(error),'margin':str(8-error)},indent=2)+'\n')
```

#### `four_mode_weak_constants.py`

```python
"""Exact arithmetic checks for the analytic weak-noise proof; no floats."""
from fractions import Fraction as Q
from math import factorial
from pathlib import Path
import sympy as S

# Density derivative and localization arithmetic.
assert 73*256 > 40*432+289
transition=[1,0,0,0,0,-126,420,-540,315,-70]
assert sum(map(abs,transition))==1472<2**11
assert 2**22*108**4<2**50
assert 12**4+4*12**3*2+6*12**2*6+4*12*20+76<2**16
assert 87+151<248
assert Q(8,3)**5>2**7
assert Q(5,2)**6>Q(24,1)**6/2**20
assert 2**11*(1+Q(48,1)**6/Q(5,2)**6)<2**37
assert 2**11*(1+Q(24,1)**6/Q(5,2)**6)<2**31
assert Q(11,4)**10<2**15
# Polynomial Gaussian norm bound for the partial transform.
assert 2**11*(1+2**6*factorial(6))<2**27
coarse=2**12*sum(Q(factorial(12),factorial(12-2*j)*2**j*factorial(j)) for j in range(7))
assert coarse==574062592<2**30
assert 33+27+3==63
assert 63+37+50==150
# e^256>2^358 from 256=5*51+1; e^170>2^238.
assert 7*51+1==358 and 7*34==238
assert 15+248+59-358==-36
assert 2+248+45-358==-63
assert 180+27-238==-31
# Lower boxes and the shifted contour.
assert Q(3)**10/(2304*3*3**4)>Q(1,2**10)
assert Q(4,5)**6>Q(1,4)
assert Q(1,4)-Q(60,512)-Q(1,128)==Q(1,8)
assert Q(11,4)<3 and (Q(11,4)-Q(1,3))/2<Q(5,4)
assert Q(1,512)<Q(1,13) and Q(1,512)<Q(1,9)
# Dimension-three Laplacian agrees with dimension-four polynomial on sum zero.
z=S.symbols('z:4'); a,b,c=S.symbols('a b c')
f=S.Poly(S.prod((z[i]-z[j])**2 for i in range(4) for j in range(i)),*z)
h=f;F=f
for j in range(1,7):
 h=sum((h.diff(v).diff(v) for v in z),S.Poly(0,*z))
 F+=h*S.Rational((-1)**j,2**j*factorial(j))
assert sum(abs(co) for _,co in F.terms())==23568
image=[(a+b+c)/2,(a-b-c)/2,(-a+b-c)/2,(-a-b+c)/2]
f3=S.Poly((a*a-b*b)**2*(a*a-c*c)**2*(b*b-c*c)**2,a,b,c)
h3=f3;F3=f3
for j in range(1,7):
 h3=sum((h3.diff(v).diff(v) for v in (a,b,c)),S.Poly(0,a,b,c))
 F3+=h3*S.Rational((-1)**j,2**j*factorial(j))
assert (S.Poly(F.as_expr().subs(dict(zip(z,image)),simultaneous=True),a,b,c)-F3).is_zero
print('PASS: all exact weak-noise constants, Gaussian-polynomial norms, and orthogonal four-coordinate formula.')
print('Analytic theorem checked by inequalities in weak_noise_proof.txt: all k>=0, 0<=sigma^2<=1/512.')
```

#### `four_mode_strong_certificate.py`

```python
"""Exact rational certificate for all-rank four-mode positivity at x >= 7/2.
Python 3.12 + SymPy; no repository imports, floating arithmetic, or scanning.
"""
from pathlib import Path
from fractions import Fraction as R
from math import factorial
import sympy as S

a,b,c=S.symbols('a b c'); A,B,C=S.symbols('A B C'); x,y=S.symbols('x y')
base=S.Poly((a*a-b*b)**2*(a*a-c*c)**2*(b*b-c*c)**2,a,b,c)
h=base; components={}
for ell in range(7):
    part=h*S.Rational((-1)**ell,2**ell*factorial(ell)*288)
    components[6-ell]=S.Poly(sum(coef*A**(mon[0]//2)*B**(mon[1]//2)*C**(mon[2]//2) for mon,coef in part.terms()),A,B,C)
    h=sum((h.diff(v).diff(v) for v in (a,b,c)),S.Poly(0,a,b,c))
assert components[0].as_expr()==1
caps=[S.Integer(1),S.Integer(4),S.Rational(14,3),S.Rational(8,3),S.Rational(5,9),S.Rational(8,45)]
for j in range(6):
    envelope=S.Poly(caps[j]*((A+B+C)/2)**j,A,B,C)
    for sign in [-1,1]: assert all(v>=0 for v in (envelope+sign*components[j]).coeffs()),j
caps.append(S.Rational(1,486)) # discriminant bound proved analytically above
T=S.symbols('T')
Bpoly=sum(caps[j]*T**j for j in range(7))
assert Bpoly.subs(T,35)<S.Rational(1,100)*35**6
assert S.Rational(10,7)*(S.Rational(67,21))**3<48

def fourier_poly(m):
    vals=[(m[0]+m[1])**2,(m[0]+m[2])**2,(m[0]+m[3])**2]
    return S.Poly(sum(components[j].eval(dict(zip([A,B,C],vals)))*x**j for j in range(7)),x)

root=fourier_poly((1,-1,0,0));Q=-12*root
assert root.as_expr()==1-4*x+S.Rational(23,6)*x*x-S.Rational(16,9)*x**3+S.Rational(25,72)*x**4-x**5/36
x0=S.Rational(7,2); Qs=S.Poly(Q.as_expr().subs(x,y+x0),y)
assert all(v>0 for v in Qs.coeffs())
assert Qs.eval(0)==S.Rational(2735,48)
# m, combined orbit size (permutations and overall sign), positive mass
orbits=[((1,1,-1,-1),6,2),((2,-1,-1,0),24,2),((2,-2,0,0),12,2),
        ((2,1,-2,-1),24,3),((3,-1,-1,-1),8,3),((3,0,-1,-2),48,3),
        ((2,2,-2,-2),6,4),((3,-3,0,0),12,3),((3,1,-2,-2),24,4)]
# Completeness of the q<10 table is finite integer arithmetic, no sampling in x.
from itertools import product,permutations
actual={m for m in product(range(-4,5),repeat=4) if sum(m)==0 and 2<=sum(v*v for v in m)//2<10}
represented=set()
for m,n,s in orbits:
    orb=set(permutations(m))|set(permutations(tuple(-v for v in m)))
    assert len(orb)==n
    represented.update(orb)
assert actual==represented

def expneg_upper(v):
    v=R(v)
    return 1/sum((v**j/R(factorial(j)) for j in range(101)),R(0))

rows=[];finite=R(0)
for m,n,s in orbits:
    q=sum(v*v for v in m)//2
    P=fourier_poly(m)
    Ps=S.Poly(P.as_expr().subs(x,y+x0),y)
    H=S.Poly.from_dict({mon:abs(coef) for mon,coef in Ps.terms()},y)
    derivative=(H.diff()-(q-1)*H)*Qs-H*Qs.diff()
    assert all(v<=0 for v in derivative.coeffs()),m
    finite+=s*n*R(abs(P.eval(x0)))*expneg_upper((q-1)*R(x0))
    rows.append((m,q,s,n,P.as_expr(),H.as_expr(),max(derivative.coeffs())))
assert finite<R(5551,100)
ratio=R(11,10)**8*expneg_upper(x0)
assert ratio<R(1,15)
tail=R(48,100)*R(x0)**6*10**8*expneg_upper(R(63,2))*R(15,14)
assert tail<R(1,500)
assert R(5551,100)+R(1,500)<R(39,40)*R(Qs.eval(0))
Path(__file__).with_name('orbit_polynomials.txt').write_text('\n\n'.join(map(str,rows))+'\n')
print('PASS: exact coefficient caps, complete q=2..9 orbit table, all nine derivative certificates, finite sum <5551/100, q>=10 tail <1/500, total ratio <39/40.')
print('Theorem: epsilon_k(4,sigma)>0 for every integer k>=0 and sigma^2>=7/2.')
print('Quantitative: N_k/B_k >= A_x + Q(x)e^-x/[20(k+2)] for k>=1.')
```

#### `four_mode_strong_extension.py`

```python
"""Single-interval exact algebraic extension of four_mode_strong_certificate.py to x>=3."""
import runpy
from fractions import Fraction as R
from math import factorial,comb
from pathlib import Path
import sympy as S
n=runpy.run_path(str(Path(__file__).with_name('four_mode_strong_certificate.py')))
x=n['x'];f=n['fourier_poly'];Q=n['Q'];u=S.symbols('u')

def bernstein(poly):
 p=S.Poly(poly,u);D=p.degree();cs=[R(p.nth(j)) for j in range(D+1)]
 return [sum(cs[j]*R(comb(i,j),comb(D,j)) for j in range(i+1)) for i in range(D+1)]

def expminus_interval(t):
 t=R(t);a=sum((t**j/R(factorial(j)) for j in range(101)),R(0))
 rem=t**101/R(factorial(101))/(1-t/102)
 assert t<102
 return 1/(a+rem),1/a

# Nonroot orbit signs on the whole interval.
items=[]
for m,count,s in n['orbits']:
 p=f(m);v=R(p.eval(3));sign=1 if v>0 else -1
 assert min(bernstein(sign*p.as_expr().subs(x,3+u/2)))>0,m
 q=sum(z*z for z in m)//2
 items.append((m,q,s,count,p,sign))
# s=2 shell positivity: e^{2x}P2+4e^xP3+2P4 >0.
# P2>=49; P3>0; P4>=-5783, e6>400.
p2=f((1,1,-1,-1));p4=f((2,-2,0,0))
assert min(bernstein(p2.as_expr().subs(x,3+u/2)-49))>=0
assert min(bernstein(p4.as_expr().subs(x,3+u/2)+5783))>0
assert sum(R(6)**j/R(factorial(j)) for j in range(101))>400
assert 49*400-2*5783>0
# Generic q>=10 tail in e^x units is less than1/12 uniformly x>=3.
assert n['Bpoly'].subs(n['T'],30)<S.Rational(1,100)*30**6
expneg=n['expneg_upper']
assert R(11,10)**8*expneg(3)<R(1,9)
assert R(48,100)*3**6*10**8*expneg(27)*R(9,8)<R(1,12)
# Prove 49 Q/50 exceeds (twice s=2 shell) plus absolute remaining mass
# moments, plus generic tail. Taylor degree20 throughout one interval.
DEG=20
poly=S.Rational(49,50)*Q.as_expr().subs(x,3+u/2)-S.Rational(1,12)
error=R(0)
for m,q,s,count,p,sign in items:
    # s=2 shell is nonnegative, and may use its signed P4 term.
    coef=s*count*(1 if s==2 else sign)
    part=S.Poly(p.as_expr().subs(x,3+u/2),u)
    lo,hi=expminus_interval(3*(q-1))
    t=R(q-1,2)
    tay=sum(S.Rational((-t)**j/R(factorial(j)))*u**j for j in range(DEG+1))
    poly-=coef*S.Rational(lo)*part.as_expr()*tay
    error+=abs(coef)*sum(abs(R(c)) for c in part.all_coeffs())*(hi-lo+lo*t**(DEG+1)/factorial(DEG+1))
poly=S.Poly(poly-S.Rational(error),u)
b=bernstein(poly.as_expr())
assert min(b)>1, min(b)
print('PASS: one exact Bernstein certificate on [3,7/2], minimum coefficient >1, complete shell-s=2 positivity and generic tail<1/12.')
print('THEOREM: epsilon_k(4,sigma)>0 for every k>=0 and sigma^2>=3.')
print('For k>=1, (Hk+Hk-1)*epsilon_k > A_x + Q(x)*exp(-x)/(25*(k+2)).')
Path(__file__).with_name('extension_bounds.txt').write_text('degree='+str(poly.degree())+'\nminimum Bernstein coefficient='+str(min(b))+'\nTaylor error='+str(error)+'\n')
```
