---
bibkey: connesconsanimoscovici2026spectralretainexactfirstrow
authors: trureturing research synthesis
year: 2026
title: "Retain exact first-row stationarity before paying the norm"
doi: null
url: https://github.com/the-omega-institute/trureturing/blob/a46069ef1b286052dfe8a7f474365272030b5ab7/Library/Weil/connesconsanimoscovici2026spectral.md#retain-exact-first-row-stationarity-before-paying-the-norm
claim: "Repository applications beginning with retain exact first-row stationarity before paying the norm. Each result uses the hypotheses stated in its section."
strata_touched: []
license: Apache-2.0
triage: anchor
---

# Research notes

The [source note](connesconsanimoscovici2026spectral.md) carries the bibliography and statement of scope. The [earlier version](https://github.com/the-omega-institute/trureturing/blob/a46069ef1b286052dfe8a7f474365272030b5ab7/Library/Weil/connesconsanimoscovici2026spectral.md#retain-exact-first-row-stationarity-before-paying-the-norm) records these sections in their original setting.

### Retain exact first-row stationarity before paying the norm

The preceding free coefficient ellipse discards the first equation of
$Cp=k$. Retain that equation for the SAME exact source-dependent
minimizer. This changes the coefficient set; it does not refine the
stopped nominal-response estimator or select a new fixed vector.
The Schur elimination and quadratic minimization used here are standard:
[Boyd--Vandenberghe, *Convex Optimization*, Appendix A.5.5,
pp.650--651](https://web.stanford.edu/~boyd/cvxbook/bv_cvxbook.pdf).
Their source-specific application below is repo-derived, without a
claim of a new general matrix inequality.

All quantities in this section are real, as in the inherited even
finite frame. Write

$$
C=\begin{pmatrix}A&c\\c&b\end{pmatrix},\qquad
k=\binom{k_1}{k_2},\qquad s=b-c^2/A.
$$

The first source is fixed independently of the uncertain second
source, so $A$ and $k_1$ are independent of that uncertainty. The exact
relations are

$$
\begin{aligned}
p_1&=k_1/A-(c/A)p_2,\\
p_2&=(k_2-ck_1/A)/s,\\
p^*Cp&=k_1^2/A+sp_2^2.
\end{aligned}
$$

In the existing positive-source representation,

$$
s=D_{\rm lo}
+f_b(C_0+t_+f_r^*f_r)^{-1}f_b^*\ge D_{\rm lo}.
$$

Hence the inherited $p^*Cp\le E_+$ also gives

$$
D_{\rm lo}p_2^2\le E_+-k_1^2/A.
$$

This constraint is used together with the signed Schur ratio, rather
than permitting $p_1$ and $p_2$ to vary independently in the former
ellipse.

Use the inherited inverse reference $R$, transport $T$, measured pair
$m=(m_1,m_2)$ and conditional core row

$$
b_V=b_{J,V}+m\Gamma+q,\qquad q^*q\preceq\overline\Delta S_F.
$$

The saved trace packet already supplies $R(\Gamma T)^*$, the two
regression reference actions. The only new mixed source quantities are
the two scalar entries

$$
\ell=(r_VT)R(\Gamma T)^*.
$$

No reference vector action is repeated. With the saved reference
energies $E_r=r_VTRT^*r_V^*$, $E_{\rm res}$ and
$E_{\rm complete}$, a reference centre and a complete radius for the
actual cross entry are

$$
\begin{aligned}
c_{\rm ref}
&=G_{12}+m_1+(r_VT)R(b_{J,V}T)^*+\ell m^*,\\
|c-c_{\rm ref}|
&\le\sqrt{E_rE_{\rm res}}
+\frac{\eta}{1-\eta}\sqrt{E_rE_{\rm complete}}.
\end{aligned}
$$

Here the finite reference cross is saved, not recontracted. The
conditional part uses Cauchy in the reference metric. The inverse
part uses the existing two-sided relative certificate. In particular,
$A=t_+^{-1}+G_{11}+r_VTP_+^{-1}T^*r_V^*$ is enclosed using the same
$E_r$ and $\eta$.

The second diagonal also has an available lower bound. Set

$$
B_J=D_{\rm lo}+G_{22}+2m_2+Q_J,
\qquad Q_J=mG^{-1}m^*.
$$

The saved mean reference energy $E_{\rm mean}$ and residual reference
energy upper give, by reverse triangle and the two-sided certificate,

$$
b\ge B_J+
\frac{\bigl(\sqrt{\operatorname{lb}E_{\rm mean}}
-\sqrt{E_{\rm res}}\bigr)_+^2}{1+\eta}.
$$

Its upper is the previously accepted $c_2$. The saved finite negative
coordinate plus the intersected far-coordinate interval enclose
$k_2$. These data enclose $s$ and the Schur ratio for $p_2$. Intersect
that interval with the energy bound above. Denote the resulting
interval by $[p_-,p_+]$. Empty or uncertified positive denominator
intervals stop the application.

Let $K$ be the saved five-response Euclidean Gram in its existing
order. Put

$$
x=k_1/A,\qquad y=c/A,\qquad
h_0=(1,-x,0,0,0)^*,\qquad
h_2=(0,y,-1,-m_1,-m_2)^*.
$$

For each SAME realization, the nominal reference-family norm squared
is exactly

$$
\mathcal N(p_2)=(h_0+p_2h_2)^*K(h_0+p_2h_2).
$$

The exact $K$ is PSD, so this quadratic is convex in real $p_2$.
Consequently

$$
\mathcal N(p_2)\le
\max\{\mathcal N(p_-),\mathcal N(p_+)\}.
$$

Three scalar contractions of the saved Gram enclose the constant,
half-linear and quadratic coefficients. Upward evaluation at both
endpoints gives $N_{\rm stat,0}$. This endpoint comparison holds for
every realization even though $x,y,m,p_2$ are dependent. Interval
hulls need not have jointly attainable corners; no such attainability
or PSD property of a full entry box is used.

Reuse the preceding conditional Euclidean trace $\tau_Q$ and the
complete inverse-reference error bound $e_{\rm inv}$. With
$P_2=\max(|p_-|,|p_+|)$ the complete bound is

$$
\begin{aligned}
e_{\rm cond}&\le
P_2\sqrt{\overline\Delta\tau_Q},\\
N_{\rm stat}&=
\bigl(\sqrt{N_{\rm stat,0}}+e_{\rm cond}+e_{\rm inv}\bigr)^2,\\
U_{\rm stat}&=-\mu+\delta N_{\rm stat}.
\end{aligned}
$$

The SAME family still has positive energy at most $E_+$, so the
accepted inverse-reference norm payment remains applicable.
The margin $\mu$, endpoint parameters and complete original $\delta$
are unchanged. Strict $U_{\rm stat}<0$ would exclude only the SAME
stronger endpoint comparison under all inherited premises. A
nonnegative sufficient upper is inconclusive about its actual sign.

The single directed application gives:

| Computed sufficient quantity | Enclosure |
|---|---:|
| Signed exact second coefficient interval | $[8.6391331,12.4704686]\cdot10^{-18}$ |
| Signed exact first coefficient interval | $[1.6769537,4.3412752]\cdot10^{-19}$ |
| Nominal norm-squared upper $N_{\rm stat,0}$ | $[3.0020727,3.0020728]\cdot10^{101}$ |
| Conditional response norm upper | $[1.6107661,1.6107662]\cdot10^{50}$ |
| Complete norm-squared upper $N_{\rm stat}$ | $[5.0266447,5.0266448]\cdot10^{101}$ |
| Original gain payment upper | $[2.1536571,2.1536572]\cdot10^{-33}$ |
| Complete sufficient quadratic upper | $[5.4658264,5.4658265]\cdot10^{-34}$ |
| Sufficient coefficient threshold lower | $[3.1971117,3.1971118]\cdot10^{-135}$ |

The normalized inherited margin remains in
$[1.6070745,1.6070746]\cdot10^{-33}$ and the original gain coefficient
remains in $[4.2844825,4.2844826]\cdot10^{-135}$. The complete
norm-squared upper is smaller than the preceding response-ellipse
upper by a factor in $(3.12,3.13)$. Its original gain payment still
exceeds the certified margin by a factor in $(1.34,1.35)$.
The complete sufficient upper is positive, so this application is
inconclusive about the SAME stronger comparison's actual sign.
The threshold is sufficient only, not maximal.

The signed coefficient intervals show that the exact first-row
constraint supplies information discarded by the previous ellipse.
They do not establish a jointly attained worst source or determine the
second-row source response. This estimator stops here. No present
formula, precision, source, direction or parameter retry follows.
Further joint information includes
$sp_2=k_2-ck_1/A$ coupled with the SAME residual $q$ that contributes
to both $c,k_2$ and the physical response; separately enclosing these
quantities has not settled the full payment.

The258-line source has SHA256
`e16031be55706d509027664c7bb0132a7a862e0fc1b1c31caeaec57dd0f28972`;
the9170-byte packet has SHA256
`169e858deb9f06ca677098da032849450074f794627eb0174711717abc5ca1b8`.
The one1024-working/640-export application takes<0.038870seconds
excluding serialization. Its only new geometric contractions are the
two mixed scalar dots and three contractions of the saved response
Gram. All accepted reference actions, Grams, traces, energies,
normalized margin, original complete allowance and scientific
producers/fixtures are reused without replay. No new inverse, solve,
reference vector action, source/far query or fixed vector is selected.

The [source and directed packet at the immutable experimental commit](https://github.com/the-omega-institute/trureturing-experiments/tree/54668e4c10f8df1043cb23534502d0ca2bc7dd20/docs/reports/weil-c27)
retain the sole application. All inherited actual/common-source,
domain, exact-frame, physical and Euclidean PSD, conditional-source,
two-sided reference, complete original512metadata allowance and
endpoint/charge/baseline-order premises remain. This is a
source-specific application of established inequalities. No generic
novelty, actual stronger-target sign, actual retained/cofinal
positivity, Robin, RH or Lean proof is claimed.


### Compare the same source's negative energy and physical cost jointly

The preceding scalar norm upper remains valid. A different comparison
retains the source-dependent negative energy until after the physical
cost is added. All saved norm and error bounds are reused unchanged.
This is a source-specific application of standard Schur elimination,
energy completion and quadratic norm expansion; the mathematical
method is not claimed as new. The Schur identities are those already
cited from Boyd--Vandenberghe, Appendix A.5.5.

For each SAME real source realization, reuse the exact minimizer and
write

$$
\alpha=k_1^2/A,\qquad
h=b-c^2/A>0,\qquad
\beta=k_2-ck_1/A,\qquad p_2=\beta/h.
$$

The accepted pointwise energy identity gives

$$
p^*Cp=\alpha+\beta^2/h\le E_+,
\qquad\beta^2\le eh,\quad e=E_+-\alpha\ge0.
$$

Here $E_+$ is the inherited uniform energy cap, whereas $\alpha,h$
and $\beta$ are the SAME realization's exact quantities. The saved
first-row remaining-energy upper already encloses $e$.

Let $n_0,\gamma,\rho_H$ denote the three saved coefficients of the
nominal Euclidean norm quadratic:

$$
\mathcal N_{\rm nom}
=n_0+2p_2\gamma+p_2^2\rho_H,\qquad \rho_H\ge0.
$$

These are coefficients of the SAME nominal reference response, with
the actual source-dependent coefficients retained. The conditional
row and inverse-reference effects are still separate paid errors.
Substituting $p_2=\beta/h$ and using the energy inequality only on
the nonnegative square term gives

$$
\mathcal N_{\rm nom}
\le n_0+\frac{2\beta\gamma+e\rho_H}{h}.
$$

The sign of $\beta\gamma$ is kept. No absolute cross support is
substituted. In particular, $\beta$ in the energy, cross and negative
quadratic belongs to one realization.

The previous nominal norm-squared upper $N_0$ and complete norm-error
uppers $e_{\rm cond},e_{\rm inv}$ are unchanged. Set

$$
\varepsilon=e_{\rm cond}+e_{\rm inv},\qquad
K_{\rm err}=2\sqrt{N_0}\,\varepsilon+\varepsilon^2.
$$

Triangle and $\mathcal N_{\rm nom}\le N_0$ imply

$$
\|Aw\|^2\le\mathcal N_{\rm nom}+K_{\rm err}.
$$

This is the expansion of the existing complete norm payment. It
neither sharpens its components nor drops their cross terms.

The old endpoint's exact quadratic on this family is
$-d+\alpha+\beta^2/h$. The SAME strengthened endpoint lower comparison
adds at most $\delta\|Aw\|^2$ under the inherited baseline ordering.
Consequently its family quadratic satisfies

$$
Q_{\rm str}(w)\le-\Omega/h,
$$

where

$$
\boxed{
\Omega=
\bigl(d-\alpha-\delta(n_0+K_{\rm err})\bigr)h
-\beta^2-2\delta\beta\gamma-\delta e\rho_H.
}
$$

This comparison forms the SAME source's negative energy minus its
physical cost before taking a uniform bound. It uses the original
$\delta$, endpoint $t_+$ and charge floor $D_{\rm lo}$. No new
source, minimizer, reference action, inverse, Gram or trace is needed.

Evaluate the saved scalar enclosures outward, using the accepted
upper for $e$ and the upper for $\rho_H$. The exact $\rho_H$ is
nonnegative, so these substitutions have the required direction.
The interval products enclose every common realization without
asserting that their corners can occur simultaneously. Round the
resulting lower $\underline\Omega$ to the640 grid before normalization.
For the saved $h\in[h_-,h_+]$,

$$
Q_{\rm str}(w)\le
\begin{cases}
-\underline\Omega/h_+,&\underline\Omega>0,\\
-\underline\Omega/h_-,&\underline\Omega\le0.
\end{cases}
$$

Only a strictly negative complete upper excludes this endpoint lower
comparison. Monotonicity then covers the inherited dominated parameter
range $0<t\le t_+$ and $D\ge K\ge D_{\rm lo}$ for each SAME source.
The exact witnessing vector may depend on that source; a common fixed
vector is not asserted. The comparison is the particular sufficient
lower comparison used by this proof route. Its failure does not
determine the actual retained Weil form or its cofinal limit.

The single directed application gives:

| Computed sufficient quantity | Enclosure |
|---|---:|
| Complete squared-error cost upper $K_{\rm err}$ | $[2.0245720,2.0245721]\cdot10^{101}$ |
| Complete coefficient $d-\alpha-\delta(n_0+K_{\rm err})$ | $[7.1552412,7.1552413]\cdot10^{-32}$ |
| Signed cross gain $-2\delta\beta\gamma$ | $[3.5658829,4.0047579]\cdot10^{-31}$ |
| Conditional energy-cost upper $\delta\overline e\,\overline\rho_H$ | $[9.0037697,9.0037698]\cdot10^{-31}$ |
| Rounded sufficient numerator lower $\underline\Omega$ | $[2.0929367,2.0929368]\cdot10^{-30}$ |
| Complete uniform quadratic upper | $[-3.6680036,-3.6680035]\cdot10^{-33}$ |

Thus the rounded numerator lower is strictly positive and the
complete uniform upper is strictly negative. Under ALL inherited
premises, every admissible SAME source has a source-dependent
negative vector for this particular strengthened endpoint LOWER
comparison, throughout its dominated range
$0<t\le t_+$ and $D\ge K\ge D_{\rm lo}$.
This excludes that sufficient comparison route. It does not establish
a common fixed vector, an actual retained/cofinal Weil sign, Robin
or RH. The original allowance and every saved error payment remain.

The positive sufficient upper from the preceding norm estimate was
inconclusive. The new result comes from retaining the SAME source's
negative energy and physical cost in one numerator. It does not
invalidate the older norm bound or sharpen its components.
Under the stated premises, this lower-comparison route now stops;
continued research requires the actual retained form or a different
comparison with an explicitly justified bridge to it.

The170-line source has SHA256
`d64767daa7375eb460e44d7051b5c966c1ed38ec85797dbb86191fb753503d03`;
the7434-byte packet has SHA256
`cdb77c01221bd7289c5c593c928360471075b4d43850aec7bc75c410d9cf09da`.
The sole1024-working/640-export scalar application takes
<0.029441seconds excluding serialization. It performs zero new
geometric contractions, Grams, traces, reference actions, inverses,
solves, source/far queries or fixed-vector selections. All accepted
scientific producers and fixtures are reused without replay; no
source, direction, parameter, precision or present-formula retry is
performed.

The [source and directed packet at the immutable experimental commit](https://github.com/the-omega-institute/trureturing-experiments/tree/d21b88f6c9c4db3a7d16b0668680a33a63b4025e/docs/reports/weil-c27)
retain the single application. This is a numerical certificate for
the specified conditional comparison, not a Lean proof or a generic
novelty claim. All inherited actual/common-source, domain,
exact20frame, physical and Euclidean PSD, conditional-source,
two-sided reference, complete original512metadata allowance,
normalization, endpoint-charge and baseline-order premises remain.

## One propagated positive row for the actual prime slack

Keep the SAME actual $c=27$ clipped prime operator, common form/domain,
global cancellation $H_{\rm ext}-T=A_\Gamma-\Lambda-C_{\rm p}$,
and $\Lambda\preceq A_\Gamma-(59/10)I$. Reuse the
[weighted Schur formula](liu2026tailcompensation.md#a-source-formula-application-to-the-actual-prime-block-at-c9).
The particular old endpoint lower comparison remains excluded.
The application here only sharpens a global bound on the actual
prime operator; it supplies no sign of the actual retained form.

Put $L=\log27/2$ and

$$
q_0(x)=1+\frac{29}{50}(x/L)^2,\qquad
q_1=C_{\rm p}q_0,\qquad
R_1=\mathop{\rm ess\,sup}_{x\in(-L,L)}
\frac{C_{\rm p}^2q_0(x)}{q_1(x)}.
$$

This is one canonical positive-weight propagation, not a new Schur
theorem or a weight optimization. Both $q_0$ and $q_1$ are even.
The shift $-\log2$ is active everywhere on $[0,L]$, so
$q_1\ge(\log2)/\sqrt2>0$ there and, by reflection, on the full
interval. Its upper bound is finite because the prime sum is finite.

### Exact ordered clipping and a finite ratio certificate

For $x\in[0,L]$ use $e=\exp(L-x)\in[1,\sqrt{27}]$.
A signed shift has factor $a=n$ or $1/n$, with weight
$w_n=(\log p)/\sqrt n$ when $n=p^k$. It is active exactly when

$$
a<e<27a.
$$

An ordered two-step path $(a,b)$ contributes to $C_{\rm p}^2q_0$
only when, in addition, $ab<e<27ab$. Thus both its intermediate
and final points must remain in the interval. The possible switches
$a,27a,ab,27ab$ are rational. Group equal factors and sort those in
$(1,\sqrt{27})$ exactly; their membership is decided by rational
squares. This supplies the exact cell order independently of the
uncertain logarithms. A rational sample between consecutive switch
labels only selects the constant active set; it is not sampled
quadrature or a numerical maximum search. Isolated switch points
do not change the operator or its essential bound.

On an exact normalized cell $[l,r]$, write $z=(1-t)l+tr$.
Each term $1+(29/50)(z+s)^2$ has degree-two Bernstein coefficients

$$
1+\frac{29}{50}(l+s)^2,\quad
1+\frac{29}{50}(l+s)(r+s),\quad
1+\frac{29}{50}(r+s)^2.
$$

Let $D_i,N_i$ be the resulting coefficients of $q_1$ and
$C_{\rm p}^2q_0$. All three $D_i$ are certified positive. Since
the Bernstein basis functions $B_i(t)$ are nonnegative,

$$
\frac{\sum_iN_iB_i(t)}{\sum_iD_iB_i(t)}
=\sum_i\frac{D_iB_i(t)}{\sum_jD_jB_j(t)}\frac{N_i}{D_i}
\le\max_i\frac{N_i}{D_i}.
$$

The saved rational logarithm enclosures and outward Arb arithmetic
enclose the exact endpoints, weights and coefficients. Exporting
each cell upper outward to the 640 grid preserves the direction.
The bound below is the maximum of those certified cell uppers,
not a claim that the true essential maximum attains it.

### Global slack and the complete source budget

Weighted Schur gives $C_{\rm p}\preceq\overline R_1 I$ and hence

$$
H_{\rm ext}-T\succeq gI,\qquad
g=59/10-\overline R_1.
$$

When $g>0$, taking the infimum over the SAME legal finite $E$
coordinate gives $\Pi\succeq gI$ on $O$. No preservation of
Fourier bands by $C_{\rm p}$ is assumed. For the SAME archived
full $u=\mathcal Mw_0$, use its accepted complete squared-norm
upper $N$ and $0<h_{\rm lo}\le h=\langle w_0,u\rangle$.
The full far action remains included in $N$. Standard Cauchy gives

$$
uu^*\preceq NI\preceq\frac Ng\Pi,\qquad
\mathcal M+\rho uu^*\preceq\mathcal M+\Pi=\mathcal A,
\quad 0\le\rho\le\frac gN.
$$

The coefficient $\rho$ is distinct from the normalized parameter
$\tau=h\rho$ and the shrink parameter $\tau/(1+\tau)$.
In particular the inherited excluded coefficient endpoint is
$t_+\simeq2.531919772\cdot10^{-5}$; the earlier $0.0272333894$
is a normalized $\tau$ cap, not that coefficient. The directed
comparison below uses $g/N$ and the exact saved $t_+$.

The single directed application supplies:

| Certified sufficient quantity | Directed bound |
|---|---:|
| Row upper $\overline R_1$ | $<5.53914888029651$ |
| Actual slack lower $g$ | $>0.36085111970349$ |
| Complete-source directional budget upper $N/g$ | $<12585.2937174196$ |
| One eligible rank-one coefficient $\rho_{\rm cert}=g/N$ | $>7.9457819773874\cdot10^{-5}$ |
| Its normalized parameter lower $h_{\rm lo}\rho_{\rm cert}$ | $>0.08546502014787$ |

In particular, under the stated premises,

$$
\boxed{H_{\rm ext}-T\succeq\frac9{25}I,\qquad
\Pi\succeq\frac9{25}I.}
$$

This strengthens the inherited $1/632$ floor using the actual
nonlocal prime operator. The complete-source norm and far bound
are unchanged. The supplied coefficient satisfies
$\rho_{\rm cert}>3t_+$, beyond the range of the stopped endpoint
exclusion. This comparison of scales is an eligibility result;
the missing actual joint retained-sign estimate is separate.
It does not evaluate or revive the excluded lower construction.
The value is one certified sufficient coefficient, not a maximum
of all eligible coefficients.

All original actual common-form/domain, SAME-source, unitary mass,
finite-short and sound-cache premises remain. This is a conditional
numerical application of established weighted Schur, Bernstein and
rank-one inequalities, without a Lean or generic novelty claim.
An eligible coefficient does not establish the joint retained
Gamma/pole/prime sign, cofinal positivity, Robin or RH.

The 233-line source has SHA256 `0b72a6ba263c545fd6ed03958c8d4e8ff82faf05197eb9eee03dc02a81c3f767`; the 138683-byte
directed packet has SHA256 `935b2c0707c3187fa652730b1e40d5937a4e071158b7cb9f1f4a6a78f8459ce6`. The single application
uses 102 exact support cells and 9350 active ordered path-cell
contributions, with 1024 working/640 export bits. It takes
<0.103267seconds excluding serialization. Accepted logarithms,
full-source energies, complete far bounds and endpoint data are read
without replaying their producers or fixtures. There is no new
source action, Gram, inverse, solve or far query and no propagation
order, weight, parameter, precision or partition scan.

The [source and directed packet](https://github.com/the-omega-institute/trureturing-experiments/tree/e08384fdadbf3cf9cd135c824c8d85a480439502/docs/reports/weil-c27)
retain this one application.


### A whole-inverse consumer and its necessary scalar check

The propagated positive row supplies a uniform actual surplus. To use it
on all retained coefficients, reuse the existing inverse order and actual
residual identity, with the SAME original exact support trial $Y$:

$$
H_{\rm ext}\succeq T+gI,\quad T=\Lambda+B_{\rm GP}>0,\qquad
Q=A_N-C_N^*Y-Y^*C_N+Y^*H_{\rm ext}Y,
$$

$$
R=C_N-H_{\rm ext}Y,\qquad S_N=Q-R^*H_{\rm ext}^{-1}R.
$$

All inherited actual common form/domain, basis, trial and sound-cache
premises remain. The bounded operator $T$ keeps the complete positive even
Gamma boundary and pole. The original nineteen-channel Young comparison
satisfies $\overline W\succeq T^{-1}$ on the residual range and
$Q-R^*\overline W R\succeq L_*$, at its original $\rho=1/32$.

For any valid $T\preceq M_T I$, the standard positive-operator calculus
gives

$$
H_{\rm ext}^{-1}\preceq(T+gI)^{-1}\preceq cT^{-1}
\preceq c\overline W,\qquad c=\frac{M_T}{M_T+g}<1,
$$

where comparison with $\overline W$ is on that same residual range.
Consequently there is a coefficient-uniform sufficient lower target

$$
\boxed{S_N\succeq\mathcal L_{\rm unif}
:=cL_*+(1-c)Q.}
$$

Indeed, $Q-cR^*\overline W R
=c(Q-R^*\overline W R)+(1-c)Q$.
The actual $H_{\rm ext}$ need not be bounded; its inverse comparison uses
the inherited closed-form order. This is an application of the existing
operator-order and residual results, without a new general theorem.

The missing separate diagonals of the full initial-trial matrix $Q$
cannot be recovered from a scalar $Q(v)$. A cached scalar nevertheless
supplies a necessary check before producing that matrix. Take the SAME
exact256-bit, all1281-coordinate direction saved by the original
nineteen-channel test, and put

$$
q=Q(v)>0,\qquad\ell=v^*L_*v<0.
$$

Its finite dual packet pins that exact direction and original trial.
For this fixed comparison,

$$
v^*\mathcal L_{\rm unif}v=\frac{M_T\ell+gq}{M_T+g}>0
\quad\Longleftrightarrow\quad
M_T<M_{\rm crit}(v;g):=\frac{gq}{-\ell}.
$$

A negative upper excludes the sufficient target before any complete
retained factorization. A positive lower would pass only this necessary
direction check.

The [cached contraction consumer](https://github.com/the-omega-institute/trureturing-experiments/tree/11b6f791e7ef9acbd2924d89e17dd43da795006a/docs/reports/weil-c27)
uses all exterior weights1281–32768, including the selected support, and
the positive constant far weight $D$. Let

$$
\lambda_{\max}=\max\{W_n^{-1}:1281\le n\le32768,\ D^{-1}\}.
$$

The complete Gamma bound G2 and the positive even pole supply the fixed
rational bound

$$
M_T=\lambda_{\max}+\frac{22}{3}+\frac{729}{364}+\frac{52}{5}.
$$

For its Gamma part, use $\pi<22/7$, $e^2>7$, $\sqrt{27}>5$ and
$\log27<4$ in G2. Its two terms are then bounded by $22/3$ and
$729/364$. The complete even pole has norm at most
$4\sinh(\log27/2)=52/\sqrt{27}<52/5$. Restriction/compression preserves
these norm upper bounds. This uses the full boundary, including every
Gamma rate. The reciprocal maximum uses all exterior modes rather than
only the residual rows after the selected support.

| Quantity | Rounded value or enclosing interval |
|---|---:|
| $\lambda_{\max}$, attained on the far constant | $3.30454609429024$ |
| Supplied complete norm upper $M_T$ | $23.04062668037082$ |
| Accepted uniform surplus lower $g$ | $0.360851119703494$ |
| Whole-inverse contraction $c$ | $0.984579985811736$ |
| Same cached initial-trial $Q(v)$ | $2.97162648706417\cdot10^{-30}$ |
| Same cached $v^*L_*v$ | $-1.17771656935993\cdot10^{-31}$ |
| Necessary ceiling $M_{\rm crit}(v;g)$ | $[9.1050323405,9.1050323406]$ |
| $v^*\mathcal L_{\rm unif}v$ | $[-7.013309373,-7.013309371]\cdot10^{-32}$ |

The archived exact rational endpoints determine the sign. One fixed
Fraction-only consumption takes0.18862seconds, using four pinned packets.
It supplies the norm bound and necessary comparison without another
trial quadratic, residual, Gram, inverse, solve, far query or full target.
No accepted scientific producer or fixture is replayed, and no norm,
weight, direction, parameter or precision scan is used.

This fixed uniform-contraction target is therefore insufficient. The
actual norm of $T$ and the actual retained Weil sign remain undetermined
by this check. A stronger common inverse-residual estimate still needs its
full joint coupling and good-block metric; a scalar initial-trial value
cannot replace those data. The earlier stopped rank-one endpoint family
remains a separate insufficient construction. There is no actual
retained/cofinal positivity, Robin, Lean or RH conclusion here.

#### A whole-space Young gain on the saved nineteen channels

The existing inverse-order, variational projection and good-block Woodbury
interfaces can consume the accepted uniform surplus without a new complete
initial-trial matrix. Keep the SAME actual form/domain, original exact
support trial $Y$, residual $R$, retained basis and sound-cache premises.
Write $J_0=\{1281,\ldots,32768\}$, including the selected support
$E=\{1281,\ldots,2048\}$, and $\mathcal F=\{32769,\ldots\}$.
Use the original nineteen channels and their saved matrices

$$
A=U_{J_0}^*W_{J_0}U_{J_0},\qquad
\beta=U_{J_0}^*W_{J_0}R_{J_0},\qquad
s=1+33\delta_{\rm ch},\qquad\rho=1/32.
$$

Here $A$ includes $E$ even though $R_E=0$ allows its omission from the
production of $\beta$. The charge $\delta_{\rm ch}$ is the original
nineteen-channel far Gram upper, decoded with its original640-bit grid
and1024-bit working precision. It is not any later source-defect charge.

The old comparison restricted to the residual range cannot by itself be
inverted as a full-space statement. Instead apply the SAME Young argument
to every exterior vector, including vectors with nonzero $E$ components.
This gives the full exterior inverse majorant

$$
\mathcal V=
\left[W_{J_0}-W_{J_0}U_{J_0}(A+sI)^{-1}U_{J_0}^*W_{J_0}\right]
\oplus(1+\rho)W_{\mathcal F}
\succeq(\Lambda+UU^*)^{-1}\succeq T^{-1}.
$$

Indeed, in the existing Woodbury variational upper bound insert
$z=(A+sI)^{-1}U_{J_0}^*W_{J_0}x_{J_0}$. Young's inequality pays the far
mixed term by $\rho\|x_{\mathcal F}\|_W^2$ and
$\rho^{-1}z^*U_{\mathcal F}^*W_{\mathcal F}U_{\mathcal F}z$.
The additional far channel Gram costs another
$z^*U_{\mathcal F}^*W_{\mathcal F}U_{\mathcal F}z$.
Their combined channel charge is therefore
$(1+\rho^{-1})\delta_{\rm ch}=33\delta_{\rm ch}$.
No cancellation specific to $R_E=0$ is used in this full-vector argument.

Woodbury also gives

$$
\mathcal V^{-1}=
\left[\Lambda_{J_0}+s^{-1}U_{J_0}U_{J_0}^*\right]
\oplus\frac{\Lambda_{\mathcal F}}{1+\rho}.
$$

Consequently $H_{\rm ext}\succeq T+gI\succeq\mathcal V^{-1}+gI$ and

$$
K_g:=\mathcal V-(\mathcal V^{-1}+gI)^{-1}
=g\mathcal V^2(I+g\mathcal V)^{-1}\succ0.
$$

This uses inverse order followed by functional calculus of the single
operator $\mathcal V$. It does not assume operator monotonicity of
$t^{-1}-(t+g)^{-1}$.

All original far payments remain in

$$
L_*=Q-R^*\mathcal VR-\mathcal E_{\mathcal F},\qquad
\mathcal E_{\mathcal F}=(1+\rho)
(F_{\rm up}-R_{\mathcal F}^*W_{\mathcal F}R_{\mathcal F})\succeq0.
$$

The signed far core is still only part of its paid positive Gram upper;
its complete operator allowance is retained. Thus

$$
S_N\succeq L_*+R^*K_gR.
$$

To use the saved thin observations, set

$$
\Phi=\iota_{J_0}W_{J_0}U_{J_0},\qquad C_A=I+A/s,\qquad
\ell_\Lambda=\max_{n\in J_0}W_n^{-1}.
$$

Only finite middle weights enter this maximum because $\Phi$ has no far
component; all selected $E$ weights still enter. The identities
$\Phi^*R=\beta$ and
$K_g^{-1}=\mathcal V^{-1}+g^{-1}\mathcal V^{-2}$ give

$$
\Phi^*K_g^{-1}\Phi
=AC_A+g^{-1}C_A(U_{J_0}^*U_{J_0})C_A
\preceq D_g:=AC_A+\frac{\ell_\Lambda}{g}C_AAC_A.
$$

The last step uses $U_{J_0}^*U_{J_0}\preceq\ell_\Lambda A$.
For $D_g\succ0$, square completion in the common channel vector $z$ yields

$$
v^*R^*K_gRv\ge2\Re z^*\beta v-z^*D_gz,
\qquad
\boxed{S_N\succeq\mathcal L_g^{(19)}
:=L_*+\beta^*D_g^{-1}\beta.}
$$

This is a joint gain for all retained coefficients. No unsaved
unweighted-channel Gram, complete $Q$ or residual Gram is supplied by
this derivation. It cannot be added to another projection of the SAME
$K_g$ without paying their common observation Gram.

A necessary screen reuses the SAME saved exact256-bit full1281-coordinate
direction $v$. With $u=\beta v$ and the already saved $\ell_v=v^*L_*v$,
it evaluates $\ell_v+u^*D_g^{-1}u$ once. A strictly negative upper rejects
this fixed sufficient target before a new good-block action. A positive
lower passes only this direction and requires the fully paid test

$$
\Sigma_*+\beta_V^*(D_g+\Omega_\beta)^{-1}\beta_V,\qquad
\beta_V=\beta_{\rm bad}-\beta_GX,\qquad
\Omega_\beta=\beta_GP^{-1}\beta_G^*.
$$

Here $P,X,\Sigma_*$ are the saved1263-positive block, old18-column lift
and18-coordinate complement. The old lift and the archived two-row
metric do not provide the inverse action on the nineteen new right sides.
If needed, that action is a new query using the saved $P$ as input; the
old lift solve is not repeated. This is the existing Woodbury interface
with its required good-block payment, not a different inverse algorithm.

The [fixed staged application and new joint metric](https://github.com/the-omega-institute/trureturing-experiments/tree/29e7df207a22d193d516c767dd801a59e760d833/docs/reports/weil-c27)
retain these exact common-object bindings.

The one fixed application takes102.73939seconds; its new19-RHS solve takes
93.58200seconds. The consumer uses1024-bit working precision and a
640-bit output grid, with the exact original charge and all finite middle
weights retained.

| Quantity | Rounded value or enclosing interval |
|---|---:|
| Accepted $g$ | $0.360851119703494$ |
| All-middle reciprocal bound $\ell_\Lambda$ | $3.30451557620074$ |
| Original channel-tail charge $\delta_{\rm ch}$ | $0.000106746688356027$ |
| Original $s=1+33\delta_{\rm ch}$ | $1.00352264071575$ |
| Saved $v^*L_*v$ | $[-1.177716570,-1.177716569]\cdot10^{-31}$ |
| New direction gain $(\beta v)^*D_g^{-1}(\beta v)$ | $[2.250035340,2.250035341]\cdot10^{-31}$ |
| New sufficient target on that SAME $v$ | $[1.072318771,1.072318772]\cdot10^{-31}$ |
| First paid-complement leading minor | $[-3.207347831,3.207347831]\cdot10^{-16}$ |

All19 leading minors of $D_g$ are certified positive, and the saved-direction
screen has a strictly positive lower endpoint. The consumer therefore completes the new1263-by19 inverse
action,19-by19 $\Omega_\beta$ and19-by18 $\beta_V$, using the saved old
18-column lift. All19 leading minors of $D_g+\Omega_\beta$ also pass.
The first leading minor of the resulting18-coordinate complement contains
zero. The fixed application stops there: neither positivity nor failure
of this sufficient target is established. The earlier positive scalar is
only a necessary-direction result.

The new inverse actions and their joint metric are archived for reuse.
they need not be produced again. No original channel, residual, trial,
far Gram, positive-prefix, old lift or inertia fixture is replayed.
Reconstructing the saved positive block supplies input to the new right
sides, rather than repeating the original target producer. There is no
parameter, weight, cutoff, source, direction or precision scan. The stopped
whole-norm contraction and rank-one endpoint families remain stopped.
Under the inherited actual form/domain, exact-trial, normalization and
sound-cache premises, the common lower-bound bridge and the displayed
necessary pass are available. The paid full-target sign, actual retained
and cofinal Weil positivity and Lean verification remain open.

#### Keep the paid channel border before eliminating its inverse

The existing one-negative-core determinant and Schur/Haynsworth interfaces
also apply directly to the SAME fixed nineteen-channel lower target.
Reuse its newly saved joint arrays

$$
D=D_g+\Omega_\beta\succ0,\qquad B=\beta_V,\qquad
C=\Sigma_*+B^*D^{-1}B.
$$

The matrices have dimensions19,19-by18 and18 respectively. Both the old
inertia $\operatorname{inertia}(\Sigma_*)=(17,1,0)$ and the19 positive
leading-minor certificates for $D$ are already available. They are inputs
to this application; their computations are not repeated.

Instead of evaluating the inverse in $C$, retain the coupled border

$$
\mathcal Z=\begin{pmatrix}D&B\\B^*&-\Sigma_*\end{pmatrix}.
$$

Schur's determinant identity gives

$$
\det\mathcal Z=\det D\,\det(-C)=\det D\,\det C,
$$

because the lower block has even dimension18. The gain $B^*D^{-1}B$ is
positive semidefinite, so the old17 strictly positive eigenvalues give
at least17 strictly positive eigenvalues of $C$. Since $\det D>0$,

$$
\boxed{C\succ0\iff\det\mathcal Z>0,\qquad
n_-(C)=1\iff\det\mathcal Z<0.}
$$

The second equivalence concerns a nonzero determinant; no zero direction
occurs in that case. The updated good block
$P+\beta_G^*D_g^{-1}\beta_G$ remains positive, so its Schur
complement $C$ transports this classification to the fixed1281 lower target
$\mathcal L_g^{(19)}=L_*+\beta^*D_g^{-1}\beta$.
A zero-containing determinant enclosure classifies neither sign. These
are applications of the already owned inertia and determinant methods,
not a new RH criterion or a new determinant algorithm.

The new entry enclosure is formed from the saved $D,B,\Sigma_*$ before
explicit inverse elimination. The SAME $B$ fills both off-diagonal blocks;
$D$ and $\Sigma_*$ may be symmetrized by averaging their transpose
entries. This preserves their actual symmetric matrices. The accepted
positivity premise refers to the actual $D$, while the serialized box
need only contain it. No independently chosen endpoint matrix is used
as a Loewner upper or lower bound.

A single37-by37 FLINT determinant uses the unchanged1024-bit working
precision. Its absolute export grid is $640\cdot37+64=23744$ bits,
following the existing degree-aware rule. Supporting its exact decimal
endpoint strings is a serialization setting, not a precision increase.
No old determinant, inertia, inverse action, $D_g$, joint metric, residual,
source, far Gram or trial producer is rerun. There is no balancing,
parameter, basis, direction, cutoff, weight or precision scan.

The [source and exact archived result](https://github.com/the-omega-institute/trureturing-experiments/tree/0f72c75a1653fedddf023a8c9cdb32b7a41459c7/docs/reports/weil-c27)
are pinned at source/data commit `0f72c75a1653fedddf023a8c9cdb32b7a41459c7`.
The single application takes0.119342seconds and returns
`inconclusive-coupled-border-determinant`.

| Quantity | Value or enclosing interval |
|---|---:|
| Working precision | 1024bits |
| Saved matrix-entry grid | 640bits |
| Coupled-border dimension | 37 |
| Determinant export grid | 23744bits |
| New native determinant calls | 1 |
| Coupled-border determinant | $[-1.391,1.391]\cdot10^{-1859}$ |
| New solve, inverse, source or Gram calls | 0 |
| Old determinant or inertia fixture replays | 0 |

The exact dyadic determinant endpoints have opposite signs. The displayed
rounded enclosure therefore certifies neither positivity nor a negative
direction of the fixed lower target; it is not an exact-zero certificate.
Both target-sign flags remain false. The application stops without a new
minor, determinant, balancing, precision or parameter retry.

This archive supplies the result of the previously missing coupled-border
application; no accepted19-RHS action or earlier scientific certificate
needs recomputation. Under the inherited actual form/domain, original
exact-trial, normalization and sound-cache premises, the earlier common
lower-bound bridge remains available. The paid fixed-target sign, actual
retained/cofinal Weil positivity and Lean verification remain
open. A bounded certificate for this single trial cannot supply a uniform
cofinal estimate or the core-density and continuity bridge needed to pass
to all admissible tests.


### Complete original-source restricted inertia at eta one

The [complete directed certificate](https://github.com/the-omega-institute/trureturing-experiments/tree/ec7c9fc8c5bbe14a41ef9e3f8b083706831422e2/docs/reports/weil-c27/signed-restriction-eta1)
now supplies the formerly missing original112 inertia `(56,56,0)`.
All112 coordinates are covered exactly once by65 invertible signed pivot
blocks. The already paid21 strictly negative coordinates give original133
border inertia `(56,77,0)` and same-source restriction inertia `(1261,0,0)`.

For the unchanged1263-dimensional positive good metric $P$, retain the two
independent rows $B$, saved actions $PX=B^*$, $G=BX>0$, and the complete
physical majorant

$$
F_0=F K_f F^*+\epsilon I\succeq0,\qquad
\epsilon=\frac{27852372618143874844}{2^{512}}+2^{-542}.
$$

For a full orthonormal basis $Z$ of $\ker B$, the inherited bordered identity
is

$$
\operatorname{In}\bigl(Z^*(P-F_0)Z\bigr)
 =\bigl(1205+n_+(T_{112}),\ n_-(T_{112})-56,\ n_0(T_{112})\bigr).
$$

Thus this count establishes $F_0\prec P$ on $\ker B$, under those original
common-source and action identities. It retains every original good mode,
physical weight, boundary contribution and the complete isotropic allowance.
The partition remains1263 good and18 remaining modes, total1281.
In particular the eta-one restricted domination premise is now paid. The
separate same-source full-border budget is still required; this restricted
count does not determine the actual retained Weil sign.

The successful calculation fixes an exact upper triangular dyadic change
of basis with positive power-of-two diagonal, and then evaluates its full
congruence outward. This basis is invertible independently of the accuracy
of its approximate construction. Midpoint signs do not supply the count.
The two earlier uncertain-pivot eliminations did not establish singularity.
No large1263-dimensional Gram replay was needed for the completed count.

The archive pins all17 files, the executed arithmetic source, the original
contractions and reduction, the fixed basis, the complete interval pivot
transcript, and the independent six-fixture review. The final count took
170.580775291seconds with174096384bytes peak RSS; its actual calculation
and native execution both exited0. The result JSON has SHA256
`53c79a0f9a355b1126482f5e02ba009df8d1515dc6e62556fcbdcf00de942412`.
The portable driver can verify the archived files or replay the small
reduction and fixed-basis count; it does not repeat the large Gram.

This is a finite numerical certificate conditional on the stated source
and action identities. Hash agreement authenticates bytes and does not
prove those identities. No particular rational eta below one, matching
positive downstream budget, new Lean theorem or official kernel acceptance
is supplied here. Neither cofinal Weil positivity, the strict Robin
inequality for every integer above5040, nor RH follows from this count.

### A high-complement norm improves the complete inverse allowance

Keep the SAME actual $c=27$ exterior, $N=1280$, complete $T=\Lambda+B_{\rm GP}$, original support trial $Y$, residual $R$, all nineteen channels, far allowance and source/error premises of the whole-inverse comparison. Reuse its actual surplus $H_{\rm ext}\succeq T+(9/25)I$. The following is a paper application of the existing actual high-mode Gamma estimates and discrete Hilbert bound, not a new Hilbert-transform theorem, numerical execution or retained-sign certificate.

The old $M_T$ uses uncompressed Gamma and pole bounds. The actual exterior contains only Fourier modes $|n|\ge n_0=N+1$. Put $d=\log27<4$, $\omega_n=2\pi n/d$, and $b_j=2j+1/2$. Reuse `arithmetic_archimedean_high_mode_bounds` from [the actual high-mode source](../../D5/S3/Weil/ZetaBridge/WeilArchimedeanHighModeBounds.lean), the [existing full-form high-mode application](../../docs/develop/theory/RH_RESEARCH_LANE_THEORY.md#5-整个高补空间的统一下界), and G1--G3's same physical Fourier realization. In particular

$$
|s_\Gamma(n)|\le1+|\omega_n|^{-1}.
$$

For the Gamma boundary $B_\Gamma=Q_\Gamma-q_{D_L}$, its off-diagonal entry is the already identified divided difference
$(s_\Gamma(n)-s_\Gamma(m))/(\pi(m-n))$, up to the common phase unitary. Its diagonal correction is

$$
\delta_n=\frac2d\sum_{j\ge0}
\frac{(1-e^{-b_jd})(b_j^2-\omega_n^2)}{(b_j^2+\omega_n^2)^2},
\qquad
|\delta_n|\le\frac1{\pi|n|}+\frac d{2\pi^2n^2}.
$$

The displayed sum is the existing absolutely convergent correction series; its bound uses the same $1+|\omega|^{-1}$ majorant. The two-sided discrete Hilbert matrix $1/(\pi(m-n))$, with zero diagonal, has norm one. Compress it to $|n|\ge n_0$ before taking its commutator with the bounded diagonal $s_\Gamma$. Adding the diagonal correction gives on the actual high Fourier space

$$
\|P_{>N}B_\Gamma P_{>N}\|
\le2+\frac{d+1}{\pi n_0}+\frac d{2\pi^2n_0^2}
<\frac{1001}{500}.
\tag{HCN1}
$$

Here $n_0=1281$, $d<4$ and $\pi>3$ give the final rational bound. This norm estimate restricts to the complex even exterior. It is an operator bound, not a diagonal-only comparison, and includes every Gamma rate. The common closed-form extension is exactly G1--G3's existing bounded-correction extension.

The full even pole is $2|\langle\cosh(x/2),f\rangle|^2$. In the same normalized exterior cosine basis its compressed norm is

$$
\|P_{>N}P_{\rm even}P_{>N}\|
=\frac{4\sinh^2(d/4)}d
 \sum_{n>N}\frac1{(\omega_n^2+1/4)^2}
\le\frac{d^3\sinh^2(d/4)}{12\pi^4N^3}
<\frac1{1000}.
\tag{HCN2}
$$

This follows directly from the already retained pole moments, or from the singleton channel in the pole update. Use $\sum_{n>N}n^{-4}\le1/(3N^3)$, $d<4$, $\sinh(d/4)<3/2$ and $\pi>3$. Both pole evaluations are retained; positivity here uses the even sector.

The accepted whole-exterior reciprocal bound gives $\Lambda\preceq(331/100)I$, including the far constant. HCN1--HCN2 therefore give the SAME complete operator a smaller norm bound

$$
0<T\preceq\left(\frac{331}{100}+\frac{1001}{500}
                       +\frac1{1000}\right)I
\prec\frac{16}{3}I.
\tag{HCN3}
$$

No old weight, retained direction or arithmetic input is changed. In particular no prime term has been dropped from $H_{\rm ext}\succeq T+(9/25)I$; its prime debt was paid by the already accepted propagated-row surplus.

Reuse the same whole-inverse functional calculus and the SAME residual-range majorant $\overline W$. With $M_T^\sharp=16/3$ and $g_0=9/25$, the exact contraction coefficient is

$$
c_\sharp=\frac{M_T^\sharp}{M_T^\sharp+g_0}=\frac{400}{427},
\qquad
H_{\rm ext}^{-1}\preceq c_\sharp T^{-1}
\preceq c_\sharp\overline W
\quad\text{on the original residual range}.
$$

Consequently the complete retained Schur form has the coefficient-uniform lower comparison

$$
\boxed{S_N\succeq\mathcal L_\sharp
:=\frac{400}{427}L_*+\frac{27}{427}Q.}
\tag{HCN4}
$$

All original far payments remain in $L_*$. Since $Q-L_*\succeq R^*\overline W R\succeq0$, this target dominates the old whole-norm target, whose supplied contraction coefficient exceeded $400/427$. The earlier negative check for that old target remains valid for that old target; it is not a negative check for HCN4.

On the SAME saved exact256-bit full1281-coordinate direction $v$, reuse only the already accepted coarse rational consequences

$$
q=Q(v)>\frac{297}{100}10^{-30},\qquad
\ell=v^*L_*v>-\frac{118}{100}10^{-31}.
$$

Ordinary rational arithmetic in the proof, without a new scientific execution, gives

$$
v^*\mathcal L_\sharp v
=\frac{27q+400\ell}{427}
>\frac{3299}{4270}10^{-31}
>7\cdot10^{-32}>0.
\tag{HCN5}
$$

Thus the old whole-norm route's necessary direction screen is now paid by an actual compressed-operator estimate. HCN5 is not a positivity test for the complete1281-dimensional target. The missing full initial-trial matrix is not reconstructed from $q$.

This gain acts on residual directions beyond the nineteen observed channels. To distinguish it from the already paid nineteen-channel projection, reuse the [existing finite-head faithfulness and positive full-tail metric](../Fourier/montgomery1978largesieve.md#a-cancellation-uniform-metric-for-the-complete-finite-head-tail). At $c=27$, the actual far coupling $C_{\mathcal F}$ is injective on the1281-dimensional retained even space. The same finite support trial has range dimension at most768. Hence

$$
\operatorname{rank}R_{\mathcal F}
=\operatorname{rank}(C_{\mathcal F}-(H_{\rm ext}Y)_{\mathcal F})
\ge1281-768=513.
$$

Since $\beta$ has only19 rows, $R_{\mathcal F}$ restricted to $\ker\beta$ has rank at least494. On this kernel the old nineteen-channel update equals $L_*$, whereas HCN4 adds $(27/427)(Q-L_*)$, strictly positive on every vector with nonzero residual. This is a source-specific nonredundancy statement, not global domination of the nineteen-channel target. The two gains both consume the same inverse surplus and must not be added without a common paid comparison.

The complete target sign, good-block/border payment and cofinal positivity remain unresolved. This does not revive the separately excluded rank-one endpoint family or alter any old certificate. No new source action, matrix, inverse, solve, determinant, Gram, numerical sign run, parameter scan, Lean proof or literature-priority claim is supplied.

### The finite channel majorant pays a stronger complete contraction

Keep the SAME actual $c=27$ exterior, $N=1280$, original trial $Y$, residual $R$, nineteen Gamma bins, $\rho=1/32$, far payments and common-form/source premises. Reuse the whole-space Young majorant $\mathcal V$ and its already paid comparison

$$
H_{\rm ext}\succeq\mathcal V^{-1}+g_0I,
\qquad g_0=9/25.
$$

The inverse of this particular majorant retains only the original nineteen finite aggregate columns. Its norm need not pay the entire infinite Gamma boundary or pole. The following estimates apply the existing finite-bin Cauchy--Schwarz and positive-operator calculus to those exact columns; they assert no new general theorem or literature priority.

Put $d=\log27$, $b_j=2j+1/2$ and

$$
h_{j,n}=\frac{2b_j(-1)^n}
 {\sqrt d\,[b_j^2+(2\pi n/d)^2]},\qquad n>N.
$$

The nineteen original bins partition $0\le j<K$, where $K=6765$. For a bin $[a,b)$ the column is $U_{[a,b)}=\sqrt{c_a/(b-a)}\sum_{j=a}^{b-1}h_j$, with $0<c_a=1-e^{-b_ad}<1$. Thus

$$
\|U\|_{\rm HS}^2
 =\sum_{[a,b)}\|U_{[a,b)}\|^2
 \le\sum_{j=0}^{K-1}\|h_j\|^2.
\tag{FCM1}
$$

Every norm here uses the actual normalized even exterior cosine basis. The sum over $n>N$ retains the selected support and the complete infinite far tail. Since the summand decreases with positive $n$, integration gives two bounds for the SAME column:

$$
\begin{aligned}
\|h_j\|^2
&=\frac{4b_j^2}{d}
  \sum_{n>N}\frac1{[b_j^2+(2\pi n/d)^2]^2}\\
&\le\frac{d^3b_j^2}{12\pi^4N^3},
\qquad
\|h_j\|^2\le\frac1{2b_j}.
\end{aligned}
\tag{FCM2}
$$

The first inequality uses $\sum_{n>N}n^{-4}\le1/(3N^3)$; the second enlarges the integral to $[0,\infty)$. Split the finite rate sum at $j=N$. Since $\sum_{j=0}^{N-1}(2j+1/2)^2<4N^3/3$, the first part is less than $d^3/(9\pi^4)$. The remaining part is bounded by

$$
\frac14\sum_{j=N}^{K-1}\frac1{j+1/4}
\le\frac14\log\frac{K-3/4}{N-3/4}
=\frac14\log\frac{27057}{5117}
<\frac7{16}.
$$

For the last inequality, $27057/5117<11/2<e^{7/4}$; the exponential's degree-four positive Taylor sum already exceeds $11/2$. Also $d<10/3$, as certified by the degree-seven positive Taylor sum for $e^{10/3}>27$, and $\pi>3$. Consequently

$$
\boxed{
\|U\|_{\rm HS}^2
<\frac{1000}{19683}+\frac7{16}<\frac12.}
\tag{FCM3}
$$

This is an analytic bound on the complete nineteen-column operator, with no rate truncation beyond the original fixed bins and no finite-mode replacement of its infinite support.

Reuse the original full-space identity, with $J_0=\{1281,\ldots,32768\}$, $\mathcal F=\{32769,\ldots\}$ and $s=1+33\delta_{\rm ch}\ge1$:

$$
B:=\mathcal V^{-1}
=\left[\Lambda_{J_0}+s^{-1}U_{J_0}U_{J_0}^*\right]
 \oplus\frac{\Lambda_{\mathcal F}}{1+\rho}.
$$

The accepted complete reciprocal bound $\Lambda\preceq(331/100)I$, including the far constant, and FCM3 imply

$$
0<B\prec\frac{381}{100}I,
\qquad
H_{\rm ext}^{-1}
\preceq(B+g_0I)^{-1}
\preceq\frac{127}{139}\,\mathcal V.
\tag{FCM4}
$$

Apply the SAME whole-inverse functional calculus to $B$, rather than paying the norm of the larger $T=\Lambda+B_{\rm GP}$. No Gamma or pole term has been removed from the actual $H_{\rm ext}$; the lower comparison with $B+g_0I$ was already proved by the whole-space Young argument and paid prime surplus.

Retain the original complete far allowance

$$
L_*=Q-R^*\mathcal VR-\mathcal E_{\mathcal F},
\qquad\mathcal E_{\mathcal F}\succeq0.
$$

Then $S_N=Q-R^*H_{\rm ext}^{-1}R$ satisfies

$$
\boxed{
S_N\succeq\mathcal L_{\rm fin}
:=\frac{127}{139}L_*+\frac{12}{139}Q,\qquad
\mathcal L_{\rm fin}-\mathcal L_\sharp
=\frac{1371}{59353}(Q-L_*)\succeq0.}
\tag{FCM5}
$$

Indeed the discarded term in the first comparison is $(127/139)\mathcal E_{\mathcal F}\succeq0$. All original far charges therefore remain paid. The second comparison uses HCN4 exactly as published. It is strict as a quadratic inequality on every vector with nonzero residual, since $Q-L_*=R^*\mathcal VR+\mathcal E_{\mathcal F}$. In particular the previously established nonzero residual directions in $\ker\beta$ receive a strictly larger gain than HCN4; their rank argument is reused without repetition.

This pays a strictly stronger complete inverse allowance and a globally stronger sufficient retained target than HCN4. It does not add a second copy of the same surplus to the nineteen-channel projection, and asserts no global ordering with $\mathcal L_g^{(19)}$. The complete matrix $Q$ is still not supplied by a cached scalar. The full retained/border sign and cofinal Weil positivity remain open. These are conditional paper applications under the inherited source, form/domain and sound-cache premises; no new scientific execution, Lean build or kernel certification is supplied.

### A trace-class Hilbert model for the complete Gamma boundary

Reuse G1--G3's actual physical Fourier realization and the complete positive even Gamma series used by the original nineteen channels. Let $c\ge2$, $d=\log c$, and let the integer $N\ge\max(1,d)$. On the actual even exterior with normalized cosine indices $n>N$, write

$$
h(b)_n=\frac{2b(-1)^n}{\sqrt d\,[b^2+(2\pi n/d)^2]},
\qquad b_j=2j+1/2,
\qquad
B_{\Gamma,N}=\sum_{j\ge0}(1-e^{-b_jd})|h(b_j)\rangle\langle h(b_j)|.
$$

The complete series has the inherited bounded positive form interpretation. Define the explicit positive Hilbert matrix

$$
\mathcal C_N(n,m)=\frac{(-1)^{n+m}}{2(n+m)},\qquad n,m>N.
$$

The classical Hilbert inequality gives $0\preceq\mathcal C_N\preceq(\pi/2)I\prec2I$. Its Gram representation and this norm estimate are reused classical facts; the [existing Schur criterion](../Fourier/teschl2009mathematical.md#schur-criterion-for-the-local-frequency-kernel) with weight $n^{-1/2}$ also supplies the bound. The following is an application to the SAME complete Gamma columns, with no numerical execution or priority claim.

#### Pay the complete sum-to-integral error in trace norm

Set $F(b)=|h(b)\rangle\langle h(b)|$. The same column integrals used in FCM2 give

$$
\|h(b)\|^2\le\min\left\{
\frac{d^3b^2}{12\pi^4N^3},\frac1{2b}\right\},
\qquad \|h'(b)\|\le\frac{\|h(b)\|}{b}.
$$

Consequently $F'(b)$ is trace class and

$$
\|F'(b)\|_1\le2\|h(b)\|\|h'(b)\|
\le\min\left\{\frac{d^3b}{6\pi^4N^3},\frac1{b^2}\right\},
\quad
\int_0^\infty\|F'(b)\|_1db
\le\frac dN\left(\frac1{3\pi^2}+\frac1{2\pi}\right).
\tag{GHC1}
$$

For the integral bound split at $b=2\pi N/d$. On each interval $[2j,2j+2]$, compare its sample $F(2j+1/2)$ with half the integral. The trace norm of that difference is at most $\int_{2j}^{2j+2}\|F'(b)\|_1db$. Thus the sum of the cell errors converges in trace norm. Separately,

$$
\frac12\int_0^\infty F(b)\,db=\mathcal C_N,
\qquad
\sum_{j\ge0}b_j^2e^{-b_jd}\le\frac{113}{27}<5.
$$

The first identity follows entrywise from $\int_0^\infty b^2/[(b^2+a^2)(b^2+q^2)]\,db=\pi/[2(a+q)]$. Both positive operator integrals and the unweighted column sums are taken in their strong limits. Their individual trace integrals need not converge; only their difference is summed in trace norm. The exponentially weighted column sum is trace class, with trace at most $5d^3/(12\pi^4N^3)$. Therefore

$$
\boxed{\begin{aligned}
\|B_{\Gamma,N}-\mathcal C_N\|_1
&\le\frac dN\left(\frac1{3\pi^2}+\frac1{2\pi}\right)
       +\frac{5d^3}{12\pi^4N^3}\\
&<\frac d{4N}.
\end{aligned}}
\tag{GHC2}
$$

Indeed $\pi>3$ and $d/N\le1$ bound the coefficient by $11/54+5/972=203/972<1/4$. Every Gamma rate, the selected support and the infinite exterior tail remain. In particular the operator norm has the SAME bound. On the existing cofinal FIB schedule $c_r=3^{F_{r+1}}$, $N_r=\lceil e^{c_r}\rceil$, this actual Gamma replacement has trace-norm error less than $(\log c_r)e^{-c_r}/4$. It is uniform over the complete exterior, without a finite retained dimension or sign-complexity restriction.

#### Retain all arithmetic terms in a full inverse comparison

At the SAME actual $c=27$, $N=1280$, reuse the paid full-source order

$$
H_{\rm ext}\succeq\Lambda+B_{\Gamma,N}+P_{\rm even}+g_0I,
\qquad g_0=9/25,
\qquad 0<\Lambda\preceq(331/100)I.
$$

FCM's elementary $d<10/3$ and GHC2 give $\|B_{\Gamma,N}-\mathcal C_N\|_1<\varepsilon_0:=1/1536$. Replace only that Gamma boundary in the actual full operator:

$$
\widetilde H_{\rm ext}
=H_{\rm ext}-B_{\Gamma,N}+\mathcal C_N.
$$

All prime powers, the full even pole and the physical form domain remain in this model. Both operators are at least $g_0I$. The existing bounded-perturbation and resolvent identities therefore give

$$
\boxed{
\|H_{\rm ext}^{-1}-\widetilde H_{\rm ext}^{-1}\|_1
\le\frac{\varepsilon_0}{g_0^2}
=\frac{625}{124416}.}
\tag{GHC3}
$$

For the original exact residual map $R$, congruence gives trace-norm error at most $(625/124416)\|R\|^2$ in the corresponding retained inverse quadratic. This does not supply an unsaved numerical value of $\|R\|$ or the full initial-trial matrix $Q$.

There is also an explicit full-space inverse upper requiring no inversion of the Hilbert model. Put

$$
\alpha=g_0-\varepsilon_0=\frac{13799}{38400}>0,
\qquad D_0=\Lambda+\alpha I,
\qquad\theta=\frac{\alpha}{\alpha+2}=\frac{13799}{90599}.
$$

GHC2 pays $H_{\rm ext}\succeq D_0+\mathcal C_N$. Since $\|D_0^{-1/2}\mathcal C_ND_0^{-1/2}\|\le2/\alpha$, apply the existing scalar secant inequality for $(1+x)^{-1}$ by functional calculus to obtain

$$
\boxed{
H_{\rm ext}^{-1}\preceq
\mathsf W_{\rm H}:=
D_0^{-1}-\theta D_0^{-1}\mathcal C_ND_0^{-1}.}
\tag{GHC4}
$$

The positive Hilbert correction retains an infinite collection of coupled modes. It is not added to a separate copy of the nineteen-channel or FCM surplus. The original Schur identity consequently gives $S_N\succeq Q-R^*\mathsf W_{\rm H}R$. This quadratic retains all near/far Hilbert cross terms. Contracting it with the actual residual and supplying any numerical tail payments is a separate unpaid task; the old diagonal far allowance must not be substituted for those cross terms.

#### A quantitative consumer on actual exterior states

Reuse the constant far reciprocal $\Lambda_{\mathcal F}=\lambda_{\mathcal F}I$, $0<\lambda_{\mathcal F}\le331/100$, beyond $32768$. For any integer $L\ge32769$ take the normalized actual exterior Fourier polynomial with coefficient vector

$$
u_L(n)=\frac{(-1)^n}{\sqrt L}\mathbf1_{\{L\le n<2L\}}.
$$

These are valid even physical states, not asserted to belong to the saved finite-dimensional residual range. Directly $\langle u_L,\mathcal C_Nu_L\rangle>1/8$. Write $a=\lambda_{\mathcal F}+\alpha<4$ and reuse the raw shifted-diagonal upper $\mathsf W_0=(\Lambda+g_0I)^{-1}$. Then

$$
\boxed{\begin{aligned}
\langle u_L,(\mathsf W_0-\mathsf W_{\rm H})u_L\rangle
&>\frac{\theta/8-\varepsilon_0}{a^2}\\
&>\frac1{16}\left(\frac1{56}-\frac1{1536}\right)
>\frac1{1000}.
\end{aligned}}
\tag{GHC5}
$$

Here $\theta>1/7$. On these same far-supported vectors, $\mathsf W_0\prec(127/139)\mathcal V$ follows from the accepted far block $\mathcal V_{\mathcal F}=(33/32)\lambda_{\mathcal F}^{-1}I$ and $\lambda_{\mathcal F}\le331/100$. The nineteen observations have no far component. GHC5 thus supplies a strict quantitative upper-budget gain on arbitrarily remote, actual Fourier bands. It does not assert global ordering of $\mathsf W_{\rm H}$ with FCM4 or the nineteen-channel inverse, or a gain on an unmeasured saved residual direction.

#### A cofinal full-arithmetic inverse trace bound

The same model comparison also consumes the existing even exterior floor at growing supports. Keep the actual complete operator $H_{\rm ext}(c,N)$ and replace only $B_{\Gamma,N}$ by $\mathcal C_N$ as above. With G1--G4's original diagonal symbol $A(t)$, put

$$
\mathfrak a(c,N)=
A\!\left(\frac{2\pi(N+1)}{\log c}\right)
-2\sum_{2\le n<c}\frac{\Lambda(n)}{\sqrt n}.
$$

The original complex even Gamma boundary and pole are positive. Their Hilbert replacements are positive as well. The existing diagonal monotonicity and full prime-translation norm bound therefore give BOTH $H_{\rm ext}(c,N)\succeq\mathfrak a(c,N)I$ and $\widetilde H_{\rm ext}(c,N)\succeq\mathfrak a(c,N)I$. The sum retains every proper prime power; the shift at $n=c$, when present, is zero almost everywhere. Whenever $\mathfrak a(c,N)>0$, GHC2 and the SAME resolvent identity imply

$$
\|H_{\rm ext}(c,N)^{-1}
 -\widetilde H_{\rm ext}(c,N)^{-1}\|_1
<\frac{\log c}{4N\mathfrak a(c,N)^2}.
$$

Reuse the cited classical $A(t)=\log t+O(1)$ and the elementary complete bound $\sum_{n<c}\Lambda(n)/\sqrt n=O(\sqrt c\log c)$. At $N(c)=\lceil e^c\rceil$, these give $\mathfrak a(c,N(c))/c\to1$, hence $\mathfrak a(c,N(c))\ge c/2$ for all sufficiently large $c$. Thus

$$
\boxed{
\|H_{\rm ext}(c,N(c))^{-1}
 -\widetilde H_{\rm ext}(c,N(c))^{-1}\|_1
<\frac{\log c}{c^2N(c)}
\le\frac{\log c}{c^2}e^{-c}.}
\tag{GHC6}
$$

In particular GHC6 holds at every sufficiently large level of the original cofinal FIB support schedule. It is a complete actual exterior inverse comparison, including all prime powers and the full pole; it imposes no retained dimension bound. Applying it to a retained residual still multiplies the bound by that residual map's squared operator norm. No unmeasured residual bound, finite retained sign or convergence of a complete regularized determinant follows from GHC6 alone.

GHC2 pays a complete source-specific trace-class replacement, GHC3 consumes it with the actual full arithmetic operator, and GHC4--GHC5 supply an explicit infinite-rank inverse-budget consumer. GHC6 pays the complete exterior inverse trace error along the cofinal support schedule. No scientific producer, matrix, solve, determinant or direction screen is executed. These are conditional paper applications under the inherited form/source premises, without Lean/kernel certification. The complete retained/border sign, cofinal Weil positivity and original same-source Robin upper remain unresolved.

### Transport the complete physical Schur block with the Gamma model

Keep GHC1--GHC6's actual complex even Weil operator, its original support and Fourier split. Put $L=(\log c)/2$, let $P_N$ retain the modes $0,\ldots,N$, and write $P_N^\perp=I-P_N$. Reuse G1--G4's SAME decomposition $\mathscr H_c=D_L+V_L$, with $\|V_L\|\le K_L$. The physical retained block and full coupling are

$$
A_{c,N}=P_N\mathscr H_cP_N,\qquad
\mathscr B_{c,N}=P_N^\perp V_LP_N.
$$

The diagonal $D_L$ commutes with $P_N$, so $\mathscr B_{c,N}=P_N^\perp\mathscr H_cP_N$ on the finite Fourier space and $\|\mathscr B_{c,N}\|\le K_L$. This is the original complete physical coupling, including every prime power, both pole evaluations and the Gamma boundary. Finite Fourier vectors belong to the operator domain of $D_L+V_L$; the full exterior retains the common form domain used in GHC6.

Let $H_{\rm ext}$ be that exterior and $\widetilde H_{\rm ext}=H_{\rm ext}+\mathscr E$ its accepted Gamma model, where $\mathscr E=\mathcal C_N-B_{\Gamma,N}$. Define the two exact physical Schur blocks using the SAME retained block and coupling:

$$
S_{c,N}=A_{c,N}-\mathscr B_{c,N}^*H_{\rm ext}^{-1}\mathscr B_{c,N},
\qquad
\widetilde S_{c,N}=A_{c,N}-\mathscr B_{c,N}^*\widetilde H_{\rm ext}^{-1}\mathscr B_{c,N}.
$$

Both inverses exist whenever GHC6's $\mathfrak a(c,N)>0$. The classical two-sided trace-ideal estimate, reused rather than reproved, now consumes G4's actual coupling bound and GHC6:

$$
\boxed{
\|S_{c,N}-\widetilde S_{c,N}\|_1
<\frac{K_L^2\log c}{4N\mathfrak a(c,N)^2}.}
\tag{GHC7}
$$

The norm is the ordinary trace norm on the original $(N+1)$-dimensional orthonormal retained space. There is no multiplying rank or unsupplied residual norm. In particular, reuse G4's explicit full arithmetic budget

$$
K_{(\log c)/2}
=C_\Gamma(\log c)+4\sinh((\log c)/2)
 +2\sum_{2\le n<c}\frac{\Lambda(n)}{\sqrt n}
=O(\sqrt c\log c).
$$

Here $C_\Gamma(\log c)=O(1)$ by G2, the pole budget is $O(\sqrt c)$, and GHC6 already uses the stated complete prime bound. Thus at $N(c)=\lceil e^c\rceil$, for all sufficiently large $c$,

$$
\boxed{
\|S_{c,N(c)}-\widetilde S_{c,N(c)}\|_1
<\frac{K_{(\log c)/2}^{\,2}\log c}{c^2N(c)}
=O\!\left(\frac{(\log c)^3}{c}e^{-c}\right).}
\tag{GHC8}
$$

This controls the entire physical retained block at every sufficiently large original FIB support level, even though its dimension is $\lceil e^c\rceil+1$. The same bound also controls its operator norm and hence the difference of the two least eigenvalues. It gives an absolute model error, not a sign for either Schur block or a relative error at a vanishing eigenvalue.

#### Transport the original trial and its initial quadratic together

The full physical comparison does not require changing the original legal finite-rank trial $Y$. In the earlier notation, let

$$
Q=A_{c,N}-\mathscr B_{c,N}^*Y-Y^*\mathscr B_{c,N}
       +Y^*H_{\rm ext}Y,\qquad
R=\mathscr B_{c,N}-H_{\rm ext}Y.
$$

Its correctly transported model terms are

$$
\widetilde Q=Q+Y^*\mathscr E Y,\qquad
\widetilde R=R-\mathscr E Y.
$$

The existing exact inverse-residual identity, applied with this SAME $Y$ to each operator, gives

$$
Q-R^*H_{\rm ext}^{-1}R=S_{c,N},\qquad
\widetilde Q-\widetilde R^*\widetilde H_{\rm ext}^{-1}\widetilde R
=\widetilde S_{c,N}.
$$

Consequently GHC7--GHC8 control the fully transported trial expression too. Holding $Q$ and $R$ fixed while replacing only their inverse still gives GHC3/GHC6's separate $\|R\|^2$ allowance. The physical comparison here transports the initial quadratic and residual from their common actual coupling; it does not infer an unsaved value of $\|R\|$, construct a new trial or add a second surplus credit.

This `repo-derived` application reuses the existing trace ideal, bounded perturbation and Schur/residual identities. Its additional paid quantity is the dimension-independent absolute error of the SAME complete physical Schur block under the Gamma model. It supplies no finite target matrix, actual retained or border sign, normalized ground-state approximation, complete regularized determinant limit or original same-source Robin upper. The inherited source and form identification remains conditional paper mathematics without Lean or kernel certification. No literature priority is asserted.

### A signed Gamma model for the complete complex Fourier exterior

Keep G1--G4's periodic Fourier diagonal and actual full complex Weil form on $I=(-d/2,d/2)$, with $c\ge2$, $d=\log c$, and integer $N\ge\max(1,d)$. The even exterior uses the normalized cosines from GHC1--GHC8. On the odd exterior use $s_n(x)=\sqrt{2/d}\sin(2\pi nx/d)$, $n>N$, and put $\omega_n=2\pi n/d$. Reflection splits the complete Gamma boundary into these two invariant sectors.

The SAME image kernel already displayed after G6 is

$$
B_L(x,y)=\sum_{j\ge0}\frac{2\cosh(b_j(x-y))}{e^{b_jd}-1},
\qquad b_j=2j+1/2.
$$

Its hyperbolic decomposition retains a positive cosh square and a negative sinh square. Thus the odd compression has the exact bounded-form series

$$
B_{\Gamma,N}^{\rm odd}
=-\sum_{j\ge0}(1-e^{-b_jd})|k(b_j)\rangle\langle k(b_j)|,
\qquad
k(b)_n=\frac{2\omega_n(-1)^n}{\sqrt d\,(b^2+\omega_n^2)}.
$$

Indeed integrating $\sinh(bx)$ against $s_n$ gives $-2\sqrt{2/d}\,\omega_n(-1)^n\sinh(bd/2)/(b^2+\omega_n^2)$, which yields the displayed coefficient and sign. The source's full periodic Gamma correction is therefore not positive on both parities. The positive all-parity Neumann-resolvent completion uses a different odd reference; it is not substituted for this periodic decomposition.

#### Pay the complete odd sum-to-integral error

Reuse GHC1--GHC2's trace-class cell quadrature, with $F_{\rm o}(b)=|k(b)\rangle\langle k(b)|$. Directly from $\sum_{n>N}n^{-2}\le1/N$ and the decreasing resolvent summand,

$$
\|k(b)\|^2\le\min\left\{\frac d{\pi^2N},\frac1b\right\},
\qquad
\|k'(b)\|\le
\min\left\{\frac{2b}{(2\pi N/d)^2},\frac2b\right\}\|k(b)\|.
$$

For the second norm bound enlarge $\sum_{n>N}(b^2+\omega_n^2)^{-1}$ to its integral on $(0,\infty)$; the first uses the full tail. Hence

$$
\|F_{\rm o}'(b)\|_1
\le\min\left\{\frac{d^3b}{\pi^4N^3},\frac4{b^2}\right\},
\qquad
\int_0^\infty\|F_{\rm o}'(b)\|_1db
\le\frac dN\left(\frac2{\pi^2}+\frac2\pi\right).
$$

Split this integral at $b=2\pi N/d$. The classical rational integral gives, with the SAME $\mathcal C_N(n,m)=(-1)^{n+m}/[2(n+m)]$,

$$
\frac12\int_0^\infty F_{\rm o}(b)\,db=\mathcal C_N.
$$

The positive bodies use strong limits, while the differences of each sample and its half-cell integral sum in trace norm as in GHC2. Separately, $d\ge\log2$ gives

$$
\sum_{j\ge0}e^{-b_jd}
=\frac{e^{-d/2}}{1-e^{-2d}}\le\frac4{3\sqrt2}<1,
\qquad
\sum_{j\ge0}e^{-b_jd}\|k(b_j)\|^2<\frac d{\pi^2N}.
$$

Thus, using $\pi>3$,

$$
\boxed{
\|B_{\Gamma,N}^{\rm odd}+\mathcal C_N\|_1
<\frac dN\left(\frac3{\pi^2}+\frac2\pi\right)
<\frac dN.}
\tag{GHC9}
$$

Every Gamma rate remains. No individual positive body's trace integral is assumed finite. GHC9 is an application to the actual odd sine columns; the classical Hilbert Gram and trace-ideal tools are reused.

#### Consume both signs in the full arithmetic operator

Let $B_{\Gamma,N}^{\rm all}=B_{\Gamma,N}^{\rm even}\oplus B_{\Gamma,N}^{\rm odd}$ and define

$$
\mathcal C_N^{\rm signed}=\mathcal C_N\oplus(-\mathcal C_N).
$$

GHC2 and GHC9 give the complete complex-exterior comparison

$$
\boxed{
\|B_{\Gamma,N}^{\rm all}-\mathcal C_N^{\rm signed}\|_1
<\frac{5d}{4N},\qquad
\|B_{\Gamma,N}^{\rm all}-\mathcal C_N^{\rm signed}\|<\frac dN.}
\tag{GHC10}
$$

The operator-norm bound uses the maximum of the two parity blocks. Replace only this exterior Gamma boundary in the actual full complex operator, keeping the full pole and all prime-power terms. In particular the odd pole is $-2|\langle\sinh(x/2),f\rangle|^2$ and remains in the operator; no positive odd-pole or odd-Gamma assumption is used.

Write $H_{\rm ext}^{\rm all}$ and $\widetilde H_{\rm ext}^{\rm all}$ for the actual and signed-model exteriors. G4's complete bounded perturbation and GHC10 give both the SAME floor

$$
\mathfrak b(c,N)=A\!\left(\frac{2\pi(N+1)}{\log c}\right)
-K_{(\log c)/2}-\frac{\log c}{N}.
$$

Whenever $\mathfrak b>0$, the already used resolvent and trace-ideal inequalities apply with trace allowance $5d/(4N)$ and inverse norm $1/\mathfrak b$. At $N(c)=\lceil e^c\rceil$, the owned asymptotics give $\mathfrak b/c\to1$, so $\mathfrak b\ge c/2$ eventually. On all sufficiently large original FIB support levels,

$$
\boxed{\begin{aligned}
\|(H_{\rm ext}^{\rm all})^{-1}-(\widetilde H_{\rm ext}^{\rm all})^{-1}\|_1
&<\frac{5\log c}{c^2N(c)},\\
\|S_{c,N(c)}^{\rm all}-\widetilde S_{c,N(c)}^{\rm all}\|_1
&<\frac{5K_{(\log c)/2}^{\,2}\log c}{c^2N(c)}
=O\!\left(\frac{(\log c)^3}{c}e^{-c}\right).
\end{aligned}}
\tag{GHC11}
$$

Here the physical Schur blocks retain all complex modes $-N,\ldots,N$, equivalently $N+1$ even and $N$ odd coordinates. Their SAME full coupling is $P_N^\perp V_LP_N$ with norm at most $K_L$, exactly as in GHC7. Both pole evaluations, every prime power, the original domain and every Gamma rate remain. The trace bound covers all $2N(c)+1$ coordinates without a rank factor. The original legal-trial transport from GHC7--GHC8 applies with the full signed exterior change; it introduces no reselected trial, separate surplus credit or inferred residual norm.

This `repo-derived` application extends the quantitative model from the complex even sector to the entire complex physical form, with the negative odd boundary and pole explicitly retained. It does not establish positivity of either Schur block, a favorable joint prime discrepancy, the complete determinant limit, the original Robin strict upper or RH. The inherited source/form identification and these deductions remain paper mathematics without Lean/kernel certification. No literature priority is asserted.

### A cubic complete Gamma remainder retains the signed odd endpoint

Keep exactly GHC1--GHC11's full complex exterior, $c\ge2$, $d=\log c$, integer $N\ge\max(1,d)$, rates $b_j=2(j+1/4)$ and columns $h(b),k(b)$. The Hilbert matrix and both complete Gamma series are reused. The extra source-specific input is the fixed quarter-lattice endpoint and the evenness of both column products in $b$; the first-derivative quadrature bound did not use these cancellations. Classical Euler--Maclaurin summation and its periodic Bernoulli remainder are reused, as in [DLMF 2.10(i)](https://dlmf.nist.gov/2.10.i). No new general summation theorem, numerical certificate, literature priority or Lean/kernel verification is asserted.

Put
$$
 \ell_N=k(0),\qquad
 (\ell_N)_n=\frac{\sqrt d\,(-1)^n}{\pi n},\qquad
 \tau_d=\frac{e^{-d/2}}{1-e^{-2d}}-\frac14,
$$
and define the explicit signed model
$$
 \boxed{\mathcal C_N^{[3]}=
 \mathcal C_N\oplus\bigl(-\mathcal C_N+
               \tau_d|\ell_N\rangle\langle\ell_N|\bigr).}
 \tag{GHC12}
$$
The correction is negative for $c\ge25$: $4/\sqrt c\le4/5<1-c^{-2}$. It stays in the odd model with this sign. Also
$\|\ell_N\|^2\le d/(\pi^2N)$, so it is an actual bounded rank-one operator on the entire odd exterior.

#### Use the actual lattice before taking a trace norm

For $F_{\rm e}(b)=|h(b)\rangle\langle h(b)|$ and
$F_{\rm o}(b)=|k(b)\rangle\langle k(b)|$, both $F$ are even and $F'(0)=0$. Apply shifted Euler--Maclaurin first to $0\le b\le2J$ with samples $2j+1/2$, $0\le j<J$, in trace-class pairings. Here
$B_1(1/4)=-1/4$, $B_3(1/4)=3/64$ and
$|B_3(x)|=|x(x-1/2)(x-1)|\le1/8$ on $[0,1]$.
The upper-endpoint terms tend to zero in trace norm. The third-order integral remainder therefore gives
$$
 \boxed{\left\|\mathcal E(F)\right\|_1
 \le\frac1{32}\|F''(0)\|_1+
          \frac1{12}\int_0^\infty\|F'''(b)\|_1\,db,}
 \qquad
 \mathcal E(F)=\sum_{j\ge0}F(b_j)
           -\frac12\int_0^\infty F(b)\,db-\frac14F(0).
 \tag{GHC13}
$$
The displayed difference means the limit of those finite-cutoff differences. Neither positive body is asserted trace class. The inherited strong sums and integrals identify the two bodies after the difference has converged in trace norm.

Here all the trace-class differentiability and endpoint conditions can be paid explicitly. Set $\Omega=2\pi N/d$ and let $u$ denote either $h$ or $k$. Partial fractions give, for $0\le r\le3$,
$$
 |u_n^{(r)}(b)|
 \le\frac{2r!}{\sqrt d\,(b^2+\omega_n^2)^{(r+1)/2}}.
$$
If $U_r$ is the $\ell^2$ norm of this majorant, decreasing-sum integrals give
$$
 U_r(b)^2\le
 \frac{2(r!)^2}{\pi(2r+1)}\Omega^{-2r-1},\qquad
 U_r(b)^2\le
 \frac{2(r!)^2}{\pi}b^{-2r-1}
       \int_0^\infty(1+t^2)^{-r-1}\,dt\quad(b>0).
$$
The four integrals in the second bound are
$\pi/2,\pi/4,3\pi/16,5\pi/32$. Since
$\|F'''\|_1\le2U_0U_3+6U_1U_2$, these imply respectively
$\|F'''(b)\|_1\le6\Omega^{-4}$ for $b\le\Omega$ and
$\|F'''(b)\|_1\le12b^{-4}$ for $b\ge\Omega$. Thus, for either product,
$$
 \boxed{\int_0^\infty\|F'''(b)\|_1\,db
             \le10\Omega^{-3},\qquad
 \|F_{\rm e}''(0)\|_1\le\frac{d^3}{6\pi^4N^3},\qquad
 \|F_{\rm o}''(0)\|_1\le\frac{d^3}{\pi^4N^3}.}
 \tag{GHC14}
$$
For example, the even endpoint is $2|h'(0)\rangle\langle h'(0)|$.
For the odd endpoint, use $k'(0)=0$,
$k''(0)_n=-2(\ell_N)_n/\omega_n^2$ and
$\|\ell_N\|^2\le d/(\pi^2N)$. The same derivative bounds show that
$F,F',F''$ tend to zero in trace norm at infinity, justifying the cutoff passage in GHC13. All derivatives are taken in trace norm on each finite interval.

#### Retain the exponentially weighted body in the same cancellation

Reuse GHC2's entire-rate bound $\sum_jb_j^2e^{-db_j}<5$.
Since $h(0)=0$ and
$\|h(b)\|^2\le b^2d^3/(12\pi^4N^3)$,
$$
 \left\|\sum_{j\ge0}e^{-db_j}F_{\rm e}(b_j)\right\|_1
       \le\frac{5d^3}{12\pi^4N^3}.
$$
For the odd body,
$\|k(b)-\ell_N\|\le(b/\Omega)^2\|\ell_N\|$ and
$\|k(b)\|\le\|\ell_N\|$, hence
$$
 \left\|\sum_{j\ge0}e^{-db_j}
          [F_{\rm o}(b_j)-F_{\rm o}(0)]\right\|_1
       \le\frac{5d^3}{2\pi^4N^3}.
$$
Its omitted constant is exactly
$\sum_je^{-db_j}F_{\rm o}(0)$, already retained in $\tau_d$.
The actual identities are therefore
$$
 B_{\Gamma,N}^{\rm even}-\mathcal C_N
   =\mathcal E(F_{\rm e})-\sum_je^{-db_j}F_{\rm e}(b_j),
$$
$$
 B_{\Gamma,N}^{\rm odd}+\mathcal C_N
       -\tau_d|\ell_N\rangle\langle\ell_N|
   =-\mathcal E(F_{\rm o})
       +\sum_je^{-db_j}[F_{\rm o}(b_j)-F_{\rm o}(0)].
$$
Every Gamma rate and each parity sign remains. GHC13--GHC14 now give
$$
 \boxed{\begin{aligned}
 \|B_{\Gamma,N}^{\rm even}-\mathcal C_N\|_1
 &\le\left(\frac{27}{64\pi^4}+\frac5{48\pi^3}\right)
                   \frac{d^3}{N^3}<\frac{d^3}{100N^3},\\
 \|B_{\Gamma,N}^{\rm odd}+\mathcal C_N
        -\tau_d|\ell_N\rangle\langle\ell_N|\|_1
 &\le\left(\frac{81}{32\pi^4}+\frac5{48\pi^3}\right)
                   \frac{d^3}{N^3}<\frac{d^3}{25N^3},\\
 \|B_{\Gamma,N}^{\rm all}-\mathcal C_N^{[3]}\|_1
 &<\frac{d^3}{20N^3}.
 \end{aligned}}
 \tag{GHC15}
$$
The strict constants follow already from $\pi>3$:
$1/192+5/1296<1/100$ and $1/32+5/1296<1/25$.
The full-space bound sums the two trace norms. It has no finite exterior dimension, coefficient or rank restriction.

At the original $c=27$, $N=1280$, the EVEN Hilbert model is unchanged. GHC3's actual full-arithmetic operators still both exceed $g_0I$, so the same resolvent identity directly improves its allowance to
$$
 \boxed{\|H_{\rm ext}^{-1}-\widetilde H_{\rm ext}^{-1}\|_1
       <\frac{d^3}{100N^3g_0^2}
       <\frac{6250}{2187\cdot1280^3}<10^{-8}.}
 \tag{GHC16}
$$
This is an exact paper bound, without a numerical solve or an inferred saved-residual norm. Congruence with the original residual still carries its squared norm as in GHC3.

#### The same full physical Schur block has a cubic-rate model error

For the entire complex physical operator, replace only the exterior Gamma boundary by $\mathcal C_N^{[3]}$. Call the resulting exterior $\widehat H_{\rm ext}^{\rm all}$ and its physical retained Schur block $\widehat S_{c,N}^{\rm all}$. The actual complete coupling $\mathscr B=P_N^\perp V_LP_N$ is unchanged, with $\|\mathscr B\|\le K_{d/2}$ as in GHC7--GHC11. Every prime power, both pole evaluations, the negative odd pole and the original common form domain remain.

GHC15 gives the common sufficient floor
$$
 \mathfrak b_3(c,N)=
 A\!\left(\frac{2\pi(N+1)}d\right)-K_{d/2}
          -\frac{d^3}{20N^3}.
$$
Whenever $\mathfrak b_3>0$, the existing resolvent and two-sided trace-ideal inequalities apply. At the SAME $N(c)=\lceil e^c\rceil$, $\mathfrak b_3/c\to1$ and hence $\mathfrak b_3\ge c/2$ eventually. Consequently
$$
 \boxed{\begin{aligned}
 \|(H_{\rm ext}^{\rm all})^{-1}
        -(\widehat H_{\rm ext}^{\rm all})^{-1}\|_1
 &<\frac{(\log c)^3}{5c^2N(c)^3},\\
 \|S_{c,N(c)}^{\rm all}-\widehat S_{c,N(c)}^{\rm all}\|_1
 &<\frac{K_{(\log c)/2}^{\,2}(\log c)^3}
                   {5c^2N(c)^3}
 =O\!\left(\frac{(\log c)^5}{c}e^{-3c}\right).
 \end{aligned}}
 \tag{GHC17}
$$
The last step reuses GHC8's $K_{(\log c)/2}^2=O(c(\log c)^2)$. This controls all $2N(c)+1$ actual retained coordinates without a dimension factor, also on the original cofinal FIB supports. The legal-trial transport of GHC7--GHC8 applies with this same exterior change; its initial quadratic and residual must still be transported together.

The gain is the actual cubic complete-source error and its explicit signed odd endpoint, rather than a new determinant or positivity criterion. Absolute accuracy still gives no sign for a vanishing Schur minimum, no relative control at that minimum, no complete determinant limit and no favorable joint prime discrepancy. The original same-source Robin strict upper remains unresolved. These deductions retain the inherited paper source/form premises and are not Lean/kernel-certified.

### The signed odd endpoint has a nonzero complete physical Schur contribution

Keep GHC10--GHC17's SAME full complex physical operator, retained block and complete coupling $\mathscr B=P_N^\perp V_{d/2}P_N$, now along integer $c\to\infty$, $d=\log c$ and $N=\lceil e^c\rceil$. Let $\widetilde H,\widetilde S$ denote the original uncorrected signed-Hilbert exterior and its Schur block, and $\widehat H,\widehat S$ the endpoint-corrected versions from GHC12--GHC17. The original exterior and Schur block are $H,S$. All these symbols retain the original support, domain, prime powers, both poles and physical orthonormal Fourier coordinates.

The added estimate evaluates the strength of the actual coupled endpoint. Classical partial summation, bounded-discrepancy summation and the rank-one resolvent formula are reused inside this source calculation. No general perturbation criterion, literature-priority claim, numerical execution or Lean/kernel verification is asserted.

#### The existing full prime counts fix the source scales

Reuse the classical unconditional PNT input already used in the [Robin source](../ArithSums/nicolas2025comparison.md), and the exact folded prime variance and consecutive-block discrepancies in [the complete-tail source, (2), (39), (48)](../Fourier/montgomery1978largesieve.md). Partial summation gives
$$
 W_c:=\sum_{2\le j<c}\frac{\Lambda(j)}{\sqrt j}=O(\sqrt c),
 \qquad
 \sum_{2\le j<c}\frac{\Lambda(j)^2}{j}
       \sim\frac12(\log c)^2.
$$
For the second application the proper-power part is $O(1)$, since
$\sum_p(\log p)^2/[p^2(1-1/p)]<\infty$; partial summation with
$\vartheta(x)\sim x$ supplies the prime part. The ordered resonance numerator
$\sum_{ab=c}\Lambda(a)\Lambda(b)$ is $O(d^2)$: it is zero for three or more distinct prime factors, has only the two ordered factors for two distinct prime bases, and equals $(k-1)(\log p)^2$ for $c=p^k$. Thus the SAME exact variance, including all resonances, satisfies
$$
 \boxed{K_{d/2}=O(\sqrt c),\qquad
 \mu_c=\frac12\left[
   \sum_{j<c}\frac{\Lambda(j)^2}{j}
   -\frac1{\sqrt c}\sum_{ab=c}\Lambda(a)\Lambda(b)\right]
       \sim\frac{d^2}{4}.}
 \tag{GHC18}
$$
The $K$ bound applies directly to G4's complete budget, with its full pole and bounded Gamma part. It does not replace that budget by the prime variance.

The existing actual symbol is
$s_c(n)=-\kappa-P_c(n)+h_c(n)$ for $n>0$, with
$\kappa=\pi/4$, $|h_c(n)|\le G_c/n$ and $G_c=O(\sqrt c\,d)$.
Its proved full-symbol budget gives $\sup_n|s_c(n)|=O(\sqrt c)$.
The already owned discrepancies are
$$
 \left|\sum_{n\in J}P_c(n)\right|\le D_cW_c,\qquad
 \left|\sum_{n\in J}(P_c(n)^2-\mu_c)\right|\le D_cW_c^2,
 \qquad D_c=(c+1)d,
$$
on every consecutive integer block $J$. These are polynomial in $c$; every alias remains in $\mu_c$.

#### Evaluate the same complete boundary-to-retained vector

Embed $\ell_N$ from GHC12 in the odd exterior and put
$r_{c,N}=\mathscr B^*\ell_N$. Reflection makes its even retained coordinates zero. Reuse the actual phase-adjusted physical entry
$(s_c(n)-s_c(m))/[\pi(m-n)]$ from the [existing Fourier identification](../../D5/S3/Weil/ZetaBridge/WeilArithmeticCouplingJet.lean). In the normalized physical sine basis its odd folding is
$$
 Q^{\rm o}_{mn}=\frac2\pi(-1)^{m+n}
       \frac{m s_c(n)-n s_c(m)}{m^2-n^2}\qquad(m\ne n).
$$
Consequently every retained odd coordinate, including those next to $N$, has the exact absolutely convergent formula
$$
 \boxed{\begin{aligned}
 (r_{c,N})_m&=\frac{2\sqrt d}{\pi^2}(-1)^m
       [s_c(m)T_1(m)-mT_2(m)],\qquad 1\le m\le N,\\
 T_1(m)&=\sum_{n>N}\frac1{n^2-m^2},\\
 T_2(m)&=\sum_{n>N}\frac{s_c(n)}{n(n^2-m^2)}.
 \end{aligned}}
 \tag{GHC19}
$$
This is a calculation in the already identified physical coupling, not an asserted new Lean identification.

Set
$$
 \mathcal A(t)=\frac{\operatorname{arctanh}t}{t},\qquad
 G(t)=\frac{\log(1+t)}t,\qquad 0<t<1,
$$
with their continuous values at zero. Let $\delta=c^{-8}$ and first take $\delta N\le m\le(1-\delta)N$, $t=m/N$.
Decreasing-sum integration gives
$T_1(m)=\mathcal A(t)/N+O(N^{-2}\delta^{-1})$ and
$$
 m\sum_{n>N}\frac1{n(n^2-m^2)}
 =-\frac{\log(1-t^2)}{2Nt}+O(N^{-2}\delta^{-1}).
$$
Partial summation with the SAME $P_c$ discrepancy bounds its tail contribution to $mT_2$ by $O(D_cW_c/(N^2\delta))$. The full $h_c$ contribution is bounded using $G_c/n$, also at all exterior indices. Inserting $s_c(m)$ in GHC19 and using
$\mathcal A(t)+\log(1-t^2)/(2t)=G(t)$ therefore gives uniformly on this bulk
$$
 (r_{c,N})_m
 =-\frac{2\sqrt d\,(-1)^m}{\pi^2N}
       [\mathcal A(t)P_c(m)+\kappa G(t)]+O(c^{12}/N^2).
$$
For clarity, before the harmless polynomial majorization the error is bounded by
$$
 \frac{C\sqrt d}{N^2\delta}
 \left[\sup_n|s_c(n)|+1+D_cW_c
             +G_c(1+\log(2/\delta))\right].
$$
No cancellation of separately chosen extremizers is used.

All remaining rows are paid. For every $1\le m\le N$,
$T_1(m)\le C(1+\log N)/N$, and $m/n\le1$ in $T_2$.
Thus their complete contribution to $\|r_{c,N}\|^2$ is at most
$$
 C\,dc(1+\log N)^2
       \left(\frac{\delta}{N}+\frac1{N^2}\right)
       =o(d/N).
$$
This includes the last rows where $\mathcal A(m/N)$ would be singular; they are not omitted from the actual vector.

On the bulk, the supremum plus total variation of each weight
$\mathcal A^2,\mathcal A G,G^2$ is $O(d^2)$: $\mathcal A$ is increasing and $G$ decreasing.
The existing consecutive-block discrepancies and ordinary bounded-variation quadrature therefore replace $P_c^2$ by its SAME $\mu_c$ and $P_c$ by zero, with errors polynomial in $c$ divided by $N$. The squared bulk approximation error and its cross with the main profile contribute $o(d/N)$ as well. Finally
$\int_{[0,\delta]\cup[1-\delta,1]} \mathcal A(t)^2dt
=O(\delta\log^2(2/\delta))$.
These bounds establish the complete norm asymptotic
$$
 \boxed{\begin{aligned}
 \frac{\pi^4N}{4d}\|r_{c,N}\|^2
 &=\frac{\pi^2}{6}\mu_c+
      \kappa^2\left(\frac{\pi^2}{6}-2\log^22\right)+o(1),\\
 \|r_{c,N}\|^2&\sim\frac{d^3}{6\pi^2N}.
 \end{aligned}}
 \tag{GHC20}
$$
The integrals used here are
$\int_0^1 \mathcal A^2=\pi^2/6$ and
$\int_0^1 G^2=\pi^2/6-2\log^22$.
For the first, $t=\tanh u$ gives
$\int_0^\infty u^2/\sinh^2u\,du=\sum_{j\ge1}j^{-2}$.
The second follows by integration by parts and
$\int_0^1\log(1+t)/t\,dt=\pi^2/12$.
All source parameters grow together as specified; this is not a fixed-$c$ asymptotic with an unspecified $c$-dependent cutoff.

#### Transport the actual endpoint through the complete exterior inverse

Let
$$
 a_{c,N}=\langle\ell_N,\widetilde H^{-1}\ell_N\rangle,\qquad
 q_{c,N}=\mathscr B^*\widetilde H^{-1}\ell_N.
$$
These use the original uncorrected full-arithmetic model. Its floor is at least $c/2$ eventually. On the exterior the original Fourier diagonal has
$D_n=A(2\pi n/d)=\log(n/d)+O(d^2/n^2)$.
The vector $\ell_N$ belongs to this diagonal's operator domain, and
$$
 \|(D-c)\ell_N\|\le C(1+\log d)\|\ell_N\|,
 \qquad
 \|\ell_N\|^2\sim\frac d{\pi^2N}.
$$
The first inequality follows by summing
$n^{-2}(1+\log^2(n/N)+\log^2d)$; no uniform approximation of the unbounded diagonal by $cI$ is asserted.
GHC18 and the existing resolvent identity now yield
$\|\widetilde H^{-1}\ell_N-\ell_N/c\|
=O(c^{-3/2})\|\ell_N\|$. Multiplication by the SAME
$\|\mathscr B\|\le K_{d/2}=O(\sqrt c)$ gives
$$
 \boxed{\begin{aligned}
 a_{c,N}&\sim\frac d{\pi^2cN},\\
 \|q_{c,N}-r_{c,N}/c\|&=O(\|\ell_N\|/c),\\
 \|q_{c,N}\|^2&\sim\frac{d^3}{6\pi^2c^2N}.
 \end{aligned}}
 \tag{GHC21}
$$
The last relative conclusion uses the paid norm GHC20:
$\|r_{c,N}\|\sim(d/\sqrt6)\|\ell_N\|$. The coupling's global norm alone would not supply this conclusion.

Since $\widehat H=\widetilde H+\tau_d|\ell_N\rangle\langle\ell_N|$, the classical rank-one inverse formula gives the exact signed comparison
$$
 \boxed{\widehat S-\widetilde S=
    \frac{\tau_d}{1+\tau_da_{c,N}}
       |q_{c,N}\rangle\langle q_{c,N}|,\qquad
 \|S-\widehat S\|_1=O\!\left(\frac{d^3}{cN^3}\right).}
 \tag{GHC22}
$$
The denominator is positive eventually and tends to one; $\tau_d\to-1/4$. The second line is GHC17 with GHC18's sharper bound for the SAME $K$. Thus every complete arithmetic and pole contribution remains in $a,q,r$ and in the paid remainder.

In particular, with $e_c=r_{c,N}/\|r_{c,N}\|$ (nonzero eventually), the full retained matrices satisfy
$$
 \boxed{\begin{aligned}
 \left\|\frac{c^2N}{d^3}(S-\widetilde S)
       +\frac1{24\pi^2}|e_c\rangle\langle e_c|\right\|_1
       &\longrightarrow0,\\
 \operatorname{Tr}(S-\widetilde S)
       &\sim-\frac{d^3}{24\pi^2c^2N}.
 \end{aligned}}
 \tag{GHC23}
$$
Indeed
$\|\,|q\rangle\langle q|-|r/c\rangle\langle r/c|\,\|_1
\le(\|q\|+\|r/c\|)\|q-r/c\|=O(d^2/(c^2N))$,
and the cubic remainder is smaller than $d^3/(c^2N)$.
The positive-part trace of $S-\widetilde S$ is
$o(d^3/(c^2N))$, whereas its negative-part trace is
asymptotic to $d^3/(24\pi^2c^2N)$.
These norms compare matrices in the same physical retained space at each $c$; no fixed limiting vector or identification of different finite spaces is assumed.

GHC23 pays a nonzero signed contribution to the ACTUAL model discrepancy, including its complete source strength and direction. It does not assert that the original Schur block is negative or positive. A positivity certificate for the uncorrected Hilbert model must still pay this negative endpoint, and a certificate for the corrected model must still pay its cubic remainder and establish its own sign. No retained/cofinal Weil positivity, dense fixed-window theta positivity, original same-source Robin strict upper, determinant limit or RH follows. The inherited source/form premises and paper-only status remain.

### The complete prime--pole perturbation has sharp square-root spectral edges

Keep the full complex physical form and G1--G4's exact decomposition
$Q_L=q_{D_L}+\langle\cdot,V_L\cdot\rangle$ on its original form domain.
Let $c\to\infty$ through integers, $d=\log c$, $L=d/2$ and $a=e^L=\sqrt c$.
Write $I=(-L,L)$ and extend functions by zero. Put
$$
 u(x)=e^{x/2},\qquad v(x)=e^{-x/2},\qquad
 b=2\sinh L=a-a^{-1}.
$$
The paired prime and true two-pole operators are
$$
 \begin{aligned}
 (\mathsf P_Lf)(x)
 &=\sum_{2\le n<c}\frac{\Lambda(n)}{\sqrt n}
       [f(x+\log n)+f(x-\log n)],\\
 \mathsf R_L&=|u\rangle\langle v|+|v\rangle\langle u|,\\
 V_L&=\mathsf R_L-\mathsf P_L+B_L .
 \end{aligned}
 \tag{JPP1}
$$
These are G4's actual terms, with every prime power, both orientations and both poles retained.
The prime operator preserves nonnegative functions; it is not asserted to be positive semidefinite.
The periodic Gamma boundary correction is the SAME $B_L$ from G1, with
$\|B_L\|\le C_\Gamma(d)=O(1)$ from G2.

This application reuses the classical unconditional PNT already consumed in GHC18, the weighted Schur test, finite-rank block estimates, Riemann--Lebesgue and finite-torus recurrence.
The recurrence is already owned by
[PrimeOnlyNoGap.exists_pos_nsmul_mem](../../D5/S3/Weil/PrimeOnly/PrimeOnlyNoGap.lean)
and the [Kronecker source](../Fourier/onishchik2020kronecker.md); no new general recurrence theorem is proposed.
The added calculation concerns the sharp complete source norm and its finite-complement spectral edges, not a new PNT or abstract perturbation theorem.
No literature-priority or Lean/kernel claim is made.

#### Pay the prime norm and its two actual pole directions together

For $t\ge1$, use the strict-endpoint sums
$$
 \Psi(t)=\sum_{2\le n<t}\Lambda(n),\qquad
 M(t)=\sum_{2\le n<t}\frac{\Lambda(n)}n .
$$
PNT gives $\Psi(t)=t+o(t)$ and the reused Chebyshev/partial-summation bound gives
$M(t)=O(1+\log t)$.
The actual zero-extended translations have the following almost-everywhere actions:
$$
 \begin{aligned}
 \mathsf P_Lu(x)&=u(x)[\Psi(e^{L-x})+M(e^{L+x})],\\
 \mathsf P_Lv(x)&=v(x)[M(e^{L-x})+\Psi(e^{L+x})].
 \end{aligned}
$$
Let $h=u+v>0$. For every fixed $\varepsilon>0$,
$\Psi(t)\le(1+\varepsilon)t+C_\varepsilon$ for all $t\ge1$.
Consequently
$$
 \mathsf P_Lh
 \le[(1+\varepsilon)a+O_\varepsilon(1+d)]h.
$$
Apply the classical weighted Schur inequality to this SAME positive-kernel finite translation sum.
Equivalently, use $2|f(x)f(y)|\le
|f(x)|^2h(y)/h(x)+|f(y)|^2h(x)/h(y)$ separately on each actual shift and then change variables.
Selfadjointness yields
$\|\mathsf P_L\|\le a(1+o(1))$.
No continuum approximation of the prime operator in operator norm has been made.

There is also an actual two-direction approximation, which must be paid before subtracting the pole.
Put $E(t)=\Psi(t)-t$. A change of variables gives
$$
 \|u(x)E(e^{L-x})\|_2^2
   =a\int_1^c\frac{|E(t)|^2}{t^2}\,dt
   =o(a^3).
$$
Here the last equality follows directly from $E(t)/t\to0$ by splitting at a fixed threshold; it is uniform in the growing upper endpoint.
The $M$ term is $O(d)\|u\|_2$, and $\|u\|_2^2=\|v\|_2^2=b\sim a$.
The reflected estimate holds for $v$.
On the SAME vectors
$$
 \mathsf R_Lu=d\,u+b\,v,\qquad
 \mathsf R_Lv=b\,u+d\,v .
$$
Thus, for the orthonormal vectors
$$
 e_+=\frac{u+v}{\sqrt{2(b+d)}},\qquad
 e_-=\frac{u-v}{\sqrt{2(b-d)}},
$$
one obtains
$$
 \boxed{\begin{aligned}
 \mathsf P_Le_+&=a e_++o(a),&
 \mathsf P_Le_-&=-a e_-+o(a),\\
 \|\mathsf P_L\|&\sim a,&
 \|(\mathsf P_L-\mathsf R_L)\mathsf E_L\|&=o(a),
 \end{aligned}}
 \qquad
 \mathsf E_L=|e_+\rangle\langle e_+|+|e_-\rangle\langle e_-|.
 \tag{JPP2}
$$
All vector errors are in $L^2(I)$; the last is an operator-norm estimate on this actual rank-two space.

The pole vanishes on $\mathsf E_L^\perp$.
The $\mathsf E_L$ block and its cross blocks of
$\mathsf R_L-\mathsf P_L$ are $o(a)$ by JPP2 and selfadjointness.
Its remaining block is
$-(I-\mathsf E_L)\mathsf P_L(I-\mathsf E_L)$, of norm at most $a(1+o(1))$.
Therefore
$$
 \boxed{\|\mathsf R_L-\mathsf P_L\|\le a(1+o(1)),
 \qquad \|V_L\|\le a(1+o(1)).}
 \tag{JPP3}
$$
This uses the common pole/prime alignment.
Adding separately optimized norms would give no such estimate.

#### The sharp signed edges survive every finite-dimensional removal

Fix $c$ temporarily.
Finite-torus recurrence supplies an unbounded sequence $t_j$ such that
$e^{it_j\log n}\to1$ for every contributing $n<c$.
It needs no rational independence.
For $U_tf=e^{itx}f$ the finite actual sum then satisfies
$$
 \|U_{t_j}^*\mathsf P_LU_{t_j}-\mathsf P_L\|\longrightarrow0 .
$$
Riemann--Lebesgue gives $U_{t_j}e_\pm\rightharpoonup0$.
The true pole is finite rank, so
$\|\mathsf R_LU_{t_j}e_\pm\|\to0$, while the SAME Gamma contribution remains bounded by $C_\Gamma(d)$.
It follows that the negative Rayleigh edge of $V_L$ is at most
$-\langle e_+,\mathsf P_Le_+\rangle+C_\Gamma(d)$,
and its positive edge is at least
$-\langle e_-,\mathsf P_Le_-\rangle-C_\Gamma(d)$.

More strongly, let $\mathsf F_c$ be ANY finite-rank orthogonal projection at each $c$.
Its rank, choice of vectors and dependence on $c$ are unrestricted.
For fixed $c$,
$\|\mathsf F_cU_{t_j}e_\pm\|\to0$.
Project these vectors into $\mathsf F_c^\perp$ and normalize; their bounded-operator Rayleigh values change by $o_j(1)$.
Writing $\lambda_-(c,\mathsf F_c)$ and $\lambda_+(c,\mathsf F_c)$ for the infimum and supremum of the compression's Rayleigh quotients on that complement, JPP2--JPP3 give
$$
 \boxed{\begin{aligned}
 \lambda_-(c,\mathsf F_c)/\sqrt c&\longrightarrow-1,\\
 \lambda_+(c,\mathsf F_c)/\sqrt c&\longrightarrow 1,\\
 \|V_L\|/\sqrt c&\longrightarrow1 .
 \end{aligned}}
 \tag{JPP4}
$$
The errors in the first two limits can be chosen independently of the finite projection.
The order of choices is essential: for each $c$ and its given finite projection, arbitrarily high recurrence times are allowed; no effective uniform recurrence time or bounded-frequency trial is asserted.
This is a statement about the bounded perturbation $V_L$.
Its modulated vectors pay an unbounded diagonal Gamma energy in the FULL form, so the negative edge proves no negativity of $Q_L$.

#### Consume the joint norm in a smaller complete exterior section

Let $\alpha>1$ be fixed and use the same physical Fourier projections at
$$
 N_\alpha(c)=\left\lceil e^{\alpha\sqrt c}\right\rceil .
$$
This changes only the finite section, with the original support and full operator unchanged.
Since $A(2\pi n/d)=\log(n/d)+O(d^2/n^2)$ on the exterior, JPP3--JPP4 give the actual full-complex exterior floor
$$
 A(2\pi(N_\alpha+1)/d)-\|V_L\|
     =(\alpha-1+o(1))\sqrt c.
$$
In particular the true exterior $H$ is eventually positive.
Let $\widehat H$ be GHC12--GHC17's corrected signed-Hilbert Gamma model on this SAME exterior.
Reuse their complete estimate
$\|H-\widehat H\|_1<d^3/(20N_\alpha^3)$.
Both floors are eventually at least $(\alpha-1)\sqrt c/2$, so the inherited inverse and trace-ideal estimates, with the SAME complete coupling
$\mathscr B=P_{N_\alpha}^\perp V_LP_{N_\alpha}$, give
$$
 \boxed{\begin{aligned}
 H,\widehat H&\succeq
       \frac{\alpha-1}{2}\sqrt c\,I,\\
 \|H^{-1}-\widehat H^{-1}\|_1
   &\le\frac{d^3}{5(\alpha-1)^2cN_\alpha^3},\\
 \|S-\widehat S\|_1
   &=O_\alpha\!\left(\frac{d^3}{N_\alpha^3}\right).
 \end{aligned}}
 \tag{JPP5}
$$
These estimates cover all $2N_\alpha+1$ retained coordinates and every actual source term, with no retained-rank factor.
They apply along any of the original unbounded integer FIB support schedules as well.
The finite section is defined anew at this cutoff; no old finite matrix, trial or cache is identified with it.
GHC20--GHC23's inverse asymptotic at $N=\lceil e^c\rceil$ is not asserted at the new cutoff.

JPP3--JPP5 give a sharp leading complete perturbation budget, its two signed finite-complement edges, and an actual exterior/model comparison at the smaller cutoff.
G4's separate allowance is asymptotic to $6\sqrt c$; no $o(\sqrt c)$ complete-complement norm allowance is possible, despite the pole cancellation on its own two directions.
This last boundary concerns a norm-only method, not the attainable positivity threshold of the full form with its frequency-dependent diagonal.
No finite retained Schur sign, cofinal Weil positivity, original same-source strict Robin upper, determinant limit or RH is established.
The original source/form premises and paper-only status remain.

### The complete odd endpoint has a smaller error at the Schur minimum

Keep GHC18--GHC23's SAME complete physical operator, exterior models and coupling, with integer $c\to\infty$, $d=\log c$ and
$N=\lceil e^c\rceil$.
This subsection uses that original cutoff; it does not transport the inverse asymptotic to JPP5's smaller section.
All vectors and Schur matrices use the inherited physical orthonormal coordinates.
The added source input is the WHOLE action on $\ell_N$, including its exterior component, rather than only the already owned retained vector
$r=\mathscr B^*\ell_N$.

#### Pay every zero-extended prime translate of the boundary vector

In the normalized odd sine basis, GHC12's vector has coefficients
$\sqrt d(-1)^n/(\pi n)$ for $n>N$.
Writing $z=x+d/2\in(0,d)$, its actual physical function is
$$
 g_N(z)=\frac{\sqrt2}{\pi}
       \sum_{n>N}\frac{\sin(2\pi nz/d)}n,\qquad
 \|\ell_N\|^2=\frac d{\pi^2}\sum_{n>N}\frac1{n^2}
       \sim\frac d{\pi^2N}.
$$
Let $\delta=d/N$.
The classical sawtooth Fourier series and Dirichlet summation give, almost everywhere,
$$
 |g_N(z)|\le C\min\!\left(1,
       \frac{\delta}{\operatorname{dist}(z,\{0,d\})}\right).
 \tag{JLS1}
$$
Indeed, away from the endpoints summation by parts bounds the tail by
$C/[N|\sin(\pi z/d)|]$.
Within distance $\delta$, the full sawtooth is bounded and
$\sum_{n\le N}|\sin(2\pi nz/d)|/n\le2\pi$ after reflection to the nearer endpoint.
This is an estimate for the actual Fourier tail, not a replacement profile.

Reuse JPP1's complete prime operator $\mathsf P_L$ and weights
$w_n=\Lambda(n)/\sqrt n$.
Each of its two zero-extended translates has one internal peak, centered at
$\log n$ or $d-\log n$.
Its other endpoint lies outside $(0,d)$ by at least $\log2$, and contributes a pointwise envelope at most $C\delta$.
Coincident internal centers are grouped before estimating.
Each group has multiplicity at most two; the coincidences include every actual ordered resonance $nm=c$.
Distinct grouped centers are separated by at least $1/(2c)$, since either their distance is a nonzero $\log(n/m)$ or a nonzero $\log(nm/c)$ with integer numerator data.

For $a_\xi(z)=\min(1,\delta/|z-\xi|)$, the elementary overlap bounds on $(0,d)$ are
$$
 \int a_\xi^2\le C\delta,\qquad
 \int a_\xi a_\eta
   \le\frac{C\delta^2}{|\xi-\eta|}(1+\log N)
       \quad(\xi\ne\eta).
$$
For the second, partition according to the nearer center; the other factor is at most
$2\delta/|\xi-\eta|$, and $\int a_\xi\le C\delta(1+\log N)$.
The sum of squared grouped weights is at most
$4\sum_{n<c}w_n^2$, and their total weight is at most $2W_c$.
The outside-endpoint envelopes have squared integral at most
$Cd\delta^2W_c^2$.
Thus, retaining all groups, cross terms and outside endpoints, the WHOLE prime action satisfies
$$
 \|\mathsf P_L\ell_N\|^2
 \le C\left[
   \delta\sum_{n<c}\frac{\Lambda(n)^2}{n}
       +\delta^2c(1+\log N)W_c^2\right].
$$
Here $d\le c(1+\log N)$ absorbs the outside-endpoint term.
The original cutoff has $\delta\ll1/c$.
GHC18's existing full prime-power sums give
$W_c^2=O(c)$ and $\sum_{n<c}\Lambda(n)^2/n=O(d^2)$.
Consequently
$\|\mathsf P_L\ell_N\|=O(d)\|\ell_N\|$.
No independence or favorable cancellation of distinct prime translates has been assumed.

The other actual source terms are also paid.
For JPP2's normalized odd pole direction $e_-$, direct integration against the physical sine basis gives
$|\langle\phi_n^{\rm o},e_-\rangle|\le C\sqrt d/n$ for large $c$ and $n>N$.
Since $\mathsf R_Le_-=(d-b)e_-$ and $\ell_N$ is odd,
$$
 \|\mathsf R_L\ell_N\|\le C\sqrt c\,d/N .
$$
The SAME Gamma boundary term has norm $O(1)$ by G2.
It follows that
$$
 \boxed{\|V_L\ell_N\|=O(d)\|\ell_N\|.}
 \tag{JLS2}
$$
This improves the global $\sqrt c$ source budget on this particular actual vector and includes the exterior-to-exterior response.
The recurrence vectors of JPP4 do not give a contrary bound on this fixed vector.

#### Transport the vector and its frequency weight together

Let $\widetilde H,\widetilde S$ be GHC21's original uncorrected signed-Hilbert model and let
$q=\mathscr B^*\widetilde H^{-1}\ell_N$.
The diagonal-domain estimate
$\|(D-c)\ell_N\|=O(1+\log d)\|\ell_N\|$
and the exterior floor $\widetilde H\succeq(c/2)I$ are already owned.
The difference between the original and uncorrected exterior has operator norm $O(d/N)$:
its endpoint is rank one of norm $O(\|\ell_N\|^2)$ and its remaining Gamma error is cubic.
Thus JLS2 and the SAME vector resolvent identity give
$$
 \boxed{\begin{aligned}
 \|\widetilde H^{-1}\ell_N-\ell_N/c\|
     &=O(d/c^2)\|\ell_N\|,\\
 \|q-r/c\|&=O(d/c^{3/2})\|\ell_N\|,\\
 \|q\|&\sim\frac d{\sqrt6\,c}\|\ell_N\|.
 \end{aligned}}
 \tag{JLS3}
$$
The second line uses the complete coupling norm $O(\sqrt c)$.
The last norm is reused from GHC20--GHC21, not recalculated from a generic bound.

The retained diagonal must also be paid on the actual $r$.
Reuse GHC20's complete bulk formula with $\delta_0=c^{-8}$ and its actual profiles
$\mathcal A(t)=\operatorname{arctanh}(t)/t$ and
$G(t)=\log(1+t)/t$.
The additional weights are controlled because
$$
 \int_0^1[\mathcal A(t)^2+G(t)^2]\log^2t\,dt<\infty.
$$
On $\delta_0\le t\le1-\delta_0$ their weighted variations have polynomial bounds in $c$, so the SAME full prime discrepancies give polynomial-in-$c$ errors divided by $N$.
The actual bulk approximation error remains negligible after multiplication by $O(c)$.
Every excluded row is still included: GHC20's bound for its unweighted squared norm is
$O(dc(1+\log N)^2(\delta_0/N+N^{-2}))$.
Multiplying it by $O(c^2)$ gives $o(d^3/N)$.
Thus with $D_N=P_ND_LP_N$ on the full retained space,
$$
 \|(D_N-c)r\|\le C(1+\log d)\|r\|.
$$
This is a new weighted consumption of the existing actual profile, not a fixed-head limit or a deletion of the cutoff rows.

On the retained space $\|D_N-c\|=O(c)$.
Also
$\|\widetilde S-D_N\|\le\|V_L\|+
\|\mathscr B\|^2\|\widetilde H^{-1}\|=O(\sqrt c)$.
Combining these bounds with JLS3, the normalized actual endpoint
$\nu_c=q/\|q\|$ satisfies
$$
 \boxed{\|(\widetilde S-cI)\nu_c\|=O(\sqrt c).}
 \tag{JLS4}
$$
It is concentrated near the high Schur energy $c$; no assertion about a full-form eigenfunction or a simple minimum is used.

#### Pay the negative endpoint at the lowest Schur value

Reuse GHC22's exact signed formula. For sufficiently large $c$, put
$$
 \varepsilon_c=
 -\frac{\tau_d}{1+\tau_d a_{c,N}}\|q\|^2
 \sim\frac{d^3}{24\pi^2c^2N}>0 .
$$
Then
$\widehat S=\widetilde S-\varepsilon_c|\nu_c\rangle\langle\nu_c|$.
JLS4 applies to $\widehat S$ as well, since $\varepsilon_c=o(1)$.
The classical spectral theorem therefore gives the whole low-energy projection bound
$$
 \left\|
 \mathbf1_{(-\infty,c/2]}(\widehat S)\nu_c
 \right\|^2=O(1/c).
$$
The uncorrected Schur minimum is at most
$A_0+\|V_L\|=O(\sqrt c)$ by the retained constant vector and the negative Schur charge.
Thus a unit minimizing vector $w$ for $\widehat S$ lies in this low-energy space.
For any such vector, with no simplicity assumption,
$|\langle\nu_c,w\rangle|^2=O(1/c)$.
The variational principle yields
$$
 \boxed{0\le
 \lambda_{\min}(\widetilde S)-\lambda_{\min}(\widehat S)
       \le C\varepsilon_c/c
       =O\!\left(\frac{d^3}{c^3N}\right).}
 \tag{JLS5}
$$
This uses the evaluated complete source vector and its frequency weight.
The total trace charge from GHC23 alone would give only the larger scale $\varepsilon_c$.

Finally let
$\rho_c=\|S-\widehat S\|\le\|S-\widehat S\|_1
=O(d^3/(cN^3))$, the already paid complete cubic Gamma remainder.
For the ORIGINAL physical Schur matrix,
$$
 \boxed{
 -C\varepsilon_c/c-\rho_c
 \le\lambda_{\min}(S)-\lambda_{\min}(\widetilde S)
 \le\rho_c.}
 \tag{JLS6}
$$
All minima are those of the same finite physical Schur space at the original cutoff; they are not identified with the full operator's ground-state value.
This reduces the asymptotic endpoint allowance needed at the Schur minimum by a factor $c$, while retaining its negative sign and all source terms.
It does not evaluate the remaining model minimum or give its positive margin.
No new sign certificate at $c=27,N=1280$, retained/cofinal Weil positivity, original same-source strict Robin upper, determinant limit or RH follows.
All statements remain paper applications under the inherited source/form premises, without Lean/kernel certification or a literature-priority claim.


### A smaller negative-index budget for the complete physical form

Keep JPP1--JPP5's entire complex physical operator, its original form domain and its source/form identification. Let $c\to\infty$ through integers, $d=\log c$, $a=\sqrt c$, and write
$$
 \mathcal H_c=D_L+\mathsf R_L-\mathsf P_L+B_L
 \quad\text{on }L^2((-d/2,d/2)).
$$
The Gamma diagonal has compact resolvent and the remaining operator is bounded, so $\mathcal H_c$ is selfadjoint, bounded below and has compact resolvent. Let $n_-(\mathcal H_c)$ count its strictly negative eigenvalues, with multiplicity. Then
$$
 \boxed{\limsup_{\substack{c\to\infty\\c\in\mathbb N}}
 \frac{\log(1+n_-(\mathcal H_c))}{\sqrt c}\le\frac23.}
 \tag{NPC1}
$$
Equivalently, for every fixed $\varepsilon>0$, eventually
$n_-(\mathcal H_c)\le\exp((2/3+\varepsilon)\sqrt c)$.
The start can depend on $\varepsilon$. This is an upper bound on possible negative multiplicity, not an assertion that a negative eigenvalue exists.

This source-specific application reuses JPP's complete prime/pole norm and exterior comparison, the classical bounded-variable exponential estimate, Selberg's discrete large sieve, Hilbert--Schmidt ideal bounds, the min--max principle and the trace inequality of [Junge--LaRacuente, arXiv:2009.11866v2, Theorem 1.2](https://arxiv.org/pdf/2009.11866v2). Independent circle variables below extract finite Laurent coefficients exactly; they are not a probability model for actual prime phases. No new general concentration, trace or spectral-counting theorem, literature-priority claim or Lean/kernel certification is proposed. All proper prime powers, both orientations, both poles and the actual Gamma boundary remain present.

#### Growing moments on the actual Fourier exterior

Fix $0<\kappa<1$, $\tau>1$ and $0<\eta<\kappa$. Put
$$
 N=\lceil e^{\kappa a}\rceil,\qquad Q=\mathbf1_{\{|m|>N\}},
 \qquad A=Q\mathsf P_LQ\big|_{\operatorname{ran}Q},
 \qquad \rho=Qe^{-\tau D_L}Q,\quad Z=\operatorname{Tr}\rho.
$$
The projection uses JPP's physical orthonormal Fourier coordinates; it is not a finite band or a periodic replacement of the zero-extended prime translations. The actual Gamma eigenvalues $A_m$ give, with $h_m=e^{-\tau A_m}$,
$$
 \log Z=-(\tau-1)\kappa a+o(a),\qquad
 \frac{h_{N+1}}{Z}=O_\tau(N^{-1}).
$$
For sufficiently large $c$, uniformly for integers $1\le r\le\lfloor\eta a/d\rfloor$, there is an absolute $C$ such that
$$
 \boxed{\frac{\operatorname{Tr}(\rho A^{2r})}{Z}
       \le(Crd^2)^r.}
 \tag{NPC2}
$$
The starting scale may depend on the three fixed parameters. Here every intermediate $Q$ in $A^{2r}$ is included.

To pay both arithmetic frequencies and these projections, write $w_n=\Lambda(n)/\sqrt n$, $W=\sum_{2\le n<c}w_n=O(a)$ and $K=\|\mathsf P_L\|\sim a$. Expand $\mathsf P_L^r\phi_m$ into actual signed translation words. A word with partial sums $S_j$ contributes only where $x+S_j\in(-d/2,d/2)$ for every $0\le j\le r$. Group its nonnegative coefficient function by its exact rational endpoint $q=e^{S_r}$, and denote the resulting function by $C_r(q,x)$. Put
$$
 E_r=\frac1d\int_{-d/2}^{d/2}\sum_q C_r(q,x)^2\,dx.
$$
For each surviving word, its total positive and negative logarithmic increments differ by less than $d$. Counting the two signs therefore bounds both reduced endpoint integers by $H_r=c^{\lceil r/2\rceil}$. If two endpoints are active at the same $x$, their ratio lies strictly between $1/c$ and $c$. Distinct endpoints cannot then alias modulo multiplication by an integral power of $c$. Their active circular Fourier frequencies have separation at least
$$
 \delta_r=\frac{\log(1+1/(cH_r^2))}{d},\qquad
 D_r=\delta_r^{-1}\le2d\,c^{r+2}.
$$
At each fixed $x$, restrict to its finite active endpoint set. The discrete large-sieve inequality (1) of the [existing Montgomery source](../Fourier/montgomery1978largesieve.md) applies to its $\delta_r$-separated circular frequencies and coefficients $C_r(q,x)$. Its constant is uniform in both the active set and the initial integer sample. After integration, for every integer $U\ge0$ and $H\ge1$ it gives
$$
 \sum_{m=U+1}^{U+H}\|\mathsf P_L^r\phi_m\|^2
 \le(H-1+D_r)E_r.
$$
Here disjoint-support aliases are removed separately at each $x$; no assertion of separation for the global endpoint list is needed. With $U=N$, summation by parts against the actual decreasing $h_m$ gives
$$
 \sum_{m>N}h_m\|\mathsf P_L^r\phi_m\|^2
 \le E_r\left[\sum_{m>N}h_m+(D_r-1)h_{N+1}\right].
$$
The terminal term vanishes since the unweighted partial sums are $O(H)$ for each fixed $c,r$. The negative modes have the same norms by complex conjugation, so
$$
 \frac{\operatorname{Tr}(\rho\mathsf P_L^{2r})}{Z}
 \le E_r\left[1+2(D_r-1)\frac{h_{N+1}}Z\right]
 \le E_r\left[1+O_\tau\!\left(\frac{D_r}{N}\right)\right].
 \tag{NPC3}
$$
This relative bound uses the coefficient energy rather than the sum of absolute cross coefficients. Its trace retains all output frequencies; it has not yet replaced the compressed moment in NPC2.

Dropping the surviving-prefix indicators gives nonnegative unrestricted word coefficients $G_r(q)$ and $E_r\le\sum_qG_r(q)^2$. Unique prime factorization identifies the latter sum with the constant coefficient of the $2r$th power of the finite Laurent polynomial for the paired prime-power shifts. Grouping by prime gives independent auxiliary circle polynomials
$$
 X_p(\theta_p)=2\log p\sum_{\substack{j\ge1\\p^j<c}}
                 p^{-j/2}\cos(j\theta_p),\qquad
 |X_p|\le b_p=\frac{2\log p}{\sqrt p-1},\qquad
 \sum_{p<c}b_p^2\le C_0d^2.
$$
The last estimate is the classical Chebyshev bound with partial summation. Each $X_p$ has mean zero. The classical convexity bound
$\mathbb E e^{tX_p}\le\cosh(tb_p)\le e^{t^2b_p^2/2}$ gives the even-moment estimate
$E_r\le(C_1rd^2)^r$ for every integer $r\ge1$. This is exact finite coefficient extraction followed by an auxiliary integral bound; the actual Fourier phases remain accounted for in NPC3. Uniformly on the stated range,
$$
 \log\!\left(\frac{D_r}N\right)
 \le(\eta-\kappa)a+o(a),
$$
so NPC3's relative factor tends to one.

It remains to pay every intermediate projection. Write $F=I-Q$. The actual Fourier translation overlaps give
$$
 |(\mathsf P_L)_{nm}|\le\frac{2W}{\pi|n-m|}\quad(n\ne m),
 \qquad
 L_N^2:=\|F\mathsf P_LQ\|_{\rm HS}^2
       \le C_2W^2(1+\log N).
$$
Extend $A$ by zero on $\operatorname{ran}F$. Exact telescoping on exterior inputs gives
$$
 (\mathsf P_L^r-A^r)Q
 =\sum_{j=0}^{r-1}\mathsf P_L^{r-1-j}F\mathsf P_LQ A^jQ.
$$
The Hilbert--Schmidt ideal inequality, with the heat factor kept on the right, therefore gives
$$
 \frac{\|(\mathsf P_L^r-A^r)\rho^{1/2}\|_{\rm HS}}{\sqrt Z}
 \le rK^{r-1}L_N\sqrt{h_{N+1}/Z}
 \le\exp\!\left(\left[\frac{\eta-\kappa}{2}+o(1)\right]a\right).
$$
This tends to zero uniformly. The Hilbert--Schmidt triangle inequality and NPC3 prove NPC2 after increasing $C$. No ordering between $(Q\mathsf P_LQ)^{2r}$ and $Q\mathsf P_L^{2r}Q$ is used.

#### Use the heat bound as a count, without asserting positivity

On the same exterior let
$$
 H_E=Q\mathcal H_cQ\big|_{\operatorname{ran}Q}
     =D_E-A+C_E,\qquad C_E=Q(\mathsf R_L+B_L)Q.
$$
JPP's actual pole bound
$\|\mathsf R_LQ\|\le(\sqrt2/\pi)a\sqrt{d/N}$ and $\|B_L\|=O(1)$ give $\|C_E\|=O(1)$. The cited trace inequality, applied with the faithful reference $e^{-\tau D_E}$ and bounded factors $-\tau C_E/2$, $\tau A/2$, gives
$$
 \operatorname{Tr}e^{-\tau H_E}
 \le e^{\tau\|C_E\|}\operatorname{Tr}(\rho e^{\tau A}).
$$
Equivalently one may first bound the eigenvalues after replacing $C_E$ by $-\|C_E\|I$ and then use the ordinary Golden--Thompson trace inequality. This is trace monotonicity from min--max, not operator monotonicity of the exponential.

Take $r=\lfloor\eta a/d\rfloor$. For real $|x|\le K$, Taylor's remainder gives
$$
 e^{\tau x}\le\sum_{j=0}^{2r-1}\frac{(\tau x)^j}{j!}
           +e^{\tau K}\frac{x^{2r}}{K^{2r}}.
$$
In the positive state $\rho/Z$, NPC2 and scalar Hölder on $A$'s spectral measure bound the polynomial term by
$\exp(\tau\sqrt{Cr}\,d)=\exp(o(a))$. Its remainder allowance is
$$
 e^{\tau K}\left(\frac{Crd^2}{K^2}\right)^r
 =\exp\!\left(\left[\tau-\frac\eta2+o(1)\right]a\right).
$$
Consequently the complete exterior heat trace satisfies
$$
 \boxed{\limsup_{c\to\infty}
 \frac{\log\operatorname{Tr}e^{-\tau H_E}}a
 \le L(\kappa,\tau,\eta):=
 \tau-(\tau-1)\kappa-\frac\eta2.}
 \tag{NPC4}
$$
All three parameters stay fixed in this limit. The positive value of $L$ prevents this allowance from certifying exterior positivity; it still supplies a signed spectral count.

Every negative eigenvalue of $H_E$ contributes more than one to its heat trace. Restricting a full negative subspace to the Fourier exterior loses at most $\operatorname{rank}F=2N+1$ dimensions, regardless of its cross blocks. The min--max principle thus gives
$$
 \boxed{n_-(\mathcal H_c)
 \le 2N+1+n_-(H_E)
 \le2N+1+\operatorname{Tr}e^{-\tau H_E}.}
 \tag{NPC5}
$$
In particular its upper exponential rate is at most $\max(\kappa,L)$. Set
$\kappa=2/3$, $\tau=1+\delta$, $\eta=2/3-\delta$ for any fixed $0<\delta<2/3$. Then
$$
 L=\frac23+\frac56\delta.
$$
First take $c\to\infty$ at each fixed $\delta$, then let $\delta\downarrow0$. This proves NPC1 without taking the inadmissible values $\tau=1$ or $\eta=\kappa$, and without a uniform starting scale at either endpoint. The norm-only comparison using JPP3 gives an upper rate $1$ instead of $2/3$.

#### Consume the count in the original retained Schur matrix

For every fixed $\alpha>1$, JPP5 supplies the positive complete exterior for all sufficiently large integer $c$; the starting scale may depend on $\alpha$. Use its actual Fourier cutoff $N_\alpha=\lceil e^{\alpha a}\rceil$ and denote that exterior by $H_\alpha$. Let $F_\alpha=I-Q_{N_\alpha}$, $\mathscr B_\alpha=Q_{N_\alpha}(\mathsf R_L-\mathsf P_L+B_L)F_\alpha$, and keep the original finite Schur matrix
$$
 S_\alpha=F_\alpha\mathcal H_cF_\alpha
          -\mathscr B_\alpha^*H_\alpha^{-1}\mathscr B_\alpha.
$$
Completion of the square in the full form, using the strictly positive $H_\alpha$, gives the classical exact inertia identity
$$
 \boxed{n_-(S_\alpha)=n_-(\mathcal H_c),\qquad
 \limsup_{c\to\infty}
 \frac{\log(1+n_-(S_\alpha))}{\sqrt c}\le\frac23.}
 \tag{NPC6}
$$
Thus the bound applies to the same complete retained matrix, including every coupling and every arithmetic, pole and Gamma term. It covers every original source direction; no positive subclass replaces the full form. It also applies along the original unbounded integer FIB support schedules.

NPC1 and NPC6 bound possible negative multiplicity more strongly than the leading norm-only budget. They do not identify a negative eigenspace, provide a computable smaller Fourier section, determine the remaining Schur minimum or prove that its negative index is zero. In particular they give no $\kappa<1$ positive exterior floor, cofinal Weil positivity, original same-source Robin upper or RH proof. The inherited source/form premises and paper-only status remain.
