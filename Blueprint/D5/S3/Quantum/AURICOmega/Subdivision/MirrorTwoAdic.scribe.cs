using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Subdivision;

internal sealed class MirrorTwoAdicDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/Subdivision/MirrorTwoAdic.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For a real lam such that, when lam > 0, every integer polynomial vanishing at 1 / lam has an even linear coefficient, a rational start q and n steps of the mirror-line reading, with h(s) = s / lam + 2, c(s) = 2 / (s + 1) and d the degree of the minimal polynomial of 1 / lam over Q: the n-th point of the orbit of q is 2 exactly when 4 (-2)^n (q - 1) = q + 2; it is 1 exactly when q = 1, or lam > 0 and q = c^j(h^k(1)) for some j + k <= n with k = d or k = d + 1; and for lam > 0 every rational h^k(1) with k >= 1 has k = d or k = d + 1.",
        H("A two-adic criterion on the mirror line"),
        Blocks(
            Paragraph(Text(
                "The mirror-line reading mirrorStep lam sends t > 2 to lam (t - 2) and t <= 2 to 2 / t - 1. " +
                "A rational start q is on the trivial list when q = 1 or 4 (-2)^k (q - 1) = q + 2 for some natural k; these starts reach 1 or 2 for every multiplier (the frozen theorem iterate_eq_two of MirrorLineAddress). " +
                "Write mu = 1 / lam, h(s) = mu s + 2, c(s) = 2 / (s + 1) and u_k = h^k(1), so u_0 = 1 and u_(k+1) = mu u_k + 2. Let m be the minimal polynomial of mu over Q (m = 0 when mu is transcendental) and d its degree. " +
                "The parity hypothesis (H) says: every integer polynomial T with T(mu) = 0 has an even linear coefficient T_1.")),
            Paragraph(Text(
                "The question. The frozen criteria of this directory that carry a concrete hypothesis look at the position of the conjugates of lam in R or C: lam <= 0, or some real embedding sends lam below -1 (MirrorLineAddress); non-real conjugates in a cone or disc condition (MirrorConeCriterion, MirrorConjugateDisc, MirrorOneDiscExact, MirrorLargeConjugate, MirrorCubicIntegers); or two distinct real embeddings of Q(lam), one sending lam above 1, whose images s_1 and s_2 of lam satisfy 2 <= 3 (s_1 - 1)(s_2 - 1) (MirrorTwoReal). " +
                "A multiplier all of whose conjugates are real and lie in (-1, 1), such as 1 / sqrt 2, meets none of these hypotheses (hand check of each listed hypothesis, not compiled; for MirrorOneDiscExact through the frozen oneDisc_neg_real_iff of MirrorConjugateDisc, by which OneDisc(-sqrt 2) fails). " +
                "This module gives a criterion that looks only at arithmetic at the prime 2, and it is a complete classification by step count and end point: which rational starts are at 2, and which are at 1, after exactly n steps.")),
            Paragraph(Text(
                "Literature. The map mirrorStep is defined in this repository and the statement of this module is derived in this repository (repo-derived). " +
                "Adjacent work was checked as follows. Of Roberts and Vivaldi, Arithmetic exponents in piecewise-affine planar maps, the first three pages were read: the objects are planar piecewise affine maps with rational parameters, and the results concern the growth of heights and p-adic exponents along rational orbits; the statement of this module does not occur there. " +
                "Of Jones and Levy (arXiv:1603.00673, eventual stability of backward orbits of rational functions), Sookdeo (arXiv:0808.2679, integer points in backward orbits) and Juul (arXiv:2302.11736, Galois groups of backward orbits of critical points) only the abstracts were read; the abstracts do not state this result, and the full texts were not read. " +
                "Not finding a source does not show that none exists. No novelty is claimed.")),
            Describe.Lean(
                DescribeId.Create("mirror-two-adic-main"),
                DeclarationHandle.Create(Module + "mirrorStep_iterate_eq_iff_of_linear_coeff_even"),
                H("Arrival at 2 and at 1 under the linear-coefficient parity condition"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let lam be real and suppose that (H) holds when lam > 0. Let q be rational and n natural. Then: " +
                        "(i) (mirrorStep lam)^n (q) = 2 exactly when 4 (-2)^n (q - 1) = q + 2; " +
                        "(ii) (mirrorStep lam)^n (q) = 1 exactly when q = 1, or lam > 0 and q = c^j(u_k) for some natural j and k with j + k <= n and k = d or k = d + 1; " +
                        "(iii) if lam > 0, every k >= 1 for which u_k is rational is d or d + 1. " +
                        "The step count in (i) is exact, since 2 is reached at most once; in (ii) the bound j + k <= n is an inequality, since 1 is a fixed point. " +
                        "For lam <= 0 the proof does not use (H) and the third alternative of (ii) is false. The reading c^j(u_0) = 1 for k = 0 belongs to the alternative q = 1. " +
                        "When mu is transcendental, d = 0 and no u_k with k >= 1 is rational (hand derivation: u_k = mu^k + 2 mu^(k-1) + ... + 2 mu + 2, so a rational u_k with k >= 1 would make mu algebraic), so (iii) holds vacuously and the third alternative of (ii) occurs only with k = 0 = d, where it gives q = 1. " +
                        "Taking an existential quantifier over n gives the step-free form: a rational start reaches 1 or 2 exactly when it is on the trivial list, or lam > 0 and q = c^j(u_k) for some j and k with k = d or k = d + 1.")),
                    Paragraph(Text(
                        "Readings of words. The frozen theorem mirrorStep_iterate_eq_back of MirrorBackwardWords says, for x >= 0: a start t that is the backward reading back(mu, x, l) of a word l of length n in corner steps (true, inverted by u -> 2 + mu u) and central steps (false, inverted by u -> 2 / (1 + u)), admissible in that lam > 0 or l has no corner step, is at x after n steps; and when x != 0 every start at x after n steps is such a reading. " +
                        "It is used, with x = 2 or x = 1, in the forward direction of (i), the forward direction of (ii) and the third alternative of the backward direction of (ii); the backward direction of (i) uses only the frozen iterate_eq_two of MirrorLineAddress. " +
                        "The word false^j followed by true^k reads c^j(h^k(x)). A word without corner steps reads 1 from 1, since c(1) = 1, and its reading from x does not depend on the multiplier.")),
                    Paragraph(Text(
                        "Two parity facts. (H) is the first. Applying (H) to X T, whose linear coefficient is the constant term of T, gives (F0): every integer polynomial vanishing at mu has an even constant term. " +
                        "Consequently (N): an integer polynomial Q with odd constant term has Q(mu) != 0.")),
                    Paragraph(Text(
                        "The invariant. Inv(s) says that s Q(mu) = 2 P(mu) for some integer polynomials P and Q with odd constant terms. " +
                        "(1) Inv(2) holds with P = Q = 1. " +
                        "(2) Inv(s) implies s + 1 != 0 and Inv(c(s)) with the pair (Q, Q + 2P): (Q + 2P)(mu) = (s + 1) Q(mu), and Q + 2P has odd constant term, so by (N) this number is not 0; then c(s) (Q + 2P)(mu) = 2 Q(mu). " +
                        "(3) Inv(s) implies Inv(h(s)) with the pair (X P + Q, Q): h(s) Q(mu) = 2 (X P + Q)(mu). " +
                        "These two closure steps have the shape of the recursion of the frozen backPair of MirrorBackwardWords. Inv is a predicate on the value s because its consumer, the key lemma (4), uses only the value identity s Q(mu) = 2 P(mu) with odd constant terms; the pairs that occur are (1, 1) at s = 2 and (1, R + 1) at s = c(u_k), with R as in (5). " +
                        "(4) Key lemma: Inv(s) implies that h(s) is not rational. Suppose h(s) = r is rational and write r - 2 = m / n in lowest terms, n > 0. " +
                        "Then mu s = m / n, and multiplying s Q(mu) = 2 P(mu) by n mu gives that T = 2n X P - m Q vanishes at mu. " +
                        "(F0) on T: its constant term -m Q(0) is even and Q(0) is odd, so m = 2m'. " +
                        "Halving, T' = n X P - m' Q vanishes at mu. (F0) on T': m' Q(0) is even, so m' is even. " +
                        "(H) on T': its linear coefficient n P(0) - m' Q_1 is even, m' is even and P(0) is odd, so n is even. " +
                        "Then 2 divides both m and n, contradicting lowest terms. " +
                        "(5) For k >= 1, u_k = R(mu) with R the first component of backPair(true^k, (1, 2)); the second component stays 2, so the frozen back_eq_backPair of MirrorBackwardWords on this word, from the seed 2 * 1 / 2 = 1, gives u_k = 2 R(mu) / 2. The constant term of R is 2. This representation is one lemma with two consumers: Inv(c(u_k)) holds with the pair (1, R + 1), whose second member has constant term 3, and the degree restriction (6) below.")),
                    Paragraph(Text(
                        "Classification of readings, for lam > 0 under (H), by induction on the word. " +
                        "(a) From the seed 2: every reading v satisfies Inv(v), and if v is rational then v = c^|l|(2). A corner step gives Inv by (3) and an irrational reading by (4); a central step gives Inv by (2), and if c(v) is rational then v = 2 / c(v) - 1 is rational, since v + 1 != 0 and c(v) != 0. " +
                        "(b) From the seed 1: every reading v is u_k for some k <= |l|, or satisfies Inv(v) and, if rational, equals c^j(u_k) with j + k <= |l|. A corner step sends u_k to u_(k+1); a central step sends u_0 to c(1) = 1 = u_0 and, for k >= 1, u_k to c(u_k) with Inv by (5); the second kind is handled by (2), (3) and (4) as in (a).")),
                    Paragraph(Text(
                        "Two orbit facts, for every multiplier. (P1) 1 is fixed: mirrorStep lam 1 = 2 / 1 - 1 = 1. " +
                        "(P2) 2 is reached at most once: mirrorStep lam 2 = 0, and the frozen iterate_nonpos of MirrorLineAddress keeps every later point at most 0; so if q is at 2 after n steps and after k steps, then n = k.")),
                    Paragraph(Text(
                        "Proof of (i). The backward direction is the frozen iterate_eq_two. Forward: first q = 1 or some relation 4 (-2)^k (q - 1) = q + 2 holds. For lam <= 0 this is the frozen mirrorStep_hits_iff of MirrorLineAddress. " +
                        "For lam > 0, q is a reading from 2 of a word of length n, so by (a) q = c^n(2); this reading is that of the word false^n, which is admissible for the multiplier 0, so q is at 2 after n steps of mirrorStep 0, and mirrorStep_hits_iff at the multiplier 0 gives the trivial list. " +
                        "q = 1 is excluded by (P1). If the relation holds with k, iterate_eq_two puts q at 2 after k steps and (P2) gives k = n.")),
                    Paragraph(Text(
                        "Proof of (ii). Backward: q = 1 by (P1); for the third alternative the word false^j true^k is admissible since lam > 0 and reads c^j(u_k), so q is at 1 after j + k steps and stays there by (P1). " +
                        "Forward: q is a reading from 1 of an admissible word of length n. For lam <= 0 the word has no corner step, so the reading is 1. For lam > 0, (b) gives q = u_k = c^0(u_k) with k <= n, or q = c^j(u_k) with j + k <= n. " +
                        "This is (ii) without the restriction of k, kept as a private lemma. To restrict k: if k = 0, then q = c^j(1) = 1. If k >= 1, then u_k is rational, since c(s) = r gives s = 2 / r - 1 (when s + 1 = 0, also r = 0 with the convention 2 / 0 = 0 of the formalization, and 2 / 0 - 1 = -1 = s), by induction on j; so (6) gives k = d or k = d + 1. The backward direction forgets the restriction.")),
                    Paragraph(Text(
                        "(6) Degree restriction, which is (iii). Let (H) hold, k >= 1 and u_k = a / b with b > 0 in lowest terms. Then b R - a vanishes at mu, with R as in (5), and its constant term 2b - a is even by (F0), so a is even, and b is odd since a and b are coprime. " +
                        "The frozen theorem iterate_two_adic_iff_shape of MirrorIterateShape (its second component, forward direction, at the field R) then gives one of three alternatives. Write E(x) when b' x = a' for some even integer a' and odd integer b'. " +
                        "First, E(mu): excluded, since b' X - a' vanishes at mu and its linear coefficient b' is odd, against (H). Second, k = d. Third, k = d + 1. " +
                        "So k = d or k = d + 1. " +
                        "Conjunct (iii) is not an instance of the frozen theorem: the frozen theorem characterizes when u_k has even numerator and odd denominator, and it allows the alternative E(mu); (H) is what forces every rational u_k into that class and excludes the alternative E(mu).")),
                    Paragraph(Text(
                        "The frozen theorem iterate_two_adic_iff_shape, stated over a field K of characteristic zero with mu in K and k >= 1, says in full: for every rational r, if u_k = r then 1 <= d <= k; if k = d, then u_k = r exactly when m_i = 2 for 1 <= i < k and m_0 = 2 - r; if k = d + 1, then u_k = r exactly when for some rational c, m_i = h_c^(k-1-i)(1) for i < k and r = h_c^k(1), where h_c(s) = c s + 2. " +
                        "And E(u_k) holds exactly when E(mu), or k = d, m_i = 2 for 1 <= i < k and E(m_0), or k = d + 1 and there is a rational c with E(c) and m_i = h_c^(k-1-i)(1) for i < k.")),
                    Paragraph(Text(
                        "Both values of k occur (hand derivations, checked with exact symbolic arithmetic outside the repository, not compiled). " +
                        "For lam = (1 + sqrt 3)/2: mu = sqrt 3 - 1 with minimal polynomial X^2 + 2X - 2, u_1 = sqrt 3 + 1 and u_2 = 4, so d = 2 = k. " +
                        "For lam the positive root of 2X^3 - 2X^2 - 1 (about 1.2972): mu is the real root of X^3 + 2X - 2, which is irreducible by Eisenstein at 2, so d = 3; u_4 - 6 = mu^4 + 2 mu^3 + 2 mu^2 + 2 mu - 4 = (mu + 2)(mu^3 + 2 mu - 2) = 0, so u_4 = 6 and k = 4 = d + 1. " +
                        "In both cases (H) holds: the minimal polynomial m is monic with even linear and constant coefficients, every integer polynomial vanishing at mu is m S with S an integer polynomial (Gauss's lemma), and the linear coefficient m_0 S_1 + m_1 S_0 of m S is even.")),
                    Paragraph(Text(
                        "Strength of the hypotheses. " +
                        "(H) is required only when lam > 0, and only the linear coefficient is assumed: (F0), evenness of the constant term, is derived from (H) and compiled in this module. " +
                        "(H) also implies that lam is irrational (hand derivation): if mu = a / b in lowest terms, the linear coefficients of b X - a and of X (b X - a) are b and -a, which are not both even. " +
                        "Equivalent form of (H) (hand derivation using Gauss's lemma, not part of this module): if lam is algebraic of degree d >= 2 with primitive integer minimal polynomial P_lam, then (H) holds exactly when the coefficients of X^d and X^(d-1) in P_lam are both even. " +
                        "A transcendental lam satisfies (H), since then only T = 0 vanishes at mu, and every u_k with k >= 1 is irrational, so only the trivial list occurs (hand derivation).")),
                    Paragraph(Text(
                        "(H) cannot be dropped. For lam = 2 - sqrt 2, whose minimal polynomial X^2 - 4X + 2 has odd leading coefficient, the start 28/13 is at 2 after five steps and is not on the trivial list, so (i) fails at n = 5 (compiled as orbit_start and rhs_start in the registration Reg/D5/S3/Quantum/AURICOmega/Subdivision/MirrorLargeConjugate/Common.lean). " +
                        "The linear coefficient in (H) cannot be replaced by the constant term. For lam = 1/2, mu = 2, every integer polynomial T vanishing at 2 has an even constant term, since T(0) and T(2) are congruent modulo 2 (one-line reason, not compiled); yet 14/5 goes to 2/5, then to 4, then to 1 (exact computation, not compiled), and 14/5 is neither 1 nor of the form c^j(u_k) (hand derivation: here u_k = 3 2^k - 2 is an integer at least 1, and c^j(u_k) < 2 for j >= 1), so (ii) fails at n = 3. " +
                        "Nor can it be replaced by an even constant term together with irrational lam. For lam = (sqrt 33 - 3)/12, mu^2 - 3 mu - 6 = 0 has even constant term and odd linear coefficient; the start 14 goes to sqrt 33 - 3, to 4 - 2 sqrt 33 / 3, to 5 + sqrt 33 and then to 2 (exact computation, not compiled), and 14 is not on the trivial list, so (i) fails at n = 4.")),
                    Paragraph(Text(
                        "The condition lam > 0 inside the third alternative of (ii) cannot be dropped. lam = (1 - sqrt 3)/2 < 0 satisfies (H), and u_2 = 4: mu = -(1 + sqrt 3), u_1 = 1 - sqrt 3 and u_2 = mu (1 - sqrt 3) + 2 = 4, so q = 4 = c^0(u_2) with j + k = 2. " +
                        "Without the positivity, (ii) at n = 2 would put 4 at 1 after two steps; in fact 4 goes to 1 - sqrt 3 and then to -2 - sqrt 3 (exact computation by hand, not compiled), and by the frozen mirrorStep_hits_iff at lam <= 0 the start 4, which is not on the trivial list, never reaches 1 or 2. " +
                        "These facts, (H) at this lam, u_2 = 4, lam <= 0 and that 4 never reaches 1 or 2, are compiled in the registration of this theorem; there (H) at mu = -(1 + sqrt 3) is proved by dividing a vanishing polynomial by the monic X^2 + 2X - 2 and using that the remainder, of degree at most 1, has linear coefficient 0 because sqrt 3 is irrational.")),
                    Paragraph(Text(
                        "The step bound j + k <= n can neither be dropped nor be replaced by an equality. Equality fails at q = 1, which is at 1 after every n. Dropping the bound fails for lam = (1 + sqrt 3)/2: 4 = u_2, and after one step 4 is at 1 + sqrt 3, not at 1 (exact computation, not compiled).")),
                    Paragraph(Text(
                        "Exceptions off the trivial list occur (exact computation, not compiled): for lam = (1 + sqrt 3)/2 the start 4 = u_2 goes to 1 + sqrt 3 and then to 1; for lam = (1 + sqrt 11)/10, a root of 10X^2 - 2X - 1, the start 12 = u_2 goes to 1 + sqrt 11 and then to 1; for the positive root of 6X^3 - 2X^2 - 2X - 1, about 0.9051, the start 8 reaches 1 in 3 steps; for the positive root of 2X^3 - 2X^2 - 1, about 1.2972, the start 6 = u_4 reaches 1 in 4 steps. " +
                        "For lam = 1 / sqrt 2, sqrt 3 / 2 and 2^(-1/3), which satisfy (H), there is no exception: every u_k with k >= 1 is irrational because u_k is a polynomial in mu with positive coefficients and mu = sqrt 2, 2 / sqrt 3 or 2^(1/3) (hand derivation), so the theorem gives the trivial list.")),
                    Paragraph(Text(
                        "(H) is sufficient; it is not claimed to be necessary, and for (i) and for (ii) without the restriction of k it is not necessary. For lam = 1 + sqrt 5, mu = (sqrt 5 - 1)/4 has minimal integer polynomial 4X^2 + 2X - 1, and (H) fails: X (4X^2 + 2X - 1) vanishes at mu and has linear coefficient -1. " +
                        "Here the conjugate 1 - sqrt 5 of lam lies below -1 (hand derivation), and when some real embedding of Q(lam) sends lam below -1, (i) and (ii) without the restriction of k hold by the frozen mirrorStep_hits_iff of MirrorLineAddress together with (P1), (P2) and the backward reading of false^j true^k; this was compiled in a scratch file outside the repository, not compiled in this module.")),
                    Paragraph(Text(
                        "Classification of the statement: content. The module carries the invariant Inv with its closure under h and c, the key lemma that h(s) is irrational under Inv, the classification of readings from 2 and from 1, the word lemma for false^j true^k, the two orbit facts and the degree restriction (6). " +
                        "It consumes mirrorStep_iterate_eq_back and back_eq_backPair of MirrorBackwardWords, mirrorStep_hits_iff, iterate_eq_two and iterate_nonpos of MirrorLineAddress, and iterate_two_adic_iff_shape of MirrorIterateShape."))),
                DescribeRole.Theorem))));
}
