using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Subdivision;

internal sealed class MirrorTwoAdicDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/Subdivision/MirrorTwoAdic.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For a positive real lam of degree d over Q such that every integer polynomial vanishing at 1 / lam has an even linear coefficient, a rational start q reaches 1 or 2 on the mirror line exactly when q is on the trivial list or q = c^j(h^k(1)) for some j and some k in {d, d + 1}, with h(s) = s / lam + 2 and c(s) = 2 / (s + 1); the proof uses the invariant s Q(1 / lam) = 2 P(1 / lam) with integer polynomials P, Q of odd constant term, which is preserved by h and c and forces h(s) to be irrational, and, via Gauss's lemma, a comparison of b W_k - a with a primitive integer polynomial of degree d vanishing at 1 / lam modulo 2 and 4, which shows that h^k(1) = a / b with k >= 1 forces k = d or k = d + 1.",
        H("A two-adic criterion on the mirror line"),
        Blocks(
            Paragraph(Text(
                "The mirror-line reading mirrorStep lam sends t > 2 to lam (t - 2) and t <= 2 to 2 / t - 1. " +
                "A rational start q is on the trivial list when q = 1 or 4 (-2)^k (q - 1) = q + 2 for some natural k; these starts reach 1 or 2 for every multiplier, and they are all at most 2. " +
                "Write mu = 1 / lam, h(s) = mu s + 2, c(s) = 2 / (s + 1) and u_k = h^k(1), so u_0 = 1 and u_(k+1) = mu u_k + 2; write d for the degree of lam over Q, which is 0 when lam is transcendental. " +
                "The maps h and c are the backward branches of mirrorStep lam: mirrorStep lam (h(s)) = s when h(s) > 2, and mirrorStep lam (c(s)) = s when 0 < c(s) <= 2.")),
            Paragraph(Text(
                "The question. The frozen criteria of this directory that carry a concrete hypothesis look at the position of the conjugates of lam in R or C: some conjugate at most 0 or below -1 (MirrorLineAddress), non-real conjugates in a cone or disc condition (MirrorConeCriterion, MirrorConjugateDisc, MirrorOneDiscExact, MirrorLargeConjugate, MirrorCubicIntegers), or two real conjugates above 1 (MirrorTwoReal). " +
                "A multiplier all of whose conjugates are real and lie in (-1, 1), such as 1 / sqrt 2, meets none of these hypotheses. " +
                "This module gives a criterion that looks only at arithmetic at the prime 2. It gives a complete classification of the rational starts reaching 1 or 2, and the classification is a finite check: only u_d and u_(d+1) can produce starts off the trivial list.")),
            Paragraph(Text(
                "Literature. The map mirrorStep is defined in this repository and the statement of this module is derived in this repository. " +
                "Adjacent work was checked as follows. Of Roberts and Vivaldi, Arithmetic exponents in piecewise-affine planar maps, the first three pages were read: the objects are planar piecewise affine maps with rational parameters, and the results concern the growth of heights and p-adic exponents along rational orbits; the statement of this module does not occur there. " +
                "Of Jones and Levy (arXiv:1603.00673, eventual stability of backward orbits of rational functions), Sookdeo (arXiv:0808.2679, integer points in backward orbits) and Juul (arXiv:2302.11736, Galois groups of backward orbits of critical points) only the abstracts were read; the abstracts do not state this result, and the full texts were not read. " +
                "Not finding a source does not show that none exists. No novelty is claimed.")),
            Describe.Lean(
                DescribeId.Create("mirror-two-adic-main"),
                DeclarationHandle.Create(Module + "mirrorStep_hits_iff_of_linear_coeff_even"),
                H("Classification under the linear-coefficient parity condition"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let lam > 0 be real, and suppose (H): every integer polynomial T with T(mu) = 0 has an even linear coefficient T_1. " +
                        "Then for every rational q the orbit of q under mirrorStep lam reaches 1 or 2 if and only if q is on the trivial list, or q = c^j(u_k) for some natural j and some k in {d, d + 1}. " +
                        "The proof first shows the same equivalence with k ranging over all natural numbers, and then shows that only k = d and k = d + 1 contribute. " +
                        "For a transcendental lam the third alternative leaves k in {0, 1}: k = 0 gives q = 1, and u_1 = mu + 2 is irrational, so the conclusion is the trivial list.")),
                    Paragraph(Text(
                        "Two parity facts. (H) is the first. Applying (H) to X T, whose linear coefficient is the constant term of T, gives (F0): every integer polynomial vanishing at mu has an even constant term. " +
                        "Consequently (N): an integer polynomial Q with odd constant term has Q(mu) != 0.")),
                    Paragraph(Text(
                        "The invariant. Inv(s) says that s Q(mu) = 2 P(mu) for some integer polynomials P and Q with odd constant terms. " +
                        "(1) Inv(2) holds with P = Q = 1; no parity fact is used. " +
                        "(2) Inv(s) implies s + 1 != 0 and Inv(c(s)) with the pair (Q, Q + 2P): (Q + 2P)(mu) = (s + 1) Q(mu), and Q + 2P has odd constant term, so by (N), that is by (F0), this number is not 0; then c(s) (Q + 2P)(mu) = 2 Q(mu). " +
                        "(3) Inv(s) implies Inv(h(s)) with the pair (X P + Q, Q): h(s) Q(mu) = mu s Q(mu) + 2 Q(mu) = 2 (X P + Q)(mu); no parity fact is used. " +
                        "(4) Key lemma: Inv(s) implies that h(s) is not rational. Suppose h(s) = r is rational and write r - 2 = m / n in lowest terms, n > 0. " +
                        "Then mu s = m / n, and multiplying s Q(mu) = 2 P(mu) by n mu gives that T = 2n X P - m Q vanishes at mu. " +
                        "(F0) on T: its constant term -m Q(0) is even and Q(0) is odd, so m = 2m'. " +
                        "Halving, T' = n X P - m' Q vanishes at mu. (F0) on T': m' Q(0) is even, so m' is even. " +
                        "(H) on T': its linear coefficient n P(0) - m' Q_1 is even, m' is even and P(0) is odd, so n is even. " +
                        "Then 2 divides both m and n, contradicting lowest terms; the case r = 2 is included, with m = 0 and n = 1.")),
                    Paragraph(Text(
                        "(5) Let W_0 = 1 and W_(k+1) = X W_k + 2, so W_k = X^k + 2 (X^(k-1) + ... + X + 1) for k >= 1 and u_k = W_k(mu). " +
                        "For k >= 1, Inv(c(u_k)) holds with the pair (1, W_k + 1): W_k + 1 has constant term 3, so (N), that is (F0), gives u_k + 1 != 0, and c(u_k) (W_k + 1)(mu) = 2.")),
                    Paragraph(Text(
                        "The equivalence for all k, forward direction. Let G be the set of the numbers c^j(2) and c^j(u_k) for all natural j and k, and U the set of the numbers u_k together with the real numbers s such that Inv(s) holds and s lies in G whenever s is rational. " +
                        "1 = u_0 and 2 lie in U by (1). U is mapped into itself by h: h(u_k) = u_(k+1), and for an element s of the second kind (3) gives Inv(h(s)) while (4) makes the rationality condition vacuous. " +
                        "U is mapped into itself by c: c(u_0) = 1 = u_0; for k >= 1, (5) gives Inv(c(u_k)) and c(u_k) lies in G; for s of the second kind, (2) gives Inv(c(s)), and if c(s) is rational then s = 2 / c(s) - 1 is rational, since s + 1 != 0 and c(s) != 0, so s lies in G and hence c(s) lies in G. " +
                        "The frozen theorem mirrorStep_iterate_ne_of_not_mem of MirrorConjugateDisc, applied with L = R, the inclusion of Q(lam) into R and the start q, shows that a rational start outside U never reaches 1 or 2. " +
                        "So a rational start that reaches 1 or 2 equals some u_k, which is c^0(u_k), or lies in G. " +
                        "If q = c^j(2), the forward lemma below at the multiplier 0 gives that q reaches 2 under mirrorStep 0, and the frozen theorem mirrorStep_hits_iff of MirrorLineAddress, applied at the multiplier 0 through its alternative lam <= 0, puts q on the trivial list.")),
                    Paragraph(Text(
                        "Forward lemma: for every multiplier lam' and every x > 0, (mirrorStep lam')^j (c^j(x)) = x. For y > 0 one has 0 < c(y) < 2, so mirrorStep lam' (c(y)) = 2 / c(y) - 1 = y, and induction on j gives the claim. " +
                        "Backward direction. q = 1 reaches 1 in no step, and the other starts of the trivial list reach 2 by the frozen theorem iterate_eq_two of MirrorLineAddress. " +
                        "For q = c^j(u_k): since lam > 0, mu > 0 and every u_k is positive, so u_(k+1) = mu u_k + 2 > 2 and mirrorStep lam (u_(k+1)) = lam mu u_k = u_k; hence u_k reaches 1 in k steps, and with the forward lemma q reaches 1 in j + k steps. " +
                        "This direction uses only lam > 0, not (H).")),
                    Paragraph(Text(
                        "The degree lemma (compiled). Suppose (H), k >= 1 and u_k = r rational. Then lam is algebraic and k = d or k = d + 1. This lemma uses neither lam > 0 nor lam != 0. " +
                        "Step 1: write r = a / b in lowest terms with b > 0. T_0 = b W_k - a is an integer polynomial of degree k (the coefficient of X^k is b) with T_0(mu) = 0, so mu is algebraic over Q. " +
                        "Step 2: let d' be the degree of mu over Q. Clearing the denominators of the minimal polynomial of mu over Q and taking the primitive part gives a primitive p = a_0 + a_1 X + ... in Z[X] with p(mu) = 0, of degree d', whose image in Q[X] divides that minimal polynomial. The minimal polynomial divides T_0 in Q[X], so by Gauss's lemma (Mathlib's IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast, which needs p primitive) T_0 = p S with S = s_0 + s_1 X + ... in Z[X], and k = d' + f with f the degree of S. " +
                        "Step 3: (H) on p and on X p makes a_1 and a_0 even. " +
                        "Step 4: the constant term 2b - a = a_0 s_0 of T_0 is even, so a is even, and b is odd since a and b are coprime. " +
                        "Step 5: modulo 2, T_0 is congruent to X^k, since b is odd and 2b and 2b - a are even. In (ZMod 2)[X] the trailing degree is additive under multiplication, so the trailing degrees of p and S modulo 2 add up to k; the first is at most the degree of p modulo 2, hence at most d', so the second is at least f: s_j is even for j < f. " +
                        "Step 6: if f >= 2, then k >= 2 and the linear coefficient 2b = a_0 s_1 + a_1 s_0 of T_0 is a sum of products of even numbers, hence divisible by 4, while b is odd; a contradiction. So f is 0 or 1, that is k = d' or k = d' + 1. " +
                        "Step 7: d' = d, because mu = 1 / lam and lam generate the same subfield of R over Q.")),
                    Paragraph(Text(
                        "From all k to k in {d, d + 1}. Let q = c^j(u_k) reach 1 or 2. If k = 0 then u_0 = 1 and c(1) = 1, so q = 1, which is the first alternative. " +
                        "If k >= 1 then u_k > 0 since mu > 0, and for x > 0 the rationality of c^j(x) forces that of x (induction on j: c(x) > 0 and x = 2 / c(x) - 1); so u_k is rational and the degree lemma gives k in {d, d + 1}. " +
                        "The backward direction forgets the restriction on k.")),
                    Paragraph(Text(
                        "Strength of the hypotheses. " +
                        "(H) concerns only the linear coefficient: (F0), evenness of the constant term, is derived from (H) and not assumed; the derivation is compiled in this module. " +
                        "(H) also implies that lam is irrational (hand derivation): if mu = a / b in lowest terms, the linear coefficients of b X - a and of X (b X - a) are b and -a, which are not both even. " +
                        "(H) never holds when lam is an algebraic integer (hand derivation): then lam != 0, and reversing the monic integer minimal polynomial of lam gives an integer polynomial vanishing at mu whose constant term is the leading coefficient 1, which is odd, against (F0). " +
                        "Equivalent form of (H) (hand derivation using Gauss's lemma, not part of this module): if lam is algebraic of degree d >= 2 with primitive integer minimal polynomial P_lam, then (H) holds exactly when the coefficients of X^d and X^(d-1) in P_lam are both even. " +
                        "A transcendental lam satisfies (H), since then only T = 0 vanishes at mu; the conclusion is then the trivial list, which the frozen criterion mirrorStep_hits_iff of MirrorLineAddress also gives, through an embedding of Q(lam) into R that sends lam to a transcendental number below -1 (hand derivation).")),
                    Paragraph(Text(
                        "(H) cannot be dropped. For lam = 2 + sqrt 2, whose minimal polynomial X^2 - 4X + 2 has odd leading coefficient, the start 28/13 reaches 2 (exact computation, recorded in MirrorTwoReal, not compiled), and 28/13 is not on the trivial list. " +
                        "It is also not of the form c^j(u_k) (hand derivation): W_k has positive coefficients, and mu and its conjugate are two different positive numbers, so u_k is irrational for k >= 1, and so is c^j(u_k). " +
                        "The linear coefficient in (H) cannot be replaced by the constant term. For lam = 1/2, mu = 2, every integer polynomial vanishing at 2 has an even constant term, yet 14/5 goes to 2/5, then to 4, then to 1 (exact computation, not compiled), and 14/5 is neither on the trivial list nor of the form c^j(u_k) (hand derivation: here u_k = 3 2^k - 2 is an integer at least 1, and c^j(u_k) < 2 for j >= 1). " +
                        "(H) is also needed for the restriction of k: for lam = (1 + sqrt 5)/2, where mu is a root of X^2 + X - 1 with odd linear coefficient, u_6 = 5 (exact computation, not compiled) while d = 2.")),
                    Paragraph(Text(
                        "lam > 0 cannot be dropped. lam = (1 - sqrt 3)/2 < 0, a root of 2X^2 - 2X - 1, satisfies (H), and u_2 = 4: mu = -(1 + sqrt 3), u_1 = 1 - sqrt 3 and u_2 = mu (1 - sqrt 3) + 2 = 4, so with d = 2 the third alternative holds for q = 4. " +
                        "Since lam <= 0, the frozen criterion mirrorStep_hits_iff of MirrorLineAddress shows that only the trivial list reaches 1 or 2, and 4 is not on it, because 12 (-2)^k = 6 has no solution. " +
                        "This example is compiled in the registration of this theorem; there (H) at mu = -(1 + sqrt 3) is proved by dividing a vanishing polynomial by the monic X^2 + 2X - 2. " +
                        "The case lam <= 0 is completely answered by that frozen criterion, so stating the equivalence under lam > 0 loses no range.")),
                    Paragraph(Text(
                        "Both values of k occur, so {d, d + 1} cannot be narrowed to one of them (exact computation, not compiled). " +
                        "k = d: for lam = (1 + sqrt 3)/2, mu = sqrt 3 - 1 is a root of X^2 + 2X - 2, d = 2 and u_2 = 4; the start 4 goes to 1 + sqrt 3 and then to 1. " +
                        "k = d + 1: for the positive root of 2X^3 - 2X^2 - 1, about 1.2972, mu is a root of X^3 + 2X - 2, d = 3 and u_4 = 6, since W_4 - 6 = (X^3 + 2X - 2)(X + 2); the start 6 reaches 1 in 4 steps. " +
                        "Further exceptions off the trivial list (exact computation, not compiled): for lam = (1 + sqrt 11)/10, a root of 10X^2 - 2X - 1, the start 12 = u_2 goes to 1 + sqrt 11 and then to 1; for the positive root of 6X^3 - 2X^2 - 2X - 1, about 0.9051, the start 8 reaches 1 in 3 steps. " +
                        "For lam = 1 / sqrt 2, sqrt 3 / 2 and 2^(-1/3), which satisfy (H), there is no exception: every u_k with k >= 1 is irrational because W_k has positive coefficients and mu = sqrt 2, 2 / sqrt 3 or 2^(1/3) (hand derivation), so the theorem gives the trivial list.")),
                    Paragraph(Text(
                        "By-products of the proof (hand derivation, not compiled). " +
                        "When an exceptional start off the trivial list exists, p is congruent to X^d modulo 2: the leading coefficient b = a_d s_f is odd, so p has degree d modulo 2, and the trailing degrees in Step 5 are then equal to d and f, so a_i is even for i < d; so if (H) holds and p does not have this shape, only the trivial list reaches 1 or 2. " +
                        "In that case d >= 2, since a_0 and a_1 are even and a_d is odd. " +
                        "Under lam > 0 and (H), at most one of u_d and u_(d+1) is rational, since u_(d+1) = mu u_d + 2 with u_d >= 1 and mu irrational; so the exceptions form at most one c-orbit c^j(r). " +
                        "Under lam > 0 and (H), the trivial list is the full answer exactly when u_d and u_(d+1) are both irrational: a rational u_k with k >= 1 is greater than 2, hence a start off the trivial list that reaches 1.")),
                    Paragraph(Text(
                        "Exact enumeration (an exact computation, not a proof and not compiled). For primitive irreducible integer polynomials p of mu with positive leading coefficient and nonzero constant term, W_k is reduced modulo p in Q[X]; a constant remainder means that u_k is rational, whichever root of p mu is. " +
                        "Among the 2,865 polynomials satisfying (H), that is with a_0 and a_1 even: in degree 2 with coefficients of absolute value at most 6 there are 115 polynomials, and for 1 <= k <= d + 8, 11 of them have a rational u_k, with k - d equal to 0 (10 times) or 1 (2 times); " +
                        "in degree 3 with coefficients of absolute value at most 6 there are 2,090 polynomials, 10 of them have a rational u_k, with k - d equal to 0 (9 times) or 1 (2 times); " +
                        "in degree 4 with coefficients of absolute value at most 3 and 1 <= k <= d + 10 there are 660 polynomials, 2 of them have a rational u_k, with k - d equal to 0 (2 times) or 1 (1 time). " +
                        "Every polynomial with a rational u_k is congruent to X^d modulo 2, and k = d and k = d + 1 occur on the same polynomial only for p = W_d, where u_d = 0 and u_(d+1) = 2 (such mu has no positive conjugate). " +
                        "As a control without (H): in degree 2, 22 of 552 polynomials have a rational u_k, with k - d taking the values 0, 1, 2, 4, 6 and 7 (for example X^2 + X - 1 with u_6 = 5), and in degree 4 with coefficients of absolute value at most 3, k - d reaches 8."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "Classification of the statement: the theorem carries the invariant Inv with its closure under h and c, the key lemma that h(s) is irrational under Inv, the invariant set U, and the degree lemma on the rational values of u_k; " +
                "it consumes mirrorStep_iterate_ne_of_not_mem of MirrorConjugateDisc for the forward direction, mirrorStep_hits_iff of MirrorLineAddress at the multiplier 0 for the starts c^j(2), and iterate_eq_two of MirrorLineAddress for the backward direction on the trivial list.")))));
}
