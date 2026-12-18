using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Subdivision;

internal sealed class MirrorTwoAdicDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/Subdivision/MirrorTwoAdic.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "On the mirror line, for lam > 0 and x >= 0 the point c^j(h^k(x)) returns to x after k + j steps, with h(s) = s / lam + 2 and c(s) = 2 / (s + 1); if, when lam > 0, every integer polynomial vanishing at 1 / lam has an even linear coefficient, a rational start q reaches 1 or 2 exactly when q is on the trivial list or lam > 0 and q = c^j(h^k(1)) for some j and k; and with m the minimal polynomial of 1 / lam over Q and d its degree, h^k(1) is rational when k = d and m_i = 2 for 1 <= i < d, or k = d + 1 and m_i = h_a^(d-i)(1) for i <= d with h_a(s) = a s + 2 and a rational, while under the parity hypothesis a rational c^j(h^k(1)) with k >= 1 forces d >= 2 and one of these two shapes.",
        H("A two-adic criterion on the mirror line"),
        Blocks(
            Paragraph(Text(
                "The mirror-line reading mirrorStep lam sends t > 2 to lam (t - 2) and t <= 2 to 2 / t - 1. " +
                "A rational start q is on the trivial list when q = 1 or 4 (-2)^k (q - 1) = q + 2 for some natural k; these starts reach 1 or 2 for every multiplier (the frozen theorem iterate_eq_two of MirrorLineAddress), and they are all at most 2 (hand derivation: q - 2 = 4 (1 - (-2)^k) / (4 (-2)^k - 1), whose numerator and denominator have opposite signs or the numerator is 0). " +
                "Write mu = 1 / lam, h(s) = mu s + 2, c(s) = 2 / (s + 1) and u_k = h^k(1), so u_0 = 1 and u_(k+1) = mu u_k + 2. Write m = m_0 + m_1 X + ... for the minimal polynomial of mu over Q and d for its degree; m is monic of degree d >= 1 when mu is algebraic, and m = 0, d = 0 when mu is transcendental. " +
                "The maps h and c are the backward branches of mirrorStep lam: mirrorStep lam (h(s)) = s when lam > 0 and s >= 0, and mirrorStep lam (c(s)) = s when s >= 0. " +
                "The parity hypothesis (H) says: every integer polynomial T with T(mu) = 0 has an even linear coefficient T_1. " +
                "Let W_0 = 1 and W_(k+1) = X W_k + 2, so W_k = X^k + 2 (X^(k-1) + ... + X + 1) for k >= 1 and u_k = W_k(mu); for rational a let h_a(s) = a s + 2.")),
            Paragraph(Text(
                "The question. The frozen criteria of this directory that carry a concrete hypothesis look at the position of the conjugates of lam in R or C: lam <= 0, or some real embedding sends lam below -1 (MirrorLineAddress); non-real conjugates in a cone or disc condition (MirrorConeCriterion, MirrorConjugateDisc, MirrorOneDiscExact, MirrorLargeConjugate, MirrorCubicIntegers); or two real conjugates above 1 (MirrorTwoReal). " +
                "A multiplier all of whose conjugates are real and lie in (-1, 1), such as 1 / sqrt 2, meets none of these hypotheses (hand check of each listed hypothesis, not compiled; for MirrorOneDiscExact through the frozen oneDisc_neg_real_iff of MirrorConjugateDisc, by which OneDisc(-sqrt 2) fails). " +
                "This module gives a criterion that looks only at arithmetic at the prime 2. The first theorem shows that the backward words c^j(h^k(x)) flow back to their start for every real start x >= 0 and every lam > 0, without (H). The second classifies the rational starts reaching 1 or 2. The third describes exactly which u_k are rational, through the coefficients of m; under (H) only k = d and k = d + 1 can occur, so the classification is a finite check.")),
            Paragraph(Text(
                "Literature. The map mirrorStep is defined in this repository and the statements of this module are derived in this repository. " +
                "Adjacent work was checked as follows. Of Roberts and Vivaldi, Arithmetic exponents in piecewise-affine planar maps, the first three pages were read: the objects are planar piecewise affine maps with rational parameters, and the results concern the growth of heights and p-adic exponents along rational orbits; the statements of this module do not occur there. " +
                "Of Jones and Levy (arXiv:1603.00673, eventual stability of backward orbits of rational functions), Sookdeo (arXiv:0808.2679, integer points in backward orbits) and Juul (arXiv:2302.11736, Galois groups of backward orbits of critical points) only the abstracts were read; the abstracts do not state these results, and the full texts were not read. " +
                "Not finding a source does not show that none exists. No novelty is claimed.")),
            Describe.Lean(
                DescribeId.Create("mirror-two-adic-flow-back"),
                DeclarationHandle.Create(Module + "mirrorStep_iterate_central_iterate_corner"),
                H("Backward words flow back to their start"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let lam > 0 and x >= 0 be real and j, k natural. Then (mirrorStep lam)^(k+j) (c^j(h^k(x))) = x. " +
                        "No parity hypothesis is assumed and x need not be rational. At x = 1 every point c^j(u_k) of the third alternative of the second theorem reaches 1, whether it is rational or not.")),
                    Paragraph(Text(
                        "Proof. Central step, for every multiplier lam' and every y >= 0: c(y) = 2 / (y + 1) lies in (0, 2], so mirrorStep lam' (c(y)) = (y + 1) - 1 = y, and c(y) >= 0 again; induction on j gives (mirrorStep lam')^j (c^j(y)) = y. " +
                        "Corner step, for lam > 0 and every x >= 0: h(x) = mu x + 2 >= 2 and h(x) >= 0. If h(x) > 2 then mirrorStep lam (h(x)) = lam mu x = x; if h(x) = 2 then mu x = 0, so x = 0, and mirrorStep lam 2 = 2 / 2 - 1 = 0 = x. Induction on k gives h^k(x) >= 0 and (mirrorStep lam)^k (h^k(x)) = x. " +
                        "Then (mirrorStep lam)^(k+j) = (mirrorStep lam)^k composed with (mirrorStep lam)^j: the central step at y = h^k(x) and then the corner step.")),
                    Paragraph(Text(
                        "The hypothesis lam > 0 cannot be dropped. For lam = (1 - sqrt 3)/2 < 0, x = 1, j = 0 and k = 2: u_2 = 4, and 4 never reaches 1 or 2, by the frozen criterion mirrorStep_hits_iff of MirrorLineAddress at lam <= 0, since 4 is not on the trivial list; this is compiled in the registration of this theorem. " +
                        "The hypothesis x >= 0 cannot be dropped. For lam = 1, x = -1, j = 0 and k = 1: h(-1) = 1, and mirrorStep 1 1 = 2 / 1 - 1 = 1, which is not -1 (exact computation, not compiled)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-two-adic-main"),
                DeclarationHandle.Create(Module + "mirrorStep_hits_iff_of_linear_coeff_even"),
                H("Classification under the linear-coefficient parity condition"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let lam be real and suppose that (H) holds when lam > 0. Then for every rational q the orbit of q under mirrorStep lam reaches 1 or 2 if and only if q is on the trivial list, or lam > 0 and q = c^j(u_k) for some natural j and k. " +
                        "For lam <= 0 the third alternative is false, (H) is not used, and the statement is the frozen criterion mirrorStep_hits_iff of MirrorLineAddress, which the proof applies in that case. " +
                        "For k = 0 the third alternative gives c^j(u_0) = 1, which is on the trivial list.")),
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
                        "(5) For k >= 1 the constant term of W_k is 2, so Inv(c(u_k)) holds with the pair (1, W_k + 1): W_k + 1 has constant term 3, so (N), that is (F0), gives u_k + 1 != 0, and c(u_k) (W_k + 1)(mu) = 2.")),
                    Paragraph(Text(
                        "Forward direction for lam > 0. Let G be the set of the numbers c^j(2) and c^j(u_k) for all natural j and k, and U the set of the numbers u_k together with the real numbers s such that Inv(s) holds and s lies in G whenever s is rational. " +
                        "1 = u_0 and 2 lie in U by (1). U is mapped into itself by h: h(u_k) = u_(k+1), and for an element s of the second kind (3) gives Inv(h(s)) while (4) makes the rationality condition vacuous. " +
                        "U is mapped into itself by c: c(u_0) = 1 = u_0; for k >= 1, (5) gives Inv(c(u_k)) and c(u_k) lies in G; for s of the second kind, (2) gives Inv(c(s)), and if c(s) is rational then s = 2 / c(s) - 1 is rational, since s + 1 != 0 and c(s) != 0, so s lies in G and hence c(s) lies in G. " +
                        "The frozen theorem mirrorStep_iterate_ne_of_not_mem of MirrorConjugateDisc, applied with L = R, the inclusion of Q(lam) into R and the start q, shows that a rational start outside U never reaches 1 or 2. " +
                        "So a rational start that reaches 1 or 2 equals some u_k, which is c^0(u_k), or lies in G. " +
                        "If q = c^j(2), the central step in the proof of the first theorem, which holds for every multiplier, at the multiplier 0 gives that q reaches 2 under mirrorStep 0, and the frozen theorem mirrorStep_hits_iff of MirrorLineAddress, applied at the multiplier 0 through its alternative lam <= 0, puts q on the trivial list.")),
                    Paragraph(Text(
                        "Backward direction. q = 1 reaches 1 in no step, and the other starts of the trivial list reach 2 by the frozen theorem iterate_eq_two of MirrorLineAddress. " +
                        "For lam > 0 and q = c^j(u_k), the first theorem at x = 1 gives that q reaches 1 in k + j steps. This direction does not use (H).")),
                    Paragraph(Text(
                        "Strength of the hypotheses. " +
                        "(H) is required only when lam > 0. (H) concerns only the linear coefficient: (F0), evenness of the constant term, is derived from (H) and not assumed; the derivation is compiled in this module. " +
                        "(H) also implies that lam is irrational (hand derivation): if mu = a / b in lowest terms, the linear coefficients of b X - a and of X (b X - a) are b and -a, which are not both even. " +
                        "(H) never holds when lam is an algebraic integer (hand derivation): then lam != 0, and reversing the monic integer minimal polynomial of lam gives an integer polynomial vanishing at mu whose constant term is the leading coefficient 1, which is odd, against (F0). " +
                        "Equivalent form of (H) (hand derivation using Gauss's lemma, not part of this module): if lam is algebraic of degree d >= 2 with primitive integer minimal polynomial P_lam, then (H) holds exactly when the coefficients of X^d and X^(d-1) in P_lam are both even. " +
                        "A transcendental lam satisfies (H), since then only T = 0 vanishes at mu; the conclusion is then the trivial list (logical consequence of the second and third theorems: a rational c^j(u_k) with k >= 1 would give 2 <= d = 0).")),
                    Paragraph(Text(
                        "(H) cannot be dropped. For lam = 2 - sqrt 2, whose minimal polynomial X^2 - 4X + 2 has odd leading coefficient, the start 28/13 reaches 2 in five steps and is not on the trivial list (compiled as orbit_start and rhs_start in the registration Reg/D5/S3/Quantum/AURICOmega/Subdivision/MirrorLargeConjugate/Common.lean). " +
                        "It is also not of the form c^j(u_k) (hand derivation): mu = 1 + sqrt 2 / 2 and its conjugate 1 - sqrt 2 / 2 are two different positive numbers and W_k has positive coefficients, so u_k is irrational for k >= 1, and so is c^j(u_k). " +
                        "The linear coefficient in (H) cannot be replaced by the constant term. For lam = 1/2, mu = 2, every integer polynomial T vanishing at 2 has an even constant term, since T(0) and T(2) are congruent modulo 2 (one-line reason, not compiled); yet 14/5 goes to 2/5, then to 4, then to 1 (exact computation, not compiled), and 14/5 is neither on the trivial list nor of the form c^j(u_k) (hand derivation: here u_k = 3 2^k - 2 is an integer at least 1, and c^j(u_k) < 2 for j >= 1).")),
                    Paragraph(Text(
                        "The condition lam > 0 inside the third alternative cannot be dropped. lam = (1 - sqrt 3)/2 < 0 satisfies (H), and u_2 = 4: mu = -(1 + sqrt 3), u_1 = 1 - sqrt 3 and u_2 = mu (1 - sqrt 3) + 2 = 4, so q = 4 = c^0(u_2) lies in the third alternative without its positivity. " +
                        "Since lam <= 0, the frozen criterion mirrorStep_hits_iff of MirrorLineAddress shows that only the trivial list reaches 1 or 2, and 4 is not on it, because 12 (-2)^k = 6 has no solution. " +
                        "These four facts, (H) at this lam, u_2 = 4, lam <= 0 and that 4 never reaches 1 or 2, are compiled in the registration of this theorem; there (H) at mu = -(1 + sqrt 3) is proved by dividing a vanishing polynomial by the monic X^2 + 2X - 2 and using that the remainder, of degree at most 1, has linear coefficient 0 because sqrt 3 is irrational.")),
                    Paragraph(Text(
                        "Exceptions off the trivial list occur (exact computation, not compiled): for lam = (1 + sqrt 3)/2 the start 4 = u_2 goes to 1 + sqrt 3 and then to 1; for lam = (1 + sqrt 11)/10, a root of 10X^2 - 2X - 1, the start 12 = u_2 goes to 1 + sqrt 11 and then to 1; for the positive root of 6X^3 - 2X^2 - 2X - 1, about 0.9051, the start 8 reaches 1 in 3 steps; for the positive root of 2X^3 - 2X^2 - 1, about 1.2972, the start 6 = u_4 reaches 1 in 4 steps. " +
                        "For lam = 1 / sqrt 2, sqrt 3 / 2 and 2^(-1/3), which satisfy (H), there is no exception: every u_k with k >= 1 is irrational because W_k has positive coefficients and mu = sqrt 2, 2 / sqrt 3 or 2^(1/3) (hand derivation), so the theorem gives the trivial list.")),
                    Paragraph(Text(
                        "A consequence that is not a declaration of this module (follows from the public theorems by logic, not compiled). Suppose lam > 0 and that lam meets the hypothesis of a frozen criterion of this directory under which only the trivial list reaches 1 or 2, for instance an embedding of Q(lam) into R that sends lam below -1 (mirrorStep_hits_iff of MirrorLineAddress). Then the equivalence of this theorem holds for lam without (H): a start reaching 1 or 2 is on the trivial list, and a start in the third alternative reaches 1 by the first theorem, so it lies on the trivial list as well."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-two-adic-shape"),
                DeclarationHandle.Create(Module + "iterate_rational_iff_shape"),
                H("Rational iterates and the shape of the minimal polynomial"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let lam be real and k natural. The theorem is a conjunction of two implications. " +
                        "(A) If k = d and m_i = 2 for 1 <= i < d, or k = d + 1 and there is a rational a with m_i = h_a^(d-i)(1) for all i <= d, then u_k is rational. " +
                        "(B) If (H) holds, k >= 1 and c^j(u_k) is rational for some natural j, then d >= 2 and one of these two shapes holds. " +
                        "The two shapes say that m = W_d - r with r = 2 - m_0, and that (X - a) m = W_(d+1) - r with r = h_a^(d+1)(1); in both cases r is the value of u_k. " +
                        "Part (A) needs neither (H) nor k >= 1. The theorem does not assume lam > 0 and says nothing about orbits; it is a fact about mu. " +
                        "Under (H), the role of (H) is exactly to give d >= 2 and k <= d + 1, since k >= d is automatic once m divides the monic polynomial W_k - r of degree k.")),
                    Paragraph(Text(
                        "Proof of (A). If k = d = 0 then u_0 = 1. If k = d >= 1, then m is not 0, so mu is algebraic and m is monic of degree d; comparing coefficients, W_d - (2 - m_0) = m, and evaluating at mu gives u_d = 2 - m_0. " +
                        "If k = d + 1, comparing coefficients gives W_(d+1) - h_a^(d+1)(1) = m (X - a): the coefficient of X^(i+1) on the right is m_i - a m_(i+1), which is h_a^(d-i)(1) - a h_a^(d-i-1)(1) = 2 for i < d and m_d = 1 for i = d, and the constant term is -a m_0 = -a h_a^d(1) = 2 - h_a^(d+1)(1); evaluating at mu, where m vanishes, gives u_(d+1) = h_a^(d+1)(1). " +
                        "No integrality of mu is used in this case: the hypothesis at i = d says m_d = 1.")),
                    Paragraph(Text(
                        "From c^j(u_k) to u_k. If c(x) = r is rational for a real x, then either x + 1 = 0, so x = -1 (in Lean 2 / 0 = 0), or r != 0 and x = 2 / r - 1. By induction on j, u_k is a rational number r.")),
                    Paragraph(Text(
                        "The degree lemma, for (B). Suppose (H), k >= 1 and u_k = r rational. " +
                        "Step 1: write r = a / b in lowest terms with b > 0. T_0 = b W_k - a is an integer polynomial of degree k (the coefficient of X^k is b) with T_0(mu) = 0, so mu is algebraic over Q. " +
                        "Step 2: clearing the denominators of m and taking the primitive part gives a primitive p in Z[X] with p(mu) = 0, of degree d, whose image in Q[X] divides m. The polynomial m divides T_0 in Q[X], so by Gauss's lemma (Mathlib's IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast, which needs p primitive) T_0 = p S with S = s_0 + s_1 X + ... in Z[X], and k = d + f with f the degree of S. " +
                        "Step 3: (H) on p and on X p makes p_1 and p_0 even. " +
                        "Step 4: the constant term 2b - a = p_0 s_0 of T_0 is even, so a is even, and b is odd since a and b are coprime. " +
                        "Step 5: modulo 2, T_0 is congruent to X^k, since b is odd and 2b and 2b - a are even. In (ZMod 2)[X] the trailing degree is additive under multiplication, so the trailing degrees of p and S modulo 2 add up to k; they are at most d and f, so they equal d and f, and s_j is even for j < f. " +
                        "Step 6: the leading coefficient b = p_d s_f of T_0 is odd, so p_d is odd; with p_0 and p_1 even this gives d >= 2. " +
                        "Step 7: since k >= d >= 2, the linear coefficient of T_0 is 2b = p_0 s_1 + p_1 s_0. If f >= 2, all four factors are even, so 4 divides 2b, against b odd. So f is 0 or 1, that is k = d or k = d + 1.")),
                    Paragraph(Text(
                        "The shape, for (B). V = W_k - r is a monic rational polynomial of degree k with V(mu) = 0, so m divides V. " +
                        "If k = d, both are monic of degree d and V = m, so m_i = 2 for 1 <= i < d. " +
                        "If k = d + 1, V = m S with S monic of degree 1, S = X - a with a rational; comparing coefficients, m_d = 1 and m_i - a m_(i+1) = 2 for i < d, and induction on n = d - i gives m_i = h_a^(d-i)(1).")),
                    Paragraph(Text(
                        "Both values of k occur (exact computation, not compiled). " +
                        "k = d: for lam = (1 + sqrt 3)/2, mu = sqrt 3 - 1 has m = X^2 + 2X - 2, d = 2 and u_2 = 4 = 2 - m_0. " +
                        "k = d + 1: for the positive root of 2X^3 - 2X^2 - 1, about 1.2972, mu has m = X^3 + 2X - 2, d = 3, a = m_2 - 2 = -2 and u_4 = 6 = h_(-2)^4(1), since W_4 - 6 = (X^3 + 2X - 2)(X + 2). " +
                        "The theorem has content for negative lam: for lam = (1 - sqrt 3)/2 < 0, mu = -(1 + sqrt 3) has m = X^2 + 2X - 2 and u_2 = 4; (H) at this lam and u_2 = 4 are compiled in the registrations of the second theorem and of this theorem, and d = 2 is a hand derivation (sqrt 3 is irrational); the registration of this theorem replaces lam in the bound 2 <= d by the constant 1, of degree 1, and compiles that the bound then fails at this lam with k = 2, j = 0 and q = 4. " +
                        "For odd d, W_d has a real root, for example W_3 = X^3 + 2X^2 + 2X + 2 has the real root about -1.5437; W_2 and W_4 have no real root (exact computation by Sturm sequences, not compiled). W_d is irreducible by Eisenstein's criterion at 2, so at a real root mu of W_d one has m = W_d, and both shapes hold with a = 0: u_d = 0 and u_(d+1) = 2 are both rational (hand derivation); such mu are negative, so lam < 0.")),
                    Paragraph(Text(
                        "The hypotheses of (B) cannot be dropped. Without (H), k <= d + 1 fails: for lam = (1 + sqrt 5)/2, mu has m = X^2 + X - 1 with d = 2, and u_6 = 5 (exact computation, not compiled). " +
                        "Without k >= 1, d >= 2 fails: u_0 = 1 is rational for every lam, and a transcendental lam satisfies (H) and has d = 0 (hand derivation).")),
                    Paragraph(Text(
                        "Consequences of the shapes together with (H) (hand derivations, not compiled). " +
                        "Case k = d: the primitive integer polynomial of mu is p = beta m, with beta the reduced denominator of m_0; (H) makes beta m_0 even, so beta is odd. Hence p is congruent to X^d modulo 2, p_i = 2 beta is congruent to 2 modulo 4 for 1 <= i < d, and u_d = 2 - m_0 has even numerator and odd denominator. " +
                        "Case k = d + 1: write a = alpha / beta in lowest terms; the primitive integer polynomial of mu is p = beta^d m up to sign, with p_i = beta^i (alpha^(d-i) + 2 alpha^(d-i-1) beta + ... + 2 beta^(d-i)) up to sign, and (H) holds exactly when alpha is even. Then beta is odd, p is congruent to X^d modulo 2, p_i is congruent to 2 modulo 4 for i <= d - 2, p_(d-1) = beta^(d-1) (alpha + 2 beta) up to sign, and the numerator of u_(d+1) is congruent to 2 modulo 4. " +
                        "In particular, when k = d the numerator of u_d has no constraint modulo 4: X^2 + 2X - 2 gives u_2 = 4 and X^2 + 2X - 4 gives u_2 = 6 (exact computation, not compiled). " +
                        "Parametrization of the exceptional multipliers (hand derivation): those with k = d are the reciprocals of the irrational roots mu of W_d(X) = r with r rational of 2-adic valuation at least 1 and W_d - r irreducible (automatic by Eisenstein's criterion when the 2-adic valuation of r is at least 2); those with k = d + 1 are the reciprocals of the roots of (W_(d+1)(X) - W_(d+1)(a)) / (X - a) with a rational of 2-adic valuation at least 1 and this quotient irreducible.")),
                    Paragraph(Text(
                        "Exact enumeration (an exact computation, not a proof and not compiled). For primitive irreducible integer polynomials p of mu with positive leading coefficient and nonzero constant term, W_k is reduced modulo p in Q[X]; a constant remainder means that u_k is rational, whichever root of p mu is. The counted polynomials need not have a real root: of the 115 in degree 2 below, 67 have a real root, and of the 660 in degree 4, 396 have one (exact counts by Sturm sequences). " +
                        "Among the 2,865 polynomials satisfying (H), that is with p_0 and p_1 even: in degree 2 with coefficients of absolute value at most 6 there are 115 polynomials, and for 1 <= k <= d + 8, 11 of them have a rational u_k, with k - d equal to 0 (10 times) or 1 (2 times); " +
                        "in degree 3 with coefficients of absolute value at most 6 there are 2,090 polynomials, 10 of them have a rational u_k, with k - d equal to 0 (9 times) or 1 (2 times); " +
                        "in degree 4 with coefficients of absolute value at most 3 and 1 <= k <= d + 10 there are 660 polynomials, 2 of them have a rational u_k, with k - d equal to 0 (2 times) or 1 (1 time). " +
                        "Every polynomial with a rational u_k is congruent to X^d modulo 2, and k = d and k = d + 1 occur on the same polynomial only for p = W_d. " +
                        "Comparing the rationality of u_k with the two shapes for the 1,693 polynomials satisfying (H) among the primitive irreducible ones of degree 2 (coefficients of absolute value at most 8), 3 (at most 5) and 4 (at most 3), for 1 <= k <= d + 6, gives no disagreement, and every rational value equals 2 - m_0 or h_a^(d+1)(1). " +
                        "As a control without (H): in degree 2, 22 of 552 polynomials have a rational u_k, with k - d taking the values 0, 1, 2, 4, 6 and 7 (for example X^2 + X - 1 with u_6 = 5), and in degree 4 with coefficients of absolute value at most 3, k - d reaches 8."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "Consequences of the three theorems that are not declarations of this module (logical consequences, not compiled). " +
                "(a) For lam > 0 and (H), a rational start q reaches 1 or 2 exactly when q is on the trivial list or q = c^j(u_k) for some j and some k in {d, d + 1} at which m has the corresponding shape: the second theorem gives the equivalence for all k, k = 0 gives q = 1, and for k >= 1 the third theorem restricts k and the shape. " +
                "(b) If (H) holds and m has neither shape for k = d nor for k = d + 1, then only the trivial list reaches 1 or 2. " +
                "Further (hand derivation, not compiled): under lam > 0 and (H), at most one of u_d and u_(d+1) is rational, since u_(d+1) = mu u_d + 2 with u_d >= 1 and mu irrational, so the exceptions form at most one c-orbit; and the trivial list is the full answer exactly when u_d and u_(d+1) are both irrational, since a rational u_k with k >= 1 is greater than 2 while the trivial list is at most 2.")),
            Paragraph(Text(
                "Classification of the statements: the three theorems are content. The first carries the central step for every start y >= 0 and the corner step for every start x >= 0. " +
                "The second carries the invariant Inv with its closure under h and c, the key lemma that h(s) is irrational under Inv, and the invariant set U; it consumes mirrorStep_iterate_ne_of_not_mem of MirrorConjugateDisc for the forward direction, mirrorStep_hits_iff of MirrorLineAddress for lam <= 0 and at the multiplier 0 for the starts c^j(2), iterate_eq_two of MirrorLineAddress for the backward direction on the trivial list, and the first theorem for the backward direction on the third alternative. " +
                "The third carries the coefficient identities of part (A), and for part (B) the degree lemma (Gauss's lemma for the factorization b W_k - a = p S, the additivity of the trailing degree in (ZMod 2)[X], and the comparison of the linear coefficient modulo 4) together with the division of W_k - u_k by m.")))));
}
