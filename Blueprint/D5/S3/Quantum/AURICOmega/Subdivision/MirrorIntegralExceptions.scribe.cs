using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Subdivision;

internal sealed class MirrorIntegralExceptionsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/Subdivision/MirrorIntegralExceptions.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For real gamma, rho >= 0 and N, every positive root lam of the monic polynomial M gamma rho N sends 2 + 2 gamma / (mu_N - 1) to rho in N + 3 mirror-line steps; for a positive root of y^2 - T y + n the rational 2 + 2T / (3T^2 + 2T - 3n + 2) reaches n (3n - 2) / T in five steps; with positive rational gamma, rho, integer coefficients, gamma (rho + 2N + 3) < mu_N - 1 and rho on the trivial list, there is an algebraic integer lam in (0, 1) for which the rational classification of finite addresses fails, and this covers an infinite family in every even degree.",
        H("Algebraic integers for which the rational classification fails"),
        Blocks(
            Paragraph(Text(
                "The mirror-line reading mirrorStep lam sends t > 2 to lam (t - 2), the corner step, and t <= 2 to 2 / t - 1, the central step. " +
                "A rational start q has a finite address when its orbit reaches 1 or 2. The trivial list consists of q = 1 and the solutions of 4 (-2)^k (q - 1) = q + 2; its values are 1 and 2, 2/3, 6/5, 10/11, 22/21, ..., all in [2/3, 2]. " +
                "Every positive point on the list reaches 2 (iterate_eq_two of the mirror-line module), and the frozen classification states that for lam <= 0, or for lam with a real conjugate below -1, the rational starts with a finite address are exactly the trivial list. " +
                "This module shows that the classification fails for many algebraic integers lam in (0, 1): it gives explicit rational starts in (2, 3), which are not on the list, whose orbit reaches a point of the list.")),
            Paragraph(Text(
                "Mechanism. For lam > 0 the corner step is undone by h(u) = u / lam + 2, and lam^k h^k(e) = e + 2 (lam + ... + lam^k). " +
                "A start 2 + x whose orbit takes one corner step, one central step and then j + 1 corner steps reaches e >= 0 exactly along the relation x (e + 2 (lam + ... + lam^j) + 3 lam^(j+1)) = 2 lam^j. " +
                "The polynomials M gamma rho N are built so that this relation holds at their positive roots with j = N, e = rho and x = 2 gamma / (mu_N - 1). " +
                "The conditions on gamma and rho then make lam an algebraic integer in (0, 1) and the start a rational in (2, 3).")),
            Paragraph(Text(
                "Literature. Transferring finite expansions along a real Galois conjugate is a standard device for beta-expansions (Schmidt, On periodic expansions of Pisot numbers and Salem numbers, Bull. London Math. Soc. 12 (1980), 269-278). " +
                "No source stating the polynomials M gamma rho N, the closed-form quadratic start or the failure of the rational classification for this mirror-line reading was found; not finding a source does not show that none exists. " +
                "The statements below are derived in this repository, and no claim of priority is made. " +
                "This module gives sufficient conditions and existence results, not a classification of the exceptional multipliers.")),
            Describe.Lean(
                DescribeId.Create("mirror-integral-mu"),
                DeclarationHandle.Create(Module + "mu"),
                H("The coefficient sequence"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For gamma, rho in a field, mu gamma rho 0 = rho gamma and mu gamma rho (j + 1) = gamma (2 - 3 mu gamma rho j). " +
                    "The recursion is chosen so that mu (j + 1) + 3 gamma mu j = 2 gamma, which makes the sum in the identity below telescope."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mirror-integral-poly"),
                DeclarationHandle.Create(Module + "M"),
                H("The monic polynomials"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "M gamma rho N y = y^N + mu_(N-1) y^(N-1) + ... + mu_1 y + mu_0, with mu_j = mu gamma rho j, as a function on a field. " +
                    "It is monic of degree N in y."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mirror-integral-mu-cast"),
                DeclarationHandle.Create(Module + "mu_ratCast"),
                H("Rational parameters"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For rational gamma, rho and every j, the image in R of mu gamma rho j computed in Q is mu computed in R at the images of gamma and rho. " +
                    "Induction on j; it lets the rational statements below use the real ones."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-integral-identity"),
                DeclarationHandle.Create(Module + "M_identity"),
                H("The telescoping identity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For real gamma, rho, y and every N, (3 gamma y + 1) M gamma rho N y = gamma (rho + 2 (y + ... + y^N) + 3 y^(N+1)) - (mu_N - 1) y^N. " +
                    "Induction on N, using mu (j + 1) + 3 gamma mu j = 2 gamma. There is no hypothesis. " +
                    "The proof uses only field operations, so the same identity holds in every field; the statement is given over R, where it is used and registered (hand remark, the general form is not compiled in this module)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-integral-key"),
                DeclarationHandle.Create(Module + "address_of_key"),
                H("From the relation to the address"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let lam > 0, e >= 0 and j a natural number, and let x satisfy x (e + 2 (lam + ... + lam^j) + 3 lam^(j+1)) = 2 lam^j. " +
                        "Then 2 + x reaches e after j + 3 steps of mirrorStep lam. " +
                        "The relation forces x > 0, so the first step is a corner step to lam x; it also forces lam x <= 2, so the second step is central, to 2 / (lam x) - 1 = h^(j+1)(e). " +
                        "The remaining j + 1 corner steps return to e: for e > 0 every point is above 2, and for e = 0 the last step starts from 2, where both branches give 0.")),
                    Paragraph(Text(
                        "The endpoint may be 0 but not negative: for lam = 1/2, j = 0, e = -1/10 and x = 10/7 the relation holds, but 2 + x = 24/7 goes to 5/7, then to 9/5, which is below 2, and then to 1/9 by a central step. " +
                        "This example is a hand computation in exact arithmetic and is not compiled."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-integral-root"),
                DeclarationHandle.Create(Module + "address_of_root"),
                H("The address at a root"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let gamma, rho, lam be real with rho >= 0 and lam > 0, and let lam be a root of M gamma rho N. Then 2 + 2 gamma / (mu_N - 1) reaches rho after N + 3 steps of mirrorStep lam. " +
                    "There is no hypothesis on gamma or N: for gamma = 0 the polynomial is y^N, which has no positive root, and at a root the identity gives gamma times a positive number equal to (mu_N - 1) lam^N, so mu_N != 1. " +
                    "The identity at the root is the relation of the previous theorem with j = N, e = rho and x = 2 gamma / (mu_N - 1). " +
                    "The hypothesis rho >= 0 is the hypothesis e >= 0 of the previous theorem."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-integral-integral"),
                DeclarationHandle.Create(Module + "isIntegral_of_M_root"),
                H("Integrality"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "If mu gamma rho j is an integer for every j < N, every real root of M gamma rho N is an algebraic integer: it is a root of the monic integer polynomial X^N + z_(N-1) X^(N-1) + ... + z_0. " +
                    "When gamma = u / w in lowest terms is not an integer, the condition is a congruence condition: w must divide each 2 - 3 mu_j for j < N - 1 (hand derivation from the recursion)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-integral-exists"),
                DeclarationHandle.Create(Module + "M_root_exists"),
                H("A root in the unit interval"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let gamma, rho > 0 and N >= 1 with gamma (rho + 2N + 3) < mu_N - 1. Then M gamma rho N has a root in (0, 1), and 0 < 2 gamma / (mu_N - 1) < 1. " +
                    "M gamma rho N 0 = mu_0 = rho gamma > 0, and the identity at y = 1 gives (3 gamma + 1) M gamma rho N 1 = gamma (rho + 2N + 3) - (mu_N - 1) < 0; the intermediate value theorem gives the root. " +
                    "The same inequality gives 2 gamma / (mu_N - 1) < 2 / (rho + 2N + 3) < 1, so the start of the previous theorems lies in (2, 3)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-integral-rational"),
                DeclarationHandle.Create(Module + "classification_fails_of_family"),
                H("Failure of the classification for rational parameters"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let gamma, rho be positive rationals and N >= 1 with gamma (rho + 2N + 3) < mu_N - 1, such that mu gamma rho j is an integer for every j < N and rho is on the trivial list. " +
                        "Then some algebraic integer lam in (0, 1) is a root of M gamma rho N over R, and for this lam the rational starts that reach 1 or 2 are not exactly the trivial list. " +
                        "The witness is s = 2 + 2 gamma / (mu_N - 1): it is rational, lies in (2, 3), so it is not on the list, and reaches rho after N + 3 steps; rho is 1 or reaches 2 by iterate_eq_two.")),
                    Paragraph(Text(
                        "The two families below are instances. For the quadratic family gamma = T / (3n - 2), rho = n (3n - 2) / T and N = 2, and the inequality becomes 3T^2 - 5T - 3n^2 - n + 2 > 0, which follows from T >= n + 2. " +
                        "For the integer family gamma = q r, rho = p / q, and the inequality is the growth bound of bSeq."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-integral-quadratic"),
                DeclarationHandle.Create(Module + "quadratic_address"),
                H("The quadratic closed form"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let T > 0, n (3n - 2) >= 0 and lam > 0 a root of y^2 - T y + n. Then 2 + 2T / (3T^2 + 2T - 3n + 2) reaches n (3n - 2) / T after five steps of mirrorStep lam. " +
                    "This is the relation with j = 2, checked directly with lam^2 = T lam - n; the denominator equals 3 (T^2 - T lam + lam^2) + 2T + 2 > 0. " +
                    "No sign of n is assumed: for n <= 0 the other root is non-positive and the statement still applies. For instance T = 1, n = -1 and the golden ratio lam = (1 + sqrt 5) / 2 satisfy the hypotheses, and the start 2.2 reaches 5 in five steps. " +
                    "For T <= 0 there is no case with endpoint >= 0: T < 0 together with a positive root forces n < 0 and then n (3n - 2) / T < 0, and T = 0 divides by zero."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-integral-quadratic-int"),
                DeclarationHandle.Create(Module + "quadratic_address_int"),
                H("Integer quadratics"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let T, n be integers with n >= 1 and lam > 0 a root of y^2 - T y + n. Then the rational x0 = 2 + 2T / (3T^2 + 2T - 3n + 2) lies in (2, 3) and reaches n (3n - 2) / T after five steps. " +
                    "No relation between T and n is assumed: 0 < T and 4n <= T^2 follow from the existence of the positive root."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-integral-quadratic-not"),
                DeclarationHandle.Create(Module + "quadratic_not_classified"),
                H("A sufficient condition on quadratics"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Under the hypotheses of the previous theorem, if n (3n - 2) / T reaches 1 or 2 under mirrorStep lam, then the rational starts that reach 1 or 2 are not exactly the trivial list; the witness is x0. " +
                    "The hypothesis is that the endpoint reaches 1 or 2, which is weaker than being on the trivial list. When the endpoint reaches 1 or 2 without being on the list, the rational endpoint is itself a witness, so the content of the statement is the case where the endpoint is on the list, which the next theorem uses."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-integral-quadratic-fails"),
                DeclarationHandle.Create(Module + "quadratic_classification_fails"),
                H("Quadratic exceptions"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let T, n be integers with n >= 1 and n + 2 <= T such that n (3n - 2) / T is on the trivial list. Then the root lam in (0, 1) of y^2 - T y + n is an algebraic integer for which the rational classification fails. " +
                        "The other root n / lam is above 1, so these examples do not meet the hypothesis of the frozen classification.")),
                    Paragraph(Text(
                        "The two members with the smallest T are (T, n) = (4, 2), with lam = 2 - sqrt 2, endpoint 2 and start 28/13, and (8, 2), with lam = 4 - sqrt 14, endpoint 1 and start 106/51. " +
                        "The member (44, 4) has endpoint 10/11 (k = 3) and start 2 + 44/2943; it corresponds to gamma = 22/5, which is not an integer, so it is not in the integer family below, and it is covered by this theorem and by the rational theorem above. " +
                        "These values are exact hand computations and are not compiled."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-integral-bseq"),
                DeclarationHandle.Create(Module + "bSeq"),
                H("The integer sequence"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For integers p, q, r, bSeq p q r 0 = p and bSeq p q r (j + 1) = -3 q r bSeq p q r j + 2 q."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mirror-integral-bridge"),
                DeclarationHandle.Create(Module + "mu_bridge"),
                H("The integer family as real parameters"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For integers p, q, r with q != 0 and every j, mu (q r) (p / q) j = r bSeq p q r j in R. Induction on j. " +
                    "The module proves the same equation in every field of characteristic zero as a private lemma, which it uses over Q; the public statement is the real one."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-integral-growth"),
                DeclarationHandle.Create(Module + "bSeq_growth"),
                H("Growth of the integer sequence"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let p, q, r >= 1 and let N >= 2 be even, outside the case N = 2, r = 1, p = 1, q <= 2. Then p + (2N + 3) q + 2 <= bSeq p q r N. " +
                        "The two-step recursion is bSeq (j + 2) = 9 q^2 r^2 bSeq j - 6 q^2 r + 2 q. At N = 2 the difference is p (9 q^2 r^2 - 1) - 6 q^2 r - 5 q - 2, which is non-negative outside the exception; the exceptional parameters are checked at N = 4, where bSeq is 41 and 556. " +
                        "The induction step uses bSeq (j + 2) >= bSeq j + 4 q when bSeq j >= 8.")),
                    Paragraph(Text(
                        "The exception is exact. For (p, q, r, N) = (1, 1, 1, 2), bSeq 2 = 5 < 10 and M = y^2 - y + 1, which has no real root; for (1, 2, 1, 2), bSeq 2 = 16 < 17 and M = (y - 1)^2, whose only root is 1. " +
                        "These are exact hand computations and are not compiled."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-integral-family"),
                DeclarationHandle.Create(Module + "integer_family_main"),
                H("The integer family in every even degree"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Under the hypotheses of the growth bound, some algebraic integer lam in (0, 1) is a root of M (q r) (p / q) N, and the rational x0 = 2 + 2 q r / (r bSeq p q r N - 1) lies in (2, 3) and reaches p / q after N + 3 steps of mirrorStep lam. " +
                        "The coefficients mu_j = r bSeq j are integers, and the growth bound gives the inequality of the existence of a root.")),
                    Paragraph(Text(
                        "Evenness of N is needed. For odd N, r bSeq N < 0 (hand derivation: the sign of bSeq alternates from bSeq 1 on), while at a positive root the identity gives gamma times a positive number equal to (mu_N - 1) lam^N, so mu_N > 1 when gamma = q r > 0; hence M has no positive root. " +
                        "The identity and the address at a root hold for every N. " +
                        "Every lam of this family has a real conjugate above 1: for the quadratic case this is immediate, since the other root is n / lam; for higher degree it is a hand derivation from a Rouche estimate on the unit circle and is not formalized. " +
                        "So these examples do not contradict the frozen classification, and they show that a condition excluding other positive real conjugates is relevant."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-integral-family-fails"),
                DeclarationHandle.Create(Module + "integer_family_classification_fails"),
                H("Failure of the classification for the integer family"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Under the hypotheses of the growth bound, if p / q is on the trivial list, then some algebraic integer lam in (0, 1) is a root of M (q r) (p / q) N for which the rational classification fails. " +
                    "It is the rational theorem above with gamma = q r and rho = p / q. Since the degree N can be any even number at least 4 (and 2 outside the exception), the failure occurs in every even degree."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "Classification of the statements: the content is in the identity, the address from the relation, integrality, the root in the unit interval, the quadratic closed form and the growth bound; " +
                "the address at a root, the integer quadratic form, the quadratic sufficient condition, the rational failure, the quadratic and integer-family failures, the main theorem of the family and the real form of mu_bridge combine these with iterate_eq_two of the mirror-line module and the fact that rationals in (2, 3) are not on the trivial list.")))));
}
