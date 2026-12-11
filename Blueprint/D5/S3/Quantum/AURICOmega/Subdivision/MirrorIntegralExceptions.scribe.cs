using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Subdivision;

internal sealed class MirrorIntegralExceptionsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/Subdivision/MirrorIntegralExceptions.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For real gamma, rho >= 0 and N, every positive root lam of the monic polynomial M gamma rho N sends 2 + 2 gamma / (mu_N - 1), a point of (2, 3), to rho in N + 3 mirror-line steps; for rational gamma and rho and a positive real root lam of M gamma rho N, if rho reaches 1 or 2 then the classification of rational starts fails for lam; such roots exist in (0, 1) and are algebraic integers when gamma > 0, rho >= 0, gamma (rho + 2N + 3) < mu_N - 1 and mu_j is an integer for j < N; this holds for M (q r) (p / q) N for all integers q, r >= 1 and p with p / q on the trivial list and every even N >= 2, outside N = 2, r = 1, p = 1, q <= 2.",
        H("Algebraic integers for which the rational classification fails"),
        Blocks(
            Paragraph(Text(
                "The mirror-line reading mirrorStep lam sends t > 2 to lam (t - 2), the corner step, and t <= 2 to 2 / t - 1, the central step. " +
                "A rational start q has a finite address when its orbit reaches 1 or 2. The trivial list consists of q = 1 and the solutions of 4 (-2)^k (q - 1) = q + 2; its values are 1 and 2, 2/3, 6/5, 10/11, 22/21, ..., all in [2/3, 2]. " +
                "Every point on the list reaches 1 or 2 for every multiplier (iterate_eq_two of the mirror-line module), and the frozen classification states that for lam <= 0, or for lam with a real conjugate below -1, the rational starts with a finite address are exactly the trivial list. " +
                "This module shows that the classification fails for many algebraic integers lam in (0, 1): it gives explicit rational starts in (2, 3), which are not on the list, whose orbit reaches a point of the list.")),
            Paragraph(Text(
                "Mechanism. For lam > 0 the corner step is undone by h(u) = u / lam + 2, and lam^k h^k(e) = e + 2 (lam + ... + lam^k). " +
                "A start 2 + x whose orbit takes one corner step, one central step and then j + 1 corner steps reaches e >= 0 exactly along the relation x (e + 2 (lam + ... + lam^j) + 3 lam^(j+1)) = 2 lam^j. " +
                "The polynomials M gamma rho N are built so that this relation holds at their positive roots with j = N, e = rho and x = 2 gamma / (mu_N - 1). " +
                "At such a root with rho >= 0 the start lies in (2, 3); the conditions on gamma and rho give a root in (0, 1), which is an algebraic integer when the first N coefficients are integers.")),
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
                    "The identity is polynomial, and it is stated over the reals because every use in the module is real."))),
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
                Blocks(
                    Paragraph(Text(
                        "Let gamma, rho, lam be real with rho >= 0 and lam > 0, and let lam be a root of M gamma rho N. Then 0 < 2 gamma / (mu_N - 1) < 1, and 2 + 2 gamma / (mu_N - 1) reaches rho after N + 3 steps of mirrorStep lam. " +
                        "There is no hypothesis on gamma or N. For N = 0 there is no root, since M = 1. For gamma = 0 the polynomial is y^N, which has no positive root. For N >= 1 the identity at the root gives (mu_N - 1) lam^N = gamma (rho + 2 (lam + ... + lam^N) + 3 lam^(N+1)), whose right factor exceeds 2 lam^N > 0, so mu_N != 1 and 2 gamma / (mu_N - 1) = 2 lam^N / (rho + 2 (lam + ... + lam^N) + 3 lam^(N+1)), which lies in (0, 1). " +
                        "This is the relation of the previous theorem with j = N, e = rho and x = 2 gamma / (mu_N - 1), so the start lies in (2, 3) and reaches rho.")),
                    Paragraph(Text(
                        "The hypothesis rho >= 0 is needed: for (gamma, rho, N) = (1, -10, 1) the polynomial is y - 10 with the root lam = 10, and the start 64/31 goes to 20/31, 21/10, 1 and 1, so after 4 steps it is at 1 and not at rho. The hypothesis lam > 0 is needed: (gamma, rho, N, lam) = (1, 1, 1, -1) is a root of y + 1, and 2 gamma / (mu_1 - 1) = -1. " +
                        "For (T, n) = (1, -1), that is gamma = -1/5, rho = 5 and N = 2, the polynomial is y^2 - y - 1, the golden ratio lam = (1 + sqrt 5) / 2 is a positive root, and the start 2.2 reaches 5 in five steps. " +
                        "These examples are exact hand computations and are not compiled."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-integral-integral"),
                DeclarationHandle.Create(Module + "isIntegral_of_M_root"),
                H("Integrality"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "If mu gamma rho j is an integer for every j < N, every real root of M gamma rho N is an algebraic integer: it is a root of the monic integer polynomial X^N + z_(N-1) X^(N-1) + ... + z_0. " +
                    "When gamma = u / w in lowest terms is not an integer, the condition is a congruence condition: mu_0 = rho gamma is an integer and w must divide each 2 - 3 mu_j for j < N - 1 (hand derivation from the recursion)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-integral-exists"),
                DeclarationHandle.Create(Module + "M_root_exists"),
                H("A root in the unit interval"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let gamma > 0 and rho >= 0 with gamma (rho + 2N + 3) < mu_N - 1. Then M gamma rho N has a root in (0, 1). " +
                        "The inequality forces N >= 2: for N = 0 it reads 3 gamma < -1, and for N = 1 it reads 3 gamma + gamma rho + 3 rho gamma^2 + 1 < 0, both impossible. " +
                        "Put y0 = gamma / (mu_N - 1), which lies in (0, 1) since mu_N - 1 > gamma (rho + 2N + 3) >= 7 gamma. At y0 the identity gives (3 gamma y0 + 1) M(y0) = gamma (rho + 2 (y0 + ... + y0^N) + 3 y0^(N+1)) - gamma y0^(N-1), which is positive because y0^(N-1) <= y0; at y = 1 it gives (3 gamma + 1) M(1) = gamma (rho + 2N + 3) - (mu_N - 1) < 0. The intermediate value theorem gives a root in (y0, 1). " +
                        "The lower bound y0 is a by-product of the proof and is not sharp, so the statement keeps the interval (0, 1).")),
                    Paragraph(Text(
                        "The hypothesis gamma > 0 is needed: (gamma, rho, N) = (-1, 0, 0) satisfies the inequality and M = 1. The hypothesis rho >= 0 is needed: (gamma, rho, N) = (2, -1, 1) satisfies the inequality (8 < 15) and M = y - 2. These are exact hand computations and are not compiled."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-integral-not-classified"),
                DeclarationHandle.Create(Module + "not_classified_of_root"),
                H("Failure of the classification at a root"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let gamma, rho be rational and let lam > 0 be a real root of M gamma rho N. If rho reaches 1 or 2 under mirrorStep lam, then the rational starts that reach 1 or 2 are not exactly the trivial list. " +
                        "A start that reaches 1 or 2 is positive, so rho > 0. The start s = 2 + 2 gamma / (mu_N - 1) of the address at a root is rational, above 2, and reaches rho, hence reaches 1 or 2. Numbers on the trivial list are at most 2: a point on the list reaches 1 or 2 for every multiplier, while under the multiplier 0 a point above 2 goes to 0 and then stays non-positive; so s is not on the list. " +
                        "No inequality, no sign of gamma, no integrality and no bound lam < 1 is used. When the classification holds for lam, as for the multipliers of the frozen classification theorems, the hypothesis on rho must therefore fail. " +
                        "The hypothesis lam > 0 is needed: (gamma, rho, N) = (1, 1, 1) gives M = y + 1 with the root lam = -1, and rho = 1 reaches 1, but for lam <= 0 the classification holds by the frozen theorem of the mirror-line module (exact hand computation, not compiled).")),
                    Paragraph(Text(
                        "Quadratic instance. For integers T != 0 and n, gamma = T / (3n - 2), rho = n (3n - 2) / T and N = 2 give mu_0 = n and mu_1 = -T, so M = y^2 - T y + n, and s = 2 + 2T / (3T^2 + 2T - 3n + 2). So for a positive root lam of y^2 - T y + n, if n (3n - 2) / T reaches 1 or 2, the classification fails for lam. With T > 0 the endpoint n (3n - 2) / T is non-negative, and by the address at a root this s lies in (2, 3) and reaches rho in five steps. These coefficient computations are hand derivations from the recursion and are not compiled."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-integral-rational"),
                DeclarationHandle.Create(Module + "classification_fails_of_family"),
                H("Failure of the classification for rational parameters"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let gamma be a positive rational and rho a rational on the trivial list with gamma (rho + 2N + 3) < mu_N - 1, such that mu gamma rho j is an integer for every j < N. Then some algebraic integer lam in (0, 1) is a root of M gamma rho N over R, and for this lam the rational starts that reach 1 or 2 are not exactly the trivial list. " +
                        "rho > 0 and N >= 1 are not assumed: a number on the trivial list is positive, and the inequality forces N >= 2. " +
                        "The proof is the existence of a root in the unit interval, integrality of the root, the failure of the classification at a root, and iterate_eq_two of the mirror-line module for rho.")),
                    Paragraph(Text(
                        "The hypothesis gamma > 0 is needed: (gamma, rho, N) = (-1, 1, 0) satisfies the other hypotheses and M = 1 has no root. The inequality is needed: (gamma, rho, N) = (1, 1, 2) satisfies the other hypotheses and M = y^2 - y + 1 has no real root. The integrality hypothesis is used only for the conclusion that lam is an algebraic integer: (3/2, 1, 2) satisfies the other hypotheses, M = y^2 - (15/4) y + 3/2, the root (15 - sqrt 129) / 8 of 4y^2 - 15y + 6 lies in (0, 1) and is not an algebraic integer, and the classification still fails for it by the previous theorem. These are exact hand computations and are not compiled.")),
                    Paragraph(Text(
                        "Degree and conjugates (hand derivation, not compiled). On the unit circle |gamma (rho + 2 (y + ... + y^N) + 3 y^(N+1))| <= gamma (rho + 2N + 3) < mu_N - 1, so by Rouche's theorem (3 gamma y + 1) M has exactly N zeros in the open unit disc and none on the circle. " +
                        "If gamma < 1/3, all N roots of M are in the open disc and |M(0)| < 1, which contradicts M(0) = rho gamma being a positive integer; gamma = 1/3 would put the zero -1 on the circle. Hence gamma > 1/3 and M has exactly one root outside the closed disc; it is real because it is unpaired, and it is above 1 because M is monic and M(1) < 0 by the identity at y = 1. " +
                        "A monic integer factor of M with all roots in the open disc would have constant term 0, but M(0) != 0; so M is irreducible over Q, lam has degree exactly N, and exactly one conjugate of lam lies outside the closed unit disc, a Pisot number. In particular the integer family gives multipliers of every even degree."))),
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
                        "These values are exact hand computations and are not compiled.")),
                    Paragraph(Text(
                        "The hypothesis n >= 1 is needed: (T, n) = (5, -1) has rho = 1 and n + 2 <= T, but y^2 - 5y - 1 has no root in (0, 1). " +
                        "The hypothesis n + 2 <= T is needed: (T, n) = (1, 1) has rho = 1, but y^2 - y + 1 has no real root. " +
                        "These are exact hand computations and are not compiled."))),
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
                        "The positivity hypotheses are needed. At N = 2, bSeq 2 is -4 at (p, q, r) = (0, 1, 1) and 2 at (1, 1, 0), below p + 7q + 2 = 9 and 10, and neither triple is in the excluded case. For q, (p, q, r, N) = (1, 0, 1, 4) is outside the excluded case and bSeq 4 = 0 < 3 = p + 11q + 2. " +
                        "These are exact hand computations and are not compiled."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-integral-family"),
                DeclarationHandle.Create(Module + "integer_family_main"),
                H("The integer family for every even N"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Under the hypotheses of the growth bound, some algebraic integer lam in (0, 1) is a root of M (q r) (p / q) N, and the rational x0 = 2 + 2 q r / (r bSeq p q r N - 1) lies in (2, 3) and reaches p / q after N + 3 steps of mirrorStep lam. " +
                        "The coefficients mu_j = r bSeq j are integers, and the growth bound gives the inequality of the existence of a root.")),
                    Paragraph(Text(
                        "Evenness of N is needed. For odd N, r bSeq N < 0 (hand derivation: the sign of bSeq alternates from bSeq 1 on), while at a positive root the identity gives gamma times a positive number equal to (mu_N - 1) lam^N, so mu_N > 1 when gamma = q r > 0; hence M has no positive root. " +
                        "The identity and the address at a root hold for every N. " +
                        "The positivity hypotheses are needed: (p, q, r, N) = (0, 1, 1, 2) gives M = y^2 + 2y, which has no root in (0, 1), and q = 0 or r = 0 gives gamma = 0 and M = y^N (exact hand computations, not compiled). " +
                        "The degree of lam and its conjugate outside the unit disc are described by the hand derivation in the entry on rational parameters. " +
                        "So these examples do not contradict the frozen classification, and they show that a condition excluding other positive real conjugates is relevant."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-integral-family-fails"),
                DeclarationHandle.Create(Module + "integer_family_classification_fails"),
                H("Failure of the classification for the integer family"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let q, r >= 1 be integers and let N >= 2 be even, outside the case N = 2, r = 1, p = 1, q <= 2. If p / q is on the trivial list, then some algebraic integer lam in (0, 1) is a root of M (q r) (p / q) N for which the rational classification fails. " +
                    "p >= 1 is not assumed: p / q on the list is positive and q >= 1, so p >= 1. " +
                    "It is the rational theorem above with gamma = q r and rho = p / q. The degree of these multipliers is described by the hand derivation in the entry on rational parameters."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "Classification of the statements: the content is in the identity, the address from the relation, the address and interval at a root, integrality, the root in the unit interval, the failure of the classification at a root and the growth bound; " +
                "the rational failure, the quadratic and integer-family failures and the main theorem of the family combine these with iterate_eq_two of the mirror-line module.")))));
}
