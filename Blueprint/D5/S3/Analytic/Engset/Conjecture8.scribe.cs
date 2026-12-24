using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Engset;

internal sealed class Conjecture8Document : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Analytic/Engset/Conjecture8.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Convexity/azimzadehcarpenter2016engset");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The finite limits of the Engset quotient define a convex function on the full nonnegative half-line.",
        H("Global convexity of the Engset function"),
        Blocks(
            Describe.Lean(DescribeId.Create("engset-raw-domain"),
                DeclarationHandle.Create(Owner + "rawDomain"), H("Raw domain of the quotient"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("For natural numbers N and m and real alpha, the domain consists of "
                    + "real t where 1 − alpha(1 − t) and the sum S(t) are both nonzero. Here "
                    + "M(t) = alpha/(1 − alpha(1 − t)) and S(t) = sum from r = 0 to m of "
                    + "binom(N − 1,r) M(t)^r."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("engset-raw-quotient"),
                DeclarationHandle.Create(Owner + "raw"), H("Engset quotient"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("For natural N and m and real alpha and t, the expression is "
                    + "binom(N − 1,m) M(t)^m / S(t). The source interprets it on the raw domain."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("engset-conjecture-eight"),
                DeclarationHandle.Create(Owner + "conjecture8"), H("Conjecture 8"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For every pair of natural numbers N and m with 0 < m < N "
                        + "and every real alpha > 0, there exists f from the reals to the reals. "
                        + "For each real P ≥ 0 the neighborhood filter at P within the raw domain "
                        + "with P removed is nontrivial, and the quotient tends along it to the finite "
                        + "real value f(P). The function f is convex on [0, ∞).")),
                    Paragraph(Text("Set y = t + 1/alpha and C = binom(N − 1,m). Away from "
                        + "t = 1 − 1/alpha, the denominator is M(t)^m H(y), where H(y) is "
                        + "the sum from r = 0 to m of binom(N − 1,r) (y − 1)^(m − r). "
                        + "The binomial theorem gives H(y) = y^m when N = m + 1. When N ≥ m + 2, "
                        + "Pascal's identity gives the coefficients a_k = binom(N − 2 − k,m − k) "
                        + "of y^k for 0 ≤ k ≤ m. Extend the coefficients by zero above m. "
                        + "Both cases give H(y) > 0 for y > 0.")),
                    Paragraph(Text("Near each P ≥ 0, every point other than the pole lies in the raw "
                        + "domain and the quotient equals C/H(t + 1/alpha). Removing P yields the "
                        + "ordinary two-sided punctured neighborhood filter. Thus the limit is the "
                        + "continuous polynomial reciprocal, including at P = 0. At the pole "
                        + "the translated argument is 1 and H(1) = C, so the value is 1 whenever "
                        + "the pole lies on the half-line. This includes the endpoint pole at alpha = 1.")),
                    Paragraph(Text("The coefficient-ratio method is Azimzadeh and Carpenter's Lemma 11. "
                        + "Karp and Sitnik's Lemma 1 uses the same pairing of unequal indices. "
                        + "Here the polynomials are A = H' and B = (yH)', so AB' − A'B equals "
                        + "2(H')^2 − HH''. The coefficients are log-concave with interval support. Apply "),
                        Ref("D5/S3/Analytic/KarpZhangReciprocal/Result.balanced_step"),
                        Text(" at total index i + j + 1 and left index i to see that "
                            + "a_(i+1) a_j − a_i a_(j+1) ≥ 0 for i < j. In the paired finite sum "
                            + "the term (m − 1,m) is strictly positive at y > 0 because a_m = 1 "
                            + "and a_(m+1) = 0.")),
                    Paragraph(Text("The reciprocal extension has positive second derivative throughout "
                        + "P > −1/alpha. Its strict convexity on the closed nonnegative half-line "
                        + "gives the source's convexity conclusion."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("azimzadeh-carpenter-2016-engset-convexity"),
                    ResolutionKind.Proved))),
        anchors: [
            Anchor.ParseCanonical("lit/azimzadehcarpenter2016engset"),
            Anchor.ParseCanonical("lit/karpsitnik2010logconvexity")]));
}
